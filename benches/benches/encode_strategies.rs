//! Benchmark four encoding strategies against alloy-rlp baseline.
//!
//! 1. Two-pass (alloy-style): length() then encode()
//! 2. Backpatching: write payload, backpatch list header
//! 3. Stack bookkeeping: current RlpBuf but with inline arrays
//! 4. Hybrid: const-size fields skip length(), variable fields use two-pass

use std::hint::black_box;

use criterion::{Criterion, criterion_group, criterion_main};

// ─── Shared test data ────────────────────────────────────────────────────────

struct SimpleStruct {
    hash1: [u8; 32],
    hash2: [u8; 32],
    value: u64,
}

struct Transaction {
    nonce: u64,
    gas_price: u64,
    gas_limit: u64,
    to: [u8; 20],
    value: u64,
    data: Vec<u8>,
    v: u64,
    r: [u8; 32],
    s: [u8; 32],
}

struct BlockHeader {
    parent_hash: [u8; 32],
    uncles_hash: [u8; 32],
    coinbase: [u8; 20],
    state_root: [u8; 32],
    transactions_root: [u8; 32],
    receipts_root: [u8; 32],
    logs_bloom: [u8; 32],
    difficulty: u64,
    number: u64,
    gas_limit: u64,
    gas_used: u64,
    timestamp: u64,
    extra_data: Vec<u8>,
    mix_hash: [u8; 32],
    nonce: u64,
    base_fee: u64,
}

fn simple_struct() -> SimpleStruct {
    SimpleStruct {
        hash1: [0xAA; 32],
        hash2: [0xBB; 32],
        value: 1_000_000,
    }
}

fn transaction() -> Transaction {
    Transaction {
        nonce: 42,
        gas_price: 20_000_000_000,
        gas_limit: 21_000,
        to: [0xCC; 20],
        value: 1_000_000_000_000_000_000,
        data: vec![],
        v: 27,
        r: [0xDD; 32],
        s: [0xEE; 32],
    }
}

fn block_header() -> BlockHeader {
    BlockHeader {
        parent_hash: [0x11; 32],
        uncles_hash: [0x22; 32],
        coinbase: [0x33; 20],
        state_root: [0x44; 32],
        transactions_root: [0x55; 32],
        receipts_root: [0x66; 32],
        logs_bloom: [0x77; 32],
        difficulty: 1_000_000_000,
        number: 15_000_000,
        gas_limit: 30_000_000,
        gas_used: 15_000_000,
        timestamp: 1_700_000_000,
        extra_data: vec![0x88; 32],
        mix_hash: [0x99; 32],
        nonce: 0,
        base_fee: 30_000_000_000,
    }
}

// ─── Shared encoding helpers ─────────────────────────────────────────────────

#[inline]
fn byte_length(value: usize) -> usize {
    if value == 0 {
        0
    } else {
        (usize::BITS as usize - value.leading_zeros() as usize).div_ceil(8)
    }
}

#[inline]
fn list_header_len(payload_len: usize) -> usize {
    if payload_len < 56 {
        1
    } else {
        1 + byte_length(payload_len)
    }
}

#[inline]
fn uint_encoded_len(x: u64) -> usize {
    if x < 0x80 {
        1
    } else {
        let significant_len = 8 - (x.leading_zeros() / 8) as usize;
        1 + significant_len
    }
}

#[inline]
fn write_uint(x: u64, out: &mut Vec<u8>) {
    if x == 0 {
        out.push(0x80);
    } else if x < 0x80 {
        out.push(x as u8);
    } else {
        let be = x.to_be_bytes();
        let start = (x.leading_zeros() / 8) as usize;
        let significant = &be[start..];
        out.push(0x80 + significant.len() as u8);
        out.extend_from_slice(significant);
    }
}

#[inline]
fn write_fixed_bytes<const N: usize>(arr: &[u8; N], out: &mut Vec<u8>) {
    if N <= 55 {
        out.push(0x80 + N as u8);
        out.extend_from_slice(arr);
    } else {
        let len_bytes = byte_length(N);
        out.push(0xB7 + len_bytes as u8);
        let be = N.to_be_bytes();
        let start = core::mem::size_of::<usize>() - len_bytes;
        out.extend_from_slice(&be[start..]);
        out.extend_from_slice(arr);
    }
}

#[inline]
fn write_byte_slice(bytes: &[u8], out: &mut Vec<u8>) {
    match bytes.len() {
        0 => out.push(0x80),
        1 if bytes[0] < 0x80 => out.push(bytes[0]),
        len @ 1..=55 => {
            out.push(0x80 + len as u8);
            out.extend_from_slice(bytes);
        }
        len => {
            let len_bytes = byte_length(len);
            out.push(0xB7 + len_bytes as u8);
            let be = len.to_be_bytes();
            let start = core::mem::size_of::<usize>() - len_bytes;
            out.extend_from_slice(&be[start..]);
            out.extend_from_slice(bytes);
        }
    }
}

#[inline]
fn write_list_header(payload_len: usize, out: &mut Vec<u8>) {
    if payload_len < 56 {
        out.push(0xC0 + payload_len as u8);
    } else {
        let len_bytes = byte_length(payload_len);
        out.push(0xF7 + len_bytes as u8);
        let be = payload_len.to_be_bytes();
        let start = core::mem::size_of::<usize>() - len_bytes;
        out.extend_from_slice(&be[start..]);
    }
}

#[inline]
fn byte_slice_encoded_len(bytes: &[u8]) -> usize {
    match bytes.len() {
        0 => 1,
        1 if bytes[0] < 0x80 => 1,
        len @ 1..=55 => 1 + len,
        len => 1 + byte_length(len) + len,
    }
}

// ─── Strategy 1: Two-pass (alloy-style) ─────────────────────────────────────

mod two_pass {
    use super::*;

    #[inline]
    pub fn encode_simple(s: &SimpleStruct) -> Vec<u8> {
        let payload = 33 + 33 + uint_encoded_len(s.value);
        let total = list_header_len(payload) + payload;
        let mut out = Vec::with_capacity(total);
        write_list_header(payload, &mut out);
        write_fixed_bytes(&s.hash1, &mut out);
        write_fixed_bytes(&s.hash2, &mut out);
        write_uint(s.value, &mut out);
        out
    }

    #[inline]
    pub fn encode_transaction(tx: &Transaction) -> Vec<u8> {
        let payload = uint_encoded_len(tx.nonce)
            + uint_encoded_len(tx.gas_price)
            + uint_encoded_len(tx.gas_limit)
            + 21 // [u8; 20]
            + uint_encoded_len(tx.value)
            + byte_slice_encoded_len(&tx.data)
            + uint_encoded_len(tx.v)
            + 33 // [u8; 32]
            + 33; // [u8; 32]
        let total = list_header_len(payload) + payload;
        let mut out = Vec::with_capacity(total);
        write_list_header(payload, &mut out);
        write_uint(tx.nonce, &mut out);
        write_uint(tx.gas_price, &mut out);
        write_uint(tx.gas_limit, &mut out);
        write_fixed_bytes(&tx.to, &mut out);
        write_uint(tx.value, &mut out);
        write_byte_slice(&tx.data, &mut out);
        write_uint(tx.v, &mut out);
        write_fixed_bytes(&tx.r, &mut out);
        write_fixed_bytes(&tx.s, &mut out);
        out
    }

    #[inline]
    pub fn encode_block_header(bh: &BlockHeader) -> Vec<u8> {
        let payload = 33
            + 33
            + 21
            + 33
            + 33
            + 33
            + 33
            + uint_encoded_len(bh.difficulty)
            + uint_encoded_len(bh.number)
            + uint_encoded_len(bh.gas_limit)
            + uint_encoded_len(bh.gas_used)
            + uint_encoded_len(bh.timestamp)
            + byte_slice_encoded_len(&bh.extra_data)
            + 33
            + uint_encoded_len(bh.nonce)
            + uint_encoded_len(bh.base_fee);
        let total = list_header_len(payload) + payload;
        let mut out = Vec::with_capacity(total);
        write_list_header(payload, &mut out);
        write_fixed_bytes(&bh.parent_hash, &mut out);
        write_fixed_bytes(&bh.uncles_hash, &mut out);
        write_fixed_bytes(&bh.coinbase, &mut out);
        write_fixed_bytes(&bh.state_root, &mut out);
        write_fixed_bytes(&bh.transactions_root, &mut out);
        write_fixed_bytes(&bh.receipts_root, &mut out);
        write_fixed_bytes(&bh.logs_bloom, &mut out);
        write_uint(bh.difficulty, &mut out);
        write_uint(bh.number, &mut out);
        write_uint(bh.gas_limit, &mut out);
        write_uint(bh.gas_used, &mut out);
        write_uint(bh.timestamp, &mut out);
        write_byte_slice(&bh.extra_data, &mut out);
        write_fixed_bytes(&bh.mix_hash, &mut out);
        write_uint(bh.nonce, &mut out);
        write_uint(bh.base_fee, &mut out);
        out
    }
}

// ─── Strategy 2: Backpatching ────────────────────────────────────────────────

mod backpatch {
    use super::*;

    /// Reserve space for list header, write payload, backpatch.
    /// We reserve `max_header` bytes. After writing, if actual header is smaller,
    /// we shift the payload left.
    #[inline]
    fn begin_list(out: &mut Vec<u8>, max_header: usize) -> (usize, usize) {
        let header_pos = out.len();
        // Reserve max_header bytes
        out.resize(out.len() + max_header, 0);
        (header_pos, max_header)
    }

    #[inline]
    fn end_list(out: &mut Vec<u8>, header_pos: usize, reserved: usize) {
        let payload_len = out.len() - header_pos - reserved;
        let actual_header_len = list_header_len(payload_len);

        if actual_header_len < reserved {
            // Shift payload left to close the gap
            let gap = reserved - actual_header_len;
            let payload_start = header_pos + reserved;
            out.copy_within(
                payload_start..payload_start + payload_len,
                header_pos + actual_header_len,
            );
            out.truncate(out.len() - gap);
        }

        // Write header
        if payload_len < 56 {
            out[header_pos] = 0xC0 + payload_len as u8;
        } else {
            let len_bytes = byte_length(payload_len);
            out[header_pos] = 0xF7 + len_bytes as u8;
            let be = payload_len.to_be_bytes();
            let start = core::mem::size_of::<usize>() - len_bytes;
            out[header_pos + 1..header_pos + 1 + len_bytes].copy_from_slice(&be[start..]);
        }
    }

    #[inline]
    pub fn encode_simple(s: &SimpleStruct) -> Vec<u8> {
        let mut out = Vec::with_capacity(80);
        let (pos, res) = begin_list(&mut out, 2); // payload ~70, header = 2
        write_fixed_bytes(&s.hash1, &mut out);
        write_fixed_bytes(&s.hash2, &mut out);
        write_uint(s.value, &mut out);
        end_list(&mut out, pos, res);
        out
    }

    #[inline]
    pub fn encode_transaction(tx: &Transaction) -> Vec<u8> {
        let mut out = Vec::with_capacity(120);
        let (pos, res) = begin_list(&mut out, 2); // payload ~108, header = 2
        write_uint(tx.nonce, &mut out);
        write_uint(tx.gas_price, &mut out);
        write_uint(tx.gas_limit, &mut out);
        write_fixed_bytes(&tx.to, &mut out);
        write_uint(tx.value, &mut out);
        write_byte_slice(&tx.data, &mut out);
        write_uint(tx.v, &mut out);
        write_fixed_bytes(&tx.r, &mut out);
        write_fixed_bytes(&tx.s, &mut out);
        end_list(&mut out, pos, res);
        out
    }

    #[inline]
    pub fn encode_block_header(bh: &BlockHeader) -> Vec<u8> {
        let mut out = Vec::with_capacity(300);
        let (pos, res) = begin_list(&mut out, 3); // payload ~280, header = 3
        write_fixed_bytes(&bh.parent_hash, &mut out);
        write_fixed_bytes(&bh.uncles_hash, &mut out);
        write_fixed_bytes(&bh.coinbase, &mut out);
        write_fixed_bytes(&bh.state_root, &mut out);
        write_fixed_bytes(&bh.transactions_root, &mut out);
        write_fixed_bytes(&bh.receipts_root, &mut out);
        write_fixed_bytes(&bh.logs_bloom, &mut out);
        write_uint(bh.difficulty, &mut out);
        write_uint(bh.number, &mut out);
        write_uint(bh.gas_limit, &mut out);
        write_uint(bh.gas_used, &mut out);
        write_uint(bh.timestamp, &mut out);
        write_byte_slice(&bh.extra_data, &mut out);
        write_fixed_bytes(&bh.mix_hash, &mut out);
        write_uint(bh.nonce, &mut out);
        write_uint(bh.base_fee, &mut out);
        end_list(&mut out, pos, res);
        out
    }
}

// ─── Strategy 3: Stack bookkeeping (inline arrays instead of Vec) ────────────

mod stack_buf {
    use super::*;

    struct StackRlpBuf {
        data: Vec<u8>,
        // Stack of open list start offsets (max 8 nesting levels)
        list_offsets: [usize; 8],
        list_depth: usize,
        // Completed list headers: (offset, payload_size)
        completed: [(usize, usize); 16],
        completed_len: usize,
    }

    impl StackRlpBuf {
        #[inline]
        fn new() -> Self {
            Self {
                data: Vec::new(),
                list_offsets: [0; 8],
                list_depth: 0,
                completed: [(0, 0); 16],
                completed_len: 0,
            }
        }

        #[inline]
        fn begin_list(&mut self) {
            self.list_offsets[self.list_depth] = self.data.len();
            self.list_depth += 1;
        }

        #[inline]
        fn end_list(&mut self) {
            self.list_depth -= 1;
            let offset = self.list_offsets[self.list_depth];
            let payload_size = self.data.len() - offset;
            let nested_header_bytes: usize = self.completed[..self.completed_len]
                .iter()
                .filter(|(off, _)| *off >= offset)
                .map(|(_, size)| list_header_len(*size))
                .sum();
            self.completed[self.completed_len] = (offset, payload_size + nested_header_bytes);
            self.completed_len += 1;
        }

        #[inline]
        fn put_u8(&mut self, byte: u8) {
            self.data.push(byte);
        }

        #[inline]
        fn put_bytes(&mut self, bytes: &[u8]) {
            self.data.extend_from_slice(bytes);
        }

        fn finish(mut self) -> Vec<u8> {
            if self.completed_len == 0 {
                return self.data;
            }

            let completed = &mut self.completed[..self.completed_len];
            completed.sort_by(|a, b| a.0.cmp(&b.0).then(b.1.cmp(&a.1)));

            let total_header_bytes: usize = completed
                .iter()
                .map(|(_, size)| list_header_len(*size))
                .sum();
            let total_size = self.data.len() + total_header_bytes;

            let mut out = Vec::with_capacity(total_size);
            let mut data_pos = 0;
            let mut header_buf = [0u8; 9];

            for &(offset, payload_size) in completed.iter() {
                if offset > data_pos {
                    out.extend_from_slice(&self.data[data_pos..offset]);
                }
                data_pos = offset;

                // Write list header
                if payload_size < 56 {
                    header_buf[0] = 0xC0 + payload_size as u8;
                    out.push(header_buf[0]);
                } else {
                    let len_bytes = byte_length(payload_size);
                    header_buf[0] = 0xF7 + len_bytes as u8;
                    let be = payload_size.to_be_bytes();
                    let start = core::mem::size_of::<usize>() - len_bytes;
                    header_buf[1..1 + len_bytes].copy_from_slice(&be[start..]);
                    out.extend_from_slice(&header_buf[..1 + len_bytes]);
                }
            }

            if data_pos < self.data.len() {
                out.extend_from_slice(&self.data[data_pos..]);
            }

            out
        }
    }

    // Reuse the same helpers but write to StackRlpBuf
    #[inline]
    fn encode_uint(x: u64, buf: &mut StackRlpBuf) {
        if x == 0 {
            buf.put_u8(0x80);
        } else if x < 0x80 {
            buf.put_u8(x as u8);
        } else {
            let be = x.to_be_bytes();
            let start = (x.leading_zeros() / 8) as usize;
            let significant = &be[start..];
            buf.put_u8(0x80 + significant.len() as u8);
            buf.put_bytes(significant);
        }
    }

    #[inline]
    fn encode_fixed<const N: usize>(arr: &[u8; N], buf: &mut StackRlpBuf) {
        if N <= 55 {
            buf.put_u8(0x80 + N as u8);
            buf.put_bytes(arr);
        } else {
            let len_bytes = byte_length(N);
            buf.put_u8(0xB7 + len_bytes as u8);
            let be = N.to_be_bytes();
            let start = core::mem::size_of::<usize>() - len_bytes;
            buf.put_bytes(&be[start..]);
            buf.put_bytes(arr);
        }
    }

    #[inline]
    fn encode_bytes(bytes: &[u8], buf: &mut StackRlpBuf) {
        match bytes.len() {
            0 => buf.put_u8(0x80),
            1 if bytes[0] < 0x80 => buf.put_u8(bytes[0]),
            len @ 1..=55 => {
                buf.put_u8(0x80 + len as u8);
                buf.put_bytes(bytes);
            }
            len => {
                let len_bytes = byte_length(len);
                buf.put_u8(0xB7 + len_bytes as u8);
                let be = len.to_be_bytes();
                let start = core::mem::size_of::<usize>() - len_bytes;
                buf.put_bytes(&be[start..]);
                buf.put_bytes(bytes);
            }
        }
    }

    #[inline]
    pub fn encode_simple(s: &SimpleStruct) -> Vec<u8> {
        let mut buf = StackRlpBuf::new();
        buf.begin_list();
        encode_fixed(&s.hash1, &mut buf);
        encode_fixed(&s.hash2, &mut buf);
        encode_uint(s.value, &mut buf);
        buf.end_list();
        buf.finish()
    }

    #[inline]
    pub fn encode_transaction(tx: &Transaction) -> Vec<u8> {
        let mut buf = StackRlpBuf::new();
        buf.begin_list();
        encode_uint(tx.nonce, &mut buf);
        encode_uint(tx.gas_price, &mut buf);
        encode_uint(tx.gas_limit, &mut buf);
        encode_fixed(&tx.to, &mut buf);
        encode_uint(tx.value, &mut buf);
        encode_bytes(&tx.data, &mut buf);
        encode_uint(tx.v, &mut buf);
        encode_fixed(&tx.r, &mut buf);
        encode_fixed(&tx.s, &mut buf);
        buf.end_list();
        buf.finish()
    }

    #[inline]
    pub fn encode_block_header(bh: &BlockHeader) -> Vec<u8> {
        let mut buf = StackRlpBuf::new();
        buf.begin_list();
        encode_fixed(&bh.parent_hash, &mut buf);
        encode_fixed(&bh.uncles_hash, &mut buf);
        encode_fixed(&bh.coinbase, &mut buf);
        encode_fixed(&bh.state_root, &mut buf);
        encode_fixed(&bh.transactions_root, &mut buf);
        encode_fixed(&bh.receipts_root, &mut buf);
        encode_fixed(&bh.logs_bloom, &mut buf);
        encode_uint(bh.difficulty, &mut buf);
        encode_uint(bh.number, &mut buf);
        encode_uint(bh.gas_limit, &mut buf);
        encode_uint(bh.gas_used, &mut buf);
        encode_uint(bh.timestamp, &mut buf);
        encode_bytes(&bh.extra_data, &mut buf);
        encode_fixed(&bh.mix_hash, &mut buf);
        encode_uint(bh.nonce, &mut buf);
        encode_uint(bh.base_fee, &mut buf);
        buf.end_list();
        buf.finish()
    }
}

// ─── Strategy 4: Hybrid (const acceleration + two-pass for variable) ─────────

mod hybrid {
    use super::*;

    /// For types where all const-size fields dominate, compute the const part
    /// at compile time and only measure variable fields at runtime.
    #[inline]
    pub fn encode_simple(s: &SimpleStruct) -> Vec<u8> {
        // hash1: always 33, hash2: always 33 → const part = 66
        const CONST_PAYLOAD: usize = 33 + 33;
        let payload = CONST_PAYLOAD + uint_encoded_len(s.value);
        let total = list_header_len(payload) + payload;
        let mut out = Vec::with_capacity(total);
        write_list_header(payload, &mut out);
        write_fixed_bytes(&s.hash1, &mut out);
        write_fixed_bytes(&s.hash2, &mut out);
        write_uint(s.value, &mut out);
        out
    }

    #[inline]
    pub fn encode_transaction(tx: &Transaction) -> Vec<u8> {
        // to: 21, r: 33, s: 33 → const part = 87
        const CONST_PAYLOAD: usize = 21 + 33 + 33;
        let payload = CONST_PAYLOAD
            + uint_encoded_len(tx.nonce)
            + uint_encoded_len(tx.gas_price)
            + uint_encoded_len(tx.gas_limit)
            + uint_encoded_len(tx.value)
            + byte_slice_encoded_len(&tx.data)
            + uint_encoded_len(tx.v);
        let total = list_header_len(payload) + payload;
        let mut out = Vec::with_capacity(total);
        write_list_header(payload, &mut out);
        write_uint(tx.nonce, &mut out);
        write_uint(tx.gas_price, &mut out);
        write_uint(tx.gas_limit, &mut out);
        write_fixed_bytes(&tx.to, &mut out);
        write_uint(tx.value, &mut out);
        write_byte_slice(&tx.data, &mut out);
        write_uint(tx.v, &mut out);
        write_fixed_bytes(&tx.r, &mut out);
        write_fixed_bytes(&tx.s, &mut out);
        out
    }

    #[inline]
    pub fn encode_block_header(bh: &BlockHeader) -> Vec<u8> {
        // 7 hash fields: 33*6 + 21 = 219
        const CONST_PAYLOAD: usize = 33 + 33 + 21 + 33 + 33 + 33 + 33 + 33;
        let payload = CONST_PAYLOAD
            + uint_encoded_len(bh.difficulty)
            + uint_encoded_len(bh.number)
            + uint_encoded_len(bh.gas_limit)
            + uint_encoded_len(bh.gas_used)
            + uint_encoded_len(bh.timestamp)
            + byte_slice_encoded_len(&bh.extra_data)
            + uint_encoded_len(bh.nonce)
            + uint_encoded_len(bh.base_fee);
        let total = list_header_len(payload) + payload;
        let mut out = Vec::with_capacity(total);
        write_list_header(payload, &mut out);
        write_fixed_bytes(&bh.parent_hash, &mut out);
        write_fixed_bytes(&bh.uncles_hash, &mut out);
        write_fixed_bytes(&bh.coinbase, &mut out);
        write_fixed_bytes(&bh.state_root, &mut out);
        write_fixed_bytes(&bh.transactions_root, &mut out);
        write_fixed_bytes(&bh.receipts_root, &mut out);
        write_fixed_bytes(&bh.logs_bloom, &mut out);
        write_uint(bh.difficulty, &mut out);
        write_uint(bh.number, &mut out);
        write_uint(bh.gas_limit, &mut out);
        write_uint(bh.gas_used, &mut out);
        write_uint(bh.timestamp, &mut out);
        write_byte_slice(&bh.extra_data, &mut out);
        write_fixed_bytes(&bh.mix_hash, &mut out);
        write_uint(bh.nonce, &mut out);
        write_uint(bh.base_fee, &mut out);
        out
    }
}

// ─── Current implementation (RlpBuf-based) ───────────────────────────────────

mod current {
    use super::{BlockHeader, SimpleStruct, Transaction};

    #[inline]
    pub fn encode_simple(s: &SimpleStruct) -> Vec<u8> {
        use librlp::RlpEncode;
        let mut buf = librlp::RlpBuf::new();
        buf.list(|buf| {
            s.hash1.encode(buf);
            s.hash2.encode(buf);
            s.value.encode(buf);
        });
        buf.finish()
    }

    #[inline]
    pub fn encode_transaction(tx: &Transaction) -> Vec<u8> {
        use librlp::RlpEncode;
        let mut buf = librlp::RlpBuf::new();
        buf.list(|buf| {
            tx.nonce.encode(buf);
            tx.gas_price.encode(buf);
            tx.gas_limit.encode(buf);
            tx.to.encode(buf);
            tx.value.encode(buf);
            tx.data.encode(buf);
            tx.v.encode(buf);
            tx.r.encode(buf);
            tx.s.encode(buf);
        });
        buf.finish()
    }

    #[inline]
    pub fn encode_block_header(bh: &BlockHeader) -> Vec<u8> {
        use librlp::RlpEncode;
        let mut buf = librlp::RlpBuf::new();
        buf.list(|buf| {
            bh.parent_hash.encode(buf);
            bh.uncles_hash.encode(buf);
            bh.coinbase.encode(buf);
            bh.state_root.encode(buf);
            bh.transactions_root.encode(buf);
            bh.receipts_root.encode(buf);
            bh.logs_bloom.encode(buf);
            bh.difficulty.encode(buf);
            bh.number.encode(buf);
            bh.gas_limit.encode(buf);
            bh.gas_used.encode(buf);
            bh.timestamp.encode(buf);
            bh.extra_data.encode(buf);
            bh.mix_hash.encode(buf);
            bh.nonce.encode(buf);
            bh.base_fee.encode(buf);
        });
        buf.finish()
    }
}

// ─── alloy-rlp baseline ─────────────────────────────────────────────────────

mod alloy {
    use alloy_rlp::RlpEncodable;

    #[derive(RlpEncodable)]
    pub struct SimpleStruct {
        pub hash1: [u8; 32],
        pub hash2: [u8; 32],
        pub value: u64,
    }

    #[derive(RlpEncodable)]
    pub struct Transaction {
        pub nonce: u64,
        pub gas_price: u64,
        pub gas_limit: u64,
        pub to: [u8; 20],
        pub value: u64,
        pub data: alloy_rlp::Bytes,
        pub v: u64,
        pub r: [u8; 32],
        pub s: [u8; 32],
    }

    #[derive(RlpEncodable)]
    pub struct BlockHeader {
        pub parent_hash: [u8; 32],
        pub uncles_hash: [u8; 32],
        pub coinbase: [u8; 20],
        pub state_root: [u8; 32],
        pub transactions_root: [u8; 32],
        pub receipts_root: [u8; 32],
        pub logs_bloom: [u8; 32],
        pub difficulty: u64,
        pub number: u64,
        pub gas_limit: u64,
        pub gas_used: u64,
        pub timestamp: u64,
        pub extra_data: alloy_rlp::Bytes,
        pub mix_hash: [u8; 32],
        pub nonce: u64,
        pub base_fee: u64,
    }

    pub fn simple_struct() -> SimpleStruct {
        SimpleStruct {
            hash1: [0xAA; 32],
            hash2: [0xBB; 32],
            value: 1_000_000,
        }
    }

    pub fn transaction() -> Transaction {
        Transaction {
            nonce: 42,
            gas_price: 20_000_000_000,
            gas_limit: 21_000,
            to: [0xCC; 20],
            value: 1_000_000_000_000_000_000,
            data: alloy_rlp::Bytes::new(),
            v: 27,
            r: [0xDD; 32],
            s: [0xEE; 32],
        }
    }

    pub fn block_header() -> BlockHeader {
        BlockHeader {
            parent_hash: [0x11; 32],
            uncles_hash: [0x22; 32],
            coinbase: [0x33; 20],
            state_root: [0x44; 32],
            transactions_root: [0x55; 32],
            receipts_root: [0x66; 32],
            logs_bloom: [0x77; 32],
            difficulty: 1_000_000_000,
            number: 15_000_000,
            gas_limit: 30_000_000,
            gas_used: 15_000_000,
            timestamp: 1_700_000_000,
            extra_data: alloy_rlp::Bytes::from_static(&[0x88; 32]),
            mix_hash: [0x99; 32],
            nonce: 0,
            base_fee: 30_000_000_000,
        }
    }
}

// ─── Correctness check ──────────────────────────────────────────────────────

/// Verify all strategies produce identical output before benchmarking.
fn verify_correctness() {
    let ss = simple_struct();
    let expected = current::encode_simple(&ss);
    assert_eq!(two_pass::encode_simple(&ss), expected, "two_pass simple");
    assert_eq!(backpatch::encode_simple(&ss), expected, "backpatch simple");
    assert_eq!(stack_buf::encode_simple(&ss), expected, "stack_buf simple");
    assert_eq!(hybrid::encode_simple(&ss), expected, "hybrid simple");
    assert_eq!(
        alloy_rlp::encode(alloy::simple_struct()),
        expected,
        "alloy simple"
    );

    let tx = transaction();
    let expected = current::encode_transaction(&tx);
    assert_eq!(two_pass::encode_transaction(&tx), expected, "two_pass tx");
    assert_eq!(backpatch::encode_transaction(&tx), expected, "backpatch tx");
    assert_eq!(stack_buf::encode_transaction(&tx), expected, "stack_buf tx");
    assert_eq!(hybrid::encode_transaction(&tx), expected, "hybrid tx");
    assert_eq!(
        alloy_rlp::encode(alloy::transaction()),
        expected,
        "alloy tx"
    );

    let bh = block_header();
    let expected = current::encode_block_header(&bh);
    assert_eq!(two_pass::encode_block_header(&bh), expected, "two_pass bh");
    assert_eq!(
        backpatch::encode_block_header(&bh),
        expected,
        "backpatch bh"
    );
    assert_eq!(
        stack_buf::encode_block_header(&bh),
        expected,
        "stack_buf bh"
    );
    assert_eq!(hybrid::encode_block_header(&bh), expected, "hybrid bh");
    assert_eq!(
        alloy_rlp::encode(alloy::block_header()),
        expected,
        "alloy bh"
    );
}

// ─── Benchmarks ──────────────────────────────────────────────────────────────

fn bench_simple(c: &mut Criterion) {
    verify_correctness();

    let mut group = c.benchmark_group("encode_simple");

    let ss = simple_struct();
    let alloy_ss = alloy::simple_struct();

    group.bench_function("current", |b| {
        b.iter(|| black_box(current::encode_simple(black_box(&ss))))
    });
    group.bench_function("two_pass", |b| {
        b.iter(|| black_box(two_pass::encode_simple(black_box(&ss))))
    });
    group.bench_function("backpatch", |b| {
        b.iter(|| black_box(backpatch::encode_simple(black_box(&ss))))
    });
    group.bench_function("stack_buf", |b| {
        b.iter(|| black_box(stack_buf::encode_simple(black_box(&ss))))
    });
    group.bench_function("hybrid", |b| {
        b.iter(|| black_box(hybrid::encode_simple(black_box(&ss))))
    });
    group.bench_function("alloy", |b| {
        b.iter(|| black_box(alloy_rlp::encode(black_box(&alloy_ss))))
    });

    group.finish();
}

fn bench_transaction(c: &mut Criterion) {
    let mut group = c.benchmark_group("encode_tx");

    let tx = transaction();
    let alloy_tx = alloy::transaction();

    group.bench_function("current", |b| {
        b.iter(|| black_box(current::encode_transaction(black_box(&tx))))
    });
    group.bench_function("two_pass", |b| {
        b.iter(|| black_box(two_pass::encode_transaction(black_box(&tx))))
    });
    group.bench_function("backpatch", |b| {
        b.iter(|| black_box(backpatch::encode_transaction(black_box(&tx))))
    });
    group.bench_function("stack_buf", |b| {
        b.iter(|| black_box(stack_buf::encode_transaction(black_box(&tx))))
    });
    group.bench_function("hybrid", |b| {
        b.iter(|| black_box(hybrid::encode_transaction(black_box(&tx))))
    });
    group.bench_function("alloy", |b| {
        b.iter(|| black_box(alloy_rlp::encode(black_box(&alloy_tx))))
    });

    group.finish();
}

fn bench_block_header(c: &mut Criterion) {
    let mut group = c.benchmark_group("encode_bh");

    let bh = block_header();
    let alloy_bh = alloy::block_header();

    group.bench_function("current", |b| {
        b.iter(|| black_box(current::encode_block_header(black_box(&bh))))
    });
    group.bench_function("two_pass", |b| {
        b.iter(|| black_box(two_pass::encode_block_header(black_box(&bh))))
    });
    group.bench_function("backpatch", |b| {
        b.iter(|| black_box(backpatch::encode_block_header(black_box(&bh))))
    });
    group.bench_function("stack_buf", |b| {
        b.iter(|| black_box(stack_buf::encode_block_header(black_box(&bh))))
    });
    group.bench_function("hybrid", |b| {
        b.iter(|| black_box(hybrid::encode_block_header(black_box(&bh))))
    });
    group.bench_function("alloy", |b| {
        b.iter(|| black_box(alloy_rlp::encode(black_box(&alloy_bh))))
    });

    group.finish();
}

criterion_group!(benches, bench_simple, bench_transaction, bench_block_header);
criterion_main!(benches);
