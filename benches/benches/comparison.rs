use std::hint::black_box;

use criterion::{Criterion, criterion_group, criterion_main};

// ---------------------------------------------------------------------------
// Data structures for librlp
// ---------------------------------------------------------------------------

mod librlp_types {
    use librlp::{RlpDecode, RlpEncode};

    #[derive(Debug, Clone, PartialEq, RlpEncode, RlpDecode)]
    pub struct SimpleStruct {
        pub hash1: [u8; 32],
        pub hash2: [u8; 32],
        pub value: u64,
    }

    #[derive(Debug, Clone, PartialEq, RlpEncode, RlpDecode)]
    pub struct Transaction {
        pub nonce: u64,
        pub gas_price: u64,
        pub gas_limit: u64,
        pub to: [u8; 20],
        pub value: u64,
        pub data: Vec<u8>,
        pub v: u64,
        pub r: [u8; 32],
        pub s: [u8; 32],
    }

    #[derive(Debug, Clone, PartialEq, RlpEncode, RlpDecode)]
    pub struct BlockHeader {
        pub parent_hash: [u8; 32],
        pub uncles_hash: [u8; 32],
        pub coinbase: [u8; 20],
        pub state_root: [u8; 32],
        pub transactions_root: [u8; 32],
        pub receipts_root: [u8; 32],
        pub logs_bloom: [u8; 32], // simplified
        pub difficulty: u64,
        pub number: u64,
        pub gas_limit: u64,
        pub gas_used: u64,
        pub timestamp: u64,
        pub extra_data: Vec<u8>,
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
            data: vec![],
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
            extra_data: vec![0x88; 32],
            mix_hash: [0x99; 32],
            nonce: 0,
            base_fee: 30_000_000_000,
        }
    }

    pub fn large_payload() -> Vec<u8> {
        vec![0xAB; 24_000] // 24KB contract bytecode
    }
}

// ---------------------------------------------------------------------------
// Data structures for alloy-rlp
// ---------------------------------------------------------------------------

mod alloy_types {
    use alloy_rlp::{RlpDecodable, RlpEncodable};

    #[derive(Debug, Clone, PartialEq, RlpEncodable, RlpDecodable)]
    pub struct SimpleStruct {
        pub hash1: [u8; 32],
        pub hash2: [u8; 32],
        pub value: u64,
    }

    #[derive(Debug, Clone, PartialEq, RlpEncodable, RlpDecodable)]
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

    #[derive(Debug, Clone, PartialEq, RlpEncodable, RlpDecodable)]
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

// ---------------------------------------------------------------------------
// Data structures for parity-rlp
// ---------------------------------------------------------------------------

mod parity_types {
    use rlp::{Decodable, DecoderError, Encodable, Rlp, RlpStream};

    pub struct SimpleStruct {
        pub hash1: [u8; 32],
        pub hash2: [u8; 32],
        pub value: u64,
    }

    impl Encodable for SimpleStruct {
        fn rlp_append(&self, s: &mut RlpStream) {
            s.begin_list(3);
            s.append(&self.hash1.as_slice());
            s.append(&self.hash2.as_slice());
            s.append(&self.value);
        }
    }

    impl Decodable for SimpleStruct {
        fn decode(rlp: &Rlp) -> Result<Self, DecoderError> {
            let hash1_vec: Vec<u8> = rlp.val_at(0)?;
            let hash2_vec: Vec<u8> = rlp.val_at(1)?;
            let mut hash1 = [0u8; 32];
            let mut hash2 = [0u8; 32];
            hash1.copy_from_slice(&hash1_vec);
            hash2.copy_from_slice(&hash2_vec);
            Ok(SimpleStruct {
                hash1,
                hash2,
                value: rlp.val_at(2)?,
            })
        }
    }

    pub fn simple_struct() -> SimpleStruct {
        SimpleStruct {
            hash1: [0xAA; 32],
            hash2: [0xBB; 32],
            value: 1_000_000,
        }
    }
}

// ---------------------------------------------------------------------------
// Data structures for ethrex-rlp
// ---------------------------------------------------------------------------

mod ethrex_types {
    use alloy_rlp::bytes::{BufMut, Bytes};
    use ethrex_rlp::decode::RLPDecode;
    use ethrex_rlp::encode::RLPEncode;
    use ethrex_rlp::error::RLPDecodeError;
    use ethrex_rlp::structs::{Decoder, Encoder};

    pub struct SimpleStruct {
        pub hash1: [u8; 32],
        pub hash2: [u8; 32],
        pub value: u64,
    }

    impl RLPEncode for SimpleStruct {
        fn encode(&self, buf: &mut dyn BufMut) {
            Encoder::new(buf)
                .encode_field(&self.hash1)
                .encode_field(&self.hash2)
                .encode_field(&self.value)
                .finish();
        }
    }

    impl RLPDecode for SimpleStruct {
        fn decode_unfinished(rlp: &[u8]) -> Result<(Self, &[u8]), RLPDecodeError> {
            let decoder = Decoder::new(rlp)?;
            let (hash1, decoder): ([u8; 32], _) = decoder.decode_field("hash1")?;
            let (hash2, decoder): ([u8; 32], _) = decoder.decode_field("hash2")?;
            let (value, decoder): (u64, _) = decoder.decode_field("value")?;
            let rest = decoder.finish()?;
            Ok((
                SimpleStruct {
                    hash1,
                    hash2,
                    value,
                },
                rest,
            ))
        }
    }

    pub struct Transaction {
        pub nonce: u64,
        pub gas_price: u64,
        pub gas_limit: u64,
        pub to: [u8; 20],
        pub value: u64,
        pub data: Bytes,
        pub v: u64,
        pub r: [u8; 32],
        pub s: [u8; 32],
    }

    impl RLPEncode for Transaction {
        fn encode(&self, buf: &mut dyn BufMut) {
            Encoder::new(buf)
                .encode_field(&self.nonce)
                .encode_field(&self.gas_price)
                .encode_field(&self.gas_limit)
                .encode_field(&self.to)
                .encode_field(&self.value)
                .encode_field(&self.data)
                .encode_field(&self.v)
                .encode_field(&self.r)
                .encode_field(&self.s)
                .finish();
        }
    }

    impl RLPDecode for Transaction {
        fn decode_unfinished(rlp: &[u8]) -> Result<(Self, &[u8]), RLPDecodeError> {
            let decoder = Decoder::new(rlp)?;
            let (nonce, decoder): (u64, _) = decoder.decode_field("nonce")?;
            let (gas_price, decoder): (u64, _) = decoder.decode_field("gas_price")?;
            let (gas_limit, decoder): (u64, _) = decoder.decode_field("gas_limit")?;
            let (to, decoder): ([u8; 20], _) = decoder.decode_field("to")?;
            let (value, decoder): (u64, _) = decoder.decode_field("value")?;
            let (data, decoder): (Bytes, _) = decoder.decode_field("data")?;
            let (v, decoder): (u64, _) = decoder.decode_field("v")?;
            let (r, decoder): ([u8; 32], _) = decoder.decode_field("r")?;
            let (s, decoder): ([u8; 32], _) = decoder.decode_field("s")?;
            let rest = decoder.finish()?;
            Ok((
                Transaction {
                    nonce,
                    gas_price,
                    gas_limit,
                    to,
                    value,
                    data,
                    v,
                    r,
                    s,
                },
                rest,
            ))
        }
    }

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
        pub extra_data: Bytes,
        pub mix_hash: [u8; 32],
        pub nonce: u64,
        pub base_fee: u64,
    }

    impl RLPEncode for BlockHeader {
        fn encode(&self, buf: &mut dyn BufMut) {
            Encoder::new(buf)
                .encode_field(&self.parent_hash)
                .encode_field(&self.uncles_hash)
                .encode_field(&self.coinbase)
                .encode_field(&self.state_root)
                .encode_field(&self.transactions_root)
                .encode_field(&self.receipts_root)
                .encode_field(&self.logs_bloom)
                .encode_field(&self.difficulty)
                .encode_field(&self.number)
                .encode_field(&self.gas_limit)
                .encode_field(&self.gas_used)
                .encode_field(&self.timestamp)
                .encode_field(&self.extra_data)
                .encode_field(&self.mix_hash)
                .encode_field(&self.nonce)
                .encode_field(&self.base_fee)
                .finish();
        }
    }

    impl RLPDecode for BlockHeader {
        fn decode_unfinished(rlp: &[u8]) -> Result<(Self, &[u8]), RLPDecodeError> {
            let decoder = Decoder::new(rlp)?;
            let (parent_hash, decoder): ([u8; 32], _) = decoder.decode_field("parent_hash")?;
            let (uncles_hash, decoder): ([u8; 32], _) = decoder.decode_field("uncles_hash")?;
            let (coinbase, decoder): ([u8; 20], _) = decoder.decode_field("coinbase")?;
            let (state_root, decoder): ([u8; 32], _) = decoder.decode_field("state_root")?;
            let (transactions_root, decoder): ([u8; 32], _) =
                decoder.decode_field("transactions_root")?;
            let (receipts_root, decoder): ([u8; 32], _) = decoder.decode_field("receipts_root")?;
            let (logs_bloom, decoder): ([u8; 32], _) = decoder.decode_field("logs_bloom")?;
            let (difficulty, decoder): (u64, _) = decoder.decode_field("difficulty")?;
            let (number, decoder): (u64, _) = decoder.decode_field("number")?;
            let (gas_limit, decoder): (u64, _) = decoder.decode_field("gas_limit")?;
            let (gas_used, decoder): (u64, _) = decoder.decode_field("gas_used")?;
            let (timestamp, decoder): (u64, _) = decoder.decode_field("timestamp")?;
            let (extra_data, decoder): (Bytes, _) = decoder.decode_field("extra_data")?;
            let (mix_hash, decoder): ([u8; 32], _) = decoder.decode_field("mix_hash")?;
            let (nonce, decoder): (u64, _) = decoder.decode_field("nonce")?;
            let (base_fee, decoder): (u64, _) = decoder.decode_field("base_fee")?;
            let rest = decoder.finish()?;
            Ok((
                BlockHeader {
                    parent_hash,
                    uncles_hash,
                    coinbase,
                    state_root,
                    transactions_root,
                    receipts_root,
                    logs_bloom,
                    difficulty,
                    number,
                    gas_limit,
                    gas_used,
                    timestamp,
                    extra_data,
                    mix_hash,
                    nonce,
                    base_fee,
                },
                rest,
            ))
        }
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
            data: Bytes::new(),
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
            extra_data: Bytes::from_static(&[0x88; 32]),
            mix_hash: [0x99; 32],
            nonce: 0,
            base_fee: 30_000_000_000,
        }
    }
}

// ---------------------------------------------------------------------------
// Benchmarks
// ---------------------------------------------------------------------------

fn bench_encode(c: &mut Criterion) {
    let mut group = c.benchmark_group("encode");

    // Simple struct
    {
        let librlp_val = librlp_types::simple_struct();
        let alloy_val = alloy_types::simple_struct();
        let parity_val = parity_types::simple_struct();
        let ethrex_val = ethrex_types::simple_struct();

        group.bench_function("simple_struct/librlp", |b| {
            b.iter(|| black_box(librlp::RlpEncode::to_rlp(black_box(&librlp_val))))
        });
        group.bench_function("simple_struct/alloy", |b| {
            b.iter(|| black_box(alloy_rlp::encode(black_box(&alloy_val))))
        });
        group.bench_function("simple_struct/parity", |b| {
            b.iter(|| black_box(rlp::encode(black_box(&parity_val))))
        });
        group.bench_function("simple_struct/ethrex", |b| {
            b.iter(|| {
                black_box(ethrex_rlp::encode::RLPEncode::encode_to_vec(black_box(
                    &ethrex_val,
                )))
            })
        });
    }

    // Transaction
    {
        let librlp_val = librlp_types::transaction();
        let alloy_val = alloy_types::transaction();
        let ethrex_val = ethrex_types::transaction();

        group.bench_function("transaction/librlp", |b| {
            b.iter(|| black_box(librlp::RlpEncode::to_rlp(black_box(&librlp_val))))
        });
        group.bench_function("transaction/alloy", |b| {
            b.iter(|| black_box(alloy_rlp::encode(black_box(&alloy_val))))
        });
        group.bench_function("transaction/ethrex", |b| {
            b.iter(|| {
                black_box(ethrex_rlp::encode::RLPEncode::encode_to_vec(black_box(
                    &ethrex_val,
                )))
            })
        });
    }

    // Block header
    {
        let librlp_val = librlp_types::block_header();
        let alloy_val = alloy_types::block_header();
        let ethrex_val = ethrex_types::block_header();

        group.bench_function("block_header/librlp", |b| {
            b.iter(|| black_box(librlp::RlpEncode::to_rlp(black_box(&librlp_val))))
        });
        group.bench_function("block_header/alloy", |b| {
            b.iter(|| black_box(alloy_rlp::encode(black_box(&alloy_val))))
        });
        group.bench_function("block_header/ethrex", |b| {
            b.iter(|| {
                black_box(ethrex_rlp::encode::RLPEncode::encode_to_vec(black_box(
                    &ethrex_val,
                )))
            })
        });
    }

    // Large payload
    {
        let payload = librlp_types::large_payload();

        group.bench_function("large_payload/librlp", |b| {
            b.iter(|| black_box(librlp::RlpEncode::to_rlp(black_box(&payload))))
        });
        group.bench_function("large_payload/alloy", |b| {
            use alloy_rlp::Encodable;
            let payload_ref: &[u8] = &payload;
            b.iter(|| {
                let mut out = Vec::with_capacity(payload_ref.length());
                black_box(payload_ref).encode(&mut out);
                black_box(out)
            })
        });
        group.bench_function("large_payload/ethrex", |b| {
            use ethrex_rlp::encode::RLPEncode;
            let payload_ref: &[u8] = &payload;
            b.iter(|| {
                let mut out = Vec::new();
                black_box(payload_ref).encode(&mut out);
                black_box(out)
            })
        });
    }

    // Batch 1000 transactions
    {
        let librlp_tx = librlp_types::transaction();
        let alloy_tx = alloy_types::transaction();
        let ethrex_tx = ethrex_types::transaction();

        group.bench_function("batch_1000/librlp", |b| {
            b.iter(|| {
                for _ in 0..1000 {
                    black_box(librlp::RlpEncode::to_rlp(black_box(&librlp_tx)));
                }
            })
        });
        group.bench_function("batch_1000/alloy", |b| {
            b.iter(|| {
                for _ in 0..1000 {
                    black_box(alloy_rlp::encode(black_box(&alloy_tx)));
                }
            })
        });
        group.bench_function("batch_1000/ethrex", |b| {
            b.iter(|| {
                for _ in 0..1000 {
                    black_box(ethrex_rlp::encode::RLPEncode::encode_to_vec(black_box(
                        &ethrex_tx,
                    )));
                }
            })
        });
        group.bench_function("batch_1000_reuse/librlp", |b| {
            b.iter(|| {
                let mut buf = Vec::new();
                for _ in 0..1000 {
                    librlp::RlpEncode::encode_into(black_box(&librlp_tx), &mut buf);
                    black_box(&buf);
                }
            })
        });
    }

    group.finish();
}

fn bench_decode(c: &mut Criterion) {
    let mut group = c.benchmark_group("decode");

    // Simple struct
    {
        let encoded = librlp::RlpEncode::to_rlp(&librlp_types::simple_struct());

        group.bench_function("simple_struct/librlp", |b| {
            b.iter(|| {
                let mut buf: &[u8] = black_box(&encoded);
                black_box(librlp_types::SimpleStruct::decode(&mut buf).unwrap())
            })
        });
        group.bench_function("simple_struct/alloy", |b| {
            b.iter(|| {
                let mut buf: &[u8] = black_box(&encoded);
                black_box(alloy_types::SimpleStruct::decode(&mut buf).unwrap())
            })
        });
        group.bench_function("simple_struct/parity", |b| {
            b.iter(|| {
                let rlp_obj = rlp::Rlp::new(black_box(&encoded));
                black_box(parity_types::SimpleStruct::decode(&rlp_obj).unwrap())
            })
        });
        group.bench_function("simple_struct/ethrex", |b| {
            b.iter(|| {
                let (val, rest) =
                    ethrex_types::SimpleStruct::decode_unfinished(black_box(&encoded)).unwrap();
                debug_assert!(rest.is_empty());
                black_box(val)
            })
        });
    }

    // Transaction
    {
        let encoded = librlp::RlpEncode::to_rlp(&librlp_types::transaction());

        group.bench_function("transaction/librlp", |b| {
            b.iter(|| {
                let mut buf: &[u8] = black_box(&encoded);
                black_box(librlp_types::Transaction::decode(&mut buf).unwrap())
            })
        });
        group.bench_function("transaction/alloy", |b| {
            b.iter(|| {
                let mut buf: &[u8] = black_box(&encoded);
                black_box(alloy_types::Transaction::decode(&mut buf).unwrap())
            })
        });
        group.bench_function("transaction/ethrex", |b| {
            b.iter(|| {
                let (val, rest) =
                    ethrex_types::Transaction::decode_unfinished(black_box(&encoded)).unwrap();
                debug_assert!(rest.is_empty());
                black_box(val)
            })
        });
    }

    // Block header
    {
        let encoded = librlp::RlpEncode::to_rlp(&librlp_types::block_header());

        group.bench_function("block_header/librlp", |b| {
            b.iter(|| {
                let mut buf: &[u8] = black_box(&encoded);
                black_box(librlp_types::BlockHeader::decode(&mut buf).unwrap())
            })
        });
        group.bench_function("block_header/alloy", |b| {
            b.iter(|| {
                let mut buf: &[u8] = black_box(&encoded);
                black_box(alloy_types::BlockHeader::decode(&mut buf).unwrap())
            })
        });
        group.bench_function("block_header/ethrex", |b| {
            b.iter(|| {
                let (val, rest) =
                    ethrex_types::BlockHeader::decode_unfinished(black_box(&encoded)).unwrap();
                debug_assert!(rest.is_empty());
                black_box(val)
            })
        });
    }

    group.finish();
}

fn bench_lazy(c: &mut Criterion) {
    let mut group = c.benchmark_group("lazy");

    let tx_encoded = librlp::RlpEncode::to_rlp(&librlp_types::transaction());

    // Single field via RlpRef vs full decode
    group.bench_function("single_field/rlpref", |b| {
        b.iter(|| {
            let r = librlp::RlpRef::new(black_box(&tx_encoded)).unwrap();
            let nonce: u64 = r.get(0).unwrap().decode().unwrap();
            black_box(nonce)
        })
    });
    group.bench_function("single_field/full_decode", |b| {
        b.iter(|| {
            let mut buf: &[u8] = black_box(&tx_encoded);
            let tx = librlp_types::Transaction::decode(&mut buf).unwrap();
            black_box(tx.nonce)
        })
    });
    group.bench_function("single_field/alloy_full_decode", |b| {
        b.iter(|| {
            let mut buf: &[u8] = black_box(&tx_encoded);
            let tx = alloy_types::Transaction::decode(&mut buf).unwrap();
            black_box(tx.nonce)
        })
    });

    // Iterate all items
    group.bench_function("iterate/rlpref", |b| {
        b.iter(|| {
            let r = librlp::RlpRef::new(black_box(&tx_encoded)).unwrap();
            let mut count = 0u64;
            for item in r.iter().unwrap() {
                black_box(item.unwrap());
                count += 1;
            }
            black_box(count)
        })
    });

    group.finish();
}

// Import decode traits for struct benchmarks. Primitive decode benchmarks
// use fully-qualified syntax to avoid ambiguity.
use alloy_rlp::Decodable;
use ethrex_rlp::decode::RLPDecode;
use librlp::RlpDecode;
use rlp::Decodable as _;

fn bench_primitives(c: &mut Criterion) {
    let mut group = c.benchmark_group("primitives");

    // u64 encode
    {
        let val: u64 = 20_000_000_000;
        group.bench_function("encode_u64/librlp", |b| {
            b.iter(|| black_box(librlp::RlpEncode::to_rlp(black_box(&val))))
        });
        group.bench_function("encode_u64/alloy", |b| {
            b.iter(|| black_box(alloy_rlp::encode(black_box(&val))))
        });
        group.bench_function("encode_u64/ethrex", |b| {
            b.iter(|| {
                black_box(ethrex_rlp::encode::RLPEncode::encode_to_vec(black_box(
                    &val,
                )))
            })
        });
        group.bench_function("encode_u64/parity", |b| {
            b.iter(|| black_box(rlp::encode(black_box(&val))))
        });
    }

    // u64 decode
    {
        let encoded = librlp::RlpEncode::to_rlp(&20_000_000_000u64);
        group.bench_function("decode_u64/librlp", |b| {
            b.iter(|| {
                let mut buf: &[u8] = black_box(&encoded);
                black_box(<u64 as librlp::RlpDecode>::decode(&mut buf).unwrap())
            })
        });
        group.bench_function("decode_u64/alloy", |b| {
            b.iter(|| {
                let mut buf: &[u8] = black_box(&encoded);
                black_box(<u64 as alloy_rlp::Decodable>::decode(&mut buf).unwrap())
            })
        });
        group.bench_function("decode_u64/ethrex", |b| {
            b.iter(|| {
                let (val, _) =
                    <u64 as ethrex_rlp::decode::RLPDecode>::decode_unfinished(black_box(&encoded))
                        .unwrap();
                black_box(val)
            })
        });
    }

    // [u8; 32] encode
    {
        let hash: [u8; 32] = [0xAA; 32];
        group.bench_function("encode_hash32/librlp", |b| {
            b.iter(|| black_box(librlp::RlpEncode::to_rlp(black_box(&hash))))
        });
        group.bench_function("encode_hash32/alloy", |b| {
            b.iter(|| black_box(alloy_rlp::encode(black_box(&hash))))
        });
        group.bench_function("encode_hash32/ethrex", |b| {
            b.iter(|| {
                black_box(ethrex_rlp::encode::RLPEncode::encode_to_vec(black_box(
                    &hash,
                )))
            })
        });
    }

    // [u8; 32] decode
    {
        let encoded = librlp::RlpEncode::to_rlp(&[0xAA_u8; 32]);
        group.bench_function("decode_hash32/librlp", |b| {
            b.iter(|| {
                let mut buf: &[u8] = black_box(&encoded);
                black_box(<[u8; 32] as librlp::RlpDecode>::decode(&mut buf).unwrap())
            })
        });
        group.bench_function("decode_hash32/alloy", |b| {
            b.iter(|| {
                let mut buf: &[u8] = black_box(&encoded);
                black_box(<[u8; 32] as alloy_rlp::Decodable>::decode(&mut buf).unwrap())
            })
        });
        group.bench_function("decode_hash32/ethrex", |b| {
            b.iter(|| {
                let (val, _) = <[u8; 32] as ethrex_rlp::decode::RLPDecode>::decode_unfinished(
                    black_box(&encoded),
                )
                .unwrap();
                black_box(val)
            })
        });
    }

    // Vec<u8> 1KB encode
    {
        let data: Vec<u8> = vec![0xAB; 1024];
        group.bench_function("encode_bytes_1kb/librlp", |b| {
            b.iter(|| black_box(librlp::RlpEncode::to_rlp(black_box(&data))))
        });
        group.bench_function("encode_bytes_1kb/alloy", |b| {
            use alloy_rlp::Encodable;
            let data_ref: &[u8] = &data;
            b.iter(|| {
                let mut out = Vec::with_capacity(data_ref.length());
                black_box(data_ref).encode(&mut out);
                black_box(out)
            })
        });
        group.bench_function("encode_bytes_1kb/ethrex", |b| {
            use ethrex_rlp::encode::RLPEncode;
            let data_ref: &[u8] = &data;
            b.iter(|| {
                let mut out = Vec::new();
                black_box(data_ref).encode(&mut out);
                black_box(out)
            })
        });
    }

    // Vec<u8> 1KB decode
    {
        let encoded = librlp::RlpEncode::to_rlp(&vec![0xAB_u8; 1024]);
        group.bench_function("decode_bytes_1kb/librlp", |b| {
            b.iter(|| {
                let mut buf: &[u8] = black_box(&encoded);
                black_box(<Vec<u8> as librlp::RlpDecode>::decode(&mut buf).unwrap())
            })
        });
        group.bench_function("decode_bytes_1kb/alloy", |b| {
            b.iter(|| {
                let mut buf: &[u8] = black_box(&encoded);
                black_box(<alloy_rlp::Bytes as alloy_rlp::Decodable>::decode(&mut buf).unwrap())
            })
        });
        group.bench_function("decode_bytes_1kb/ethrex", |b| {
            b.iter(|| {
                let (val, _) =
                    <alloy_rlp::bytes::Bytes as ethrex_rlp::decode::RLPDecode>::decode_unfinished(
                        black_box(&encoded),
                    )
                    .unwrap();
                black_box(val)
            })
        });
    }

    group.finish();
}

fn bench_nested(c: &mut Criterion) {
    let mut group = c.benchmark_group("nested");

    // Vec<Transaction> encode (100 items)
    {
        let librlp_txs: Vec<librlp_types::Transaction> = (0..100)
            .map(|i| {
                let mut tx = librlp_types::transaction();
                tx.nonce = i;
                tx
            })
            .collect();

        group.bench_function("vec_100_tx_encode/librlp", |b| {
            b.iter(|| black_box(librlp::encode_list_to_rlp(black_box(&librlp_txs))))
        });

        // Encode with alloy: need Vec of alloy transactions
        let alloy_txs: Vec<alloy_types::Transaction> = (0..100)
            .map(|i| {
                let mut tx = alloy_types::transaction();
                tx.nonce = i;
                tx
            })
            .collect();

        group.bench_function("vec_100_tx_encode/alloy", |b| {
            b.iter(|| {
                let mut out = Vec::new();
                alloy_rlp::encode_list(black_box(&alloy_txs), &mut out);
                black_box(out)
            })
        });
    }

    group.finish();
}

criterion_group!(
    benches,
    bench_encode,
    bench_decode,
    bench_lazy,
    bench_primitives,
    bench_nested
);
criterion_main!(benches);
