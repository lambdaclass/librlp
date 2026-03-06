use librlp::RlpEncode;
use librlp_derive::{RlpDecode, RlpEncode};

/// Simple struct with two hashes and a value (all fixed-size fields).
#[derive(Debug, Clone, PartialEq, RlpEncode, RlpDecode)]
pub struct SimpleStruct {
    pub hash1: [u8; 32],
    pub hash2: [u8; 32],
    pub value: u64,
}

/// Ethereum legacy transaction (mixed fixed + variable fields).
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

/// Ethereum block header (many fields, mixed fixed + variable).
#[derive(Debug, Clone, PartialEq, RlpEncode, RlpDecode)]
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
    vec![0xAB; 24_000]
}

/// Create n transactions with varying nonces.
pub fn make_transactions(n: usize) -> Vec<Transaction> {
    (0..n)
        .map(|i| {
            let mut tx = transaction();
            tx.nonce = i as u64;
            tx
        })
        .collect()
}

/// Pre-encode a value to bytes for decode benchmarks.
pub fn pre_encode<T: RlpEncode>(value: &T) -> Vec<u8> {
    value.to_rlp()
}
