//! Demonstrates lazy decoding with RlpRef.
//!
//! RlpRef parses only headers, deferring field decoding until accessed.
//! This is useful when you only need a few fields from a large structure.

use librlp::{RlpEncode, RlpRef};
use librlp_derive::RlpEncode;

#[derive(RlpEncode)]
struct BlockHeader {
    parent_hash: [u8; 32],
    uncles_hash: [u8; 32],
    coinbase: [u8; 20],
    state_root: [u8; 32],
    number: u64,
    gas_limit: u64,
    gas_used: u64,
    timestamp: u64,
    extra_data: Vec<u8>,
}

fn main() {
    let header = BlockHeader {
        parent_hash: [0x11; 32],
        uncles_hash: [0x22; 32],
        coinbase: [0x33; 20],
        state_root: [0x44; 32],
        number: 15_000_000,
        gas_limit: 30_000_000,
        gas_used: 15_000_000,
        timestamp: 1_700_000_000,
        extra_data: vec![0x88; 32],
    };

    let encoded = header.to_rlp();
    println!("BlockHeader encoded: {} bytes", encoded.len());

    // ── Access single field without decoding everything ──
    let r = RlpRef::new(&encoded).unwrap();

    // Field 4 = number
    let number: u64 = r.get(4).unwrap().decode().unwrap();
    println!("Block number (field 4): {number}");

    // Field 7 = timestamp
    let timestamp: u64 = r.get(7).unwrap().decode().unwrap();
    println!("Timestamp (field 7):    {timestamp}");

    // ── Count fields ──
    println!("Total fields: {}", r.item_count().unwrap());

    // ── Iterate without decoding ──
    println!("\nField sizes:");
    for (i, item) in r.iter().unwrap().enumerate() {
        let item = item.unwrap();
        println!("  [{i}] {} bytes", item.payload().len());
    }

    println!("\nAll lazy decoding examples passed.");
}
