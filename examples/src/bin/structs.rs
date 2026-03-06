//! Demonstrates RLP encoding and decoding of structs using derive macros.

use librlp::{RlpDecode, RlpEncode};
use librlp_derive::{RlpDecode, RlpEncode};

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
struct Transaction {
    nonce: u64,
    gas_price: u64,
    gas_limit: u64,
    to: [u8; 20],
    value: u64,
    data: Vec<u8>,
}

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
struct Point {
    x: u64,
    y: u64,
}

fn main() {
    // ── Simple struct ──
    println!("=== Point {{ x: u64, y: u64 }} ===");
    let point = Point { x: 100, y: 200 };
    let encoded = point.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = Point::decode(&mut buf).unwrap();
    assert_eq!(decoded, point);
    println!("  Encoded: {encoded:02x?} ({} bytes)", encoded.len());
    println!("  Decoded: {decoded:?}");

    // ── Transaction ──
    println!("\n=== Transaction ===");
    let tx = Transaction {
        nonce: 42,
        gas_price: 20_000_000_000,
        gas_limit: 21_000,
        to: [0xCC; 20],
        value: 1_000_000_000_000_000_000,
        data: b"transfer".to_vec(),
    };
    let encoded = tx.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = Transaction::decode(&mut buf).unwrap();
    assert_eq!(decoded, tx);
    println!("  Encoded: {} bytes", encoded.len());
    println!("  nonce={}, gas_price={}", decoded.nonce, decoded.gas_price);
    println!("  data={:?}", String::from_utf8_lossy(&decoded.data));

    println!("\nAll struct examples passed.");
}
