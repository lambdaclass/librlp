//! Demonstrates RLP encoding and decoding of basic types.

use librlp::{RlpDecode, RlpEncode};

fn main() {
    // ── u8 (single byte) ──
    let val: u8 = 127;
    let encoded = val.to_rlp();
    assert_eq!(encoded, [0x7f]); // single byte < 0x80 encodes as itself
    let mut buf: &[u8] = &encoded;
    let decoded = u8::decode(&mut buf).unwrap();
    println!("u8:   {val} -> {encoded:02x?} -> {decoded}");

    // ── u64 ──
    let val: u64 = 1024;
    let encoded = val.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = u64::decode(&mut buf).unwrap();
    println!("u64:  {val} -> {encoded:02x?} -> {decoded}");

    // ── bool ──
    let val = true;
    let encoded = val.to_rlp();
    assert_eq!(encoded, [0x01]);
    let mut buf: &[u8] = &encoded;
    let decoded = bool::decode(&mut buf).unwrap();
    println!("bool: {val} -> {encoded:02x?} -> {decoded}");

    // ── [u8; 32] (hash) ──
    let mut val = [0u8; 32];
    val[0] = 0xAB;
    val[31] = 0xCD;
    let encoded = val.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = <[u8; 32]>::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
    println!(
        "[u8;32]: first={:#04x}, last={:#04x} -> ({} bytes) -> OK",
        val[0],
        val[31],
        encoded.len()
    );

    // ── Vec<u8> (byte string) ──
    let val = b"hello world".to_vec();
    let encoded = val.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = Vec::<u8>::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
    println!(
        "Vec<u8>: {:?} -> ({} bytes) -> OK",
        String::from_utf8_lossy(&val),
        encoded.len()
    );

    // ── String ──
    let val = String::from("hello RLP");
    let encoded = val.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = String::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
    println!(
        "String: {val:?} -> ({} bytes) -> {decoded:?}",
        encoded.len()
    );

    // ── Error handling ──
    let err = bool::decode(&mut [2u8].as_slice());
    println!("\nInvalid bool byte: {err:?}");

    let err = u64::decode(&mut [0x88, 0x01].as_slice());
    println!("Truncated u64:     {err:?}");

    println!("\nAll basic type examples passed.");
}
