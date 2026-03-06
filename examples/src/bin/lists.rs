//! Demonstrates RLP encoding and decoding of lists and nested structures.

use librlp::{RlpBuf, RlpEncode, RlpRef, encode_list_to_rlp};
use librlp_derive::{RlpDecode, RlpEncode};

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
struct Point {
    x: u64,
    y: u64,
}

fn main() {
    // ── Vec<T> as RLP list ──
    println!("=== Vec<Point> ===");
    let points = vec![
        Point { x: 1, y: 2 },
        Point { x: 3, y: 4 },
        Point { x: 5, y: 6 },
    ];
    let encoded = encode_list_to_rlp(&points);
    println!("  Encoded {} points: {} bytes", points.len(), encoded.len());

    // Decode back using RlpRef
    let r = RlpRef::new(&encoded).unwrap();
    println!("  Items in list: {}", r.item_count().unwrap());
    for (i, item) in r.iter().unwrap().enumerate() {
        let item = item.unwrap();
        let point: Point = item.decode().unwrap();
        println!("  [{i}] {point:?}");
    }

    // ── Manual list building with RlpBuf ──
    println!("\n=== Manual list with RlpBuf ===");
    let mut buf = RlpBuf::new();
    buf.list(|buf| {
        42u64.encode(buf);
        true.encode(buf);
        "hello".encode(buf);
    });
    let encoded = buf.finish();
    println!("  [42, true, \"hello\"] -> {} bytes", encoded.len());

    // Decode the heterogeneous list
    let r = RlpRef::new(&encoded).unwrap();
    let val: u64 = r.get(0).unwrap().decode().unwrap();
    let flag: bool = r.get(1).unwrap().decode().unwrap();
    let msg: String = r.get(2).unwrap().decode().unwrap();
    println!("  Decoded: [{val}, {flag}, {msg:?}]");

    // ── Nested lists ──
    println!("\n=== Nested lists ===");
    let mut buf = RlpBuf::new();
    buf.list(|buf| {
        buf.list(|buf| {
            1u64.encode(buf);
            2u64.encode(buf);
        });
        buf.list(|buf| {
            3u64.encode(buf);
            4u64.encode(buf);
        });
    });
    let encoded = buf.finish();
    println!(
        "  [[1, 2], [3, 4]] -> {} bytes: {encoded:02x?}",
        encoded.len()
    );

    println!("\nAll list examples passed.");
}
