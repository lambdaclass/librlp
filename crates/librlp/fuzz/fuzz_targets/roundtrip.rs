#![no_main]

use arbitrary::Arbitrary;
use libfuzzer_sys::fuzz_target;
use librlp::{RlpDecode, RlpEncode};

#[derive(Debug, Clone, PartialEq, Arbitrary)]
struct FuzzData {
    a: u8,
    b: u16,
    c: u32,
    d: u64,
    e: u128,
    f: bool,
    g: Vec<u8>,
    h: String,
    addr: [u8; 20],
    hash: [u8; 32],
    opt: Option<u64>,
    pair: (u64, u64),
    triple: (u64, bool, Vec<u8>),
}

fuzz_target!(|data: FuzzData| {
    macro_rules! roundtrip {
        ($val:expr, $ty:ty) => {{
            let encoded = <$ty as RlpEncode>::to_rlp(&$val);
            let mut buf: &[u8] = &encoded;
            let decoded = <$ty as RlpDecode>::decode(&mut buf).unwrap();
            assert_eq!($val, decoded);
            assert!(buf.is_empty(), "trailing bytes after decode");
        }};
    }

    roundtrip!(data.a, u8);
    roundtrip!(data.b, u16);
    roundtrip!(data.c, u32);
    roundtrip!(data.d, u64);
    roundtrip!(data.e, u128);
    roundtrip!(data.f, bool);
    roundtrip!(data.g, Vec<u8>);
    roundtrip!(data.h, String);
    roundtrip!(data.addr, [u8; 20]);
    roundtrip!(data.hash, [u8; 32]);
    // Option roundtrip: None encodes as 0x80, same as Some(0).
    // Only test values where roundtrip is unambiguous.
    if data.opt != Some(0) {
        roundtrip!(data.opt, Option<u64>);
    }
    roundtrip!(data.pair, (u64, u64));
    roundtrip!(data.triple, (u64, bool, Vec<u8>));
});
