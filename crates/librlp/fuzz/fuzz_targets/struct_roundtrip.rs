#![no_main]

use arbitrary::Arbitrary;
use libfuzzer_sys::fuzz_target;
use librlp::{RlpDecode, RlpEncode};
use librlp_derive::{RlpDecode, RlpEncode};

// Plain struct
#[derive(Debug, Clone, PartialEq, Arbitrary, RlpEncode, RlpDecode)]
struct PlainStruct {
    a: u64,
    b: bool,
    c: Vec<u8>,
    d: [u8; 32],
}

// Wrapper struct
#[derive(Debug, Clone, PartialEq, Arbitrary, RlpEncode, RlpDecode)]
#[rlp(wrapper)]
struct WrapperStruct {
    inner: u64,
}

// Struct with skip field
#[derive(Debug, Clone, PartialEq, Arbitrary, RlpEncode, RlpDecode)]
struct SkipStruct {
    a: u64,
    #[rlp(skip)]
    _skipped: u64,
    b: bool,
}

// Struct with trailing optional fields
#[derive(Debug, Clone, PartialEq, Arbitrary, RlpEncode, RlpDecode)]
#[rlp(trailing)]
struct TrailingStruct {
    required: u64,
    opt1: Option<u64>,
    opt2: Option<bool>,
}

fuzz_target!(|data: (PlainStruct, WrapperStruct, SkipStruct, TrailingStruct)| {
    let (plain, wrapper, skip, trailing) = data;

    // Plain struct roundtrip
    {
        let encoded = RlpEncode::to_rlp(&plain);
        let mut buf: &[u8] = &encoded;
        let decoded = PlainStruct::decode(&mut buf).unwrap();
        assert_eq!(plain, decoded);
        assert!(buf.is_empty());
    }

    // Wrapper struct roundtrip
    {
        let encoded = RlpEncode::to_rlp(&wrapper);
        let mut buf: &[u8] = &encoded;
        let decoded = WrapperStruct::decode(&mut buf).unwrap();
        assert_eq!(wrapper, decoded);
        assert!(buf.is_empty());
    }

    // Skip struct roundtrip (skipped field defaults to 0)
    {
        let encoded = RlpEncode::to_rlp(&skip);
        let mut buf: &[u8] = &encoded;
        let decoded = SkipStruct::decode(&mut buf).unwrap();
        assert_eq!(skip.a, decoded.a);
        assert_eq!(skip.b, decoded.b);
        assert_eq!(decoded._skipped, 0); // Default
        assert!(buf.is_empty());
    }

    // Trailing struct roundtrip
    // Skip cases where Option fields encode as 0x80 (ambiguous with None):
    // Some(0u64) and Some(false) both encode as 0x80.
    {
        let mut adjusted = trailing.clone();
        if adjusted.opt1 == Some(0) {
            adjusted.opt1 = None;
        }
        if adjusted.opt2 == Some(false) {
            adjusted.opt2 = None;
        }
        let encoded = RlpEncode::to_rlp(&adjusted);
        let mut buf: &[u8] = &encoded;
        let decoded = TrailingStruct::decode(&mut buf).unwrap();
        assert_eq!(adjusted, decoded);
        assert!(buf.is_empty());
    }
});
