#![no_main]

use arbitrary::Arbitrary;
use libfuzzer_sys::fuzz_target;
use librlp::{RlpBuf, RlpDecode, RlpEncode};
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

/// The encoding of `value`, which every encoding path must write alike.
fn encode<T: RlpEncode>(value: &T) -> Vec<u8> {
    let encoded = value.to_rlp();
    assert_eq!(value.encoded_length(), encoded.len());

    let mut buf = RlpBuf::new();
    value.encode(&mut buf);
    assert_eq!(buf.finish(), encoded);

    let mut out = vec![0xEE; encoded.len()];
    assert_eq!(value.encode_to_slice(&mut out), encoded.len());
    assert_eq!(out, encoded);
    encoded
}

fuzz_target!(|data: (PlainStruct, WrapperStruct, SkipStruct, TrailingStruct)| {
    let (plain, wrapper, skip, trailing) = data;

    // Plain struct roundtrip
    {
        let encoded = encode(&plain);
        let mut buf: &[u8] = &encoded;
        let decoded = PlainStruct::decode(&mut buf).unwrap();
        assert_eq!(plain, decoded);
        assert!(buf.is_empty());
    }

    // Wrapper struct roundtrip
    {
        let encoded = encode(&wrapper);
        let mut buf: &[u8] = &encoded;
        let decoded = WrapperStruct::decode(&mut buf).unwrap();
        assert_eq!(wrapper, decoded);
        assert!(buf.is_empty());
    }

    // Skip struct roundtrip (skipped field defaults to 0)
    {
        let encoded = encode(&skip);
        let mut buf: &[u8] = &encoded;
        let decoded = SkipStruct::decode(&mut buf).unwrap();
        assert_eq!(skip.a, decoded.a);
        assert_eq!(skip.b, decoded.b);
        assert_eq!(decoded._skipped, 0); // Default
        assert!(buf.is_empty());
    }

    // Trailing struct roundtrip
    // `Some(0)` encodes as 0x80. Before a present field, that is also how `None` is written, and
    // it decodes as `None`. In the last place it can only be the value.
    {
        let mut adjusted = trailing.clone();
        if adjusted.opt1 == Some(0) && adjusted.opt2.is_some() {
            adjusted.opt1 = None;
        }
        let encoded = encode(&adjusted);
        let mut buf: &[u8] = &encoded;
        let decoded = TrailingStruct::decode(&mut buf).unwrap();
        assert_eq!(adjusted, decoded);
        assert!(buf.is_empty());
    }
});
