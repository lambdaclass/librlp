mod common;

use common::{Item, be, encode_all_ways, reference_encode};
use librlp::{RlpDecode, RlpEncode, RlpError};
#[cfg(not(feature = "librlp-derive"))]
use librlp_derive::{RlpDecode, RlpEncode};

// ---------------------------------------------------------------------------
// Named struct
// ---------------------------------------------------------------------------

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
struct Simple {
    a: u64,
    b: u64,
    c: bool,
}

#[test]
fn named_struct_roundtrip() {
    let val = Simple {
        a: 1,
        b: 256,
        c: true,
    };
    let encoded = val.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = Simple::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
    assert!(buf.is_empty());
}

#[test]
fn named_struct_is_list() {
    let val = Simple {
        a: 1,
        b: 2,
        c: false,
    };
    let encoded = val.to_rlp();
    // First byte should be a list prefix
    assert!(encoded[0] >= 0xC0);
}

// ---------------------------------------------------------------------------
// Tuple struct
// ---------------------------------------------------------------------------

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
struct Pair(u64, u64);

#[test]
fn tuple_struct_roundtrip() {
    let val = Pair(42, 100);
    let encoded = val.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = Pair::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
}

// ---------------------------------------------------------------------------
// Wrapper
// ---------------------------------------------------------------------------

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
#[rlp(wrapper)]
struct Wrapper(u64);

#[test]
fn wrapper_roundtrip() {
    let val = Wrapper(42);
    let encoded = val.to_rlp();
    // Should encode as raw u64, not wrapped in list
    assert_eq!(encoded, 42u64.to_rlp());

    let mut buf: &[u8] = &encoded;
    let decoded = Wrapper::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
}

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
#[rlp(wrapper)]
struct NamedWrapper {
    inner: u64,
}

#[test]
fn named_wrapper_roundtrip() {
    let val = NamedWrapper { inner: 99 };
    let encoded = val.to_rlp();
    assert_eq!(encoded, 99u64.to_rlp());

    let mut buf: &[u8] = &encoded;
    let decoded = NamedWrapper::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
}

// ---------------------------------------------------------------------------
// Skip
// ---------------------------------------------------------------------------

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
struct WithSkip {
    a: u64,
    #[rlp(skip)]
    skipped: String,
    b: u64,
}

#[test]
fn skip_field_roundtrip() {
    let val = WithSkip {
        a: 1,
        skipped: "this is ignored".into(),
        b: 2,
    };
    let encoded = val.to_rlp();

    let mut buf: &[u8] = &encoded;
    let decoded = WithSkip::decode(&mut buf).unwrap();
    assert_eq!(decoded.a, 1);
    assert_eq!(decoded.b, 2);
    assert_eq!(decoded.skipped, String::default()); // Default
}

// ---------------------------------------------------------------------------
// Trailing optional fields
// ---------------------------------------------------------------------------

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
#[rlp(trailing)]
struct WithOptionals {
    required: u64,
    opt1: Option<u64>,
    opt2: Option<u64>,
}

#[test]
fn trailing_all_present() {
    let val = WithOptionals {
        required: 1,
        opt1: Some(2),
        opt2: Some(3),
    };
    let encoded = val.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = WithOptionals::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
}

#[test]
fn trailing_last_none() {
    let val = WithOptionals {
        required: 1,
        opt1: Some(2),
        opt2: None,
    };
    let encoded = val.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = WithOptionals::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
}

#[test]
fn trailing_all_none() {
    let val = WithOptionals {
        required: 1,
        opt1: None,
        opt2: None,
    };
    let encoded = val.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = WithOptionals::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
}

#[test]
fn trailing_middle_none() {
    let val = WithOptionals {
        required: 1,
        opt1: None,
        opt2: Some(3),
    };
    let encoded = val.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = WithOptionals::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
}

/// `0x80` stands for an absent field only before a later one. In the last place it is a value.
#[test]
fn trailing_final_empty_string_is_a_value() {
    let val = WithOptionals {
        required: 1,
        opt1: Some(0),
        opt2: None,
    };
    assert_eq!(val.to_rlp(), [0xC2, 0x01, 0x80]);
    assert_eq!(librlp::decode_exact(&val.to_rlp()), Ok(val));

    let val = WithOptionals {
        required: 1,
        opt1: None,
        opt2: Some(0),
    };
    assert_eq!(val.to_rlp(), [0xC3, 0x01, 0x80, 0x80]);
    assert_eq!(librlp::decode_exact(&val.to_rlp()), Ok(val));
}

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
#[rlp(trailing)]
struct OptionalHashes {
    required: u64,
    opt1: Option<[u8; 32]>,
    opt2: Option<[u8; 32]>,
}

#[test]
fn trailing_final_placeholder_is_rejected() {
    // `[1, ""]` is not how `[1]` is written, and no hash is empty.
    assert!(librlp::decode_exact::<OptionalHashes>(&[0xC2, 0x01, 0x80]).is_err());
    assert!(librlp::decode_exact::<OptionalHashes>(&[0xC3, 0x01, 0x80, 0x80]).is_err());
    let val = OptionalHashes {
        required: 1,
        opt1: None,
        opt2: Some([0xAA; 32]),
    };
    assert_eq!(val.to_rlp()[..3], [0xE3, 0x01, 0x80]);
    assert_eq!(librlp::decode_exact(&val.to_rlp()), Ok(val));
}

// ---------------------------------------------------------------------------
// Lists on both sides of 1 KiB
// ---------------------------------------------------------------------------

/// The longest list that `encode_to_vec` writes through a slice, `MAX_SLICE_LEN` in `encode.rs`.
/// Longer ones are appended field by field.
const LONGEST_SHORT_LIST: usize = 1024;

/// Checks `value` against the reference encoding of a list of `fields`, which has `len` bytes.
fn check_list<T>(value: &T, fields: &[Item], len: usize)
where
    T: std::fmt::Debug + PartialEq + RlpEncode + RlpDecode,
{
    let encoded = encode_all_ways(value);
    assert_eq!(encoded.len(), len);
    assert!(
        encoded == reference_encode(&Item::List(fields.to_vec())),
        "{len} bytes: not the reference encoding of {value:?}"
    );
    assert_eq!(librlp::decode_exact::<T>(&encoded).as_ref(), Ok(value));
}

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
struct Payload {
    nonce: u64,
    hash: [u8; 32],
    data: Vec<u8>,
    flag: bool,
}

#[test]
fn a_struct_encodes_alike_on_both_sides_of_1_kib() {
    for len in LONGEST_SHORT_LIST - 8..=LONGEST_SHORT_LIST + 8 {
        // The headers of the list and of `data` take 3 bytes each, and the other fields 3, 33 and 1.
        let val = Payload {
            nonce: 0x1234,
            hash: [0xAA; 32],
            data: vec![0xAB; len - 43],
            flag: true,
        };
        let fields = [
            Item::Bytes(vec![0x12, 0x34]),
            Item::Bytes(vec![0xAA; 32]),
            Item::Bytes(vec![0xAB; len - 43]),
            Item::Bytes(vec![1]),
        ];
        check_list(&val, &fields, len);
    }
}

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
#[rlp(trailing)]
struct TrailingPayload {
    data: Vec<u8>,
    opt1: Option<[u8; 32]>,
    opt2: Option<u64>,
}

#[test]
fn a_trailing_struct_encodes_alike_on_both_sides_of_1_kib() {
    let hash = || Item::Bytes(vec![0xCC; 32]);
    let number = || Item::Bytes(be(0x5678));
    let absent = || Item::Bytes(vec![]);
    // The optional fields, how they are written, and how many bytes that takes.
    let cases = [
        (None, None, vec![], 0),
        (Some([0xCC; 32]), None, vec![hash()], 33),
        (None, Some(0x5678), vec![absent(), number()], 4),
        (Some([0xCC; 32]), Some(0x5678), vec![hash(), number()], 36),
    ];
    for len in LONGEST_SHORT_LIST - 8..=LONGEST_SHORT_LIST + 8 {
        for (opt1, opt2, optionals, optionals_len) in &cases {
            // The headers of the list and of `data` take 3 bytes each.
            let data = vec![0xAB; len - 6 - optionals_len];
            let fields = [vec![Item::Bytes(data.clone())], optionals.clone()].concat();
            let val = TrailingPayload {
                data,
                opt1: *opt1,
                opt2: *opt2,
            };
            check_list(&val, &fields, len);
        }
    }
}

// ---------------------------------------------------------------------------
// Enum
// ---------------------------------------------------------------------------

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
enum MyEnum {
    #[rlp(discriminant = 0)]
    UnitVariant,
    #[rlp(discriminant = 1)]
    WithFields { x: u64, y: bool },
    #[rlp(discriminant = 2)]
    Tuple(u64, u64),
}

#[test]
fn enum_unit_roundtrip() {
    let val = MyEnum::UnitVariant;
    let encoded = val.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = MyEnum::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
}

#[test]
fn enum_named_fields_roundtrip() {
    let val = MyEnum::WithFields { x: 42, y: true };
    let encoded = val.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = MyEnum::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
}

#[test]
fn enum_tuple_roundtrip() {
    let val = MyEnum::Tuple(10, 20);
    let encoded = val.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = MyEnum::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
}

#[test]
fn enum_unknown_discriminant() {
    // Manually encode [99] — discriminant 99 doesn't exist
    let data = [0xC1, 0x63]; // list of [99]
    let mut buf: &[u8] = &data;
    let result = MyEnum::decode(&mut buf);
    assert!(result.is_err());
}

// ---------------------------------------------------------------------------
// Generics
// ---------------------------------------------------------------------------

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
struct GenericPair<A, B> {
    a: A,
    b: B,
}

#[test]
fn generic_struct_roundtrip() {
    let val = GenericPair { a: 1u64, b: 2u64 };
    let encoded = val.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = GenericPair::<u64, u64>::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
}

// ---------------------------------------------------------------------------
// Fixed-size fields
// ---------------------------------------------------------------------------

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
struct HashPair {
    hash1: [u8; 32],
    hash2: [u8; 32],
}

#[test]
fn fixed_size_struct_roundtrip() {
    let val = HashPair {
        hash1: [0xAA; 32],
        hash2: [0xBB; 32],
    };
    let encoded = val.to_rlp();
    let mut buf: &[u8] = &encoded;
    let decoded = HashPair::decode(&mut buf).unwrap();
    assert_eq!(decoded, val);
}

// ---------------------------------------------------------------------------
// Decode error: string where list expected
// ---------------------------------------------------------------------------

#[test]
fn decode_string_as_struct_errors() {
    let data = [0x83, 0x64, 0x6F, 0x67]; // "dog"
    let mut buf: &[u8] = &data;
    let result = Simple::decode(&mut buf);
    assert!(matches!(result, Err(RlpError::UnexpectedString)));
}

// ---------------------------------------------------------------------------
// Lengths
// ---------------------------------------------------------------------------

/// Reports a length that no value in memory has.
struct Huge(usize);

impl RlpEncode for Huge {
    fn encode(&self, _: &mut librlp::RlpBuf) {
        unreachable!()
    }

    fn encoded_length(&self) -> usize {
        self.0
    }
}

#[derive(RlpEncode)]
struct HugeFields {
    a: [u8; 32],
    b: Huge,
}

#[derive(RlpEncode)]
enum HugeVariant {
    #[rlp(discriminant = 1)]
    A(Huge, Huge),
}

#[test]
#[should_panic(expected = "RLP length overflows usize")]
fn struct_length_that_overflows_panics() {
    let val = HugeFields {
        a: [0; 32],
        b: Huge(usize::MAX - 32),
    };
    val.encoded_length();
}

#[test]
#[should_panic(expected = "RLP length overflows usize")]
fn enum_length_that_overflows_panics() {
    HugeVariant::A(Huge(1), Huge(usize::MAX - 1)).encoded_length();
}
