//! The official vectors of `ethereum/tests`. See `vectors/README.md` for their origin.

mod common;

use common::{Item, decode, encode, fault, reference_decode, reference_encode};
use librlp::{RlpEncode, RlpError, RlpRef, decode_exact};
use serde_json::{Map, Value};

const VALID: &str = include_str!("vectors/rlptest.json");
const INVALID: &str = include_str!("vectors/invalidRLPTest.json");
const RANDOM: &str = include_str!("vectors/example.json");

fn cases(json: &str) -> Map<String, Value> {
    serde_json::from_str(json).unwrap()
}

fn hex(text: &str) -> Vec<u8> {
    let digits = text.strip_prefix("0x").unwrap_or(text);
    assert!(digits.len().is_multiple_of(2), "odd hex: {text}");
    (0..digits.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&digits[i..i + 2], 16).unwrap())
        .collect()
}

/// The big-endian bytes of a decimal number, without leading zeros.
fn decimal(digits: &str) -> Vec<u8> {
    let mut bytes = Vec::new(); // least significant first
    for digit in digits.bytes() {
        let mut carry = u32::from(digit - b'0');
        for byte in &mut bytes {
            let value = u32::from(*byte) * 10 + carry;
            *byte = value as u8;
            carry = value >> 8;
        }
        if carry > 0 {
            bytes.push(carry as u8);
        }
    }
    bytes.reverse();
    bytes
}

/// The item of an input: a list, a number, a string, or a decimal number after `#`.
fn item(value: &Value) -> Item {
    match value {
        Value::Array(items) => Item::List(items.iter().map(item).collect()),
        Value::Number(number) => Item::Bytes(decimal(&number.to_string())),
        Value::String(text) => Item::Bytes(match text.strip_prefix('#') {
            Some(number) => decimal(number),
            None => text.as_bytes().to_vec(),
        }),
        other => panic!("unexpected input: {other}"),
    }
}

#[test]
fn valid_vectors_encode_and_decode() {
    let cases = cases(VALID);
    assert_eq!(cases.len(), 28);
    for (name, case) in &cases {
        let item = item(&case["in"]);
        let encoded = hex(case["out"].as_str().unwrap());
        assert_eq!(encode(&item), encoded, "{name}");
        assert_eq!(decode(&encoded).as_ref(), Ok(&item), "{name}");
        // The reference codec must pass the vectors too, or it is no oracle.
        assert_eq!(reference_encode(&item), encoded, "{name}");
        assert_eq!(reference_decode(&encoded), Ok(item), "{name}");
    }
}

#[test]
fn valid_vectors_decode_as_typed_values() {
    let cases = cases(VALID);
    let encoded = |name: &str| hex(cases[name]["out"].as_str().unwrap());
    for (name, value) in [
        ("zero", 0),
        ("smallint", 1),
        ("smallint2", 16),
        ("smallint3", 79),
        ("smallint4", 127),
        ("mediumint1", 128),
        ("mediumint2", 1000),
        ("mediumint3", 100_000),
    ] {
        assert_eq!(decode_exact::<u64>(&encoded(name)), Ok(value), "{name}");
        assert_eq!(value.to_rlp(), encoded(name), "{name}");
    }
    let value = 83_729_609_699_884_896_815_286_331_701_780_722_u128;
    assert_eq!(decode_exact(&encoded("mediumint4")), Ok(value));
    assert_eq!(value.to_rlp(), encoded("mediumint4"));
    // 2^256 fits no integer type here.
    assert_eq!(
        decode_exact::<u128>(&encoded("bigint")),
        Err(RlpError::Overflow)
    );
    assert_eq!(decode_exact(&encoded("shortstring")), Ok("dog".to_string()));
}

#[test]
fn random_vector_decodes() {
    let cases = cases(RANDOM);
    assert_eq!(cases.len(), 1);
    let encoded = hex(cases["listsoflists2"]["out"].as_str().unwrap());
    // [[], [[]], [[], [[]]]]
    let empty = Item::List(vec![]);
    let nested = Item::List(vec![empty.clone()]);
    let item = Item::List(vec![
        empty.clone(),
        nested.clone(),
        Item::List(vec![empty, nested]),
    ]);
    assert_eq!(decode(&encoded).as_ref(), Ok(&item));
    assert_eq!(encode(&item), encoded);
}

#[test]
fn valid_vectors_reject_trailing_and_missing_bytes() {
    for (name, case) in &cases(VALID) {
        let mut encoded = hex(case["out"].as_str().unwrap());
        // Miri is slow, so it skips most cuts of the longest vectors.
        let step = if cfg!(miri) {
            1 + encoded.len() / 20
        } else {
            1
        };
        for len in (0..encoded.len()).step_by(step) {
            let error = decode(&encoded[..len]).unwrap_err();
            assert_eq!(error, RlpError::InputTooShort, "{name} cut to {len}");
        }
        encoded.push(0);
        let trailing = RlpError::TrailingBytes { count: 1 };
        assert_eq!(decode(&encoded), Err(trailing), "{name}");
    }
}

/// The fault that the name of each invalid case describes.
const FAULTS: [(&str, RlpError); 26] = [
    // 0x0f00000000000002 bytes, over the 1 GiB limit of librlp.
    ("int32Overflow", TOO_LARGE),
    ("int32Overflow2", TOO_LARGE),
    ("wrongSizeList", RlpError::NonCanonicalSize),
    ("wrongSizeList2", RlpError::NonCanonicalSize),
    ("incorrectLengthInArray", RlpError::LeadingZero),
    // A list, whose second item writes its length with a leading zero.
    ("randomRLP", RlpError::LeadingZero),
    (
        "bytesShouldBeSingleByte00",
        RlpError::NonCanonicalSingleByte,
    ),
    (
        "bytesShouldBeSingleByte01",
        RlpError::NonCanonicalSingleByte,
    ),
    (
        "bytesShouldBeSingleByte7F",
        RlpError::NonCanonicalSingleByte,
    ),
    ("leadingZerosInLongLengthArray1", RlpError::LeadingZero),
    ("leadingZerosInLongLengthArray2", RlpError::LeadingZero),
    ("leadingZerosInLongLengthList1", RlpError::LeadingZero),
    ("leadingZerosInLongLengthList2", RlpError::LeadingZero),
    ("nonOptimalLongLengthArray1", RlpError::NonCanonicalSize),
    ("nonOptimalLongLengthArray2", RlpError::NonCanonicalSize),
    ("nonOptimalLongLengthList1", RlpError::NonCanonicalSize),
    ("nonOptimalLongLengthList2", RlpError::NonCanonicalSize),
    ("emptyEncoding", RlpError::InputTooShort),
    ("lessThanShortLengthArray1", RlpError::InputTooShort),
    ("lessThanShortLengthArray2", RlpError::InputTooShort),
    ("lessThanShortLengthList1", RlpError::InputTooShort),
    ("lessThanShortLengthList2", RlpError::InputTooShort),
    ("lessThanLongLengthArray1", RlpError::InputTooShort),
    ("lessThanLongLengthArray2", RlpError::InputTooShort),
    ("lessThanLongLengthList1", RlpError::InputTooShort),
    // 2^64 - 1 bytes.
    ("lessThanLongLengthList2", TOO_LARGE_MAX),
];

#[cfg(target_pointer_width = "64")]
const TOO_LARGE: RlpError = RlpError::PayloadTooLarge {
    size: 0x0F00_0000_0000_0002,
    max: 1 << 30,
};
#[cfg(target_pointer_width = "64")]
const TOO_LARGE_MAX: RlpError = RlpError::PayloadTooLarge {
    size: usize::MAX,
    max: 1 << 30,
};
// The length does not even fit in `usize`.
#[cfg(not(target_pointer_width = "64"))]
const TOO_LARGE: RlpError = RlpError::Overflow;
#[cfg(not(target_pointer_width = "64"))]
const TOO_LARGE_MAX: RlpError = RlpError::Overflow;

#[test]
fn invalid_vectors_are_rejected_for_their_fault() {
    let cases = cases(INVALID);
    assert_eq!(cases.len(), FAULTS.len());
    for (name, error) in &FAULTS {
        let input = hex(cases[*name]["out"].as_str().unwrap());
        assert_eq!(decode(&input).as_ref(), Err(error), "{name}");
        assert_eq!(reference_decode(&input), Err(fault(error)), "{name}");
        // The fault of randomRLP is inside a list, which a lazy reference does not read.
        if *name != "randomRLP" {
            assert_eq!(RlpRef::new(&input).err().as_ref(), Some(error), "{name}");
        }
        assert!(decode_exact::<Vec<u8>>(&input).is_err(), "{name}");
        assert!(decode_exact::<u128>(&input).is_err(), "{name}");
        assert!(
            librlp::decode_list::<Vec<u8>>(&mut &input[..]).is_err(),
            "{name}"
        );
    }
}
