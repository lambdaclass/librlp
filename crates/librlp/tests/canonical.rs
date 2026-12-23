//! Canonicality against a reference codec written from Appendix B of the Yellow Paper.
//!
//! A decoder must accept exactly the bytes that its encoder writes. The inputs are not sampled:
//! each test walks a whole family, and counts what it saw so that it cannot pass on nothing.

mod common;

use std::collections::BTreeMap;
use std::fmt::Debug;

use common::{
    Item, be, decode, encode, encode_all_ways, fault, for_each_boundary_string, for_each_string,
    reference_decode, reference_encode,
};
#[cfg(not(feature = "librlp-derive"))]
use librlp::{RlpDecode, RlpEncode};
#[cfg(feature = "librlp-derive")]
use librlp::{RlpDecode, RlpEncode};
use librlp::{RlpError, decode_exact, decode_list, encode_list_to_rlp};
#[cfg(not(feature = "librlp-derive"))]
use librlp_derive::{RlpDecode, RlpEncode};

/// Compares librlp with the reference on one input: same item, or same fault.
fn compare(input: &[u8], seen: &mut BTreeMap<String, usize>) {
    let expected = reference_decode(input);
    let actual = decode(input);
    let outcome = match &actual {
        Ok(item) => {
            // Canonical: the only accepted encoding of an item is the one that gets written.
            assert_eq!(encode(item), input, "{input:02x?}");
            "accepted".to_string()
        }
        Err(error) => format!("{:?}", fault(error)),
    };
    *seen.entry(outcome).or_default() += 1;
    assert_eq!(
        actual.map_err(|error| fault(&error)),
        expected,
        "{input:02x?}"
    );
}

#[test]
fn every_short_input_matches_the_reference() {
    let mut seen = BTreeMap::new();
    let every_byte: Vec<u8> = (0..=255).collect();
    let len = if cfg!(miri) { 1 } else { 2 };
    for_each_string(&every_byte, len, &mut |input| compare(input, &mut seen));
    for_each_boundary_string(&mut |input| compare(input, &mut seen));
    // The outcomes that inputs this short can have. The long forms are below.
    for outcome in [
        "accepted",
        "InputTooShort",
        "SingleByteWithPrefix",
        "TrailingBytes",
    ] {
        assert!(seen.contains_key(outcome), "{seen:?}");
    }
}

/// Every way to write a length, right or wrong, before a payload that is right or off by one.
#[test]
fn every_length_form_matches_the_reference() {
    let mut seen = BTreeMap::new();
    let lengths: Vec<usize> = if cfg!(miri) {
        vec![0, 1, 2, 55, 56, 57]
    } else {
        (0..=300).chain([65_535, 65_536]).collect()
    };
    for &length in &lengths {
        for offset in [0x80_u8, 0xC0] {
            let mut prefixes = Vec::new();
            if length < 56 {
                prefixes.push(vec![offset + length as u8]);
            }
            let digits = be(length as u128);
            for k in digits.len().max(1)..=8 {
                let mut prefix = vec![offset + 55 + k as u8];
                prefix.resize(1 + k - digits.len(), 0);
                prefix.extend(&digits);
                prefixes.push(prefix);
            }
            // 0x01 is an item, so that the payload is valid for a list too.
            for (payload, byte) in [length.saturating_sub(1), length, length + 1]
                .into_iter()
                .flat_map(|payload| [(payload, 0x01), (payload, 0xFF)])
            {
                for prefix in &prefixes {
                    let mut input = prefix.clone();
                    input.resize(prefix.len() + payload, byte);
                    compare(&input, &mut seen);
                }
            }
        }
    }
    assert_eq!(seen.len(), 6, "every fault and an accepted input: {seen:?}");
}

// ---------------------------------------------------------------------------
// Typed decoders
// ---------------------------------------------------------------------------

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
struct Pair {
    a: u64,
    b: Vec<u8>,
}

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
#[rlp(trailing)]
struct Trailing {
    a: u64,
    b: Option<u64>,
    c: Option<[u8; 1]>,
    d: Option<bool>,
}

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
enum Choice {
    #[rlp(discriminant = 0)]
    Unit,
    #[rlp(discriminant = 1)]
    Tuple(u8, Vec<u8>),
    #[rlp(discriminant = 128)]
    Named { x: bool },
}

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
#[rlp(wrapper)]
struct Wrapper(u16);

/// Checks that `T` accepts `input` only if it encodes back to it, and that it accepts it exactly
/// when `is_valid` says so about the item. Returns whether it was accepted.
fn check_typed<T: RlpDecode + RlpEncode + PartialEq + Debug>(
    input: &[u8],
    is_valid: impl Fn(&Item) -> bool,
) -> bool {
    let decoded = decode_exact::<T>(input);
    let expected = reference_decode(input).is_ok_and(|item| is_valid(&item));
    assert_eq!(decoded.is_ok(), expected, "{input:02x?}: {decoded:?}");
    if let Ok(value) = &decoded {
        assert_eq!(encode_all_ways(value), input, "{value:?}");
    }
    decoded.is_ok()
}

fn is_uint(item: &Item, bytes: usize) -> bool {
    matches!(item, Item::Bytes(x) if x.len() <= bytes && x.first() != Some(&0))
}

fn is_bool(item: &Item) -> bool {
    matches!(item, Item::Bytes(x) if x.is_empty() || x[..] == [1])
}

fn is_bytes(item: &Item) -> bool {
    matches!(item, Item::Bytes(_))
}

fn is_empty(item: &Item) -> bool {
    *item == Item::Bytes(vec![])
}

fn fields(item: &Item) -> &[Item] {
    match item {
        Item::Bytes(_) => &[],
        Item::List(items) => items,
    }
}

#[test]
fn typed_decoders_accept_exactly_what_they_encode() {
    let mut accepted = [0; 13];
    for_each_boundary_string(&mut |input| {
        let mut n = 0;
        let mut count = |is_accepted: bool| {
            accepted[n] += usize::from(is_accepted);
            n += 1;
        };
        count(check_typed::<u8>(input, |x| is_uint(x, 1)));
        count(check_typed::<u16>(input, |x| is_uint(x, 2)));
        count(check_typed::<u64>(input, |x| is_uint(x, 8)));
        count(check_typed::<u128>(input, |x| is_uint(x, 16)));
        count(check_typed::<bool>(input, is_bool));
        count(check_typed::<()>(input, is_empty));
        count(check_typed::<Vec<u8>>(input, is_bytes));
        count(check_typed::<[u8; 1]>(
            input,
            |x| matches!(x, Item::Bytes(x) if x.len() == 1),
        ));
        count(check_typed::<Wrapper>(input, |x| is_uint(x, 2)));
        count(check_typed::<(u64, Vec<u8>)>(
            input,
            |x| matches!(fields(x), [a, b] if is_uint(a, 8) && is_bytes(b)),
        ));
        count(check_typed::<Pair>(
            input,
            |x| matches!(fields(x), [a, b] if is_uint(a, 8) && is_bytes(b)),
        ));
        count(check_typed::<Choice>(input, |x| match fields(x) {
            [Item::Bytes(tag)] => tag.is_empty(),
            [Item::Bytes(tag), a, b] => tag[..] == [1] && is_uint(a, 1) && is_bytes(b),
            [Item::Bytes(tag), x] => tag[..] == [128] && is_bool(x),
            _ => false,
        }));
        count(check_typed::<Trailing>(input, |x| {
            // `0x80` stands for an absent field, but only before a later one.
            let byte = |x: &Item| matches!(x, Item::Bytes(x) if x.len() == 1);
            match fields(x) {
                [a] => is_uint(a, 8),
                [a, b] => is_uint(a, 8) && is_uint(b, 8),
                [a, b, c] => is_uint(a, 8) && is_uint(b, 8) && byte(c),
                [a, b, c, d] => {
                    is_uint(a, 8) && is_uint(b, 8) && (byte(c) || is_empty(c)) && is_bool(d)
                }
                _ => false,
            }
        }));
    });
    assert!(accepted.iter().all(|&n| n > 0), "{accepted:?}");
}

#[test]
fn decode_list_accepts_exactly_what_encode_list_writes() {
    let mut accepted = 0;
    for_each_boundary_string(&mut |input| {
        let mut rest = input;
        let decoded = decode_list::<u64>(&mut rest)
            .ok()
            .filter(|_| rest.is_empty());
        let expected = matches!(
            reference_decode(input),
            Ok(Item::List(items)) if items.iter().all(|item| is_uint(item, 8))
        );
        assert_eq!(decoded.is_some(), expected, "{input:02x?}");
        if let Some(items) = decoded {
            assert_eq!(encode_list_to_rlp(&items), input);
            accepted += 1;
        }
    });
    assert!(accepted > 0);
}

// ---------------------------------------------------------------------------
// Boundaries
// ---------------------------------------------------------------------------

macro_rules! check_uint_boundaries {
    ($($ty:ident),*) => {$(
        #[test]
        fn $ty() {
            const BYTES: usize = std::mem::size_of::<$ty>();
            let mut values: Vec<$ty> = vec![0, 1, 0x7E, 0x7F, 0x80, 0x81, 0xFE, 0xFF];
            for power in (8..128).step_by(8).filter_map(|n| (1 as $ty).checked_shl(n)) {
                values.extend([power - 1, power, power + 1]);
            }
            values.extend([<$ty>::MAX - 1, <$ty>::MAX]);
            for value in values {
                let encoded = encode_all_ways(&value);
                assert_eq!(encoded, reference_encode(&Item::Bytes(be(value as u128))));
                assert_eq!(decode_exact(&encoded), Ok(value));

                // The same number with a leading zero byte.
                let padded = [vec![0], be(value as u128)].concat();
                let padded = reference_encode(&Item::Bytes(padded));
                assert_eq!(decode_exact::<$ty>(&padded), Err(RlpError::LeadingZero));
            }
            // 2^(8 * BYTES), one more than the maximum.
            let mut above = vec![0; BYTES + 1];
            above[0] = 1;
            let above = reference_encode(&Item::Bytes(above));
            assert_eq!(decode_exact::<$ty>(&above), Err(RlpError::Overflow));
        }
    )*};
}

mod uint_boundaries {
    use super::*;
    check_uint_boundaries!(u8, u16, u32, u64, u128, usize);
}

/// The lengths around every change of the prefix: 1, 55 and 56, 2^8 and 2^16.
#[test]
fn payload_length_boundaries() {
    let mut lengths = vec![0, 1, 2, 54, 55, 56, 57];
    if !cfg!(miri) {
        lengths.extend([254, 255, 256, 257, 65_534, 65_535, 65_536, 65_537]);
    }
    for length in lengths {
        for byte in [0x00, 0x7F, 0x80, 0xFF] {
            let bytes = vec![byte; length];
            let encoded = encode_all_ways(&bytes);
            let item = Item::Bytes(bytes);
            assert_eq!(
                encoded,
                reference_encode(&item),
                "{length} bytes {byte:02x}"
            );
            assert_eq!(decode(&encoded), Ok(item));
        }

        let items = vec![1_u64; length];
        let encoded = encode_list_to_rlp(&items);
        let item = Item::List(vec![Item::Bytes(vec![1]); length]);
        assert_eq!(encoded, reference_encode(&item), "list of {length} bytes");
        assert_eq!(encode(&item), encoded, "list of {length} bytes");
        assert_eq!(decode_list(&mut &encoded[..]), Ok(items));
    }
}

/// The headers of nested lists count towards the payload of the lists around them.
#[test]
fn nested_lists_across_the_long_form_boundary() {
    for length in 50..=60 {
        let mut item = Item::Bytes(vec![0xFF; length]);
        for _ in 0..5 {
            item = Item::List(vec![Item::List(vec![]), item, Item::Bytes(vec![0x05])]);
            let encoded = encode(&item);
            assert_eq!(encoded, reference_encode(&item));
            assert_eq!(decode(&encoded).as_ref(), Ok(&item));
        }
    }
}
