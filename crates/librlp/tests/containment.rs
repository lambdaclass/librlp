//! No decoder sees a byte past the end of the list it reads.

use std::cell::RefCell;

#[cfg(feature = "librlp-derive")]
use librlp::RlpDecode;
use librlp::{Header, RlpError, RlpRef, decode_exact, decode_list, decode_list_with};
#[cfg(not(feature = "librlp-derive"))]
use {librlp::RlpDecode, librlp_derive::RlpDecode};

/// Reads one string, and keeps the bytes that it was given to read it from.
#[derive(Debug)]
struct Probe;

thread_local! {
    static SEEN: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
}

impl RlpDecode for Probe {
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        SEEN.with_borrow_mut(|seen| seen.push(buf.to_vec()));
        let header = Header::decode(buf)?;
        *buf = &buf[header.payload_length..];
        Ok(Probe)
    }
}

#[derive(Debug, RlpDecode)]
struct Named {
    _a: Probe,
    _b: Probe,
}

#[derive(Debug, RlpDecode)]
struct Tuple(Probe, Probe);

#[derive(Debug, RlpDecode)]
#[rlp(trailing)]
struct Trailing {
    _a: Probe,
    _b: Option<Probe>,
    _c: Option<Probe>,
}

#[derive(Debug, RlpDecode)]
enum Choice {
    #[rlp(discriminant = 1)]
    Tuple(Probe),
    #[rlp(discriminant = 2)]
    Named { _a: Probe },
}

/// Decodes `input` with `decode`, and returns what each probe was given and what is left.
fn observe<T>(
    input: &[u8],
    decode: impl FnOnce(&mut &[u8]) -> Result<T, RlpError>,
) -> (Vec<Vec<u8>>, Vec<u8>) {
    SEEN.take();
    let mut rest = input;
    assert!(decode(&mut rest).is_ok());
    (SEEN.take(), rest.to_vec())
}

/// Each entry point reads the list `[1, 2]`, which more bytes follow.
#[test]
fn items_are_read_from_the_payload_of_their_list() {
    let input = [0xC2, 0x01, 0x02, 0xAA, 0xBB, 0xCC];
    let both = vec![vec![0x01, 0x02], vec![0x02]];
    let after = vec![0xAA, 0xBB, 0xCC];

    let expected = (both, after.clone());
    assert_eq!(observe(&input, decode_list::<Probe>), expected);
    assert_eq!(observe(&input, <(Probe, Probe)>::decode), expected);
    assert_eq!(observe(&input, Named::decode), expected);
    assert_eq!(observe(&input, Tuple::decode), expected);
    assert_eq!(observe(&input, Trailing::decode), expected);
    let with = |buf: &mut &[u8]| {
        decode_list_with(buf, |items| {
            Ok((Probe::decode(items)?, Probe::decode(items)?))
        })
    };
    assert_eq!(observe(&input, with), expected);

    // The discriminant comes first, so there is one probe.
    let input = [0xC2, 0x01, 0x05, 0xAA, 0xBB, 0xCC];
    let expected = (vec![vec![0x05]], after);
    assert_eq!(observe(&input, Choice::decode), expected);
    let input = [0xC2, 0x02, 0x05, 0xAA, 0xBB, 0xCC];
    assert_eq!(observe(&input, Choice::decode), expected);
}

#[derive(Debug, PartialEq, RlpDecode)]
struct Inner {
    a: Vec<u8>,
}

#[derive(Debug, PartialEq, RlpDecode)]
struct Outer {
    inner: Inner,
    b: Vec<u8>,
}

/// An item declares more bytes than its list has left, and the input goes on to hold them.
#[test]
fn an_item_cannot_borrow_bytes_from_after_its_list() {
    // The list holds 1 and the head of a 3-byte string, whose bytes come after the list.
    let input = [0xC2, 0x01, 0x83, 0xAA, 0xBB, 0xCC];
    let short = RlpError::InputTooShort;
    assert_eq!(decode_list::<Vec<u8>>(&mut &input[..]), Err(short.clone()));
    assert_eq!(
        <(u64, Vec<u8>)>::decode(&mut &input[..]),
        Err(short.clone())
    );
    let item = RlpRef::new(&input).unwrap();
    assert_eq!(item.items().unwrap_err(), short);
    assert_eq!(item.get(1).unwrap_err(), short);

    // The list inside a list: c4 [ c1 [ 82 | 41 42 ] ]. The string runs past the inner list, but
    // the outer one holds its bytes.
    let input = [0xC4, 0xC1, 0x82, 0x41, 0x42];
    assert_eq!(decode_exact::<Outer>(&input), Err(short.clone()));
    assert_eq!(decode_exact::<(Inner, Vec<u8>)>(&input), Err(short.clone()));

    // The same bytes with the right lengths are fine.
    let input = [0xC5, 0xC3, 0x82, 0x41, 0x42, 0x05];
    let expected = Outer {
        inner: Inner {
            a: vec![0x41, 0x42],
        },
        b: vec![0x05],
    };
    assert_eq!(decode_exact(&input), Ok(expected));

    // A length written past the end of the list: c1 [ b8 | ...].
    let mut input = vec![0xC1, 0xB8, 56];
    input.resize(3 + 56, 0xAA);
    assert_eq!(decode_list::<Vec<u8>>(&mut &input[..]), Err(short));
}

/// A missing item is not taken from the bytes after the list, and an extra one is an error.
#[test]
fn a_list_must_hold_exactly_its_fields() {
    let one = [0xC1, 0x01, 0x02];
    let short = RlpError::InputTooShort;
    assert_eq!(<(u64, u64)>::decode(&mut &one[..]), Err(short.clone()));
    assert_eq!(
        Outer::decode(&mut &one[..]).unwrap_err(),
        RlpError::UnexpectedString
    );
    assert_eq!(Named::decode(&mut &one[..]).unwrap_err(), short);

    let three = [0xC3, 0x01, 0x02, 0x03];
    let extra = RlpError::ListLengthMismatch {
        expected: 3,
        got: 2,
    };
    assert_eq!(<(u64, u64)>::decode(&mut &three[..]), Err(extra.clone()));
    assert_eq!(Named::decode(&mut &three[..]).unwrap_err(), extra);
    let four = [0xC4, 0x01, 0x02, 0x03, 0x04];
    let extra = RlpError::ListLengthMismatch {
        expected: 4,
        got: 3,
    };
    assert_eq!(Trailing::decode(&mut &four[..]).unwrap_err(), extra);
}
