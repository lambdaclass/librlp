//! Items whose `encoded_length` or `ENCODED_LEN` is wrong.
//!
//! Both are safe to implement, so a mistake in them must not cause undefined behavior. The bytes of
//! an item do not depend on them. The header of a list does, so a wrong one is a panic and never a
//! wrong encoding. CI runs this under Miri too.
//!
//! This only uses methods that librlp had when it still wrote through raw pointers. There, Miri
//! reports writes out of bounds in these tests.

#![forbid(unsafe_code)]

use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind};

use librlp::{RlpBuf, RlpEncode, encode_list_to_rlp};
#[cfg(not(feature = "librlp-derive"))]
use librlp_derive::RlpEncode;

const DOG: [u8; 4] = [0x83, b'd', b'o', b'g'];

/// Defines an item that writes `$value`, whatever lengths it reports.
macro_rules! item {
    ($name:ident, $value:expr, $encoded_length:expr, $encoded_len:expr) => {
        #[derive(Clone, Copy)]
        struct $name;

        impl RlpEncode for $name {
            const ENCODED_LEN: Option<usize> = $encoded_len;

            fn encode(&self, buf: &mut RlpBuf) {
                $value.encode(buf);
            }

            fn encoded_length(&self) -> usize {
                $encoded_length
            }
        }
    };
}

item!(Right, "dog", 4, Some(4));
item!(TooShort, "dog", 1, None);
item!(Zero, "dog", 0, None);
item!(TooLong, "dog", 7, None);
item!(ConstTooShort, "dog", 4, Some(1));
item!(ConstTooLong, "dog", 4, Some(7));

// Longer than what an allocation is rounded up to.
item!(FarTooShort, [0xAA; 1000], 1, None);

// Lists over 1 KiB are written in another way. These write 2003 bytes, or 4.
item!(LongTooShort, [0xAA; 2000], 1999, None);
item!(LongTooLong, "dog", 5000, None);
item!(LongConstTooShort, [0xAA; 2000], 2003, Some(1999));

#[derive(RlpEncode)]
struct Struct<T> {
    before: u64,
    item: T,
    after: [u8; 2],
}

#[derive(RlpEncode)]
#[rlp(trailing)]
struct Trailing<T> {
    first: u64,
    item: Option<T>,
    last: Option<u64>,
}

#[derive(RlpEncode)]
#[rlp(wrapper)]
struct Wrapper<T>(T);

#[derive(RlpEncode)]
enum Enum<T> {
    #[rlp(discriminant = 1)]
    Item(T),
}

fn structure<T>(item: T) -> Struct<T> {
    Struct {
        before: 1,
        item,
        after: [2, 3],
    }
}

fn trailing<T>(item: T) -> Trailing<T> {
    Trailing {
        first: 1,
        item: Some(item),
        last: Some(2),
    }
}

/// The encoding of `value` by every method that returns bytes.
fn encodings<T: RlpEncode>(value: &T) -> Vec<Vec<u8>> {
    let mut buf = RlpBuf::new();
    value.encode(&mut buf);
    let mut appended = vec![0xFF];
    value.encode_to_vec(&mut appended);
    let mut reused = vec![0xFF; 2];
    value.encode_into(&mut reused);
    vec![
        buf.finish(),
        appended.split_off(1),
        value.to_rlp(),
        (&value).to_rlp(),
        reused,
    ]
}

fn assert_encodes<T: RlpEncode>(value: T, expected: &[u8]) {
    for encoding in encodings(&value) {
        assert_eq!(encoding, expected);
    }
}

/// How a list finds out that an item has a wrong length.
#[derive(Debug, PartialEq)]
enum Panic {
    /// The items do not end where the header says.
    ListEnd,
    /// An item does not fit in the slice, whose length is that of the whole list.
    Bounds,
}

fn panic_of(encode: impl FnOnce()) -> Panic {
    let payload = catch_unwind(AssertUnwindSafe(encode)).expect_err("it must panic");
    if let Some(message) = payload.downcast_ref::<&str>() {
        assert_eq!(
            *message,
            "an item of an RLP list did not have the length it reported"
        );
        return Panic::ListEnd;
    }
    let message = payload.downcast_ref::<String>().unwrap();
    assert!(
        message.contains("out of range for slice") || message.contains("index out of bounds"),
        "{message}"
    );
    Panic::Bounds
}

/// Every method that writes the header of a list from the lengths of its items must panic.
fn assert_panics<T: RlpEncode>(value: T, expected: Panic) {
    assert_eq!(panic_of(|| drop(value.to_rlp())), expected);
    assert_eq!(panic_of(|| value.encode_to_vec(&mut Vec::new())), expected);
    assert_eq!(panic_of(|| value.encode_into(&mut Vec::new())), expected);
}

#[test]
fn an_item_alone_does_not_depend_on_its_length() {
    assert_encodes(Right, &DOG);
    assert_encodes(TooShort, &DOG);
    assert_encodes(Zero, &DOG);
    assert_encodes(TooLong, &DOG);
    assert_encodes(ConstTooShort, &DOG);
    assert_encodes(ConstTooLong, &DOG);
    assert_eq!(FarTooShort.to_rlp(), [0xAA; 1000].to_rlp());
}

#[test]
fn an_item_in_an_option_or_a_wrapper_does_not_depend_on_its_length() {
    assert_encodes(Some(TooShort), &DOG);
    assert_encodes(Some(TooLong), &DOG);
    assert_encodes(Wrapper(TooShort), &DOG);
    assert_encodes(Wrapper(ConstTooShort), &DOG);
}

#[test]
fn an_enum_does_not_depend_on_the_length_of_its_fields() {
    let expected = [&[0xC5, 0x01][..], &DOG].concat();
    assert_encodes(Enum::Item(TooShort), &expected);
    assert_encodes(Enum::Item(ConstTooShort), &expected);
}

#[test]
fn a_struct_with_a_right_length_encodes() {
    let expected = [&[0xC8, 0x01][..], &DOG, &[0x82, 2, 3]].concat();
    assert_encodes(structure(Right), &expected);
    let expected = [&[0xC6, 0x01][..], &DOG, &[0x02]].concat();
    assert_encodes(trailing(Right), &expected);
}

#[test]
fn a_struct_with_a_wrong_encoded_length_panics() {
    assert_panics(structure(TooShort), Panic::Bounds);
    assert_panics(structure(Zero), Panic::Bounds);
    assert_panics(structure(TooLong), Panic::ListEnd);
    assert_panics(structure(FarTooShort), Panic::Bounds);
}

#[test]
fn a_struct_with_a_wrong_encoded_len_panics() {
    assert_panics(structure(ConstTooShort), Panic::Bounds);
    assert_panics(structure(ConstTooLong), Panic::ListEnd);
}

#[test]
fn a_long_struct_with_a_wrong_length_panics() {
    assert_panics(structure(LongTooShort), Panic::ListEnd);
    assert_panics(structure(LongTooLong), Panic::ListEnd);
    assert_panics(structure(LongConstTooShort), Panic::ListEnd);
}

/// The length of the outer list is right, but not that of the inner one.
#[test]
fn wrong_lengths_that_cancel_out_panic() {
    assert_panics(structure((structure(TooShort), TooLong)), Panic::ListEnd);
    assert_panics(((TooShort, 1u64), TooLong), Panic::ListEnd);
}

/// Reports a wrong length the first time, and the right one from then on.
struct Fickle(Cell<bool>);

impl RlpEncode for Fickle {
    fn encode(&self, buf: &mut RlpBuf) {
        "dog".encode(buf);
    }

    fn encoded_length(&self) -> usize {
        if self.0.replace(true) { 4 } else { 7 }
    }
}

/// The buffer was sized with another length than the header was written with.
#[test]
fn a_length_that_changes_between_calls_panics() {
    let value = structure(Fickle(Cell::new(false)));
    let mut out = Vec::new();
    assert_eq!(panic_of(|| value.encode_to_vec(&mut out)), Panic::ListEnd);
    out.clear();
    value.encode_to_vec(&mut out);
    assert_eq!(out, structure(Right).to_rlp());
}

#[test]
fn a_trailing_struct_with_a_wrong_encoded_length_panics() {
    assert_panics(trailing(TooShort), Panic::Bounds);
    assert_panics(trailing(TooLong), Panic::ListEnd);
}

#[test]
fn a_tuple_with_a_wrong_encoded_length_panics() {
    assert_panics((TooShort, 1u64), Panic::Bounds);
    assert_panics((1u64, TooLong), Panic::ListEnd);
    assert_panics((FarTooShort, 1u64), Panic::Bounds);
    assert_panics((LongTooShort, 1u64), Panic::ListEnd);
    // A tuple does not use the constant.
    let expected = [&[0xC5][..], &DOG, &[0x01]].concat();
    assert_encodes((ConstTooShort, 1u64), &expected);
}

#[test]
fn a_list_with_a_wrong_encoded_length_panics() {
    let list = |encode: fn() -> Vec<u8>| panic_of(|| drop(encode()));
    assert_eq!(list(|| encode_list_to_rlp(&[TooShort; 2])), Panic::ListEnd);
    assert_eq!(list(|| encode_list_to_rlp(&[TooLong])), Panic::ListEnd);
    assert_eq!(list(|| encode_list_to_rlp(&[FarTooShort])), Panic::ListEnd);
    // A list does not use the constant either.
    let expected = [&[0xC4][..], &DOG].concat();
    assert_eq!(encode_list_to_rlp(&[ConstTooShort]), expected);
}

/// The buffer keeps whatever was written before the panic, and works afterwards.
#[test]
fn a_buffer_can_be_used_after_a_panic() {
    let mut buf = Vec::new();
    panic_of(|| structure(FarTooShort).encode_into(&mut buf));
    structure(Right).encode_into(&mut buf);
    assert_eq!(buf, structure(Right).to_rlp());
}
