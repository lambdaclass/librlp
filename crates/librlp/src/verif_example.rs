//! Example types for formal proofs of the codec, in Lean through Charon and Aeneas.
//!
//! They all use the `#[derive(RlpEncode, RlpDecode)]` of `crates/librlp-derive`, so that Charon
//! translates exactly the code that the macros generate:
//!
//! * `SimpleStruct` and `TxLike` are plain structs, with fields of a fixed and of a variable length.
//! * `OptionalTrailing` has optional fields that can be left out.
//! * `Wrapper` is encoded as its only field.
//! * `TaggedEnum` has a variant of each kind.
//!
//! Only compiled with the `verif-example` feature. Not part of the API.

use alloc::vec::Vec;

use crate::{RlpDecode, RlpEncode};

#[derive(RlpEncode, RlpDecode)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub struct SimpleStruct {
    pub hash1: [u8; 32],
    pub hash2: [u8; 32],
    pub value: u64,
}

#[derive(RlpEncode, RlpDecode)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub struct TxLike {
    pub nonce: u64,
    pub gas_limit: u64,
    pub to: [u8; 20],
    pub value: u128,
    pub data: Vec<u8>,
    pub y_parity: bool,
    pub r: [u8; 32],
    pub s: [u8; 32],
}

#[derive(RlpEncode, RlpDecode)]
#[cfg_attr(test, derive(Debug, PartialEq))]
#[rlp(trailing)]
pub struct OptionalTrailing {
    pub number: u64,
    pub base_fee: Option<u64>,
    pub withdrawals_root: Option<[u8; 32]>,
}

#[derive(RlpEncode, RlpDecode)]
#[cfg_attr(test, derive(Debug, PartialEq))]
#[rlp(wrapper)]
pub struct Wrapper(pub u64);

#[derive(RlpEncode, RlpDecode)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub enum TaggedEnum {
    #[rlp(discriminant = 0)]
    Empty,
    #[rlp(discriminant = 1)]
    Transfer(u64, [u8; 20]),
    #[rlp(discriminant = 2)]
    Call { gas: u64, data: Vec<u8> },
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{RlpBuf, decode_exact};
    use alloc::vec;
    use core::fmt::Debug;

    fn check<T: RlpEncode + RlpDecode + Debug + PartialEq>(value: T, expected: &[u8]) {
        assert_eq!(value.to_rlp(), expected);
        assert_eq!(value.encoded_length(), expected.len());
        let mut buf = RlpBuf::new();
        value.encode(&mut buf);
        assert_eq!(buf.finish(), expected);
        assert_eq!(decode_exact(expected), Ok(value));
    }

    #[test]
    fn structs() {
        let hashes = [&[0xA0][..], &[1; 32], &[0xA0], &[2; 32]].concat();
        let simple = SimpleStruct {
            hash1: [1; 32],
            hash2: [2; 32],
            value: 256,
        };
        let expected = [&[0xF8, 69][..], &hashes, &[0x82, 1, 0]].concat();
        check(simple, &expected);

        let tx = TxLike {
            nonce: 0,
            gas_limit: 21_000,
            to: [3; 20],
            value: 1 << 64,
            data: vec![4],
            y_parity: true,
            r: [1; 32],
            s: [2; 32],
        };
        let mut expected = vec![0xF8, 103, 0x80, 0x82, 0x52, 0x08, 0x94];
        expected.extend([3; 20]);
        expected.extend([0x89, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1]);
        expected.extend(&hashes);
        check(tx, &expected);
    }

    #[test]
    fn trailing_fields() {
        let item = |base_fee, withdrawals_root| OptionalTrailing {
            number: 1,
            base_fee,
            withdrawals_root,
        };
        check(item(None, None), &[0xC1, 1]);
        check(item(Some(7), None), &[0xC2, 1, 7]);
        let mut expected = vec![0xE3, 1, 0x80, 0xA0];
        expected.extend([5; 32]);
        check(item(None, Some([5; 32])), &expected);
    }

    #[test]
    fn wrapper_and_enum() {
        check(Wrapper(1024), &[0x82, 4, 0]);
        check(TaggedEnum::Empty, &[0xC1, 0x80]);
        let mut expected = vec![0xD7, 1, 9, 0x94];
        expected.extend([3; 20]);
        check(TaggedEnum::Transfer(9, [3; 20]), &expected);
        let call = TaggedEnum::Call {
            gas: 300,
            data: vec![1, 2],
        };
        check(call, &[0xC7, 2, 0x82, 1, 44, 0x82, 1, 2]);
    }
}
