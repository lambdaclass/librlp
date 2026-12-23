use alloy_primitives::{Address, B256, B512, Bloom};
#[cfg(not(feature = "ruint"))]
use alloy_primitives::{U64, U128, U256};

use crate::buf::RlpBuf;
use crate::decode::RlpDecode;
use crate::encode::RlpEncode;
use crate::error::RlpError;
#[cfg(not(feature = "ruint"))]
use crate::types::trim_leading_zeros;

// Address, B256, B512, Bloom — wrap_fixed_bytes! types that Deref to FixedBytes<N>
macro_rules! impl_fixed_hash {
    ($ty:ty, $len:expr) => {
        impl RlpEncode for $ty {
            const ENCODED_LEN: Option<usize> = <[u8; $len] as RlpEncode>::ENCODED_LEN;

            #[inline]
            fn encode(&self, buf: &mut RlpBuf) {
                self.as_slice().encode(buf);
            }

            #[inline]
            fn encoded_length(&self) -> usize {
                self.as_slice().encoded_length()
            }

            #[inline]
            fn encode_to_vec(&self, out: &mut alloc::vec::Vec<u8>) {
                self.as_slice().encode_to_vec(out);
            }

            #[inline]
            unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
                unsafe { self.as_slice().encode_unchecked(out) }
            }
        }

        impl RlpDecode for $ty {
            #[inline]
            fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
                let arr: [u8; $len] = RlpDecode::decode(buf)?;
                Ok(<$ty>::new(arr))
            }
        }
    };
}

impl_fixed_hash!(Address, 20);
impl_fixed_hash!(B256, 32);
impl_fixed_hash!(B512, 64);
impl_fixed_hash!(Bloom, 256);

// Uint types — encode as big-endian integer (no leading zeros)
// When `ruint` feature is enabled, the blanket Uint impl covers these.
#[cfg(not(feature = "ruint"))]
macro_rules! impl_alloy_uint {
    ($ty:ty, $bytes:expr) => {
        impl RlpEncode for $ty {
            #[inline]
            fn encode(&self, buf: &mut RlpBuf) {
                trim_leading_zeros(&self.to_be_bytes::<$bytes>()).encode(buf);
            }

            #[inline]
            fn encoded_length(&self) -> usize {
                trim_leading_zeros(&self.to_be_bytes::<$bytes>()).encoded_length()
            }

            #[inline]
            fn encode_to_vec(&self, out: &mut alloc::vec::Vec<u8>) {
                trim_leading_zeros(&self.to_be_bytes::<$bytes>()).encode_to_vec(out);
            }

            #[inline]
            unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
                // SAFETY: the caller provides `encoded_length()` writable bytes, which is the length
                // this byte string takes.
                unsafe { trim_leading_zeros(&self.to_be_bytes::<$bytes>()).encode_unchecked(out) }
            }
        }

        impl RlpDecode for $ty {
            #[inline]
            fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
                let payload = crate::decode::decode_string_payload(buf)?;
                if payload.is_empty() {
                    return Ok(<$ty>::ZERO);
                }
                if payload[0] == 0 {
                    return Err(RlpError::LeadingZero);
                }
                if payload.len() > $bytes {
                    return Err(RlpError::Overflow);
                }
                let mut be = [0u8; $bytes];
                be[$bytes - payload.len()..].copy_from_slice(payload);
                Ok(<$ty>::from_be_bytes(be))
            }
        }
    };
}

#[cfg(not(feature = "ruint"))]
impl_alloy_uint!(U64, 8);
#[cfg(not(feature = "ruint"))]
impl_alloy_uint!(U128, 16);
#[cfg(not(feature = "ruint"))]
impl_alloy_uint!(U256, 32);

#[cfg(test)]
mod tests {
    use super::*;
    use alloy_primitives::U256;

    #[test]
    fn address_roundtrip() {
        let addr = Address::repeat_byte(0xAA);
        let encoded = addr.to_rlp();
        assert_eq!(encoded[0], 0x94);
        let mut buf: &[u8] = &encoded;
        let decoded: Address = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, addr);
    }

    #[test]
    fn b256_roundtrip() {
        let hash = B256::repeat_byte(0xBB);
        let encoded = hash.to_rlp();
        assert_eq!(encoded[0], 0xA0);
        let mut buf: &[u8] = &encoded;
        let decoded: B256 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, hash);
    }

    #[test]
    fn u256_zero() {
        let val = U256::ZERO;
        let encoded = val.to_rlp();
        assert_eq!(encoded, vec![0x80]);
        let mut buf: &[u8] = &encoded;
        let decoded: U256 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    #[test]
    fn u256_small() {
        let val = U256::from(42u64);
        let encoded = val.to_rlp();
        assert_eq!(encoded, vec![0x2A]);
        let mut buf: &[u8] = &encoded;
        let decoded: U256 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    #[test]
    fn u256_max() {
        let val = U256::MAX;
        let encoded = val.to_rlp();
        assert_eq!(encoded[0], 0xA0);
        assert_eq!(encoded.len(), 33);
        let mut buf: &[u8] = &encoded;
        let decoded: U256 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    /// `--all-features` tests the integers of `ruint` instead, so this needs `alloy` alone.
    #[test]
    fn integers_encode_alike_on_every_path() {
        for bits in [0, 1, 7, 8, 9, 63, 64, 127, 128, 255] {
            let power = U256::from(1u64) << bits;
            for value in [power - U256::from(1u64), power, U256::MAX] {
                let be = value.to_be_bytes::<32>();
                let start = be.iter().position(|&b| b != 0).unwrap_or(32);
                let expected = be[start..].to_rlp();

                assert_eq!(value.encoded_length(), expected.len());
                assert_eq!(value.to_rlp(), expected);
                let mut buf = RlpBuf::new();
                value.encode(&mut buf);
                assert_eq!(buf.finish(), expected);
                let mut out = Vec::new();
                value.encode_into(&mut out);
                assert_eq!(out, expected);
                assert_eq!(crate::decode_exact(&expected), Ok(value));
            }
        }
    }
}
