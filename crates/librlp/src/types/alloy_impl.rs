use alloy_primitives::{Address, B256, B512, Bloom};
#[cfg(not(feature = "ruint"))]
use alloy_primitives::{U64, U128, U256};

use crate::buf::RlpBuf;
use crate::decode::RlpDecode;
use crate::encode::RlpEncode;
use crate::error::RlpError;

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
                let be = self.to_be_bytes::<$bytes>();
                let start = be.iter().position(|&b| b != 0).unwrap_or(be.len());
                let significant = &be[start..];
                if significant.is_empty() {
                    buf.put_u8(0x80);
                } else if significant.len() == 1 && significant[0] < 0x80 {
                    buf.put_u8(significant[0]);
                } else {
                    let len = significant.len();
                    if len <= 55 {
                        buf.put_u8(0x80 + len as u8);
                    } else {
                        let len_bytes = crate::header::byte_length(len);
                        buf.put_u8(0xB7 + len_bytes as u8);
                        let be_len = len.to_be_bytes();
                        let start = core::mem::size_of::<usize>() - len_bytes;
                        buf.put_bytes(&be_len[start..]);
                    }
                    buf.put_bytes(significant);
                }
            }

            #[inline]
            fn encoded_length(&self) -> usize {
                if self.is_zero() {
                    1
                } else {
                    let be = self.to_be_bytes::<$bytes>();
                    let start = be.iter().position(|&b| b != 0).unwrap_or(be.len());
                    let significant_len = $bytes - start;
                    if significant_len == 1 && be[start] < 0x80 {
                        1
                    } else {
                        1 + significant_len
                    }
                }
            }

            #[inline]
            unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
                let be = self.to_be_bytes::<$bytes>();
                let start = be.iter().position(|&b| b != 0).unwrap_or(be.len());
                let significant = &be[start..];
                if significant.is_empty() {
                    unsafe {
                        *out = 0x80;
                    }
                    1
                } else if significant.len() == 1 && significant[0] < 0x80 {
                    unsafe {
                        *out = significant[0];
                    }
                    1
                } else {
                    let len = significant.len();
                    unsafe {
                        *out = 0x80 + len as u8;
                        core::ptr::copy_nonoverlapping(significant.as_ptr(), out.add(1), len);
                    }
                    1 + len
                }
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
}
