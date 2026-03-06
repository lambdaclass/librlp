use ethereum_types::{H160, H256, H512, U256};

use crate::buf::RlpBuf;
use crate::decode::RlpDecode;
use crate::encode::RlpEncode;
use crate::error::RlpError;

// Fixed-size hash types
macro_rules! impl_hash {
    ($ty:ty, $len:expr) => {
        impl RlpEncode for $ty {
            const ENCODED_LEN: Option<usize> = <[u8; $len] as RlpEncode>::ENCODED_LEN;

            #[inline]
            fn encode(&self, buf: &mut RlpBuf) {
                self.as_bytes().encode(buf);
            }

            #[inline]
            fn encoded_length(&self) -> usize {
                self.as_bytes().encoded_length()
            }

            #[inline]
            fn encode_to_vec(&self, out: &mut alloc::vec::Vec<u8>) {
                self.as_bytes().encode_to_vec(out);
            }

            #[inline]
            unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
                unsafe { self.as_bytes().encode_unchecked(out) }
            }
        }

        impl RlpDecode for $ty {
            #[inline]
            fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
                let arr: [u8; $len] = RlpDecode::decode(buf)?;
                Ok(<$ty>::from(arr))
            }
        }
    };
}

impl_hash!(H160, 20);
impl_hash!(H256, 32);
impl_hash!(H512, 64);

// U256 — big-endian integer encoding
impl RlpEncode for U256 {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        let be = self.to_big_endian();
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
                let s = core::mem::size_of::<usize>() - len_bytes;
                buf.put_bytes(&be_len[s..]);
            }
            buf.put_bytes(significant);
        }
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        if self.is_zero() {
            1
        } else {
            let be = self.to_big_endian();
            let start = be.iter().position(|&b| b != 0).unwrap_or(be.len());
            let significant_len = 32 - start;
            if significant_len == 1 && be[start] < 0x80 {
                1
            } else {
                1 + significant_len
            }
        }
    }

    #[inline]
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        let be = self.to_big_endian();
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

impl RlpDecode for U256 {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let payload = crate::decode::decode_string_payload(buf)?;
        if payload.is_empty() {
            return Ok(U256::zero());
        }
        if payload[0] == 0 {
            return Err(RlpError::LeadingZero);
        }
        if payload.len() > 32 {
            return Err(RlpError::Overflow);
        }
        Ok(U256::from_big_endian(payload))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn h160_roundtrip() {
        let val = H160::repeat_byte(0xCC);
        let encoded = val.to_rlp();
        assert_eq!(encoded[0], 0x94);
        let mut buf: &[u8] = &encoded;
        let decoded: H160 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    #[test]
    fn h256_roundtrip() {
        let val = H256::repeat_byte(0xDD);
        let encoded = val.to_rlp();
        assert_eq!(encoded[0], 0xA0);
        let mut buf: &[u8] = &encoded;
        let decoded: H256 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    #[test]
    fn u256_roundtrip() {
        let val = U256::from(1_000_000u64);
        let encoded = val.to_rlp();
        let mut buf: &[u8] = &encoded;
        let decoded: U256 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    #[test]
    fn u256_encode_via_buf() {
        let val = U256::from(1_000_000u64);
        let expected = val.to_rlp();
        let mut buf = crate::buf::RlpBuf::new();
        val.encode(&mut buf);
        assert_eq!(buf.finish(), expected);
    }

    #[test]
    fn u256_encode_unchecked() {
        for val in [U256::zero(), U256::from(42u64), U256::MAX] {
            let expected = val.to_rlp();
            let len = val.encoded_length();
            let mut out = vec![0u8; len];
            unsafe {
                let w = val.encode_unchecked(out.as_mut_ptr());
                assert_eq!(w, len);
            }
            assert_eq!(out, expected);
        }
    }

    #[test]
    fn u256_single_byte_value() {
        let val = U256::from(0x42u64);
        let encoded = val.to_rlp();
        assert_eq!(encoded, vec![0x42]);
        let mut buf: &[u8] = &encoded;
        let decoded: U256 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    #[test]
    fn u256_max() {
        let val = U256::MAX;
        let encoded = val.to_rlp();
        assert_eq!(encoded[0], 0xA0); // 0x80 + 32
        assert_eq!(encoded.len(), 33);
        let mut buf: &[u8] = &encoded;
        let decoded: U256 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    #[test]
    fn u256_decode_leading_zero() {
        let mut buf: &[u8] = &[0x82, 0x00, 0x42];
        assert_eq!(U256::decode(&mut buf), Err(RlpError::LeadingZero));
    }

    #[test]
    fn u256_zero() {
        let val = U256::zero();
        let encoded = val.to_rlp();
        assert_eq!(encoded, vec![0x80]);
        let mut buf: &[u8] = &encoded;
        let decoded: U256 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }
}
