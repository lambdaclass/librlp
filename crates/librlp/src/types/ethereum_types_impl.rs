use ethereum_types::{Bloom, H32, H64, H128, H160, H256, H264, H512, H520, U256};

use crate::buf::RlpBuf;
use crate::decode::RlpDecode;
use crate::encode::RlpEncode;
use crate::error::RlpError;
use crate::types::trim_leading_zeros;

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

impl_hash!(H32, 4);
impl_hash!(H64, 8);
impl_hash!(H128, 16);
impl_hash!(H160, 20);
impl_hash!(H256, 32);
impl_hash!(H264, 33);
impl_hash!(H512, 64);
impl_hash!(H520, 65);
impl_hash!(Bloom, 256);

// U256 — big-endian integer encoding
impl RlpEncode for U256 {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        trim_leading_zeros(&self.to_big_endian()).encode(buf);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        trim_leading_zeros(&self.to_big_endian()).encoded_length()
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut alloc::vec::Vec<u8>) {
        trim_leading_zeros(&self.to_big_endian()).encode_to_vec(out);
    }

    #[inline]
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        // SAFETY: the caller provides `encoded_length()` writable bytes, which is the length
        // this byte string takes.
        unsafe { trim_leading_zeros(&self.to_big_endian()).encode_unchecked(out) }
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
    fn h32_roundtrip() {
        let val = H32::repeat_byte(0xAA);
        let encoded = val.to_rlp();
        assert_eq!(encoded[0], 0x84); // 0x80 + 4
        assert_eq!(encoded.len(), 5);
        let mut buf: &[u8] = &encoded;
        let decoded: H32 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    #[test]
    fn h64_roundtrip() {
        let val = H64::repeat_byte(0xBB);
        let encoded = val.to_rlp();
        assert_eq!(encoded[0], 0x88); // 0x80 + 8
        let mut buf: &[u8] = &encoded;
        let decoded: H64 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    #[test]
    fn h128_roundtrip() {
        let val = H128::repeat_byte(0xCC);
        let encoded = val.to_rlp();
        assert_eq!(encoded[0], 0x90); // 0x80 + 16
        let mut buf: &[u8] = &encoded;
        let decoded: H128 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    #[test]
    fn h264_roundtrip() {
        let val = H264::repeat_byte(0xDD);
        let encoded = val.to_rlp();
        assert_eq!(encoded[0], 0xA1); // 0x80 + 33
        let mut buf: &[u8] = &encoded;
        let decoded: H264 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    #[test]
    fn h520_roundtrip() {
        let val = H520::repeat_byte(0xEE);
        let encoded = val.to_rlp();
        // 65 bytes > 55, so long string header: 0xB8 0x41
        assert_eq!(encoded[0], 0xB8);
        assert_eq!(encoded[1], 65);
        assert_eq!(encoded.len(), 2 + 65);
        let mut buf: &[u8] = &encoded;
        let decoded: H520 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    #[test]
    fn bloom_roundtrip() {
        let val = Bloom::repeat_byte(0xFF);
        let encoded = val.to_rlp();
        // 256 bytes: long string header 0xB9 0x01 0x00
        assert_eq!(encoded[0], 0xB9);
        assert_eq!(encoded[1], 0x01);
        assert_eq!(encoded[2], 0x00);
        assert_eq!(encoded.len(), 3 + 256);
        let mut buf: &[u8] = &encoded;
        let decoded: Bloom = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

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
