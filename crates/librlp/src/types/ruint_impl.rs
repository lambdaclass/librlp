use ruint::Uint;

use crate::buf::RlpBuf;
use crate::decode::RlpDecode;
use crate::encode::RlpEncode;
use crate::error::RlpError;

impl<const BITS: usize, const LIMBS: usize> RlpEncode for Uint<BITS, LIMBS> {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        let be = self.to_be_bytes_vec();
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
            let be = self.to_be_bytes_vec();
            let start = be.iter().position(|&b| b != 0).unwrap_or(be.len());
            let significant_len = be.len() - start;
            if significant_len == 1 && be[start] < 0x80 {
                1
            } else {
                1 + significant_len
            }
        }
    }

    #[inline]
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        let be = self.to_be_bytes_vec();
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

impl<const BITS: usize, const LIMBS: usize> RlpDecode for Uint<BITS, LIMBS> {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let payload = crate::decode::decode_string_payload(buf)?;
        if payload.is_empty() {
            return Ok(Uint::ZERO);
        }
        if payload[0] == 0 {
            return Err(RlpError::LeadingZero);
        }
        let byte_len = BITS / 8;
        if payload.len() > byte_len {
            return Err(RlpError::Overflow);
        }
        Uint::try_from_be_slice(payload).ok_or(RlpError::Overflow)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type U256 = Uint<256, 4>;

    #[test]
    fn ruint_u256_roundtrip() {
        let val = U256::from(12345u64);
        let encoded = val.to_rlp();
        let mut buf: &[u8] = &encoded;
        let decoded: U256 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    #[test]
    fn ruint_u256_zero() {
        let val = U256::ZERO;
        let encoded = val.to_rlp();
        assert_eq!(encoded, vec![0x80]);
        let mut buf: &[u8] = &encoded;
        let decoded: U256 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    #[test]
    fn ruint_u256_max() {
        let val = U256::MAX;
        let encoded = val.to_rlp();
        assert_eq!(encoded.len(), 33); // 0xA0 + 32 bytes
        let mut buf: &[u8] = &encoded;
        let decoded: U256 = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }
}
