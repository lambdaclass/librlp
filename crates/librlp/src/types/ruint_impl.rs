use ruint::Uint;

use crate::buf::RlpBuf;
use crate::decode::RlpDecode;
use crate::encode::RlpEncode;
use crate::error::RlpError;
use crate::header::Header;

impl<const BITS: usize, const LIMBS: usize> RlpEncode for Uint<BITS, LIMBS> {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        self.encode_to_vec(buf.payload_mut());
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        let len = self.byte_len();
        if len == 1 && self.as_limbs()[0] < 0x80 {
            1
        } else {
            Header::string_header_len(len) + len
        }
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut alloc::vec::Vec<u8>) {
        let start = out.len();
        out.resize(start + self.encoded_length(), 0);
        self.encode_to_slice(&mut out[start..]);
    }

    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        let limbs = self.as_limbs();
        let len = self.byte_len();
        if len == 1 && limbs[0] < 0x80 {
            out[0] = limbs[0] as u8;
            return 1;
        }
        let header = Header {
            list: false,
            payload_length: len,
        };
        let start = header.encode_to(out);
        let bytes = &mut out[start..start + len];
        // The limbs hold the integer from its least significant 64 bits up. RLP takes its bytes from
        // the most significant one down, so fill `bytes` from the end. The first limb may be partial.
        let mut end = len;
        let mut i = 0;
        while end >= 8 {
            bytes[end - 8..end].copy_from_slice(&limbs[i].to_be_bytes());
            end -= 8;
            i += 1;
        }
        if end > 0 {
            bytes[..end].copy_from_slice(&limbs[i].to_be_bytes()[8 - end..]);
        }
        start + len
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
        if payload.len() > BITS.div_ceil(8) {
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
    fn ruint_u256_encode_via_buf() {
        // U256 has its own encode() impl (not delegation) — test all three branches
        for val in [U256::ZERO, U256::from(0x42u64), U256::from(1_000_000u64)] {
            let expected = val.to_rlp();
            let mut buf = crate::buf::RlpBuf::new();
            val.encode(&mut buf);
            assert_eq!(buf.finish(), expected);
        }
    }

    #[test]
    fn ruint_u256_decode_leading_zero() {
        let mut buf: &[u8] = &[0x82, 0x00, 0x42];
        assert!(matches!(U256::decode(&mut buf), Err(RlpError::LeadingZero)));
    }

    #[test]
    fn ruint_u256_decode_overflow() {
        // 33 bytes of payload, exceeding U256's 32-byte capacity
        let mut data = vec![0xA1]; // 0x80 + 33
        data.extend_from_slice(&[0xFF; 33]);
        let mut buf: &[u8] = &data;
        assert!(matches!(U256::decode(&mut buf), Err(RlpError::Overflow)));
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

    /// Every encoding path, against the encoding of `BE(n)` as a byte string.
    fn check_paths<const BITS: usize, const LIMBS: usize>(value: Uint<BITS, LIMBS>) {
        let be = value.to_be_bytes_vec();
        let start = be.iter().position(|&b| b != 0).unwrap_or(be.len());
        let expected = be[start..].to_rlp();

        assert_eq!(value.encoded_length(), expected.len());
        assert_eq!(value.to_rlp(), expected);
        let mut buf = RlpBuf::new();
        value.encode(&mut buf);
        assert_eq!(buf.finish(), expected);
        let mut out = Vec::new();
        value.encode_into(&mut out);
        assert_eq!(out, expected);
        // The byte after the integer must not change.
        out.fill(0xEE);
        out.push(0xEE);
        assert_eq!(value.encode_to_slice(&mut out), expected.len());
        assert_eq!(out.pop(), Some(0xEE));
        assert_eq!(out, expected);
        assert_eq!(crate::decode_exact(&expected), Ok(value));
    }

    /// An integer without bits has no limbs, and one value.
    #[test]
    fn ruint_zero_width() {
        check_paths(Uint::<0, 0>::ZERO);
        assert_eq!(Uint::<0, 0>::ZERO.to_rlp(), [0x80]);
        let decode = crate::decode_exact::<Uint<0, 0>>;
        assert_eq!(decode(&[0x01]), Err(RlpError::Overflow));
    }

    /// Bytes that differ, so that none can be out of its place, on both sides of each limb.
    #[test]
    fn ruint_every_byte_length() {
        let bytes: [u8; 32] = core::array::from_fn(|i| i as u8 + 1);
        for len in 0..=32 {
            let value = U256::from_be_slice(&bytes[..len]);
            check_paths(value);
            assert_eq!(value.to_rlp(), bytes[..len].to_rlp());
        }
    }

    /// Over 440 bits, an integer can take the long form.
    #[test]
    fn ruint_long_form() {
        type U512 = Uint<512, 8>;
        for bits in [1, 7, 8, 432, 439, 440, 441, 448, 449, 504, 511] {
            let power = U512::from(1u64) << bits;
            check_paths(power - U512::from(1u64));
            check_paths(power);
        }
        check_paths(U512::ZERO);
        check_paths(U512::MAX);
        assert_eq!(U512::MAX.to_rlp()[..2], [0xB8, 64]);
        check_paths(Uint::<440, 7>::MAX);
        assert_eq!(Uint::<440, 7>::MAX.to_rlp()[0], 0xB7);
    }

    /// The width does not have to be a whole number of bytes.
    #[test]
    fn ruint_partial_byte_width() {
        for n in (0..1u64 << 12).step_by(if cfg!(miri) { 97 } else { 1 }) {
            check_paths(Uint::<12, 1>::from(n));
        }
        let decode = crate::decode_exact::<Uint<12, 1>>;
        assert_eq!(decode(&[0x82, 0x0F, 0xFF]), Ok(Uint::MAX));
        assert_eq!(decode(&[0x82, 0x10, 0x00]), Err(RlpError::Overflow));
        assert_eq!(decode(&[0x83, 1, 0, 0]), Err(RlpError::Overflow));
        for n in 0..1u64 << 7 {
            check_paths(Uint::<7, 1>::from(n));
        }
        let decode = crate::decode_exact::<Uint<7, 1>>;
        assert_eq!(decode(&[0x7F]), Ok(Uint::MAX));
        assert_eq!(decode(&[0x81, 0x80]), Err(RlpError::Overflow));
    }
}
