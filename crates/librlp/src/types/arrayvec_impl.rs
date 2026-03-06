use arrayvec::ArrayVec;

use crate::buf::RlpBuf;
use crate::decode::RlpDecode;
use crate::encode::RlpEncode;
use crate::error::RlpError;

impl<const N: usize> RlpEncode for ArrayVec<u8, N> {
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

impl<const N: usize> RlpDecode for ArrayVec<u8, N> {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let payload = crate::decode::decode_string_payload(buf)?;
        if payload.len() > N {
            return Err(RlpError::Custom(alloc::format!(
                "payload length {} exceeds ArrayVec capacity {}",
                payload.len(),
                N
            )));
        }
        let mut arr = ArrayVec::new();
        arr.try_extend_from_slice(payload)
            .map_err(|_| RlpError::Custom("ArrayVec capacity exceeded".into()))?;
        Ok(arr)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arrayvec_roundtrip() {
        let mut val = ArrayVec::<u8, 32>::new();
        val.try_extend_from_slice(&[0xAA; 20]).unwrap();
        let encoded = val.to_rlp();
        assert_eq!(encoded, alloc::vec![0xAA; 20].to_rlp());
        let mut buf: &[u8] = &encoded;
        let decoded: ArrayVec<u8, 32> = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded.as_slice(), val.as_slice());
    }

    #[test]
    fn arrayvec_empty() {
        let val = ArrayVec::<u8, 64>::new();
        let encoded = val.to_rlp();
        assert_eq!(encoded, alloc::vec![0x80]);
        let mut buf: &[u8] = &encoded;
        let decoded: ArrayVec<u8, 64> = RlpDecode::decode(&mut buf).unwrap();
        assert!(decoded.is_empty());
    }

    #[test]
    fn arrayvec_single_byte() {
        let mut val = ArrayVec::<u8, 4>::new();
        val.push(0x42);
        let encoded = val.to_rlp();
        assert_eq!(encoded, alloc::vec![0x42]);
        let mut buf: &[u8] = &encoded;
        let decoded: ArrayVec<u8, 4> = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded.as_slice(), &[0x42]);
    }

    #[test]
    fn arrayvec_long_payload() {
        let mut val = ArrayVec::<u8, 128>::new();
        val.try_extend_from_slice(&[0xBB; 100]).unwrap();
        let encoded = val.to_rlp();
        // 100 > 55, long string header
        assert_eq!(encoded[0], 0xB8);
        assert_eq!(encoded[1], 100);
        let mut buf: &[u8] = &encoded;
        let decoded: ArrayVec<u8, 128> = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded.as_slice(), &[0xBB; 100]);
    }

    #[test]
    fn arrayvec_capacity_overflow() {
        // Encode 33 bytes, try to decode into ArrayVec<u8, 32>
        let data = alloc::vec![0xFF; 33];
        let encoded = data.to_rlp();
        let mut buf: &[u8] = &encoded;
        let result: Result<ArrayVec<u8, 32>, _> = RlpDecode::decode(&mut buf);
        assert!(result.is_err());
    }
}
