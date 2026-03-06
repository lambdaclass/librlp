use smallvec::{Array, SmallVec};

use crate::buf::RlpBuf;
use crate::decode::RlpDecode;
use crate::encode::RlpEncode;
use crate::error::RlpError;

impl<A: Array<Item = u8>> RlpEncode for SmallVec<A> {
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

impl<A: Array<Item = u8>> RlpDecode for SmallVec<A> {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let payload = crate::decode::decode_string_payload(buf)?;
        Ok(SmallVec::from_slice(payload))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn smallvec_roundtrip() {
        let val: SmallVec<[u8; 32]> = SmallVec::from_slice(&[0xBB; 10]);
        let encoded = val.to_rlp();
        assert_eq!(encoded, alloc::vec![0xBB; 10].to_rlp());
        let mut buf: &[u8] = &encoded;
        let decoded: SmallVec<[u8; 32]> = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded.as_slice(), val.as_slice());
    }

    #[test]
    fn smallvec_empty() {
        let val: SmallVec<[u8; 16]> = SmallVec::new();
        let encoded = val.to_rlp();
        assert_eq!(encoded, alloc::vec![0x80]);
        let mut buf: &[u8] = &encoded;
        let decoded: SmallVec<[u8; 16]> = RlpDecode::decode(&mut buf).unwrap();
        assert!(decoded.is_empty());
    }

    #[test]
    fn smallvec_heap_spill() {
        // SmallVec<[u8; 8]> with 100 bytes spills to heap
        let val: SmallVec<[u8; 8]> = SmallVec::from_slice(&[0xCC; 100]);
        assert!(val.spilled());
        let encoded = val.to_rlp();
        assert_eq!(encoded, alloc::vec![0xCC; 100].to_rlp());
        let mut buf: &[u8] = &encoded;
        let decoded: SmallVec<[u8; 8]> = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded.as_slice(), val.as_slice());
    }
}
