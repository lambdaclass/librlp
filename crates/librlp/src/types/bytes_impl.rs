use bytes::{Bytes, BytesMut};

use crate::buf::RlpBuf;
use crate::decode::RlpDecode;
use crate::encode::RlpEncode;
use crate::error::RlpError;

impl RlpEncode for Bytes {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        self.as_ref().encode(buf);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        self.as_ref().encoded_length()
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut alloc::vec::Vec<u8>) {
        self.as_ref().encode_to_vec(out);
    }

    #[inline]
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        unsafe { self.as_ref().encode_unchecked(out) }
    }
}

impl RlpDecode for Bytes {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let v: Vec<u8> = RlpDecode::decode(buf)?;
        Ok(v.into())
    }
}

impl RlpEncode for BytesMut {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        self.as_ref().encode(buf);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        self.as_ref().encoded_length()
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut alloc::vec::Vec<u8>) {
        self.as_ref().encode_to_vec(out);
    }

    #[inline]
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        unsafe { self.as_ref().encode_unchecked(out) }
    }
}

impl RlpDecode for BytesMut {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let v: Vec<u8> = RlpDecode::decode(buf)?;
        Ok(BytesMut::from(v.as_slice()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bytes_roundtrip() {
        let val = Bytes::from_static(b"hello");
        let encoded = val.to_rlp();
        let mut buf: &[u8] = &encoded;
        let decoded: Bytes = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }

    #[test]
    fn bytes_encode_via_buf() {
        let val = Bytes::from_static(b"hello");
        let expected = val.to_rlp();

        let mut buf = RlpBuf::new();
        val.encode(&mut buf);
        assert_eq!(buf.finish(), expected);
    }

    #[test]
    fn bytes_mut_encode_via_buf() {
        let val = BytesMut::from(&b"world"[..]);
        let expected = val.to_rlp();

        let mut buf = RlpBuf::new();
        val.encode(&mut buf);
        assert_eq!(buf.finish(), expected);
    }

    #[test]
    fn bytes_mut_roundtrip() {
        let val = BytesMut::from(&b"world"[..]);
        let encoded = val.to_rlp();
        let mut buf: &[u8] = &encoded;
        let decoded: BytesMut = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);
    }
}
