use crate::error::RlpError;

/// Maximum allowed payload size (1 GB) to prevent DoS from malformed input.
pub const MAX_PAYLOAD_SIZE: usize = 1 << 30;

/// A parsed RLP item header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Header {
    /// Whether this item is a list (true) or a string/bytes (false).
    pub list: bool,
    /// The length of the payload in bytes (not including the header itself).
    pub payload_length: usize,
}

impl Header {
    /// Decode an RLP header from the front of `buf`, advancing past the header bytes.
    pub fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        if buf.is_empty() {
            return Err(RlpError::InputTooShort);
        }

        // SAFETY: buf is non-empty (checked above)
        let first = unsafe { *buf.get_unchecked(0) };
        let (header, header_len) = match first {
            // Single byte: 0x00..=0x7F
            0x00..=0x7F => {
                let h = Header {
                    list: false,
                    payload_length: 1,
                };
                // Don't advance past the byte — it IS the payload
                return Ok(h);
            }

            // Short string: 0x80..=0xB7
            0x80..=0xB7 => {
                let len = (first - 0x80) as usize;
                (
                    Header {
                        list: false,
                        payload_length: len,
                    },
                    1,
                )
            }

            // Long string: 0xB8..=0xBF
            0xB8..=0xBF => {
                let len_of_len = (first - 0xB7) as usize;
                if buf.len() < 1 + len_of_len {
                    return Err(RlpError::InputTooShort);
                }
                // SAFETY: buf.len() >= 1 + len_of_len (checked above)
                let len = decode_length(unsafe { buf.get_unchecked(1..1 + len_of_len) })?;
                if len < 56 {
                    return Err(RlpError::NonCanonicalSize);
                }
                (
                    Header {
                        list: false,
                        payload_length: len,
                    },
                    1 + len_of_len,
                )
            }

            // Short list: 0xC0..=0xF7
            0xC0..=0xF7 => {
                let len = (first - 0xC0) as usize;
                (
                    Header {
                        list: true,
                        payload_length: len,
                    },
                    1,
                )
            }

            // Long list: 0xF8..=0xFF
            0xF8..=0xFF => {
                let len_of_len = (first - 0xF7) as usize;
                if buf.len() < 1 + len_of_len {
                    return Err(RlpError::InputTooShort);
                }
                // SAFETY: buf.len() >= 1 + len_of_len (checked above)
                let len = decode_length(unsafe { buf.get_unchecked(1..1 + len_of_len) })?;
                if len < 56 {
                    return Err(RlpError::NonCanonicalSize);
                }
                (
                    Header {
                        list: true,
                        payload_length: len,
                    },
                    1 + len_of_len,
                )
            }
        };

        if header.payload_length > MAX_PAYLOAD_SIZE {
            return Err(RlpError::PayloadTooLarge {
                size: header.payload_length,
                max: MAX_PAYLOAD_SIZE,
            });
        }

        if buf.len() < header_len + header.payload_length {
            return Err(RlpError::InputTooShort);
        }

        // SAFETY: buf.len() >= header_len + header.payload_length (checked above)
        *buf = unsafe { buf.get_unchecked(header_len..) };
        Ok(header)
    }

    /// Returns the number of bytes needed to encode a list header for a given payload length.
    #[inline]
    pub const fn list_header_len(payload_length: usize) -> usize {
        if payload_length < 56 {
            1
        } else {
            1 + byte_length(payload_length)
        }
    }

    /// Returns the number of bytes needed to encode a string header for a given payload length.
    #[inline]
    pub const fn string_header_len(payload_length: usize) -> usize {
        if payload_length == 1 {
            // Could be a single-byte encoding (no header), handled by caller
            0
        } else if payload_length < 56 {
            1
        } else {
            1 + byte_length(payload_length)
        }
    }

    /// Encode this header into a byte buffer, returning the number of bytes written.
    #[inline]
    pub fn encode_to(&self, out: &mut [u8]) -> usize {
        let (base, len) = if self.list {
            (0xC0, self.payload_length)
        } else {
            (0x80, self.payload_length)
        };

        if len < 56 {
            out[0] = base + len as u8;
            1
        } else {
            let len_bytes = byte_length(len);
            out[0] = base + 55 + len_bytes as u8;
            let be = len.to_be_bytes();
            let start = core::mem::size_of::<usize>() - len_bytes;
            out[1..1 + len_bytes].copy_from_slice(&be[start..]);
            1 + len_bytes
        }
    }
}

/// Decode a big-endian integer from bytes, rejecting leading zeros.
fn decode_length(bytes: &[u8]) -> Result<usize, RlpError> {
    if bytes.is_empty() {
        return Ok(0);
    }
    // SAFETY: bytes is non-empty (checked above)
    if unsafe { *bytes.get_unchecked(0) } == 0 {
        return Err(RlpError::LeadingZero);
    }
    if bytes.len() > core::mem::size_of::<usize>() {
        return Err(RlpError::Overflow);
    }
    let mut result = 0usize;
    for i in 0..bytes.len() {
        // SAFETY: i < bytes.len()
        result = result << 8 | unsafe { *bytes.get_unchecked(i) } as usize;
    }
    Ok(result)
}

/// Returns the number of bytes needed to represent `value` in big-endian.
#[inline]
pub(crate) const fn byte_length(value: usize) -> usize {
    if value == 0 {
        0
    } else {
        (usize::BITS as usize - value.leading_zeros() as usize).div_ceil(8)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn decode_single_byte() {
        let mut buf: &[u8] = &[0x42];
        let h = Header::decode(&mut buf).unwrap();
        assert_eq!(
            h,
            Header {
                list: false,
                payload_length: 1
            }
        );
        // Buffer not advanced for single-byte — the byte IS the payload
        assert_eq!(buf, &[0x42]);
    }

    #[test]
    fn decode_empty_string() {
        let mut buf: &[u8] = &[0x80];
        let h = Header::decode(&mut buf).unwrap();
        assert_eq!(
            h,
            Header {
                list: false,
                payload_length: 0
            }
        );
        assert!(buf.is_empty());
    }

    #[test]
    fn decode_short_string() {
        let mut buf: &[u8] = &[0x83, 0x64, 0x6F, 0x67]; // "dog"
        let h = Header::decode(&mut buf).unwrap();
        assert_eq!(
            h,
            Header {
                list: false,
                payload_length: 3
            }
        );
        assert_eq!(buf, &[0x64, 0x6F, 0x67]);
    }

    #[test]
    fn decode_long_string() {
        // 56-byte string
        let mut data = vec![0xB8, 56];
        data.extend_from_slice(&[0xAA; 56]);
        let mut buf: &[u8] = &data;
        let h = Header::decode(&mut buf).unwrap();
        assert_eq!(
            h,
            Header {
                list: false,
                payload_length: 56
            }
        );
        assert_eq!(buf.len(), 56);
    }

    #[test]
    fn decode_empty_list() {
        let mut buf: &[u8] = &[0xC0];
        let h = Header::decode(&mut buf).unwrap();
        assert_eq!(
            h,
            Header {
                list: true,
                payload_length: 0
            }
        );
        assert!(buf.is_empty());
    }

    #[test]
    fn decode_short_list() {
        let mut buf: &[u8] = &[0xC3, 0x01, 0x02, 0x03];
        let h = Header::decode(&mut buf).unwrap();
        assert_eq!(
            h,
            Header {
                list: true,
                payload_length: 3
            }
        );
        assert_eq!(buf, &[0x01, 0x02, 0x03]);
    }

    #[test]
    fn decode_long_list() {
        let mut data = vec![0xF8, 56];
        data.extend_from_slice(&[0x01; 56]);
        let mut buf: &[u8] = &data;
        let h = Header::decode(&mut buf).unwrap();
        assert_eq!(
            h,
            Header {
                list: true,
                payload_length: 56
            }
        );
        assert_eq!(buf.len(), 56);
    }

    #[test]
    fn reject_empty_input() {
        let mut buf: &[u8] = &[];
        assert_eq!(Header::decode(&mut buf), Err(RlpError::InputTooShort));
    }

    #[test]
    fn reject_non_canonical_short_as_long_string() {
        // Encoding length 5 with long form: 0xB8 0x05
        let mut buf: &[u8] = &[0xB8, 0x05, 0x01, 0x02, 0x03, 0x04, 0x05];
        assert_eq!(Header::decode(&mut buf), Err(RlpError::NonCanonicalSize));
    }

    #[test]
    fn reject_non_canonical_short_as_long_list() {
        // Encoding length 3 with long form: 0xF8 0x03
        let mut buf: &[u8] = &[0xF8, 0x03, 0x01, 0x02, 0x03];
        assert_eq!(Header::decode(&mut buf), Err(RlpError::NonCanonicalSize));
    }

    #[test]
    fn reject_leading_zero_in_length() {
        // Long string with leading zero in length: 0xB9 0x00 0x38 (= 56 but with leading zero)
        let mut data = vec![0xB9, 0x00, 0x38];
        data.extend_from_slice(&[0xAA; 56]);
        let mut buf: &[u8] = &data;
        assert_eq!(Header::decode(&mut buf), Err(RlpError::LeadingZero));
    }

    #[test]
    fn reject_truncated_payload() {
        // Header says 3 bytes but only 2 available
        let mut buf: &[u8] = &[0x83, 0x64, 0x6F];
        assert_eq!(Header::decode(&mut buf), Err(RlpError::InputTooShort));
    }

    #[test]
    fn byte_length_values() {
        assert_eq!(byte_length(0), 0);
        assert_eq!(byte_length(1), 1);
        assert_eq!(byte_length(255), 1);
        assert_eq!(byte_length(256), 2);
        assert_eq!(byte_length(65535), 2);
        assert_eq!(byte_length(65536), 3);
    }

    #[test]
    fn reject_truncated_long_string_header() {
        // 0xB8 requires 1 more byte for length, but it's missing
        let mut buf: &[u8] = &[0xB8];
        assert_eq!(Header::decode(&mut buf), Err(RlpError::InputTooShort));
    }

    #[test]
    fn reject_truncated_long_list_header() {
        // 0xF8 requires 1 more byte for length, but it's missing
        let mut buf: &[u8] = &[0xF8];
        assert_eq!(Header::decode(&mut buf), Err(RlpError::InputTooShort));
    }

    #[test]
    fn reject_payload_too_large() {
        // Craft a header claiming > MAX_PAYLOAD_SIZE payload
        // 0xBB = long string with 4 bytes of length (0xB7 + 4)
        // Length = 0x40000001 = 1GB + 1, exceeds MAX_PAYLOAD_SIZE
        let mut data = vec![0xBB, 0x40, 0x00, 0x00, 0x01];
        // Add enough bytes so InputTooShort doesn't trigger first
        data.extend_from_slice(&[0; 100]);
        let mut buf: &[u8] = &data;
        assert!(matches!(
            Header::decode(&mut buf),
            Err(RlpError::PayloadTooLarge { .. })
        ));
    }

    #[test]
    fn string_header_len_values() {
        assert_eq!(Header::string_header_len(1), 0); // single byte, no header
        assert_eq!(Header::string_header_len(2), 1);
        assert_eq!(Header::string_header_len(55), 1);
        assert_eq!(Header::string_header_len(56), 2);
        assert_eq!(Header::string_header_len(256), 3);
    }

    #[test]
    fn header_encode_roundtrip() {
        let mut out = [0u8; 9];

        let h = Header {
            list: true,
            payload_length: 3,
        };
        let n = h.encode_to(&mut out);
        assert_eq!(&out[..n], &[0xC3]);

        let h = Header {
            list: true,
            payload_length: 56,
        };
        let n = h.encode_to(&mut out);
        assert_eq!(&out[..n], &[0xF8, 56]);

        let h = Header {
            list: false,
            payload_length: 20,
        };
        let n = h.encode_to(&mut out);
        assert_eq!(&out[..n], &[0x94]);
    }
}
