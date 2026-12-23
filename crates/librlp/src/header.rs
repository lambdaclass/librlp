use crate::error::RlpError;

/// Maximum accepted payload size (1 GiB).
///
/// This is a resource limit of this library, not an RLP rule: the Yellow Paper allows any
/// payload below 2^64 bytes. It has its own error, [`RlpError::PayloadTooLarge`].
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
    ///
    /// On success the whole payload is present: `buf` holds at least `payload_length` bytes.
    /// A byte below `0x80` is its own encoding, so it is not consumed: it is the payload.
    ///
    /// Every framing rule is checked here, including that a single byte below `0x80` has no
    /// prefix. The items inside a list are not checked. On error, `buf` is unchanged.
    #[inline]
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
                if let [0x81, 0x00..=0x7F, ..] = buf {
                    return Err(RlpError::NonCanonicalSingleByte);
                }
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

        // No overflow: the payload length is at most `MAX_PAYLOAD_SIZE`.
        if buf.len() < header_len + header.payload_length {
            return Err(RlpError::InputTooShort);
        }

        *buf = &buf[header_len..];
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

    /// Returns the number of bytes in the header of a string of `payload_length` bytes.
    ///
    /// The length alone cannot tell whether a one-byte string needs a header: a byte below
    /// `0x80` is its own encoding and has none. This returns 1 for it, the length that
    /// [`encode_to`](Self::encode_to) writes. Use
    /// [`string_header_len_for_slice`](Self::string_header_len_for_slice) for the exact length.
    #[inline]
    pub const fn string_header_len(payload_length: usize) -> usize {
        // String and list headers differ only in the offset of the first byte.
        Self::list_header_len(payload_length)
    }

    /// Returns the number of bytes in the header of the string `payload`, which is 0 for a
    /// single byte below `0x80`.
    #[inline]
    pub const fn string_header_len_for_slice(payload: &[u8]) -> usize {
        if payload.len() == 1 && payload[0] < 0x80 {
            0
        } else {
            Self::string_header_len(payload.len())
        }
    }

    /// Encode this header into a byte buffer, returning the number of bytes written.
    ///
    /// A single byte below `0x80` is encoded without a header, so do not call this for one.
    ///
    /// # Panics
    ///
    /// Panics if `out` is shorter than the header, which takes at most 9 bytes.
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
        assert_eq!(Header::string_header_len(0), 1);
        assert_eq!(Header::string_header_len(1), 1); // 0x81, for a byte of 0x80 or more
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

    #[test]
    fn reject_prefixed_single_low_byte() {
        for byte in 0x00..=0x7F {
            let input = [0x81, byte];
            let mut buf: &[u8] = &input;
            assert_eq!(
                Header::decode(&mut buf),
                Err(RlpError::NonCanonicalSingleByte)
            );
            assert_eq!(buf, input, "buf must not move on error");
        }
        for byte in 0x80..=0xFF {
            let mut buf: &[u8] = &[0x81, byte];
            let h = Header::decode(&mut buf).unwrap();
            assert_eq!((h.list, h.payload_length, buf), (false, 1, &[byte][..]));
        }
        // A one-byte list payload is an ordinary item.
        let mut buf: &[u8] = &[0xC1, 0x05];
        assert!(Header::decode(&mut buf).unwrap().list);
    }

    #[test]
    fn reject_every_truncation() {
        for prefix in [0x80u8, 0xC0] {
            for len in [1usize, 2, 55, 56, 255, 256] {
                let mut data = vec![0u8; 9];
                let header = Header {
                    list: prefix == 0xC0,
                    payload_length: len,
                };
                let n = header.encode_to(&mut data);
                data.truncate(n);
                data.resize(n + len, 0xAA);
                for cut in 0..data.len() {
                    let mut buf = &data[..cut];
                    assert_eq!(Header::decode(&mut buf), Err(RlpError::InputTooShort));
                }
                let mut buf = &data[..];
                assert_eq!(Header::decode(&mut buf), Ok(header));
                assert_eq!(buf.len(), len);
            }
        }
    }

    #[test]
    fn payload_limit_is_checked_before_the_input_length() {
        let mut at_limit: &[u8] = &[0xBB, 0x40, 0x00, 0x00, 0x00];
        assert_eq!(Header::decode(&mut at_limit), Err(RlpError::InputTooShort));
        let mut above: &[u8] = &[0xFB, 0x40, 0x00, 0x00, 0x01];
        assert_eq!(
            Header::decode(&mut above),
            Err(RlpError::PayloadTooLarge {
                size: MAX_PAYLOAD_SIZE + 1,
                max: MAX_PAYLOAD_SIZE
            })
        );
        // The largest length that eight bytes can write.
        let mut max: &[u8] = &[0xFF; 9];
        assert!(matches!(
            Header::decode(&mut max),
            Err(RlpError::PayloadTooLarge { .. } | RlpError::Overflow)
        ));
    }

    #[test]
    fn string_header_len_for_slice_is_exact() {
        assert_eq!(Header::string_header_len_for_slice(&[]), 1);
        assert_eq!(Header::string_header_len_for_slice(&[0x00]), 0);
        assert_eq!(Header::string_header_len_for_slice(&[0x7F]), 0);
        assert_eq!(Header::string_header_len_for_slice(&[0x80]), 1);
        assert_eq!(Header::string_header_len_for_slice(&[0xFF]), 1);
        for (len, header_len) in [(2, 1), (55, 1), (56, 2), (255, 2), (256, 3)] {
            let payload = vec![0x01; len];
            assert_eq!(Header::string_header_len_for_slice(&payload), header_len);
        }
    }

    #[test]
    fn header_lens_match_encode_to() {
        for payload_length in [0, 1, 2, 55, 56, 255, 256, 65_535, 65_536, usize::MAX] {
            let mut out = [0u8; 9];
            for list in [false, true] {
                let header = Header {
                    list,
                    payload_length,
                };
                let len = if list {
                    Header::list_header_len(payload_length)
                } else {
                    Header::string_header_len(payload_length)
                };
                assert_eq!(header.encode_to(&mut out), len);
            }
        }
    }
}
