use alloc::string::String;
use alloc::vec::Vec;

use crate::error::RlpError;
use crate::header::Header;

/// Trait for RLP-decodable types.
pub trait RlpDecode: Sized {
    /// Decode a value from the front of `buf`, advancing past consumed bytes.
    ///
    /// A successful call consumes exactly one item, so at least one byte, and leaves the bytes
    /// after it to the caller. Use [`decode_exact`] when nothing may follow the item. On error,
    /// the position of `buf` is unspecified.
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError>;
}

/// Decode a value from `bytes`, which must hold exactly one item and nothing after it.
///
/// ```
/// use librlp::{RlpError, decode_exact};
///
/// assert_eq!(decode_exact::<u64>(&[0x05]), Ok(5));
/// assert_eq!(
///     decode_exact::<u64>(&[0x05, 0x00]),
///     Err(RlpError::TrailingBytes { count: 1 })
/// );
/// ```
pub fn decode_exact<T: RlpDecode>(bytes: &[u8]) -> Result<T, RlpError> {
    let mut rest = bytes;
    let value = T::decode(&mut rest)?;
    match rest.len() {
        0 => Ok(value),
        count => Err(RlpError::TrailingBytes { count }),
    }
}

/// Decode one list, whose items `decode_items` reads.
///
/// `decode_items` gets a slice of exactly the list's payload, so no item can read past the end
/// of the list, whatever length it declares. It must consume the whole payload.
///
/// ```
/// use librlp::{RlpDecode, decode_list_with};
///
/// let mut buf: &[u8] = &[0xC2, 0x01, 0x02, 0xFF];
/// let sum = decode_list_with(&mut buf, |items| {
///     Ok(u64::decode(items)? + u64::decode(items)?)
/// });
/// assert_eq!(sum, Ok(3));
/// assert_eq!(buf, [0xFF]);
/// ```
#[inline]
pub fn decode_list_with<'a, T>(
    buf: &mut &'a [u8],
    decode_items: impl FnOnce(&mut &'a [u8]) -> Result<T, RlpError>,
) -> Result<T, RlpError> {
    let mut payload = decode_list_payload(buf)?;
    let payload_len = payload.len();
    let value = decode_items(&mut payload)?;
    check_list_consumed(payload, payload_len)?;
    Ok(value)
}

/// Read the header of a list from the front of `buf`, and split off exactly the list's payload.
///
/// [`decode_list_with`] does this, reads the items from the payload, and then calls
/// [`check_list_consumed`]. Call the two directly only where a closure does not fit.
///
/// ```
/// use librlp::{RlpDecode, check_list_consumed, decode_list_payload};
///
/// let mut buf: &[u8] = &[0xC2, 0x01, 0x02, 0xFF];
/// let mut items = decode_list_payload(&mut buf)?;
/// let len = items.len();
/// assert_eq!(u64::decode(&mut items)? + u64::decode(&mut items)?, 3);
/// check_list_consumed(items, len)?;
/// assert_eq!(buf, [0xFF]);
/// # Ok::<(), librlp::RlpError>(())
/// ```
#[inline]
pub fn decode_list_payload<'a>(buf: &mut &'a [u8]) -> Result<&'a [u8], RlpError> {
    let header = Header::decode(buf)?;
    if !header.list {
        return Err(RlpError::UnexpectedString);
    }
    // `Header::decode` checked that the payload is present.
    let (payload, rest) = buf.split_at(header.payload_length);
    *buf = rest;
    Ok(payload)
}

/// Check that nothing is left of a list whose payload had `payload_len` bytes.
#[inline]
pub fn check_list_consumed(rest: &[u8], payload_len: usize) -> Result<(), RlpError> {
    if rest.is_empty() {
        Ok(())
    } else {
        Err(RlpError::ListLengthMismatch {
            expected: payload_len,
            got: payload_len.saturating_sub(rest.len()),
        })
    }
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

/// Decode an RLP string item (not a list), returning the payload bytes.
#[inline]
pub(crate) fn decode_string_payload<'a>(buf: &mut &'a [u8]) -> Result<&'a [u8], RlpError> {
    if buf.is_empty() {
        return Err(RlpError::InputTooShort);
    }

    // Single byte: 0x00..=0x7F — the byte is its own encoding
    if buf[0] < 0x80 {
        let (byte, rest) = buf.split_at(1);
        *buf = rest;
        return Ok(byte);
    }

    let header = Header::decode(buf)?;
    if header.list {
        return Err(RlpError::UnexpectedList);
    }

    // `Header::decode` checked that the payload is present.
    let (payload, rest) = buf.split_at(header.payload_length);
    *buf = rest;
    Ok(payload)
}

/// Decode a big-endian unsigned integer from RLP string payload.
/// Rejects leading zeros and overflow.
fn decode_uint_from_payload<const MAX_BYTES: usize>(payload: &[u8]) -> Result<u128, RlpError> {
    if payload.is_empty() {
        return Ok(0);
    }
    if payload[0] == 0 {
        return Err(RlpError::LeadingZero);
    }
    if payload.len() > MAX_BYTES {
        return Err(RlpError::Overflow);
    }
    if MAX_BYTES <= 8 && payload.len() >= 4 {
        // The first four bytes and the last four, which overlap if there are fewer than eight. The
        // loop below gives the same result, but it is slower.
        let mut first = [0u8; 4];
        first.copy_from_slice(&payload[..4]);
        let mut last = [0u8; 4];
        last.copy_from_slice(&payload[payload.len() - 4..]);
        let high = (u32::from_be_bytes(first) as u64) << (8 * (payload.len() - 4));
        return Ok((high | u32::from_be_bytes(last) as u64) as u128);
    }
    let mut result = 0u128;
    let mut i = 0;
    while i < payload.len() {
        result = result << 8 | payload[i] as u128;
        i += 1;
    }
    Ok(result)
}

// ---------------------------------------------------------------------------
// Unsigned integers
// ---------------------------------------------------------------------------

macro_rules! impl_uint_decode {
    ($($ty:ty),*) => {
        $(
            impl RlpDecode for $ty {
                #[inline]
                fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
                    let payload = decode_string_payload(buf)?;
                    let v = decode_uint_from_payload::<{ (<$ty>::BITS / 8) as usize }>(payload)?;
                    Ok(v as $ty)
                }
            }
        )*
    };
}

impl_uint_decode!(u8, u16, u32, u64, usize);

impl RlpDecode for u128 {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let payload = decode_string_payload(buf)?;
        decode_uint_from_payload::<16>(payload)
    }
}

// ---------------------------------------------------------------------------
// bool, ()
// ---------------------------------------------------------------------------

impl RlpDecode for bool {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let payload = decode_string_payload(buf)?;
        if payload.is_empty() {
            Ok(false) // 0x80 → empty → false
        } else if payload.len() == 1 && payload[0] == 0x01 {
            Ok(true) // 0x01 → true
        } else {
            Err(RlpError::Custom("invalid boolean encoding".into()))
        }
    }
}

impl RlpDecode for () {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let payload = decode_string_payload(buf)?;
        if payload.is_empty() {
            Ok(())
        } else {
            Err(RlpError::Custom("expected empty string for unit".into()))
        }
    }
}

// ---------------------------------------------------------------------------
// Byte arrays: [u8; N]
// ---------------------------------------------------------------------------

impl<const N: usize> RlpDecode for [u8; N] {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let payload = decode_string_payload(buf)?;
        if payload.len() != N {
            return Err(RlpError::Custom(alloc::format!(
                "expected {} bytes, got {}",
                N,
                payload.len()
            )));
        }
        let mut arr = [0u8; N];
        arr.copy_from_slice(payload);
        Ok(arr)
    }
}

// ---------------------------------------------------------------------------
// Vec<u8>, String
// ---------------------------------------------------------------------------

// Note: We can't impl RlpDecode for Vec<u8> specially and also for Vec<T>.
// We solve this by providing a module-level function for decoding bytes,
// and using the Vec<T> impl for list decoding.
// Since Vec<u8> should decode as bytes (not as a list of u8), we add a
// special impl that takes priority.

impl RlpDecode for Vec<u8> {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let payload = decode_string_payload(buf)?;
        Ok(payload.to_vec())
    }
}

impl RlpDecode for String {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let payload = decode_string_payload(buf)?;
        String::from_utf8(payload.to_vec()).map_err(|_| RlpError::Custom("invalid UTF-8".into()))
    }
}

// ---------------------------------------------------------------------------
// Cow, Box
// ---------------------------------------------------------------------------

impl<'a> RlpDecode for alloc::borrow::Cow<'a, [u8]> {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let v: Vec<u8> = RlpDecode::decode(buf)?;
        Ok(alloc::borrow::Cow::Owned(v))
    }
}

impl<'a> RlpDecode for alloc::borrow::Cow<'a, str> {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let s: String = RlpDecode::decode(buf)?;
        Ok(alloc::borrow::Cow::Owned(s))
    }
}

impl RlpDecode for alloc::boxed::Box<[u8]> {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let v: Vec<u8> = RlpDecode::decode(buf)?;
        Ok(v.into_boxed_slice())
    }
}

impl RlpDecode for alloc::boxed::Box<str> {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let s: String = RlpDecode::decode(buf)?;
        Ok(s.into_boxed_str())
    }
}

// ---------------------------------------------------------------------------
// Vec<T> (as list), tuples, Option
// ---------------------------------------------------------------------------

/// Decode a `Vec<T>` from an RLP list. Use this for `Vec<T>` where `T != u8`.
pub fn decode_list<T: RlpDecode>(buf: &mut &[u8]) -> Result<Vec<T>, RlpError> {
    let payload = decode_list_payload(buf)?;
    decode_items(payload)
}

/// Decode items until `payload` is empty.
fn decode_items<T: RlpDecode>(mut payload: &[u8]) -> Result<Vec<T>, RlpError> {
    let mut items = Vec::new();
    while !payload.is_empty() {
        items.push(T::decode(&mut payload)?);
    }
    Ok(items)
}

/// `None` is the empty string, `0x80`.
///
/// If `T` also writes a value as `0x80`, as integers do for 0, `bool` for `false` and byte
/// strings when empty, that value and `None` have the same encoding, and it decodes as `None`.
impl<T: RlpDecode> RlpDecode for Option<T> {
    #[inline]
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        if !buf.is_empty() && buf[0] == 0x80 {
            *buf = &buf[1..];
            Ok(None)
        } else {
            Ok(Some(T::decode(buf)?))
        }
    }
}

// Tuples as RLP lists
macro_rules! impl_tuple_decode {
    ($($idx:tt $ty:ident),+) => {
        impl<$($ty: RlpDecode),+> RlpDecode for ($($ty,)+) {
            fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
                let mut payload = decode_list_payload(buf)?;
                let payload_len = payload.len();
                let value = ($($ty::decode(&mut payload)?,)+);
                check_list_consumed(payload, payload_len)?;
                Ok(value)
            }
        }
    };
}

impl_tuple_decode!(0 A, 1 B);
impl_tuple_decode!(0 A, 1 B, 2 C);
impl_tuple_decode!(0 A, 1 B, 2 C, 3 D);
impl_tuple_decode!(0 A, 1 B, 2 C, 3 D, 4 E);

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn decode_zero() {
        let mut buf: &[u8] = &[0x80];
        assert_eq!(u64::decode(&mut buf).unwrap(), 0);
        assert!(buf.is_empty());
    }

    #[test]
    fn decode_single_byte() {
        let mut buf: &[u8] = &[0x7F];
        assert_eq!(u64::decode(&mut buf).unwrap(), 127);
        assert!(buf.is_empty());
    }

    #[test]
    fn decode_128() {
        let mut buf: &[u8] = &[0x81, 0x80];
        assert_eq!(u64::decode(&mut buf).unwrap(), 128);
    }

    #[test]
    fn decode_256() {
        let mut buf: &[u8] = &[0x82, 0x01, 0x00];
        assert_eq!(u64::decode(&mut buf).unwrap(), 256);
    }

    #[test]
    fn decode_with_remaining() {
        let mut buf: &[u8] = &[0x01, 0x02, 0x03];
        assert_eq!(u64::decode(&mut buf).unwrap(), 1);
        assert_eq!(buf, &[0x02, 0x03]);
    }

    #[test]
    fn decode_bool() {
        let mut buf: &[u8] = &[0x01];
        assert!(bool::decode(&mut buf).unwrap());

        let mut buf: &[u8] = &[0x80];
        assert!(!bool::decode(&mut buf).unwrap());
    }

    #[test]
    fn decode_fixed_array() {
        let mut data = vec![0x94]; // 0x80 + 20
        data.extend_from_slice(&[0xAA; 20]);
        let mut buf: &[u8] = &data;
        let arr: [u8; 20] = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(arr, [0xAA; 20]);
    }

    #[test]
    fn decode_fixed_array_wrong_len() {
        let mut data = vec![0x93]; // 0x80 + 19
        data.extend_from_slice(&[0xAA; 19]);
        let mut buf: &[u8] = &data;
        assert!(<[u8; 20]>::decode(&mut buf).is_err());
    }

    #[test]
    fn decode_vec_u8() {
        let mut buf: &[u8] = &[0x83, 0x01, 0x02, 0x03];
        let v: Vec<u8> = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(v, vec![0x01, 0x02, 0x03]);
    }

    #[test]
    fn decode_string() {
        let mut buf: &[u8] = &[0x83, 0x64, 0x6F, 0x67];
        let s: String = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(s, "dog");
    }

    #[test]
    fn decode_tuple() {
        let mut buf: &[u8] = &[0xC2, 0x01, 0x02];
        let t: (u64, u64) = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(t, (1, 2));
    }

    #[test]
    fn decode_option_none() {
        let mut buf: &[u8] = &[0x80];
        let v: Option<u64> = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(v, None);
    }

    #[test]
    fn decode_option_some() {
        let mut buf: &[u8] = &[0x01];
        let v: Option<u64> = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(v, Some(1));
    }

    #[test]
    fn reject_leading_zero() {
        let mut buf: &[u8] = &[0x82, 0x00, 0x42];
        assert_eq!(u64::decode(&mut buf), Err(RlpError::LeadingZero));
    }

    #[test]
    fn reject_non_canonical_single_byte() {
        let mut buf: &[u8] = &[0x81, 0x42];
        assert_eq!(u64::decode(&mut buf), Err(RlpError::NonCanonicalSingleByte));
    }

    #[test]
    fn reject_overflow() {
        // 9-byte integer for u64
        let mut buf: &[u8] = &[0x89, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09];
        assert_eq!(u64::decode(&mut buf), Err(RlpError::Overflow));
    }

    #[test]
    fn reject_list_when_string_expected() {
        let mut buf: &[u8] = &[0xC3, 0x01, 0x02, 0x03];
        assert_eq!(u64::decode(&mut buf), Err(RlpError::UnexpectedList));
    }

    #[test]
    fn decode_list_via_function() {
        let mut buf: &[u8] = &[0xC3, 0x01, 0x02, 0x03];
        let v: Vec<u64> = decode_list(&mut buf).unwrap();
        assert_eq!(v, vec![1, 2, 3]);
    }

    #[test]
    fn decode_list_type_mismatch() {
        // Try to decode a string as a list
        let mut buf: &[u8] = &[0x83, 0x64, 0x6F, 0x67];
        let result: Result<Vec<u64>, _> = decode_list(&mut buf);
        assert_eq!(result, Err(RlpError::UnexpectedString));
    }

    #[test]
    fn decode_empty_list() {
        let mut buf: &[u8] = &[0xC0];
        let v: Vec<u64> = decode_list(&mut buf).unwrap();
        assert_eq!(v, Vec::<u64>::new());
    }

    #[test]
    fn decode_u128() {
        use crate::encode::RlpEncode;
        let val = u128::MAX;
        let encoded = val.to_rlp();
        let mut buf: &[u8] = &encoded;
        let decoded = u128::decode(&mut buf).unwrap();
        assert_eq!(decoded, val);

        let val = 0u128;
        let encoded = val.to_rlp();
        let mut buf: &[u8] = &encoded;
        assert_eq!(u128::decode(&mut buf).unwrap(), 0);

        let val = 256u128;
        let encoded = val.to_rlp();
        let mut buf: &[u8] = &encoded;
        assert_eq!(u128::decode(&mut buf).unwrap(), 256);
    }

    /// Bytes that differ, so that none can be out of its place.
    #[test]
    fn decode_uint_of_every_byte_length() {
        fn check<T: RlpDecode + PartialEq + core::fmt::Debug>(from: fn(u128) -> T, max_len: usize) {
            let mut value = 0;
            for len in 1..=max_len {
                value = value << 8 | (0x90 + len as u128);
                let mut encoded = vec![0x80 + len as u8];
                encoded.extend((1..=len).map(|i| 0x90 + i as u8));
                assert_eq!(decode_exact::<T>(&encoded), Ok(from(value)), "{len} bytes");
            }
        }
        check(|n| n as u8, 1);
        check(|n| n as u16, 2);
        check(|n| n as u32, 4);
        check(|n| n as u64, 8);
        check(|n| n, 16);
        check(|n| n as usize, core::mem::size_of::<usize>());
    }

    #[test]
    fn decode_unit() {
        let mut buf: &[u8] = &[0x80];
        assert_eq!(<()>::decode(&mut buf).unwrap(), ());
    }

    #[test]
    fn decode_unit_non_empty_errors() {
        let mut buf: &[u8] = &[0x01];
        assert!(<()>::decode(&mut buf).is_err());
    }

    #[test]
    fn decode_bool_invalid() {
        // 0x02 is a valid single byte but not a valid boolean
        let mut buf: &[u8] = &[0x02];
        assert!(bool::decode(&mut buf).is_err());
    }

    #[test]
    fn decode_empty_input() {
        let mut buf: &[u8] = &[];
        assert_eq!(u64::decode(&mut buf), Err(RlpError::InputTooShort));
    }

    #[test]
    fn decode_list_length_mismatch() {
        // Craft a list header claiming 3 bytes payload, but items consume different amount
        // [0xC3, 0x01, 0xC0] = list(3 bytes) containing [1, []] but [] is only 1 byte
        // so total consumed = 1 + 1 = 2, but header says 3
        let mut buf: &[u8] = &[0xC3, 0x01, 0xC0, 0x00];
        let result: Result<(u64, u64), _> = RlpDecode::decode(&mut buf);
        assert!(matches!(
            result,
            Err(RlpError::UnexpectedList) | Err(RlpError::ListLengthMismatch { .. })
        ));
    }

    #[test]
    fn decode_tuple_length_mismatch() {
        // Tuple (u64, u64) expects exactly 2 items
        // Encode 3 items in a list: [0xC3, 0x01, 0x02, 0x03]
        let mut buf: &[u8] = &[0xC3, 0x01, 0x02, 0x03];
        let result: Result<(u64, u64), _> = RlpDecode::decode(&mut buf);
        assert!(matches!(result, Err(RlpError::ListLengthMismatch { .. })));
    }

    #[test]
    fn decode_tuple_string_instead_of_list() {
        let mut buf: &[u8] = &[0x83, 0x01, 0x02, 0x03];
        let result: Result<(u64, u64, u64), _> = RlpDecode::decode(&mut buf);
        assert_eq!(result, Err(RlpError::UnexpectedString));
    }

    #[test]
    fn cow_bytes_roundtrip() {
        use crate::encode::RlpEncode;
        use alloc::borrow::Cow;

        let original: Cow<'_, [u8]> = Cow::Borrowed(&[1, 2, 3]);
        let encoded = original.to_rlp();
        assert_eq!(encoded, vec![1, 2, 3].to_rlp());
        let mut buf: &[u8] = &encoded;
        let decoded: Cow<'_, [u8]> = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded.as_ref(), &[1, 2, 3]);
    }

    #[test]
    fn cow_str_roundtrip() {
        use crate::encode::RlpEncode;
        use alloc::borrow::Cow;

        let original: Cow<'_, str> = Cow::Borrowed("hello");
        let encoded = original.to_rlp();
        assert_eq!(encoded, "hello".to_rlp());
        let mut buf: &[u8] = &encoded;
        let decoded: Cow<'_, str> = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded.as_ref(), "hello");
    }

    #[test]
    fn box_bytes_roundtrip() {
        use crate::encode::RlpEncode;

        let original: alloc::boxed::Box<[u8]> = vec![0xAA; 10].into_boxed_slice();
        let encoded = original.to_rlp();
        let mut buf: &[u8] = &encoded;
        let decoded: alloc::boxed::Box<[u8]> = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, original);
    }

    #[test]
    fn box_str_roundtrip() {
        use crate::encode::RlpEncode;

        let original: alloc::boxed::Box<str> = "dog".into();
        let encoded = original.to_rlp();
        assert_eq!(encoded, vec![0x83, 0x64, 0x6F, 0x67]);
        let mut buf: &[u8] = &encoded;
        let decoded: alloc::boxed::Box<str> = RlpDecode::decode(&mut buf).unwrap();
        assert_eq!(decoded, original);
    }

    #[test]
    fn arc_bytes_encode() {
        use crate::encode::RlpEncode;

        let original: alloc::sync::Arc<[u8]> = alloc::sync::Arc::from([0xBB; 5].as_slice());
        let encoded = original.to_rlp();
        assert_eq!(encoded, (&[0xBBu8; 5] as &[u8]).to_rlp());
    }

    #[test]
    fn decode_exact_rejects_trailing_bytes() {
        assert_eq!(decode_exact::<u64>(&[0x82, 0x01, 0x00]), Ok(256));
        assert_eq!(
            decode_exact::<u64>(&[0x82, 0x01, 0x00, 0x00]),
            Err(RlpError::TrailingBytes { count: 1 })
        );
        assert_eq!(decode_exact::<u64>(&[]), Err(RlpError::InputTooShort));
    }

    #[test]
    fn zero_byte_is_a_string_but_not_an_integer() {
        assert_eq!(decode_exact::<Vec<u8>>(&[0x00]), Ok(vec![0x00]));
        assert_eq!(decode_exact::<u64>(&[0x00]), Err(RlpError::LeadingZero));
        assert!(decode_exact::<bool>(&[0x00]).is_err());
    }

    /// `Some` of a value that encodes as the empty string cannot be told from `None`.
    #[test]
    fn option_of_a_value_with_an_empty_encoding_decodes_as_none() {
        use crate::encode::RlpEncode;

        assert_eq!(Some(0u64).to_rlp(), None::<u64>.to_rlp());
        assert_eq!(decode_exact::<Option<u64>>(&Some(0u64).to_rlp()), Ok(None));
        // An array of a fixed nonzero length has no empty encoding, so it always comes back.
        for value in [None, Some([0u8; 1]), Some([0xFF; 1])] {
            assert_eq!(decode_exact::<Option<[u8; 1]>>(&value.to_rlp()), Ok(value));
        }
    }
}
