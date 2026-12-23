use alloc::string::String;
use alloc::vec::Vec;

use crate::buf::RlpBuf;
use crate::header::{Header, byte_length};

/// Trait for RLP-encodable types.
pub trait RlpEncode {
    /// The exact encoded length in bytes, if known at compile time.
    /// Used by the derive macro to select optimized encoding paths.
    ///
    /// `Some(n)` must be exactly the number of bytes that [`encode`](Self::encode) writes for every
    /// value. A derived struct with a field of this type adds `n` to the length in its header,
    /// without calling [`encoded_length`](Self::encoded_length), and panics if the field then writes
    /// a different number of bytes.
    const ENCODED_LEN: Option<usize> = None;

    /// Encode this value into the given `RlpBuf`.
    fn encode(&self, buf: &mut RlpBuf);

    /// Returns the total encoded length in bytes (header + payload).
    ///
    /// This must be exactly the number of bytes that [`encode`](Self::encode) writes. It is the
    /// capacity that [`to_rlp`](Self::to_rlp) and [`encode_into`](Self::encode_into) reserve, and
    /// what lists add up to write their header. A list panics if an item then writes a different
    /// number of bytes.
    fn encoded_length(&self) -> usize;

    /// Encode this value directly into a byte vector, after the bytes that it already holds.
    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        let mut buf = RlpBuf::new();
        self.encode(&mut buf);
        out.extend_from_slice(&buf.finish());
    }

    /// Encode this value at the start of `out`, and return the number of bytes written.
    ///
    /// The bytes after them are left as they are.
    ///
    /// # Panics
    ///
    /// Panics if `out` is too short. [`encoded_length`](Self::encoded_length) bytes are enough.
    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        let rlp = self.to_rlp();
        out[..rlp.len()].copy_from_slice(&rlp);
        rlp.len()
    }

    /// Convenience: encode to a `Vec<u8>`.
    #[inline]
    fn to_rlp(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.encoded_length());
        self.encode_to_vec(&mut out);
        out
    }

    /// Encode into an existing Vec, reusing its allocation.
    #[inline]
    fn encode_into(&self, out: &mut Vec<u8>) {
        out.clear();
        out.reserve(self.encoded_length());
        self.encode_to_vec(out);
    }
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

/// Encode a byte string (not a list) into the buffer.
#[inline]
fn encode_bytes(bytes: &[u8], buf: &mut RlpBuf) {
    encode_bytes_to_vec(bytes, buf.payload_mut());
}

/// Encode a byte string directly to a Vec.
/// Handles all three cases: single byte, short string, long string.
#[inline]
fn encode_bytes_to_vec(bytes: &[u8], out: &mut Vec<u8>) {
    if bytes.len() == 1 && bytes[0] < 0x80 {
        out.push(bytes[0]);
    } else {
        write_header(0x80, bytes.len(), out);
        out.extend_from_slice(bytes);
    }
}

/// Encode a byte string at the start of a slice, returning the number of bytes written.
#[inline]
fn encode_bytes_to_slice(bytes: &[u8], out: &mut [u8]) -> usize {
    if bytes.len() == 1 && bytes[0] < 0x80 {
        out[0] = bytes[0];
        1
    } else {
        let header = Header {
            list: false,
            payload_length: bytes.len(),
        };
        let start = header.encode_to(out);
        let end = start + bytes.len();
        out[start..end].copy_from_slice(bytes);
        end
    }
}

/// Add two encoded lengths.
///
/// A wrapped sum would give a wrong header.
///
/// # Panics
///
/// Panics if the sum overflows `usize`.
#[inline]
pub const fn add_len(a: usize, b: usize) -> usize {
    match a.checked_add(b) {
        Some(sum) => sum,
        None => panic!("RLP length overflows usize"),
    }
}

/// Write a list header directly to a Vec.
#[inline]
pub fn write_list_header(payload_len: usize, out: &mut Vec<u8>) {
    write_header(0xC0, payload_len, out);
}

/// Write a header whose first byte starts at `offset`: `0x80` for strings and `0xC0` for lists.
///
/// A string of a single byte below `0x80` has no header, so do not call this for one.
#[inline]
fn write_header(offset: u8, payload_len: usize, out: &mut Vec<u8>) {
    if payload_len < 56 {
        out.push(offset + payload_len as u8);
    } else {
        let len_bytes = byte_length(payload_len);
        out.push(offset + 55 + len_bytes as u8);
        let be = payload_len.to_be_bytes();
        out.extend_from_slice(&be[be.len() - len_bytes..]);
    }
}

/// Check that a list ends where its header says, once all its items are written.
///
/// # Panics
///
/// Panics if not. Then an item has a wrong [`RlpEncode::encoded_length`] or
/// [`RlpEncode::ENCODED_LEN`], and the header that was written from it is wrong too.
#[inline]
pub fn check_list_end(actual: usize, expected: usize) {
    assert!(
        actual == expected,
        "an item of an RLP list did not have the length it reported"
    );
}

/// The longest list that is appended to a `Vec` through a slice.
///
/// [`encode_to_slice`](RlpEncode::encode_to_slice) does not check the capacity of the `Vec` for each
/// field, but the slice must be filled with zeros first. That is faster for short lists only.
const MAX_SLICE_LEN: usize = 1024;

/// Append a list of `len` bytes to `out` through [`RlpEncode::encode_to_slice`], if it is short
/// enough for that to be faster. Returns whether it was.
///
/// A manual [`RlpEncode::encode_to_vec`] that calls this must come with its own
/// [`RlpEncode::encode_to_slice`]. The default one calls `encode_to_vec`, through
/// [`RlpEncode::to_rlp`], so the two would call each other without end.
///
/// # Panics
///
/// Panics if the list did not take `len` bytes. Then an item has a wrong length, as in
/// [`check_list_end`].
#[inline]
pub fn encode_short_list<T: RlpEncode + ?Sized>(list: &T, len: usize, out: &mut Vec<u8>) -> bool {
    if len > MAX_SLICE_LEN {
        return false;
    }
    let start = out.len();
    out.resize(add_len(start, len), 0);
    check_list_end(list.encode_to_slice(&mut out[start..]), len);
    true
}

// ---------------------------------------------------------------------------
// Unsigned integers
// ---------------------------------------------------------------------------

macro_rules! impl_uint {
    ($($ty:ty),*) => {
        $(
            impl RlpEncode for $ty {
                #[inline]
                fn encode(&self, buf: &mut RlpBuf) {
                    self.encode_to_vec(buf.payload_mut());
                }

                #[inline]
                fn encoded_length(&self) -> usize {
                    if *self < 0x80 as $ty {
                        1
                    } else {
                        1 + ((<$ty>::BITS - self.leading_zeros()).div_ceil(8) as usize)
                    }
                }

                #[inline]
                fn encode_to_vec(&self, out: &mut Vec<u8>) {
                    if *self == 0 {
                        out.push(0x80);
                    } else if *self < 0x80 as $ty {
                        out.push(*self as u8);
                    } else {
                        let be = self.to_be_bytes();
                        let start = (self.leading_zeros() / 8) as usize;
                        let significant = &be[start..];
                        out.push(0x80 + significant.len() as u8);
                        out.extend_from_slice(significant);
                    }
                }

                #[inline]
                fn encode_to_slice(&self, out: &mut [u8]) -> usize {
                    if *self == 0 {
                        out[0] = 0x80;
                        1
                    } else if *self < 0x80 as $ty {
                        out[0] = *self as u8;
                        1
                    } else {
                        let len = (<$ty>::BITS - self.leading_zeros()).div_ceil(8) as usize;
                        out[0] = 0x80 + len as u8;
                        let bytes = &mut out[1..1 + len];
                        let mut i = 0;
                        while i < len {
                            bytes[i] = (*self >> (8 * (len - 1 - i))) as u8;
                            i += 1;
                        }
                        1 + len
                    }
                }
            }
        )*
    };
}

impl_uint!(u8, u16, u32, u64, u128, usize);

// ---------------------------------------------------------------------------
// bool, ()
// ---------------------------------------------------------------------------

impl RlpEncode for bool {
    const ENCODED_LEN: Option<usize> = Some(1);

    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        buf.put_u8(if *self { 0x01 } else { 0x80 });
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        1
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        out.push(if *self { 0x01 } else { 0x80 });
    }

    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        out[0] = if *self { 0x01 } else { 0x80 };
        1
    }
}

impl RlpEncode for () {
    const ENCODED_LEN: Option<usize> = Some(1);

    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        buf.put_u8(0x80);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        1
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        out.push(0x80);
    }

    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        out[0] = 0x80;
        1
    }
}

// ---------------------------------------------------------------------------
// Byte arrays: [u8; N]
// ---------------------------------------------------------------------------

impl<const N: usize> RlpEncode for [u8; N] {
    const ENCODED_LEN: Option<usize> = {
        if N == 1 {
            None
        } else if N <= 55 {
            Some(1 + N)
        } else {
            Some(1 + byte_length(N) + N)
        }
    };

    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        encode_bytes(self.as_slice(), buf);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        match N {
            1 if self[0] < 0x80 => 1,
            1 => 2,
            n if n <= 55 => 1 + n,
            n => 1 + byte_length(n) + n,
        }
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        encode_bytes_to_vec(self.as_slice(), out);
    }

    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        encode_bytes_to_slice(self.as_slice(), out)
    }
}

// ---------------------------------------------------------------------------
// Byte slices and Vec<u8>
// ---------------------------------------------------------------------------

impl RlpEncode for [u8] {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        encode_bytes(self, buf);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        Header::string_header_len_for_slice(self) + self.len()
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        encode_bytes_to_vec(self, out);
    }

    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        encode_bytes_to_slice(self, out)
    }
}

impl RlpEncode for Vec<u8> {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        encode_bytes(self, buf);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        self[..].encoded_length()
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        encode_bytes_to_vec(self, out);
    }

    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        encode_bytes_to_slice(self, out)
    }
}

// ---------------------------------------------------------------------------
// Strings
// ---------------------------------------------------------------------------

impl RlpEncode for str {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        encode_bytes(self.as_bytes(), buf);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        self.as_bytes().encoded_length()
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        encode_bytes_to_vec(self.as_bytes(), out);
    }

    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        encode_bytes_to_slice(self.as_bytes(), out)
    }
}

impl RlpEncode for String {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        encode_bytes(self.as_bytes(), buf);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        self.as_str().encoded_length()
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        encode_bytes_to_vec(self.as_bytes(), out);
    }

    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        encode_bytes_to_slice(self.as_bytes(), out)
    }
}

// We also implement for &T where T: RlpEncode so references work.
impl<T: RlpEncode + ?Sized> RlpEncode for &T {
    const ENCODED_LEN: Option<usize> = T::ENCODED_LEN;

    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        (**self).encode(buf);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        (**self).encoded_length()
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        (**self).encode_to_vec(out);
    }

    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        (**self).encode_to_slice(out)
    }
}

// ---------------------------------------------------------------------------
// Cow, Box, Arc
// ---------------------------------------------------------------------------

impl<'a> RlpEncode for alloc::borrow::Cow<'a, [u8]> {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        self.as_ref().encode(buf);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        self.as_ref().encoded_length()
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        self.as_ref().encode_to_vec(out);
    }

    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        self.as_ref().encode_to_slice(out)
    }
}

impl<'a> RlpEncode for alloc::borrow::Cow<'a, str> {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        self.as_ref().encode(buf);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        self.as_ref().encoded_length()
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        self.as_ref().encode_to_vec(out);
    }

    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        self.as_ref().encode_to_slice(out)
    }
}

impl RlpEncode for alloc::boxed::Box<[u8]> {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        self.as_ref().encode(buf);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        self.as_ref().encoded_length()
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        self.as_ref().encode_to_vec(out);
    }

    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        self.as_ref().encode_to_slice(out)
    }
}

impl RlpEncode for alloc::boxed::Box<str> {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        self.as_ref().encode(buf);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        self.as_ref().encoded_length()
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        self.as_ref().encode_to_vec(out);
    }

    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        self.as_ref().encode_to_slice(out)
    }
}

impl RlpEncode for alloc::sync::Arc<[u8]> {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        self.as_ref().encode(buf);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        self.as_ref().encoded_length()
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        self.as_ref().encode_to_vec(out);
    }

    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        self.as_ref().encode_to_slice(out)
    }
}

// ---------------------------------------------------------------------------
// Collections: tuples, Option
// ---------------------------------------------------------------------------

// Note: Vec<T> and [T] blanket impls conflict with Vec<u8> / [u8] byte impls.
// List encoding for Vec<T>/&[T] is handled by the derive macro or the
// `encode_list` helper function below.

/// Encode a slice of items as an RLP list.
pub fn encode_list<T: RlpEncode>(items: &[T], buf: &mut RlpBuf) {
    buf.begin_list();
    let mut i = 0;
    while i < items.len() {
        items[i].encode(buf);
        i += 1;
    }
    buf.end_list();
}

/// Encode a slice of items as an RLP list, returning the bytes.
pub fn encode_list_to_rlp<T: RlpEncode>(items: &[T]) -> Vec<u8> {
    let mut payload_len = 0;
    let mut i = 0;
    while i < items.len() {
        payload_len = add_len(payload_len, items[i].encoded_length());
        i += 1;
    }
    let total = add_len(Header::list_header_len(payload_len), payload_len);
    let mut out = Vec::with_capacity(total);
    write_list_header(payload_len, &mut out);
    let mut i = 0;
    while i < items.len() {
        items[i].encode_to_vec(&mut out);
        i += 1;
    }
    check_list_end(out.len(), total);
    out
}

impl<T: RlpEncode> RlpEncode for Option<T> {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        match self {
            Some(v) => v.encode(buf),
            None => buf.put_u8(0x80),
        }
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        match self {
            Some(v) => v.encoded_length(),
            None => 1,
        }
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        match self {
            Some(v) => v.encode_to_vec(out),
            None => out.push(0x80),
        }
    }

    #[inline]
    fn encode_to_slice(&self, out: &mut [u8]) -> usize {
        match self {
            Some(v) => v.encode_to_slice(out),
            None => {
                out[0] = 0x80;
                1
            }
        }
    }
}

// Tuples as RLP lists
macro_rules! impl_tuple {
    ($($idx:tt $ty:ident),+) => {
        impl<$($ty: RlpEncode),+> RlpEncode for ($($ty,)+) {
            #[inline]
            fn encode(&self, buf: &mut RlpBuf) {
                buf.begin_list();
                $(self.$idx.encode(buf);)+
                buf.end_list();
            }

            #[inline]
            fn encoded_length(&self) -> usize {
                let payload = 0;
                $(let payload = add_len(payload, self.$idx.encoded_length());)+
                add_len(Header::list_header_len(payload), payload)
            }

            #[inline]
            fn encode_to_vec(&self, out: &mut Vec<u8>) {
                let payload = 0;
                $(let payload = add_len(payload, self.$idx.encoded_length());)+
                let len = add_len(Header::list_header_len(payload), payload);
                if !encode_short_list(self, len, out) {
                    write_list_header(payload, out);
                    let end = add_len(out.len(), payload);
                    $(self.$idx.encode_to_vec(out);)+
                    check_list_end(out.len(), end);
                }
            }

            #[inline]
            fn encode_to_slice(&self, out: &mut [u8]) -> usize {
                let payload = 0;
                $(let payload = add_len(payload, self.$idx.encoded_length());)+
                let header = Header { list: true, payload_length: payload };
                let mut pos = header.encode_to(out);
                let end = add_len(pos, payload);
                $(pos += self.$idx.encode_to_slice(&mut out[pos..]);)+
                check_list_end(pos, end);
                pos
            }
        }
    };
}

impl_tuple!(0 A, 1 B);
impl_tuple!(0 A, 1 B, 2 C);
impl_tuple!(0 A, 1 B, 2 C, 3 D);
impl_tuple!(0 A, 1 B, 2 C, 3 D, 4 E);

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn encode_zero() {
        assert_eq!(0u64.to_rlp(), vec![0x80]);
    }

    #[test]
    fn encode_single_byte() {
        assert_eq!(127u64.to_rlp(), vec![0x7F]);
    }

    #[test]
    fn encode_128() {
        assert_eq!(128u64.to_rlp(), vec![0x81, 0x80]);
    }

    #[test]
    fn encode_256() {
        assert_eq!(256u64.to_rlp(), vec![0x82, 0x01, 0x00]);
    }

    #[test]
    fn encode_bool_true() {
        assert_eq!(true.to_rlp(), vec![0x01]);
    }

    #[test]
    fn encode_bool_false() {
        assert_eq!(false.to_rlp(), vec![0x80]);
    }

    #[test]
    fn encode_unit() {
        assert_eq!(().to_rlp(), vec![0x80]);
    }

    #[test]
    fn encode_empty_bytes() {
        assert_eq!((&[] as &[u8]).to_rlp(), vec![0x80]);
    }

    #[test]
    fn encode_single_byte_low() {
        assert_eq!((&[0x42u8] as &[u8]).to_rlp(), vec![0x42]);
    }

    #[test]
    fn encode_single_byte_high() {
        assert_eq!((&[0x80u8] as &[u8]).to_rlp(), vec![0x81, 0x80]);
    }

    #[test]
    fn encode_short_string() {
        assert_eq!("dog".to_rlp(), vec![0x83, 0x64, 0x6F, 0x67]);
    }

    #[test]
    fn encode_empty_string() {
        assert_eq!("".to_rlp(), vec![0x80]);
    }

    #[test]
    fn encode_fixed_array_20() {
        let addr = [0xAAu8; 20];
        let encoded = addr.to_rlp();
        assert_eq!(encoded[0], 0x94); // 0x80 + 20
        assert_eq!(encoded.len(), 21);
    }

    #[test]
    fn encode_fixed_array_32() {
        let hash = [0xBBu8; 32];
        let encoded = hash.to_rlp();
        assert_eq!(encoded[0], 0xA0); // 0x80 + 32
        assert_eq!(encoded.len(), 33);
    }

    #[test]
    fn encoded_len_fixed_arrays() {
        assert_eq!(<[u8; 32] as RlpEncode>::ENCODED_LEN, Some(33));
        assert_eq!(<[u8; 20] as RlpEncode>::ENCODED_LEN, Some(21));
        assert_eq!(<bool as RlpEncode>::ENCODED_LEN, Some(1));
        assert_eq!(<() as RlpEncode>::ENCODED_LEN, Some(1));
        // [u8; 1] is variable because value could be < 0x80 or >= 0x80
        assert_eq!(<[u8; 1] as RlpEncode>::ENCODED_LEN, None);
    }

    #[test]
    fn encode_tuple() {
        let encoded = (1u64, 2u64).to_rlp();
        assert_eq!(encoded, vec![0xC2, 0x01, 0x02]);
    }

    #[test]
    fn encode_option_some() {
        let v: Option<u64> = Some(1);
        assert_eq!(v.to_rlp(), vec![0x01]);
    }

    #[test]
    fn encode_option_none() {
        let v: Option<u64> = None;
        assert_eq!(v.to_rlp(), vec![0x80]);
    }

    #[test]
    fn encode_long_bytes() {
        let data = vec![0xAA; 56];
        let encoded = data.as_slice().to_rlp();
        assert_eq!(encoded[0], 0xB8); // 0xB7 + 1 (1 byte for length)
        assert_eq!(encoded[1], 56);
        assert_eq!(encoded.len(), 2 + 56);
    }

    #[test]
    fn encode_list_of_ints() {
        let v: Vec<u64> = vec![1, 2, 3];
        let encoded = super::encode_list_to_rlp(&v);
        assert_eq!(encoded, vec![0xC3, 0x01, 0x02, 0x03]);
    }

    #[test]
    fn encoded_length_matches_actual() {
        // Verify encoded_length() matches actual output size for all types
        assert_eq!(0u64.encoded_length(), 0u64.to_rlp().len());
        assert_eq!(127u64.encoded_length(), 127u64.to_rlp().len());
        assert_eq!(128u64.encoded_length(), 128u64.to_rlp().len());
        assert_eq!(256u64.encoded_length(), 256u64.to_rlp().len());
        assert_eq!(u64::MAX.encoded_length(), u64::MAX.to_rlp().len());
        assert_eq!(true.encoded_length(), true.to_rlp().len());
        assert_eq!(false.encoded_length(), false.to_rlp().len());
        assert_eq!(().encoded_length(), ().to_rlp().len());
        assert_eq!([0xAAu8; 32].encoded_length(), [0xAAu8; 32].to_rlp().len());
        assert_eq!([0xAAu8; 20].encoded_length(), [0xAAu8; 20].to_rlp().len());
        assert_eq!("dog".encoded_length(), "dog".to_rlp().len());
        assert_eq!("".encoded_length(), "".to_rlp().len());
        let tuple = (1u64, 2u64);
        assert_eq!(tuple.encoded_length(), tuple.to_rlp().len());
    }

    /// Helper: encode via encode_into and encode_to_slice, and compare with to_rlp
    fn check_into<T: RlpEncode + ?Sized>(val: &T) {
        let expected = val.to_rlp();
        assert_eq!(expected.len(), val.encoded_length());
        let mut out = vec![0xEE; 3];
        val.encode_into(&mut out);
        assert_eq!(out, expected, "encode_into differs from to_rlp");

        // The byte after the value must not change.
        let mut out = vec![0xEE; expected.len() + 1];
        assert_eq!(val.encode_to_slice(&mut out), expected.len());
        assert_eq!(out.pop(), Some(0xEE));
        assert_eq!(out, expected, "encode_to_slice differs from to_rlp");
    }

    #[test]
    #[should_panic(expected = "out of range for slice")]
    fn encode_to_slice_panics_if_the_slice_is_too_short() {
        0x1234u64.encode_to_slice(&mut [0; 2]);
    }

    /// Lists on both sides of `MAX_SLICE_LEN` are appended in different ways.
    #[test]
    fn short_and_long_lists_encode_alike() {
        for len in MAX_SLICE_LEN - 10..MAX_SLICE_LEN + 10 {
            let list = (0x1234u64, vec![0xAB; len], true);
            check_into(&list);
            check_via_buf(&list);
        }
        // The first of them is as long as a list can be to go through a slice.
        let list = (0x1234u64, vec![0xAB; MAX_SLICE_LEN - 10], true);
        assert_eq!(list.encoded_length(), MAX_SLICE_LEN);
        assert_eq!(
            list.to_rlp()[..7],
            [0xF9, 0x03, 0xFD, 0x82, 0x12, 0x34, 0xB9]
        );
    }

    #[test]
    fn encode_into_integers() {
        check_into(&0u8);
        check_into(&0u64);
        check_into(&1u64);
        check_into(&127u64);
        check_into(&128u64);
        check_into(&256u64);
        check_into(&u64::MAX);
        check_into(&u128::MAX);
        check_into(&0u16);
        check_into(&0xFFFFu16);
    }

    #[test]
    fn encode_into_bool_unit() {
        check_into(&true);
        check_into(&false);
        check_into(&());
    }

    #[test]
    fn encode_into_byte_arrays() {
        check_into(&[0xAAu8; 32]);
        check_into(&[0xBBu8; 20]);
        check_into(&[0x42u8; 1]);
        check_into(&[0x80u8; 1]);
        check_into(&[0xCCu8; 64]);
    }

    #[test]
    fn encode_into_bytes_and_strings() {
        check_into("dog");
        check_into("");
        check_into("hello world this is a longer string");
        let empty_slice: &[u8] = &[];
        check_into(empty_slice);
        let short_slice: &[u8] = &[1, 2, 3];
        check_into(short_slice);
        let long_vec = vec![0xAA; 56];
        check_into(&long_vec);
    }

    #[test]
    fn encode_into_option() {
        let some_val: Option<u64> = Some(42);
        check_into(&some_val);
        let none_val: Option<u64> = None;
        check_into(&none_val);
    }

    #[test]
    fn encode_into_tuple() {
        check_into(&(1u64, 2u64));
        check_into(&(0u64, 128u64, 256u64));
    }

    // -----------------------------------------------------------------------
    // Tests exercising encode() via RlpBuf (not encode_to_vec)
    // -----------------------------------------------------------------------

    /// Helper: encode via RlpBuf and compare with to_rlp
    fn check_via_buf<T: RlpEncode + ?Sized>(val: &T) {
        let expected = val.to_rlp();
        let mut buf = RlpBuf::new();
        val.encode(&mut buf);
        let got = buf.finish();
        assert_eq!(got, expected, "encode via RlpBuf differs from to_rlp");
    }

    #[test]
    fn encode_via_buf_integers() {
        check_via_buf(&0u8);
        check_via_buf(&0u64);
        check_via_buf(&127u64);
        check_via_buf(&128u64);
        check_via_buf(&256u64);
        check_via_buf(&u64::MAX);
        check_via_buf(&0u128);
        check_via_buf(&u128::MAX);
        check_via_buf(&0usize);
        check_via_buf(&255usize);
    }

    #[test]
    fn encode_via_buf_bool_unit() {
        check_via_buf(&true);
        check_via_buf(&false);
        check_via_buf(&());
    }

    #[test]
    fn encode_via_buf_byte_arrays() {
        check_via_buf(&[0xAAu8; 32]);
        check_via_buf(&[0xBBu8; 20]);
        check_via_buf(&[0x42u8; 1]);
        check_via_buf(&[0x80u8; 1]);
        // Long byte array (>55 bytes)
        check_via_buf(&[0xCCu8; 64]);
    }

    #[test]
    fn encode_via_buf_slices_and_vecs() {
        let empty: &[u8] = &[];
        check_via_buf(empty);
        let short: &[u8] = &[1, 2, 3];
        check_via_buf(short);
        let long = vec![0xAA; 56];
        check_via_buf(long.as_slice());
        check_via_buf(&long); // Vec<u8>
    }

    #[test]
    fn encode_list_via_buf() {
        let items: Vec<u64> = vec![1, 2, 3];
        let mut buf = RlpBuf::new();
        encode_list(&items, &mut buf);
        let encoded = buf.finish();
        assert_eq!(encoded, vec![0xC3, 0x01, 0x02, 0x03]);
    }

    #[test]
    fn write_list_header_long() {
        // Payload of 56 bytes requires long list header
        let mut out = Vec::new();
        write_list_header(56, &mut out);
        assert_eq!(out, vec![0xF8, 56]);
        assert_eq!(Header::list_header_len(56), 2);

        // Payload of 256 bytes
        let mut out = Vec::new();
        write_list_header(256, &mut out);
        assert_eq!(out[0], 0xF9); // 0xF7 + 2
        assert_eq!(out[1], 0x01);
        assert_eq!(out[2], 0x00);
        assert_eq!(Header::list_header_len(256), 3);
    }

    #[test]
    fn encode_into_tuples_larger() {
        check_into(&(1u64, 2u64, 3u64));
        check_into(&(1u64, 2u64, 3u64, 4u64));
        check_into(&(1u64, 2u64, 3u64, 4u64, 5u64));
    }

    #[test]
    fn encode_via_buf_long_bytes() {
        // >55 byte payload triggers long string header in encode_bytes
        let long = vec![0xBB; 300];
        check_via_buf(long.as_slice());
        check_via_buf(&long);
    }

    #[test]
    fn encode_into_matches_to_rlp() {
        let val = 12345u64;
        let expected = val.to_rlp();
        let mut buf = Vec::new();
        val.encode_into(&mut buf);
        assert_eq!(buf, expected);

        // Reuse buffer
        let val2 = 0u64;
        val2.encode_into(&mut buf);
        assert_eq!(buf, val2.to_rlp());
    }

    /// Reports a length that no value in memory has.
    struct Huge(usize);

    impl RlpEncode for Huge {
        fn encode(&self, _: &mut RlpBuf) {
            unreachable!()
        }

        fn encoded_length(&self) -> usize {
            self.0
        }
    }

    #[test]
    fn lengths_add_up_to_the_maximum() {
        // The header of a payload that takes all of `usize` but 9 bytes, or 5 with 32 bits.
        let header = 1 + core::mem::size_of::<usize>();
        let largest = (Huge(1), Huge(usize::MAX - 1 - header));
        assert_eq!(largest.encoded_length(), usize::MAX);
    }

    #[test]
    #[should_panic(expected = "RLP length overflows usize")]
    fn tuple_payload_that_overflows_panics() {
        (Huge(1), Huge(usize::MAX)).encoded_length();
    }

    #[test]
    #[should_panic(expected = "RLP length overflows usize")]
    fn tuple_header_that_overflows_panics() {
        (Huge(1), Huge(usize::MAX - 1)).encoded_length();
    }

    #[test]
    #[should_panic(expected = "RLP length overflows usize")]
    fn list_payload_that_overflows_panics() {
        encode_list_to_rlp(&[Huge(1), Huge(usize::MAX)]);
    }
}
