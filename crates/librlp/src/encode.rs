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
    /// value. A derived struct with a field of this type sizes a buffer with `n`, without calling
    /// [`encoded_length`](Self::encoded_length), and then fills the buffer without bounds checks,
    /// so a smaller value writes out of bounds.
    const ENCODED_LEN: Option<usize> = None;

    /// Encode this value into the given `RlpBuf`.
    fn encode(&self, buf: &mut RlpBuf);

    /// Returns the total encoded length in bytes (header + payload).
    ///
    /// This must be exactly the number of bytes that [`encode`](Self::encode) writes.
    /// [`encode_into`](Self::encode_into) and the derived types size a buffer with it and then
    /// fill the buffer without bounds checks, so a smaller value writes out of bounds.
    fn encoded_length(&self) -> usize;

    /// Encode this value directly into a byte vector.
    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        let mut buf = RlpBuf::new();
        self.encode(&mut buf);
        out.extend_from_slice(&buf.finish());
    }

    /// Encode this value directly to a raw pointer, returning the number of bytes written.
    ///
    /// # Safety
    ///
    /// `out` must point to at least `self.encoded_length()` bytes of writable memory.
    #[inline]
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        // Default: delegate to encode_to_vec and copy.
        let rlp = self.to_rlp();
        unsafe {
            core::ptr::copy_nonoverlapping(rlp.as_ptr(), out, rlp.len());
        }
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
        let len = self.encoded_length();
        out.reserve(len);
        unsafe {
            let written = self.encode_unchecked(out.as_mut_ptr());
            debug_assert_eq!(written, len);
            out.set_len(written);
        }
    }
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

/// Encode a byte string (not a list) into the buffer.
/// Handles all three cases: single byte, short string, long string.
#[inline]
fn encode_bytes(bytes: &[u8], buf: &mut RlpBuf) {
    match bytes.len() {
        1 if bytes[0] < 0x80 => {
            buf.put_u8(bytes[0]);
        }
        len @ 0..=55 => {
            buf.put_u8(0x80 + len as u8);
            buf.put_bytes(bytes);
        }
        len => {
            let len_bytes = byte_length(len);
            buf.put_u8(0xB7 + len_bytes as u8);
            let be = len.to_be_bytes();
            let start = core::mem::size_of::<usize>() - len_bytes;
            buf.put_bytes(&be[start..]);
            buf.put_bytes(bytes);
        }
    }
}

/// Encode a byte string directly to a Vec.
#[inline]
pub(crate) fn encode_bytes_to_vec(bytes: &[u8], out: &mut Vec<u8>) {
    match bytes.len() {
        1 if bytes[0] < 0x80 => {
            out.push(bytes[0]);
        }
        len @ 0..=55 => {
            out.push(0x80 + len as u8);
            out.extend_from_slice(bytes);
        }
        len => {
            let len_bytes = byte_length(len);
            out.push(0xB7 + len_bytes as u8);
            let be = len.to_be_bytes();
            let start = core::mem::size_of::<usize>() - len_bytes;
            out.extend_from_slice(&be[start..]);
            out.extend_from_slice(bytes);
        }
    }
}

/// Encode a byte string directly via raw pointer, returning bytes written.
///
/// # Safety
///
/// `out` must have at least `encoded_length` bytes of writable space.
#[inline]
unsafe fn encode_bytes_unchecked(bytes: &[u8], out: *mut u8) -> usize {
    match bytes.len() {
        1 if bytes[0] < 0x80 => {
            unsafe {
                *out = bytes[0];
            }
            1
        }
        len @ 0..=55 => {
            unsafe {
                *out = 0x80 + len as u8;
                core::ptr::copy_nonoverlapping(bytes.as_ptr(), out.add(1), len);
            }
            1 + len
        }
        len => {
            let hdr = unsafe { write_string_header_unchecked(len, out) };
            unsafe {
                core::ptr::copy_nonoverlapping(bytes.as_ptr(), out.add(hdr), len);
            }
            hdr + len
        }
    }
}

/// Add two encoded lengths.
///
/// A wrapped sum would give a wrong header, and a buffer too small for
/// [`RlpEncode::encode_unchecked`].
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
    if payload_len < 56 {
        out.push(0xC0 + payload_len as u8);
    } else {
        let len_bytes = byte_length(payload_len);
        out.push(0xF7 + len_bytes as u8);
        let be = payload_len.to_be_bytes();
        let start = core::mem::size_of::<usize>() - len_bytes;
        out.extend_from_slice(&be[start..]);
    }
}

/// Returns the length of a list header for a given payload length.
#[inline]
pub(crate) fn list_header_len(payload_len: usize) -> usize {
    if payload_len < 56 {
        1
    } else {
        1 + byte_length(payload_len)
    }
}

/// Write a list header directly via raw pointer, returning bytes written.
///
/// # Safety
///
/// `out` must point to at least `list_header_len(payload_len)` writable bytes.
#[inline]
pub unsafe fn write_list_header_unchecked(payload_len: usize, out: *mut u8) -> usize {
    if payload_len < 56 {
        unsafe {
            *out = 0xC0 + payload_len as u8;
        }
        1
    } else {
        let len_bytes = byte_length(payload_len);
        unsafe {
            *out = 0xF7 + len_bytes as u8;
            let be = payload_len.to_be_bytes();
            let start = core::mem::size_of::<usize>() - len_bytes;
            core::ptr::copy_nonoverlapping(be.as_ptr().add(start), out.add(1), len_bytes);
        }
        1 + len_bytes
    }
}

/// Write a string header directly via raw pointer, returning bytes written.
///
/// # Safety
///
/// `out` must point to at least `string_header_len(payload_len)` writable bytes.
/// Caller must handle the single-byte case (len == 1 && byte < 0x80) separately.
#[inline]
pub(crate) unsafe fn write_string_header_unchecked(payload_len: usize, out: *mut u8) -> usize {
    if payload_len < 56 {
        unsafe {
            *out = 0x80 + payload_len as u8;
        }
        1
    } else {
        let len_bytes = byte_length(payload_len);
        unsafe {
            *out = 0xB7 + len_bytes as u8;
            let be = payload_len.to_be_bytes();
            let start = core::mem::size_of::<usize>() - len_bytes;
            core::ptr::copy_nonoverlapping(be.as_ptr().add(start), out.add(1), len_bytes);
        }
        1 + len_bytes
    }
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
                    if *self == 0 {
                        buf.put_u8(0x80);
                    } else if *self < 0x80 as $ty {
                        buf.put_u8(*self as u8);
                    } else {
                        let be = self.to_be_bytes();
                        let start = (self.leading_zeros() / 8) as usize;
                        let significant = &be[start..];
                        buf.put_u8(0x80 + significant.len() as u8);
                        buf.put_bytes(significant);
                    }
                }

                #[inline]
                fn encoded_length(&self) -> usize {
                    if *self < 0x80 as $ty {
                        1
                    } else {
                        1 + (core::mem::size_of::<$ty>() - (self.leading_zeros() / 8) as usize)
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
                unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
                    if *self == 0 {
                        unsafe { *out = 0x80; }
                        1
                    } else if *self < 0x80 as $ty {
                        unsafe { *out = *self as u8; }
                        1
                    } else {
                        let be = self.to_be_bytes();
                        let start = (self.leading_zeros() / 8) as usize;
                        let len = core::mem::size_of::<$ty>() - start;
                        unsafe {
                            *out = 0x80 + len as u8;
                            core::ptr::copy_nonoverlapping(be.as_ptr().add(start), out.add(1), len);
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
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        unsafe {
            *out = if *self { 0x01 } else { 0x80 };
        }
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
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        unsafe {
            *out = 0x80;
        }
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
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        unsafe { encode_bytes_unchecked(self.as_slice(), out) }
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
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        unsafe { encode_bytes_unchecked(self, out) }
    }
}

impl RlpEncode for Vec<u8> {
    #[inline]
    fn encode(&self, buf: &mut RlpBuf) {
        encode_bytes(self.as_slice(), buf);
    }

    #[inline]
    fn encoded_length(&self) -> usize {
        self.as_slice().encoded_length()
    }

    #[inline]
    fn encode_to_vec(&self, out: &mut Vec<u8>) {
        encode_bytes_to_vec(self.as_slice(), out);
    }

    #[inline]
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        unsafe { encode_bytes_unchecked(self.as_slice(), out) }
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
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        unsafe { encode_bytes_unchecked(self.as_bytes(), out) }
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
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        unsafe { encode_bytes_unchecked(self.as_bytes(), out) }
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
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        unsafe { (**self).encode_unchecked(out) }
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
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        unsafe { self.as_ref().encode_unchecked(out) }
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
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        unsafe { self.as_ref().encode_unchecked(out) }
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
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        unsafe { self.as_ref().encode_unchecked(out) }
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
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        unsafe { self.as_ref().encode_unchecked(out) }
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
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        unsafe { self.as_ref().encode_unchecked(out) }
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
    buf.list(|buf| {
        for item in items {
            item.encode(buf);
        }
    });
}

/// Encode a slice of items as an RLP list, returning the bytes.
pub fn encode_list_to_rlp<T: RlpEncode>(items: &[T]) -> Vec<u8> {
    let payload_len = items
        .iter()
        .fold(0, |len, item| add_len(len, item.encoded_length()));
    let total = add_len(list_header_len(payload_len), payload_len);
    let mut out = Vec::with_capacity(total);
    write_list_header(payload_len, &mut out);
    for item in items {
        item.encode_to_vec(&mut out);
    }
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
    unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
        match self {
            Some(v) => unsafe { v.encode_unchecked(out) },
            None => {
                unsafe {
                    *out = 0x80;
                }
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
                buf.list(|buf| {
                    $(self.$idx.encode(buf);)+
                });
            }

            #[inline]
            fn encoded_length(&self) -> usize {
                let payload = 0;
                $(let payload = add_len(payload, self.$idx.encoded_length());)+
                add_len(list_header_len(payload), payload)
            }

            #[inline]
            fn encode_to_vec(&self, out: &mut Vec<u8>) {
                let payload = 0;
                $(let payload = add_len(payload, self.$idx.encoded_length());)+
                write_list_header(payload, out);
                $(self.$idx.encode_to_vec(out);)+
            }

            #[inline]
            unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
                let payload = 0;
                $(let payload = add_len(payload, self.$idx.encoded_length());)+
                let mut pos = unsafe { write_list_header_unchecked(payload, out) };
                $(pos += unsafe { self.$idx.encode_unchecked(out.add(pos)) };)+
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

    /// Helper: encode via encode_unchecked and compare with to_rlp
    fn check_unchecked<T: RlpEncode + ?Sized>(val: &T) {
        let expected = val.to_rlp();
        let len = val.encoded_length();
        assert_eq!(expected.len(), len);
        let mut buf = vec![0u8; len];
        unsafe {
            let written = val.encode_unchecked(buf.as_mut_ptr());
            assert_eq!(written, len, "encode_unchecked returned wrong length");
        }
        assert_eq!(buf, expected, "encode_unchecked produced different bytes");
    }

    #[test]
    fn encode_unchecked_integers() {
        check_unchecked(&0u8);
        check_unchecked(&0u64);
        check_unchecked(&1u64);
        check_unchecked(&127u64);
        check_unchecked(&128u64);
        check_unchecked(&256u64);
        check_unchecked(&u64::MAX);
        check_unchecked(&u128::MAX);
        check_unchecked(&0u16);
        check_unchecked(&0xFFFFu16);
    }

    #[test]
    fn encode_unchecked_bool_unit() {
        check_unchecked(&true);
        check_unchecked(&false);
        check_unchecked(&());
    }

    #[test]
    fn encode_unchecked_byte_arrays() {
        check_unchecked(&[0xAAu8; 32]);
        check_unchecked(&[0xBBu8; 20]);
        check_unchecked(&[0x42u8; 1]);
        check_unchecked(&[0x80u8; 1]);
        check_unchecked(&[0xCCu8; 64]);
    }

    #[test]
    fn encode_unchecked_bytes_and_strings() {
        check_unchecked("dog");
        check_unchecked("");
        check_unchecked("hello world this is a longer string");
        let empty_slice: &[u8] = &[];
        check_unchecked(empty_slice);
        let short_slice: &[u8] = &[1, 2, 3];
        check_unchecked(short_slice);
        let long_vec = vec![0xAA; 56];
        check_unchecked(&long_vec);
    }

    #[test]
    fn encode_unchecked_option() {
        let some_val: Option<u64> = Some(42);
        check_unchecked(&some_val);
        let none_val: Option<u64> = None;
        check_unchecked(&none_val);
    }

    #[test]
    fn encode_unchecked_tuple() {
        check_unchecked(&(1u64, 2u64));
        check_unchecked(&(0u64, 128u64, 256u64));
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
        assert_eq!(list_header_len(56), 2);

        // Payload of 256 bytes
        let mut out = Vec::new();
        write_list_header(256, &mut out);
        assert_eq!(out[0], 0xF9); // 0xF7 + 2
        assert_eq!(out[1], 0x01);
        assert_eq!(out[2], 0x00);
        assert_eq!(list_header_len(256), 3);
    }

    #[test]
    fn encode_unchecked_tuples_larger() {
        check_unchecked(&(1u64, 2u64, 3u64));
        check_unchecked(&(1u64, 2u64, 3u64, 4u64));
        check_unchecked(&(1u64, 2u64, 3u64, 4u64, 5u64));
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
