use alloc::vec::Vec;

use crate::decode::{RlpDecode, decode_exact};
use crate::error::RlpError;
use crate::header::Header;

/// A lazy reference to an RLP-encoded item.
///
/// `RlpRef` parses only the header on construction. Payload bytes are
/// not decoded until explicitly requested via `decode()`, `get()`, or `iter()`.
#[derive(Debug, Clone, Copy)]
pub struct RlpRef<'a> {
    /// Whether this item is a list.
    list: bool,
    /// The payload bytes (after the header).
    payload: &'a [u8],
    /// The full raw bytes (header + payload) — needed for `decode()`.
    raw: &'a [u8],
}

impl<'a> RlpRef<'a> {
    /// Parse an RLP header from the front of `bytes` and return an `RlpRef`
    /// covering exactly one RLP item.
    ///
    /// The framing of this item is fully checked. The items inside a list are checked only
    /// when they are read, and the bytes after the item are ignored: use
    /// [`new_exact`](Self::new_exact) to reject them.
    #[inline]
    pub fn new(bytes: &'a [u8]) -> Result<Self, RlpError> {
        if bytes.is_empty() {
            return Err(RlpError::InputTooShort);
        }

        let first = bytes[0];

        // Single byte: 0x00..=0x7F
        if first < 0x80 {
            return Ok(Self {
                list: false,
                payload: &bytes[..1],
                raw: &bytes[..1],
            });
        }

        let mut buf = bytes;
        let header = Header::decode(&mut buf)?;
        let header_len = bytes.len() - buf.len();
        let total_len = header_len + header.payload_length;

        if bytes.len() < total_len {
            return Err(RlpError::InputTooShort);
        }

        Ok(Self {
            list: header.list,
            payload: &bytes[header_len..total_len],
            raw: &bytes[..total_len],
        })
    }

    /// Like [`new`](Self::new), but `bytes` must hold exactly one item and nothing after it.
    pub fn new_exact(bytes: &'a [u8]) -> Result<Self, RlpError> {
        let item = Self::new(bytes)?;
        match bytes.len() - item.raw.len() {
            0 => Ok(item),
            count => Err(RlpError::TrailingBytes { count }),
        }
    }

    /// Whether this item is a list.
    #[inline]
    pub fn is_list(&self) -> bool {
        self.list
    }

    /// Whether this item is a string/bytes (not a list).
    #[inline]
    pub fn is_bytes(&self) -> bool {
        !self.list
    }

    /// The raw payload bytes (after the header).
    #[inline]
    pub fn payload(&self) -> &'a [u8] {
        self.payload
    }

    /// Extract the payload as bytes. Returns `Err` if this is a list.
    #[inline]
    pub fn as_bytes(&self) -> Result<&'a [u8], RlpError> {
        if self.list {
            return Err(RlpError::UnexpectedList);
        }
        Ok(self.payload)
    }

    /// Decode this item into a concrete type using `RlpDecode`, which must consume all of it.
    pub fn decode<T: RlpDecode>(&self) -> Result<T, RlpError> {
        decode_exact(self.raw)
    }

    /// Access the nth item in this list (0-indexed). O(n) scan.
    /// Returns `Err(UnexpectedString)` if not a list.
    pub fn get(&self, index: usize) -> Result<RlpRef<'a>, RlpError> {
        if !self.list {
            return Err(RlpError::UnexpectedString);
        }

        item_at(self.payload, index)
    }

    /// Count the number of items in this list. O(n) scan.
    pub fn item_count(&self) -> Result<usize, RlpError> {
        if !self.list {
            return Err(RlpError::UnexpectedString);
        }

        count_items(self.payload)
    }

    /// Parse all item headers into a vec for O(1) indexed access.
    pub fn items(&self) -> Result<Vec<RlpRef<'a>>, RlpError> {
        if !self.list {
            return Err(RlpError::UnexpectedString);
        }

        let mut result = Vec::new();
        let mut remaining = self.payload;

        while !remaining.is_empty() {
            let item = RlpRef::new(remaining)?;
            remaining = &remaining[item.raw.len()..];
            result.push(item);
        }

        Ok(result)
    }

    /// Iterate over items in this list without decoding them.
    pub fn iter(&self) -> Result<RlpIter<'a>, RlpError> {
        if !self.list {
            return Err(RlpError::UnexpectedString);
        }
        Ok(RlpIter {
            remaining: self.payload,
        })
    }
}

/// The item at `index` in the payload of a list.
fn item_at(payload: &[u8], index: usize) -> Result<RlpRef<'_>, RlpError> {
    let mut pos = 0;
    let mut current = 0;
    while pos < payload.len() {
        let item = RlpRef::new(&payload[pos..])?;
        if current == index {
            return Ok(item);
        }
        pos += item.raw.len();
        current += 1;
    }
    Err(RlpError::IndexOutOfBounds {
        index,
        count: current,
    })
}

/// The number of items in the payload of a list.
fn count_items(payload: &[u8]) -> Result<usize, RlpError> {
    let mut pos = 0;
    let mut count = 0;
    while pos < payload.len() {
        pos += RlpRef::new(&payload[pos..])?.raw.len();
        count += 1;
    }
    Ok(count)
}

/// Iterator over RLP list items.
pub struct RlpIter<'a> {
    remaining: &'a [u8],
}

impl<'a> Iterator for RlpIter<'a> {
    type Item = Result<RlpRef<'a>, RlpError>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining.is_empty() {
            return None;
        }
        match RlpRef::new(self.remaining) {
            Ok(item) => {
                self.remaining = &self.remaining[item.raw.len()..];
                Some(Ok(item))
            }
            Err(e) => {
                self.remaining = &[]; // stop iteration on error
                Some(Err(e))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encode::RlpEncode;
    use alloc::vec;

    #[test]
    fn ref_single_byte() {
        let r = RlpRef::new(&[0x42]).unwrap();
        assert!(r.is_bytes());
        assert_eq!(r.as_bytes().unwrap(), &[0x42]);
    }

    #[test]
    fn ref_string() {
        let encoded = "dog".to_rlp();
        let r = RlpRef::new(&encoded).unwrap();
        assert!(r.is_bytes());
        assert_eq!(r.as_bytes().unwrap(), b"dog");
    }

    #[test]
    fn ref_list_get() {
        // RLP([1, 2, 3]) = [0xC3, 0x01, 0x02, 0x03]
        let data = [0xC3, 0x01, 0x02, 0x03];
        let r = RlpRef::new(&data).unwrap();
        assert!(r.is_list());

        let first = r.get(0).unwrap();
        assert_eq!(first.decode::<u64>().unwrap(), 1);

        let third = r.get(2).unwrap();
        assert_eq!(third.decode::<u64>().unwrap(), 3);
    }

    #[test]
    fn ref_list_out_of_bounds() {
        let data = [0xC3, 0x01, 0x02, 0x03];
        let r = RlpRef::new(&data).unwrap();
        let err = r.get(5).unwrap_err();
        assert!(matches!(err, RlpError::IndexOutOfBounds { .. }));
    }

    #[test]
    fn ref_item_count() {
        let data = [0xC3, 0x01, 0x02, 0x03];
        let r = RlpRef::new(&data).unwrap();
        assert_eq!(r.item_count().unwrap(), 3);
    }

    #[test]
    fn ref_iter() {
        let data = [0xC3, 0x01, 0x02, 0x03];
        let r = RlpRef::new(&data).unwrap();
        let items: Vec<u64> = r
            .iter()
            .unwrap()
            .map(|item| item.unwrap().decode::<u64>().unwrap())
            .collect();
        assert_eq!(items, vec![1, 2, 3]);
    }

    #[test]
    fn ref_nested() {
        // RLP([[10, 20], [30]]) = [0xC5, 0xC2, 0x0A, 0x14, 0xC1, 0x1E]
        let data = [0xC5, 0xC2, 0x0A, 0x14, 0xC1, 0x1E];
        let r = RlpRef::new(&data).unwrap();

        let inner = r.get(0).unwrap();
        let val = inner.get(1).unwrap();
        assert_eq!(val.decode::<u64>().unwrap(), 20);
    }

    #[test]
    fn ref_on_string_errors_for_list_ops() {
        let r = RlpRef::new(&[0x42]).unwrap();
        assert!(r.get(0).is_err());
        assert!(r.iter().is_err());
        assert!(r.item_count().is_err());
    }

    #[test]
    fn ref_empty_list() {
        let r = RlpRef::new(&[0xC0]).unwrap();
        assert!(r.is_list());
        assert_eq!(r.item_count().unwrap(), 0);
        assert_eq!(r.items().unwrap().len(), 0);
    }

    #[test]
    fn ref_empty_input_errors() {
        assert!(matches!(RlpRef::new(&[]), Err(RlpError::InputTooShort)));
    }

    #[test]
    fn ref_payload() {
        // String "dog" = [0x83, 'd', 'o', 'g']
        let encoded = "dog".to_rlp();
        let r = RlpRef::new(&encoded).unwrap();
        assert_eq!(r.payload(), b"dog");
    }

    #[test]
    fn ref_items() {
        let data = [0xC3, 0x01, 0x02, 0x03];
        let r = RlpRef::new(&data).unwrap();
        let items = r.items().unwrap();
        assert_eq!(items.len(), 3);
        assert_eq!(items[0].decode::<u64>().unwrap(), 1);
        assert_eq!(items[2].decode::<u64>().unwrap(), 3);
    }

    #[test]
    fn ref_truncated_input() {
        // Header says 3-byte string but only 2 bytes of payload
        let data = [0x83, 0x01, 0x02];
        assert!(RlpRef::new(&data).is_err());
    }

    #[test]
    fn ref_decode_field() {
        let data = [0xC3, 0x01, 0x02, 0x03];
        let r = RlpRef::new(&data).unwrap();
        // Decode only the 2nd field
        let val: u64 = r.get(1).unwrap().decode().unwrap();
        assert_eq!(val, 2);
    }

    #[test]
    fn ref_rejects_prefixed_single_low_byte() {
        for byte in 0x00..=0x7F {
            let error = RlpRef::new(&[0x81, byte]).unwrap_err();
            assert_eq!(error, RlpError::NonCanonicalSingleByte);
        }
        assert_eq!(
            RlpRef::new(&[0x81, 0x80]).unwrap().as_bytes(),
            Ok(&[0x80][..])
        );

        // Inside a list, when the item is read.
        let list = RlpRef::new(&[0xC3, 0x01, 0x81, 0x05]).unwrap();
        let error = RlpError::NonCanonicalSingleByte;
        assert_eq!(list.get(0).unwrap().as_bytes(), Ok(&[0x01][..]));
        assert_eq!(list.get(1).unwrap_err(), error);
        assert_eq!(list.item_count().unwrap_err(), error);
        assert_eq!(list.items().unwrap_err(), error);
        assert_eq!(list.iter().unwrap().last().unwrap().unwrap_err(), error);
    }

    #[test]
    fn ref_decode_must_consume_the_item() {
        #[derive(Debug, PartialEq)]
        struct FirstByte(u8);
        impl RlpDecode for FirstByte {
            fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
                let (&first, rest) = buf.split_first().ok_or(RlpError::InputTooShort)?;
                *buf = rest;
                Ok(Self(first))
            }
        }
        let whole = RlpRef::new(&[0x05, 0xFF]).unwrap();
        assert_eq!(whole.decode(), Ok(FirstByte(0x05)));
        let partial = RlpRef::new(&[0x82, 0xAA, 0xBB]).unwrap();
        assert_eq!(
            partial.decode::<FirstByte>(),
            Err(RlpError::TrailingBytes { count: 2 })
        );
    }

    #[test]
    fn ref_new_exact_rejects_trailing_bytes() {
        for item in [&[0x05][..], &[0x80], &[0x82, 0xAA, 0xBB], &[0xC1, 0x05]] {
            assert!(RlpRef::new_exact(item).is_ok());
            let mut longer = item.to_vec();
            longer.extend([0x00, 0x00]);
            assert!(RlpRef::new(&longer).is_ok());
            assert_eq!(
                RlpRef::new_exact(&longer).unwrap_err(),
                RlpError::TrailingBytes { count: 2 }
            );
        }
    }
}
