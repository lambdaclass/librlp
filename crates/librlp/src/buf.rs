use alloc::vec::Vec;

use crate::header::Header;

/// A deferred list header, recording where a list started in the payload buffer.
#[derive(Debug)]
struct ListHeader {
    /// Byte offset in `data` where this list's payload begins.
    offset: usize,
}

/// Single-pass RLP encoding buffer with deferred list headers.
///
/// Instead of computing sizes upfront (two-pass), `RlpBuf` records list start
/// positions and computes the headers after all data is written. The final
/// assembly interleaves headers and payload segments in one linear pass.
pub struct RlpBuf {
    /// Payload data (no list headers — those are computed at finish time).
    data: Vec<u8>,
    /// Stack of open list headers. Each entry records where the list payload starts.
    lists: Vec<ListHeader>,
    /// Completed list headers: (offset_in_data, payload_size).
    /// Stored in the order they were closed (inner lists first).
    completed: Vec<(usize, usize)>,
}

impl RlpBuf {
    /// Create a new empty encoding buffer.
    #[inline]
    pub fn new() -> Self {
        Self {
            data: Vec::new(),
            lists: Vec::new(),
            completed: Vec::new(),
        }
    }

    /// Create a new encoding buffer with pre-allocated capacity.
    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            data: Vec::with_capacity(capacity),
            lists: Vec::new(),
            completed: Vec::new(),
        }
    }

    /// Begin a new list. Call `end_list()` after encoding all items.
    #[inline]
    pub fn begin_list(&mut self) {
        self.lists.push(ListHeader {
            offset: self.data.len(),
        });
    }

    /// End the current list. Panics if no list is open.
    #[inline]
    pub fn end_list(&mut self) {
        let header = self
            .lists
            .pop()
            .expect("end_list called without matching begin_list");
        let payload_size = self.data.len() - header.offset;
        // Account for headers of nested lists that started within this list's payload.
        // We need the "real" payload size including those nested headers.
        let nested_header_bytes: usize = self
            .completed
            .iter()
            .filter(|(off, _)| *off >= header.offset)
            .map(|(_, size)| Header::list_header_len(*size))
            .sum();
        self.completed
            .push((header.offset, payload_size + nested_header_bytes));
    }

    /// Encode a list using a closure. Guarantees matching begin/end.
    #[inline]
    pub fn list(&mut self, f: impl FnOnce(&mut Self)) {
        self.begin_list();
        f(self);
        self.end_list();
    }

    /// Write raw bytes to the payload buffer.
    #[inline]
    pub fn put_bytes(&mut self, bytes: &[u8]) {
        self.data.extend_from_slice(bytes);
    }

    /// Write a single byte to the payload buffer.
    #[inline]
    pub fn put_u8(&mut self, byte: u8) {
        self.data.push(byte);
    }

    /// Returns the current position in the payload buffer.
    #[inline]
    pub fn len(&self) -> usize {
        self.data.len()
    }

    /// Returns true if the buffer contains no data.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.data.is_empty()
    }

    /// Assemble the final RLP-encoded bytes.
    ///
    /// This is the single-pass assembly: it interleaves computed list headers
    /// with payload data segments to produce the correct output.
    pub fn finish(mut self) -> Vec<u8> {
        if self.completed.is_empty() {
            // No lists at all — payload is the raw data
            return self.data;
        }

        // Sort by offset ascending, then by payload size descending.
        // When multiple lists start at the same offset (nested), the outer
        // list has a larger payload and its header must come first.
        self.completed
            .sort_by(|a, b| a.0.cmp(&b.0).then(b.1.cmp(&a.1)));

        // Compute total output size
        let total_header_bytes: usize = self
            .completed
            .iter()
            .map(|(_, size)| Header::list_header_len(*size))
            .sum();
        let total_size = self.data.len() + total_header_bytes;

        let mut out = Vec::with_capacity(total_size);
        let mut data_pos = 0;
        let mut header_buf = [0u8; 9];

        for &(offset, payload_size) in &self.completed {
            // Copy data segment before this header
            if offset > data_pos {
                out.extend_from_slice(&self.data[data_pos..offset]);
            }
            data_pos = offset;

            // Write the list header
            let h = Header {
                list: true,
                payload_length: payload_size,
            };
            let n = h.encode_to(&mut header_buf);
            out.extend_from_slice(&header_buf[..n]);
        }

        // Copy remaining data after the last header
        if data_pos < self.data.len() {
            out.extend_from_slice(&self.data[data_pos..]);
        }

        out
    }
}

impl Default for RlpBuf {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn empty_list() {
        let mut buf = RlpBuf::new();
        buf.begin_list();
        buf.end_list();
        let out = buf.finish();
        assert_eq!(out, vec![0xC0]);
    }

    #[test]
    fn flat_list_three_bytes() {
        // RLP([1, 2, 3]) = [0xC3, 0x01, 0x02, 0x03]
        let mut buf = RlpBuf::new();
        buf.begin_list();
        buf.put_u8(0x01);
        buf.put_u8(0x02);
        buf.put_u8(0x03);
        buf.end_list();
        let out = buf.finish();
        assert_eq!(out, vec![0xC3, 0x01, 0x02, 0x03]);
    }

    #[test]
    fn nested_lists() {
        // RLP([[1, 2], [3]]) = [0xC5, 0xC2, 0x01, 0x02, 0xC1, 0x03]
        let mut buf = RlpBuf::new();
        buf.begin_list(); // outer
        {
            buf.begin_list(); // [1, 2]
            buf.put_u8(0x01);
            buf.put_u8(0x02);
            buf.end_list();

            buf.begin_list(); // [3]
            buf.put_u8(0x03);
            buf.end_list();
        }
        buf.end_list(); // outer
        let out = buf.finish();
        assert_eq!(out, vec![0xC5, 0xC2, 0x01, 0x02, 0xC1, 0x03]);
    }

    #[test]
    fn closure_api() {
        let mut buf = RlpBuf::new();
        buf.list(|buf| {
            buf.put_u8(0x01);
            buf.put_u8(0x02);
        });
        let out = buf.finish();
        assert_eq!(out, vec![0xC2, 0x01, 0x02]);
    }

    #[test]
    fn no_lists_raw_data() {
        let mut buf = RlpBuf::new();
        buf.put_u8(0x83);
        buf.put_bytes(b"dog");
        let out = buf.finish();
        assert_eq!(out, vec![0x83, b'd', b'o', b'g']);
    }

    #[test]
    fn deeply_nested() {
        // [[[]]] = [0xC2, 0xC1, 0xC0]
        let mut buf = RlpBuf::new();
        buf.list(|buf| {
            buf.list(|buf| {
                buf.list(|_buf| {});
            });
        });
        let out = buf.finish();
        assert_eq!(out, vec![0xC2, 0xC1, 0xC0]);
    }

    #[test]
    fn with_capacity_and_accessors() {
        let buf = RlpBuf::with_capacity(64);
        assert!(buf.is_empty());
        assert_eq!(buf.len(), 0);

        let mut buf = RlpBuf::with_capacity(64);
        buf.put_u8(0x01);
        assert!(!buf.is_empty());
        assert_eq!(buf.len(), 1);
    }

    #[test]
    fn default_impl() {
        let buf = RlpBuf::default();
        assert!(buf.is_empty());
        let out = buf.finish();
        assert!(out.is_empty());
    }

    #[test]
    fn single_allocation() {
        let mut buf = RlpBuf::new();
        buf.list(|buf| {
            buf.put_u8(0x01);
            buf.put_u8(0x02);
            buf.put_u8(0x03);
        });
        let out = buf.finish();
        // Vec::with_capacity should allocate exactly the right amount
        assert_eq!(out.len(), out.capacity());
    }
}
