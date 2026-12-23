use alloc::vec::Vec;

use crate::encode::{add_len, write_list_header};
use crate::header::Header;

/// A list, in the order in which the lists were opened.
#[derive(Debug)]
struct List {
    /// Byte offset in `data` where this list's payload begins.
    offset: usize,
    /// The full payload size, including the headers of nested lists. Known when the list is closed.
    payload_size: usize,
    /// Index of the list around this one, if any.
    parent: Option<usize>,
}

/// Single-pass RLP encoding buffer with deferred list headers.
///
/// Instead of computing sizes upfront (two-pass), `RlpBuf` records list start
/// positions and computes the headers after all data is written. The final
/// assembly interleaves headers and payload segments in one linear pass.
pub struct RlpBuf {
    /// Payload data (no list headers — those are computed at finish time).
    data: Vec<u8>,
    /// Every list opened so far. Their headers go into the output in this order.
    lists: Vec<List>,
    /// Index of the innermost open list, if any.
    open: Option<usize>,
}

impl RlpBuf {
    /// Create a new empty encoding buffer.
    #[inline]
    pub fn new() -> Self {
        Self::with_capacity(0)
    }

    /// Create a new encoding buffer with pre-allocated capacity.
    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            data: Vec::with_capacity(capacity),
            lists: Vec::new(),
            open: None,
        }
    }

    /// Begin a new list. Call `end_list()` after encoding all items: `finish()` panics if a
    /// list is still open. [`list`](Self::list) does both.
    #[inline]
    pub fn begin_list(&mut self) {
        let index = self.lists.len();
        self.lists.push(List {
            offset: self.data.len(),
            payload_size: 0,
            parent: self.open,
        });
        self.open = Some(index);
    }

    /// End the current list.
    ///
    /// # Panics
    ///
    /// Panics if no list is open.
    #[inline]
    pub fn end_list(&mut self) {
        let index = self
            .open
            .expect("end_list called without matching begin_list");
        // The payload is the data written since the list was opened, plus the headers of the
        // lists nested in it: those opened after it, which are all closed.
        let payload_size = add_header_lens(
            self.data.len() - self.lists[index].offset,
            &self.lists[index + 1..],
        );
        self.lists[index].payload_size = payload_size;
        self.open = self.lists[index].parent;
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

    /// The payload, to append the encoding of an item that is not a list.
    #[inline]
    pub(crate) fn payload_mut(&mut self) -> &mut Vec<u8> {
        &mut self.data
    }

    /// Returns the number of bytes written so far, without the headers of the lists.
    #[inline]
    pub fn len(&self) -> usize {
        self.data.len()
    }

    /// Returns true if no bytes were written. A list with no items does not count as bytes.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.data.is_empty()
    }

    /// Assemble the final RLP-encoded bytes.
    ///
    /// This is the single-pass assembly: it interleaves computed list headers
    /// with payload data segments to produce the correct output.
    ///
    /// # Panics
    ///
    /// Panics if a list is still open. Its header is unknown, so any output would be wrong.
    pub fn finish(self) -> Vec<u8> {
        assert!(
            self.open.is_none(),
            "finish called with {} unclosed list(s)",
            self.open_lists()
        );
        if self.lists.is_empty() {
            // No lists at all — payload is the raw data
            return self.data;
        }

        let total_size = add_header_lens(self.data.len(), &self.lists);
        let mut out = Vec::with_capacity(total_size);
        let mut data_pos = 0;
        let mut i = 0;
        while i < self.lists.len() {
            let list = &self.lists[i];
            // The data between the previous header and this one
            out.extend_from_slice(&self.data[data_pos..list.offset]);
            data_pos = list.offset;
            write_list_header(list.payload_size, &mut out);
            i += 1;
        }
        // Copy remaining data after the last header
        out.extend_from_slice(&self.data[data_pos..]);
        out
    }

    /// The number of open lists.
    fn open_lists(&self) -> usize {
        let mut count = 0;
        let mut open = self.open;
        while let Some(index) = open {
            count += 1;
            open = self.lists[index].parent;
        }
        count
    }
}

/// `len` plus the bytes that the headers of `lists` take.
fn add_header_lens(len: usize, lists: &[List]) -> usize {
    let mut total = len;
    let mut i = 0;
    while i < lists.len() {
        total = add_len(total, Header::list_header_len(lists[i].payload_size));
        i += 1;
    }
    total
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
    fn sibling_empty_lists() {
        // [[], [], []] = [0xC3, 0xC0, 0xC0, 0xC0]
        let mut buf = RlpBuf::new();
        buf.list(|buf| {
            buf.list(|_buf| {});
            buf.list(|_buf| {});
            buf.list(|_buf| {});
        });
        let out = buf.finish();
        assert_eq!(out, vec![0xC3, 0xC0, 0xC0, 0xC0]);
    }

    #[test]
    fn sibling_lists_with_data_and_empty_sublists() {
        // [[0x42, [], []], [0x43, [], []]] should encode correctly with
        // sibling lists that contain data followed by empty sublists.
        let mut buf = RlpBuf::new();
        buf.list(|buf| {
            // First sibling: [0x42, [], []]
            buf.list(|buf| {
                buf.put_u8(0x42);
                buf.list(|_| {});
                buf.list(|_| {});
            });
            // Second sibling: [0x43, [], []]
            buf.list(|buf| {
                buf.put_u8(0x43);
                buf.list(|_| {});
                buf.list(|_| {});
            });
        });
        let out = buf.finish();
        // [0x42, [], []] = C3 42 C0 C0
        // [0x43, [], []] = C3 43 C0 C0
        // outer = C8 + above = [C8, C3, 42, C0, C0, C3, 43, C0, C0]
        assert_eq!(
            out,
            vec![0xC8, 0xC3, 0x42, 0xC0, 0xC0, 0xC3, 0x43, 0xC0, 0xC0]
        );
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

    #[test]
    #[should_panic(expected = "finish called with 1 unclosed list(s)")]
    fn finish_with_an_open_list_panics() {
        let mut buf = RlpBuf::new();
        buf.begin_list();
        buf.put_u8(0x01);
        buf.finish();
    }

    #[test]
    #[should_panic(expected = "finish called with 1 unclosed list(s)")]
    fn finish_with_an_open_outer_list_panics() {
        let mut buf = RlpBuf::new();
        buf.begin_list();
        buf.list(|buf| buf.put_u8(0x01));
        buf.finish();
    }

    #[test]
    #[should_panic(expected = "end_list called without matching begin_list")]
    fn end_list_without_an_open_list_panics() {
        RlpBuf::new().end_list();
    }

    #[test]
    fn header_lens_are_added_up_to_the_maximum() {
        let list = |payload_size| List {
            offset: 0,
            payload_size,
            parent: None,
        };
        // Headers of 1, 2 and 3 bytes.
        let lists = [list(55), list(56), list(256)];
        assert_eq!(add_header_lens(10, &lists), 16);
        assert_eq!(add_header_lens(usize::MAX - 6, &lists), usize::MAX);
    }

    #[test]
    #[should_panic(expected = "RLP length overflows usize")]
    fn header_lens_that_overflow_panic() {
        let list = List {
            offset: 0,
            payload_size: 256,
            parent: None,
        };
        add_header_lens(usize::MAX - 2, &[list]);
    }
}
