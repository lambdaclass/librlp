use alloc::vec::Vec;

use crate::encode::add_len;
use crate::header::Header;

/// A deferred list header, recording where a list started in the payload buffer.
#[derive(Debug)]
struct ListHeader {
    /// Byte offset in `data` where this list's payload begins.
    offset: usize,
    /// Number of completed entries when this list was opened.
    /// Used to identify which completed lists are truly nested within this one.
    completed_before: usize,
    /// Sequence number: the order in which this list was opened.
    begin_order: usize,
}

/// A completed list header ready for assembly.
#[derive(Debug)]
struct CompletedHeader {
    /// Byte offset in `data` where this list's payload begins.
    offset: usize,
    /// The full payload size (including nested list headers).
    payload_size: usize,
    /// Sequence number from when the list was opened.
    begin_order: usize,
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
    /// Completed list headers, stored in the order they were closed (inner lists first).
    completed: Vec<CompletedHeader>,
    /// Counter for assigning begin order to lists.
    next_order: usize,
}

impl RlpBuf {
    /// Create a new empty encoding buffer.
    #[inline]
    pub fn new() -> Self {
        Self {
            data: Vec::new(),
            lists: Vec::new(),
            completed: Vec::new(),
            next_order: 0,
        }
    }

    /// Create a new encoding buffer with pre-allocated capacity.
    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            data: Vec::with_capacity(capacity),
            lists: Vec::new(),
            completed: Vec::new(),
            next_order: 0,
        }
    }

    /// Begin a new list. Call `end_list()` after encoding all items: `finish()` panics if a
    /// list is still open. [`list`](Self::list) does both.
    #[inline]
    pub fn begin_list(&mut self) {
        let order = self.next_order;
        self.next_order += 1;
        self.lists.push(ListHeader {
            offset: self.data.len(),
            completed_before: self.completed.len(),
            begin_order: order,
        });
    }

    /// End the current list.
    ///
    /// # Panics
    ///
    /// Panics if no list is open.
    #[inline]
    pub fn end_list(&mut self) {
        let header = self
            .lists
            .pop()
            .expect("end_list called without matching begin_list");
        // The payload is the data written since the list was opened, plus the headers of the
        // lists nested in it: those completed after it was opened.
        let payload_size = add_header_lens(
            self.data.len() - header.offset,
            &self.completed[header.completed_before..],
        );
        self.completed.push(CompletedHeader {
            offset: header.offset,
            payload_size,
            begin_order: header.begin_order,
        });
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
    pub fn finish(mut self) -> Vec<u8> {
        assert!(
            self.lists.is_empty(),
            "finish called with {} unclosed list(s)",
            self.lists.len()
        );
        if self.completed.is_empty() {
            // No lists at all — payload is the raw data
            return self.data;
        }

        // Sort by begin order — this preserves the correct nesting/sibling
        // structure regardless of whether lists share the same data offset.
        self.completed.sort_by_key(|c| c.begin_order);

        // Compute total output size
        let total_size = add_header_lens(self.data.len(), &self.completed);

        let mut out = Vec::with_capacity(total_size);
        let mut data_pos = 0;
        let mut header_buf = [0u8; 9];

        for completed in &self.completed {
            // Copy data segment before this header
            if completed.offset > data_pos {
                out.extend_from_slice(&self.data[data_pos..completed.offset]);
            }
            data_pos = completed.offset;

            // Write the list header
            let h = Header {
                list: true,
                payload_length: completed.payload_size,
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

/// `len` plus the bytes that the headers of `lists` take.
fn add_header_lens(len: usize, lists: &[CompletedHeader]) -> usize {
    lists.iter().fold(len, |total, list| {
        add_len(total, Header::list_header_len(list.payload_size))
    })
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
        let list = |payload_size| CompletedHeader {
            offset: 0,
            payload_size,
            begin_order: 0,
        };
        // Headers of 1, 2 and 3 bytes.
        let lists = [list(55), list(56), list(256)];
        assert_eq!(add_header_lens(10, &lists), 16);
        assert_eq!(add_header_lens(usize::MAX - 6, &lists), usize::MAX);
    }

    #[test]
    #[should_panic(expected = "RLP length overflows usize")]
    fn header_lens_that_overflow_panic() {
        let list = CompletedHeader {
            offset: 0,
            payload_size: 256,
            begin_order: 0,
        };
        add_header_lens(usize::MAX - 2, &[list]);
    }
}
