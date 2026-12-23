//! Encoding a `ruint` integer into a buffer with enough room does not allocate.
//!
//! This is here because a counting allocator needs `unsafe`, which the published crates forbid.

use core::hint::black_box;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use librlp::RlpEncode;
use ruint::Uint;

struct Counting;

thread_local! {
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

// SAFETY: every call goes to `System`. The counter is constant-initialized and has no destructor, so
// using it does not allocate.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCATIONS.set(ALLOCATIONS.get() + 1);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

fn allocations(f: impl FnOnce()) -> usize {
    let before = ALLOCATIONS.get();
    f();
    ALLOCATIONS.get() - before
}

fn check<const BITS: usize, const LIMBS: usize>(value: Uint<BITS, LIMBS>) {
    let mut out = Vec::with_capacity(256);
    let count = allocations(|| {
        assert!(value.encoded_length() <= 67);
        value.encode_to_vec(&mut out);
        value.encode_into(&mut out);
        value.encode_to_slice(&mut out);
    });
    assert_eq!(count, 0, "{value}");
    // The result of `to_rlp` itself.
    assert_eq!(
        allocations(|| drop(black_box(value.to_rlp()))),
        1,
        "{value}"
    );
}

#[test]
fn encoding_an_integer_does_not_allocate() {
    // The counter works.
    assert_eq!(allocations(|| drop(black_box(vec![1u8; 100]))), 1);

    check(Uint::<0, 0>::ZERO);
    check(Uint::<7, 1>::MAX);
    check(Uint::<12, 1>::MAX);
    check(Uint::<256, 4>::ZERO);
    check(Uint::<256, 4>::from(1u64));
    check(Uint::<256, 4>::from(10u64.pow(18)));
    check(Uint::<256, 4>::MAX);
    check(Uint::<512, 8>::MAX);
}
