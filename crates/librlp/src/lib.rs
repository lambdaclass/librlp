//! Fast RLP (Recursive Length Prefix) encoding and decoding.
//!
//! # Encoding
//!
//! Implement [`RlpEncode`] or derive it with `#[derive(RlpEncode)]`:
//!
//! ```
//! use librlp::RlpEncode;
//!
//! let encoded = 42u64.to_rlp();
//! assert_eq!(encoded, vec![0x2a]);
//!
//! let bytes = b"hello".to_vec();
//! let encoded = bytes.to_rlp();
//! assert_eq!(encoded[0], 0x85); // short string prefix
//! ```
//!
//! # Decoding
//!
//! Implement [`RlpDecode`] or derive it with `#[derive(RlpDecode)]`:
//!
//! ```
//! use librlp::{RlpEncode, RlpDecode};
//!
//! let encoded = 1000u64.to_rlp();
//! let mut buf: &[u8] = &encoded;
//! let decoded: u64 = RlpDecode::decode(&mut buf).unwrap();
//! assert_eq!(decoded, 1000);
//! ```
//!
//! # Lazy Decoding with `RlpRef`
//!
//! [`RlpRef`] parses only headers, deferring field decoding until accessed:
//!
//! ```
//! use librlp::{RlpEncode, RlpRef};
//!
//! let data = (42u64, 100u64).to_rlp();
//! let r = RlpRef::new(&data).unwrap();
//! let first: u64 = r.get(0).unwrap().decode().unwrap();
//! assert_eq!(first, 42);
//! ```
//!
//! # Feature Flags
//!
//! - **`std`** (default) — enables `std::error::Error` impl
//! - **`bytes`** — `RlpEncode`/`RlpDecode` for `bytes::Bytes` and `BytesMut`
//! - **`alloy`** — support for `alloy-primitives` types (Address, B256, U256, etc.)
//! - **`ethereum-types`** — support for `ethereum-types` (H160, H256, U256, etc.)
//! - **`ruint`** — support for `ruint::Uint<BITS, LIMBS>`
//! - **`arrayvec`** — support for `arrayvec::ArrayVec<u8, N>`
//! - **`smallvec`** — support for `smallvec::SmallVec<[u8; N]>`
//! - **`librlp-derive`** — re-exports `#[derive(RlpEncode, RlpDecode)]`

#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]

extern crate alloc;

mod buf;
mod decode;
/// Encoding types and helpers.
pub mod encode;
mod error;
mod header;
mod lazy;
mod types;

// The derives refer to this library as `librlp::`.
#[cfg(feature = "verif-example")]
extern crate self as librlp;

#[cfg(feature = "verif-example")]
#[doc(hidden)]
pub mod verif_example;

pub use buf::RlpBuf;
pub use decode::{
    RlpDecode, check_list_consumed, decode_exact, decode_list, decode_list_payload,
    decode_list_with,
};
pub use encode::{RlpEncode, encode_list, encode_list_to_rlp};
pub use error::RlpError;
pub use header::Header;
pub use lazy::{RlpIter, RlpRef};

#[cfg(feature = "librlp-derive")]
pub use librlp_derive::{RlpDecode, RlpEncode};
