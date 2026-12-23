#[cfg(feature = "std")]
mod std_impl;

#[cfg(feature = "bytes")]
mod bytes_impl;

#[cfg(feature = "alloy")]
mod alloy_impl;

#[cfg(feature = "ethereum-types")]
mod ethereum_types_impl;

#[cfg(feature = "ruint")]
mod ruint_impl;

#[cfg(feature = "arrayvec")]
mod arrayvec_impl;

#[cfg(feature = "smallvec")]
mod smallvec_impl;

/// `BE(n)` of the Yellow Paper: the big-endian bytes of an integer without its leading zeros.
///
/// The RLP of an integer is the RLP of this byte string, which is empty for zero.
#[cfg(any(
    all(feature = "alloy", not(feature = "ruint")),
    feature = "ethereum-types"
))]
fn trim_leading_zeros(be: &[u8]) -> &[u8] {
    let start = be.iter().position(|&b| b != 0).unwrap_or(be.len());
    &be[start..]
}
