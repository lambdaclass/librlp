# Architecture

## Crate dependency graph

```mermaid
graph TD
    librlp["librlp<br/><i>core traits + primitives</i>"]
    librlp_derive["librlp-derive<br/><i>proc macros</i>"]

    librlp_derive -.->|"generates code using"| librlp
```

The dashed arrow indicates a compile-time (proc-macro) relationship -- `librlp-derive` generates code that references types from `librlp`, but does not depend on it at build time.

## Crate responsibilities

### `librlp` -- core encoding/decoding

The foundation crate. Defines two traits (`RlpEncode`, `RlpDecode`), an error type (`RlpError`), and helper types for RLP construction:

- `RlpBuf` -- builder for RLP lists
- `RlpRef` -- lazy decoder that parses only headers
- `Header` -- parsed RLP item header (type + length)

Provides implementations for:
- `bool`
- Unsigned integers: `u8`, `u16`, `u32`, `u64`, `u128`
- Fixed-size byte arrays: `[u8; N]` for common sizes
- `Vec<u8>`, `String`, `Vec<T>`
- Tuples up to 12 elements

Optional integrations (feature-gated):
- `bytes` -- `Bytes` and `BytesMut`
- `alloy` -- `alloy-primitives` types (Address, B256, U256, etc.)
- `ethereum-types` -- H160, H256, U256, etc.
- `ruint` -- `Uint<BITS, LIMBS>`

### `librlp-derive` -- proc macros

Derives `RlpEncode` and `RlpDecode` for named-field structs. Supports field attributes:
- `#[rlp(wrapper)]` -- encode/decode as the inner field directly
- `#[rlp(skip)]` -- skip field (uses `Default` on decode)
- `#[rlp(trailing)]` -- optional trailing field

## Data flow

### Encode

```
value.to_rlp()
  |
  +-> RlpEncode::encode_into(&self, buf)
        |
        +-- single byte (0x00..0x7f): write directly
        |
        +-- short string (0-55 bytes): 0x80+len prefix
        |
        +-- long string (>55 bytes): 0xb7+len_of_len prefix
        |
        +-- list (via RlpBuf):
              1. encode each element into payload
              2. prepend list header (0xc0/0xf7 prefix)
```

### Decode

```
T::decode(buf: &mut &[u8])
  |
  +-- read Header (type + payload length)
  |
  +-- single byte: return byte value
  |
  +-- string: read payload bytes
  |
  +-- list: decode each field sequentially from payload
```

### Lazy decode

```
RlpRef::new(bytes)
  |
  +-- parse header only (O(1))
  |
  +-- .get(n): skip n items, return RlpRef to nth item
  |
  +-- .decode::<T>(): decode the referenced payload
```

## Design rationale

### Why two crates?

1. **Minimal dependency surface.** Users who only need encoding/decoding pull in `librlp` alone (zero required dependencies). No `syn`/`quote` in the target build.

2. **Compile-time isolation.** `librlp-derive` is a proc-macro crate compiled for the host. Keeping it separate avoids bloating the target build.

3. **Optional derive.** Projects that implement traits manually (or only decode) don't pay for proc-macro compilation.

### Performance design

- **Single-pass encoding with backpatching.** `RlpBuf` writes payload first, then backpatches the list header. No two-pass length calculation needed.
- **Buffer reuse.** `encode_into(&self, buf)` appends to a caller-provided `Vec<u8>`, avoiding per-field allocations.
- **Lazy decoding.** `RlpRef` parses only headers, skipping over payloads. Extracting field N from a struct costs O(N) header reads, not O(fields) full decodes.
- **Inline primitives.** All trait methods on basic types are `#[inline]`. For `u64::encode_into`, the entire implementation is a few byte writes.

## Feature flags

```toml
[features]
default = ["std"]
std = []
bytes = ["dep:bytes"]
alloy = ["dep:alloy-primitives"]
ethereum-types = ["dep:ethereum-types"]
ruint = ["dep:ruint"]
```

- `std` enables `std::error::Error` impl for `RlpError`
- Without `std`, the crate is `no_std` (requires `alloc`)
