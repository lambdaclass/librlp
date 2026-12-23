# librlp

A fast, modular [RLP (Recursive Length Prefix)](https://ethereum.org/en/developers/docs/data-structures-and-encoding/rlp/) encoding and decoding library for Ethereum, written in Rust.

Built for `no_std` from day one — runs in zkVMs, WASM, and embedded targets. Up to 17x faster than ethrex-rlp and up to 1.4x faster than alloy-rlp on struct encode/decode. Fuzz-tested against both reference implementations.

## Performance

Benchmarked against [alloy-rlp](https://github.com/alloy-rs/rlp) v0.3, [ethrex-rlp](https://github.com/lambdaclass/ethrex) v9, and [parity-rlp](https://github.com/nickvdp/rlp) v0.6, `cargo bench --release`.

### Apple M3 Max

#### Encode

| Type | librlp | alloy-rlp | ethrex-rlp | parity-rlp | vs alloy | vs ethrex |
|------|--------|-----------|------------|------------|----------|-----------|
| `SimpleStruct` (2 hashes + u64) | **17.0 ns** | 17.9 ns | 155 ns | 230 ns | **1.05x** | **9.1x** |
| `Transaction` (9 fields) | **30.2 ns** | 32.2 ns | 198 ns | — | **1.07x** | **6.6x** |
| `BlockHeader` (16 fields) | **50.3 ns** | 52.8 ns | 312 ns | — | **1.05x** | **6.2x** |
| Large payload (24 KB) | 361 ns | **318 ns** | 337 ns | — | 0.88x | 0.93x |
| Batch 1000 transactions | **30.5 µs** | 32.2 µs | 200 µs | — | **1.06x** | **6.6x** |
| Batch 1000 (buf reuse) | **16.7 µs** | — | — | — | N/A | N/A |

#### Decode

| Type | librlp | alloy-rlp | ethrex-rlp | parity-rlp | vs alloy | vs ethrex |
|------|--------|-----------|------------|------------|----------|-----------|
| `SimpleStruct` | 40.8 ns | **35.4 ns** | 59.4 ns | 89.2 ns | 0.87x | **1.5x** |
| `Transaction` | **77.4 ns** | 95.9 ns | 181 ns | — | **1.24x** | **2.3x** |
| `BlockHeader` | **185 ns** | 229 ns | 366 ns | — | **1.24x** | **2.0x** |

#### Primitives

| Type | Op | librlp | alloy-rlp | ethrex-rlp | parity-rlp |
|------|-----|--------|-----------|------------|------------|
| `u64` | encode | **16.1 ns** | 16.0 ns | 21.0 ns | 63.3 ns |
| `u64` | decode | **3.9 ns** | 4.2 ns | 6.2 ns | — |
| `[u8; 32]` | encode | **15.8 ns** | 15.6 ns | 44.8 ns | — |
| `[u8; 32]` | decode | 11.3 ns | **9.7 ns** | 11.2 ns | — |
| `Vec<u8>` 1 KB | encode | 34.8 ns | **32.6 ns** | 64.3 ns | — |
| `Vec<u8>` 1 KB | decode | **36.1 ns** | 41.1 ns | 45.1 ns | — |

#### Lazy Decoding (RlpRef)

| Benchmark | Time | Notes |
|-----------|------|-------|
| Single field access | **7.8 ns** | Parse header + skip to field |
| Full struct decode (librlp) | 36.8 ns | For comparison |
| Full struct decode (alloy) | 44.4 ns | For comparison |
| Iterate all items | 58.5 ns | Header-only scan |

#### Nested Lists

| Type | librlp | alloy-rlp | vs alloy |
|------|--------|-----------|----------|
| `Vec<Transaction>` (100 items) encode | **2.16 µs** | 2.68 µs | **1.24x** |

### AMD Ryzen 9 9950X3D

#### Encode

| Type | librlp | alloy-rlp | ethrex-rlp | parity-rlp | vs alloy | vs ethrex |
|------|--------|-----------|------------|------------|----------|-----------|
| `SimpleStruct` (2 hashes + u64) | **7.3 ns** | 9.5 ns | 121 ns | 189 ns | **1.30x** | **16.6x** |
| `Transaction` (9 fields) | **17.5 ns** | 20.9 ns | 154 ns | — | **1.19x** | **8.8x** |
| `BlockHeader` (16 fields) | **21.2 ns** | 28.4 ns | 248 ns | — | **1.34x** | **11.7x** |
| Large payload (24 KB) | 134 ns | **128 ns** | 142 ns | — | 0.96x | 1.06x |
| Batch 1000 transactions | **16.6 µs** | 20.4 µs | 165 µs | — | **1.23x** | **10.0x** |
| Batch 1000 (buf reuse) | **12.2 µs** | — | — | — | N/A | N/A |

#### Decode

| Type | librlp | alloy-rlp | ethrex-rlp | parity-rlp | vs alloy | vs ethrex |
|------|--------|-----------|------------|------------|----------|-----------|
| `SimpleStruct` | 28.8 ns | **22.9 ns** | 56.8 ns | 84.9 ns | 0.80x | **2.0x** |
| `Transaction` | **62.3 ns** | 85.9 ns | 171 ns | — | **1.38x** | **2.7x** |
| `BlockHeader` | **117 ns** | 164 ns | 349 ns | — | **1.40x** | **3.0x** |

#### Primitives

| Type | Op | librlp | alloy-rlp | ethrex-rlp | parity-rlp |
|------|-----|--------|-----------|------------|------------|
| `u64` | encode | 6.6 ns | **6.4 ns** | 12.4 ns | 28.9 ns |
| `u64` | decode | **1.8 ns** | 3.7 ns | 5.7 ns | — |
| `[u8; 32]` | encode | **4.5 ns** | 4.6 ns | 31.6 ns | — |
| `[u8; 32]` | decode | 10.5 ns | **9.1 ns** | 10.9 ns | — |
| `Vec<u8>` 1 KB | encode | **14.3 ns** | 14.4 ns | 47.7 ns | — |
| `Vec<u8>` 1 KB | decode | **12.5 ns** | 21.8 ns | 26.0 ns | — |

#### Lazy Decoding (RlpRef)

| Benchmark | Time | Notes |
|-----------|------|-------|
| Single field access | **11.9 ns** | Parse header + skip to field |
| Full struct decode (librlp) | 31.5 ns | For comparison |
| Full struct decode (alloy) | 64.0 ns | For comparison |
| Iterate all items | 47.9 ns | Header-only scan |

#### Nested Lists

| Type | librlp | alloy-rlp | vs alloy |
|------|--------|-----------|----------|
| `Vec<Transaction>` (100 items) encode | **1.63 µs** | 1.80 µs | **1.11x** |

<details>
<summary>How</summary>

- **Single-pass `RlpBuf`** — records list start positions during encoding, computes headers after all payload data is written, and assembles final output in one linear pass. No intermediate allocations for nested lists
- **Compile-time `ENCODED_LEN`** — the derive macro const-folds field lengths at compile time. Only dynamic-length fields are measured at runtime
- **`encode_unchecked`** — unsafe direct-write path that skips bounds checks after a single upfront length calculation. Used automatically by `to_rlp()` and `encode_into()`
- **`get_unchecked` in decode** — after bounds validation, inner loops use unchecked indexing to eliminate redundant bounds checks in hot paths
- **Zero-copy `RlpRef`** — parses only RLP headers without copying payload data. Field access skips over preceding items at header-scan speed
- **Aggressive inlining** — `#[inline(always)]` on all trait impls that cross crate boundaries

</details>

## `no_std` Support

librlp is `no_std + alloc` without default features. The `std` feature, on by default, adds the `std::error::Error` impl and the `std::net` address types. Disable it for embedded, zkVM, or WASM targets:

```toml
[dependencies]
librlp = { version = "0.1", default-features = false }
```

## Quick Start

```toml
[dependencies]
librlp = "0.1"
librlp-derive = "0.1"  # optional, for derive macros
```

```rust
use librlp::{RlpEncode, RlpDecode};
use librlp_derive::{RlpEncode, RlpDecode};

#[derive(RlpEncode, RlpDecode, PartialEq, Debug)]
struct Transaction {
    nonce: u64,
    to: [u8; 20],
    value: u64,
    data: Vec<u8>,
}

let tx = Transaction {
    nonce: 1,
    to: [0xAA; 20],
    value: 1_000_000,
    data: vec![],
};

// Encode
let encoded = tx.to_rlp();

// Decode one item, and leave what follows it in `buf`
let mut buf: &[u8] = &encoded;
let decoded = Transaction::decode(&mut buf).unwrap();
assert_eq!(tx, decoded);

// Decode a whole message: bytes after the item are an error
let decoded: Transaction = librlp::decode_exact(&encoded).unwrap();
```

### Lazy Decoding

`RlpRef` parses only RLP headers, deferring field decoding until accessed:

```rust
use librlp::{RlpEncode, RlpRef};

let encoded = (42u64, 100u64, vec![0u8; 1000]).to_rlp();
let r = RlpRef::new(&encoded).unwrap();

// Access only the first field — skips parsing the rest
let nonce: u64 = r.get(0).unwrap().decode().unwrap();
```

The items of a list are checked when they are read, not when the `RlpRef` is made. `RlpRef::new`
ignores the bytes after the item, and `RlpRef::new_exact` rejects them.

### Buffer Reuse

`encode_into` reuses an existing `Vec` allocation across multiple encodes:

```rust
use librlp::RlpEncode;

let mut buf = Vec::new();
for tx in &transactions {
    tx.encode_into(&mut buf);
    send(&buf);
}
```

### List Encoding

```rust
use librlp::{decode_list, encode_list_to_rlp};

let items = vec![1u64, 2, 3, 4, 5];

// Encode a list
let encoded = encode_list_to_rlp(&items);

// Decode a list
let mut buf: &[u8] = &encoded;
let decoded: Vec<u64> = decode_list(&mut buf).unwrap();
```

To implement `RlpDecode` for a list by hand, read the items with `decode_list_with`. It gives you
exactly the bytes of the list, so that no item can read past its end.

## Canonical Decoding

A value has one encoding, and every other one is rejected, as Appendix B of the
[Yellow Paper](https://ethereum.github.io/yellowpaper/paper.pdf) requires:

| Rejected input | Example | Error |
|---|---|---|
| A single byte below `0x80` with a prefix | `81 05` | `NonCanonicalSingleByte` |
| A length below 56 in the long form | `b8 01 ff` | `NonCanonicalSize` |
| A length or an integer with a leading zero | `b9 00 40 …`, `82 00 42` | `LeadingZero` |
| Fewer bytes than declared, also inside a list | `c1 83 …` | `InputTooShort` |
| A list with more items than the type has | `c3 01 02 03` for `(u64, u64)` | `ListLengthMismatch` |
| Bytes after the item, with `decode_exact` | `05 00` | `TrailingBytes` |

Two behaviors to know about:

- `None` and an empty value are both written as `0x80`, so `Some(0u64)`, `Some(false)` and
  `Some(vec![])` decode as `None`. An `Option` of a hash or an address always comes back.
- A payload over 1 GiB is rejected with `PayloadTooLarge`. This is a limit of the library: RLP
  itself allows up to 2^64 bytes.

## Derive Attributes

| Attribute | Target | Effect |
|-----------|--------|--------|
| `#[rlp(trailing)]` | struct | Last `Option<T>` fields are omitted when `None`. Only `Option` fields can follow the first one |
| `#[rlp(skip)]` | field | Field excluded from encoding; uses `Default` on decode |
| `#[rlp(wrapper)]` | struct | Transparent encoding of single-field structs |
| `#[rlp(discriminant = N)]` | variant | Enum variant discriminant for RLP encoding, different in each variant |

## Crates

| Crate | Description |
|-------|-------------|
| [`librlp`](crates/librlp) | Core `RlpEncode` / `RlpDecode` traits, `RlpRef` lazy decoding, `RlpBuf` encoding buffer |
| [`librlp-derive`](crates/librlp-derive) | `#[derive(RlpEncode, RlpDecode)]` proc macros |

Dependency graph: `librlp-derive` is an optional dependency of `librlp` (re-exported via the `librlp-derive` feature).

## Supported Types

| RLP type | Rust type | Encode | Decode |
|----------|-----------|--------|--------|
| Single byte | `u8`, `bool` | Y | Y |
| Integer | `u16`, `u32`, `u64`, `u128`, `usize` | Y | Y |
| Byte string | `[u8; N]`, `&[u8]`, `Vec<u8>`, `&str`, `String` | Y | Y |
| List | structs via derive, tuples (up to 5) | Y | Y |
| Optional | `Option<T>` | Y | Y |
| Unit | `()` | Y | Y |

### Feature-gated types

| Feature | Types |
|---------|-------|
| `bytes` | `Bytes`, `BytesMut` |
| `alloy` | `Address`, `B256`, `B512`, `Bloom`, `U64`, `U128`, `U256` |
| `ethereum-types` | `H32`, `H64`, `H128`, `H160`, `H256`, `H264`, `H512`, `H520`, `Bloom`, `U256` |
| `ruint` | `Uint<BITS, LIMBS>` |
| `arrayvec` | `ArrayVec<u8, N>` |
| `smallvec` | `SmallVec<[u8; N]>` |

## Feature Flags

| Feature | Default | Description |
|---------|---------|-------------|
| `std` | Yes | Enables the `std::error::Error` impl and the `std::net` address types |
| `bytes` | No | `bytes` crate (`Bytes` / `BytesMut`) support |
| `alloy` | No | `alloy-primitives` types (Address, B256, U256, etc.) |
| `ethereum-types` | No | `ethereum-types` support (H160, H256, U256, etc.) |
| `ruint` | No | `ruint::Uint<BITS, LIMBS>` support |
| `arrayvec` | No | `arrayvec::ArrayVec<u8, N>` support |
| `smallvec` | No | `smallvec::SmallVec<[u8; N]>` support |
| `librlp-derive` | No | Re-exports derive macros from `librlp-derive` |

## Testing

```sh
cargo test --workspace                    # all tests, default features
cargo test --workspace --all-features     # all tests, all features
cargo test -p librlp --no-default-features  # without std
cargo test -p librlp --features alloy     # the alloy integers, which `ruint` replaces
```

The tests include the [`RLPTests` and `ttWrongRLP` vectors](crates/librlp/tests/vectors) of
`ethereum/tests`. They also compare librlp with a small reference codec, written from the Yellow
Paper, on every input of up to 2 bytes, on every string of up to 4 bytes that sit on a prefix
boundary, and on every way to write a length.

### Miri (undefined behavior detection)

```sh
cargo +nightly miri test -p librlp --all-features --lib --tests
cargo +nightly miri test -p librlp --all-features --lib --tests --target i686-unknown-linux-gnu
```

### Fuzzing

Seven fuzz targets, differential-tested against alloy-rlp and ethrex-rlp:

| Target | Strategy |
|--------|----------|
| `roundtrip` | encode -> decode -> equality for all primitive types |
| `decode_arbitrary` | decode random bytes, assert no panics |
| `differential` | compare encoding output against alloy-rlp and ethrex-rlp |
| `canonical` | whatever decodes, as any type, encodes back to the same bytes |
| `rlpref` | the same for a tree read through `RlpRef`, and no API panics |
| `cross_lib_roundtrip` | decode with one library what another one encoded |
| `struct_roundtrip` | encode -> decode -> equality for derived structs |

```sh
make fuzz-quick    # all targets, 10s each
make fuzz          # all targets, 60s each
```

### Benchmarks

```sh
cargo bench --bench comparison    # vs alloy-rlp, ethrex-rlp, parity-rlp
```

## CI

Every PR runs:

1. **Format, Clippy, Doc** — with warnings as errors
2. **Tests** — default features, no default features, all features, and `alloy` alone
3. **`no_std`** — each feature, for `thumbv7m-none-eabi`
4. **Miri** — undefined behavior detection, with 64-bit and 32-bit `usize`
5. **Fuzz smoke** — each of the 7 fuzz targets for 60 seconds
6. **Package** — both crates, as crates.io would build them
7. **Dependencies** — licenses, sources and known vulnerabilities

[docs/verification.md](docs/verification.md) lists what the tests guarantee, and what they do not.
[RELEASE.md](RELEASE.md) describes how releases are made.

## License

Licensed under either of

- [Apache License, Version 2.0](LICENSE-APACHE)
- [MIT License](LICENSE-MIT)

at your option.
