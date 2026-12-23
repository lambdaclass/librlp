# librlp

A fast, modular [RLP (Recursive Length Prefix)](https://ethereum.org/en/developers/docs/data-structures-and-encoding/rlp/) encoding and decoding library for Ethereum, written in Rust.

Built for `no_std` from day one — runs in zkVMs, WASM, and embedded targets. No `unsafe` code. Encodes structs as fast as alloy-rlp or up to 1.3x faster, and 6x to 10x faster than ethrex-rlp. Fuzz-tested against both reference implementations.

## Performance

Benchmarked against [alloy-rlp](https://github.com/alloy-rs/rlp) v0.3.17, [ethrex-rlp](https://github.com/lambdaclass/ethrex) v9.0.0, and [parity-rlp](https://github.com/nickvdp/rlp) v0.6.1.

### Apple M3 Max

macOS, Rust 1.99.1.
Each time is the median across 10 alternating runs (within each run, the fastest Criterion sample).
A run is this command for one benchmark, and the runs alternated with those of a build of `8fa6a81`, the
last version with `unsafe` code:

```sh
cargo bench -p rlp-bench --bench comparison -- --noplot --warm-up-time 0.05 --measurement-time 0.12 --sample-size 20 --nresamples 1000 --exact encode/transaction/librlp
```

The laptop was in use. The medians of the same code differed by up to 8.5% between the two builds, so
only differences of 10% or more are in bold. The ratio columns are computed from the medians before
rounding.

#### Encode

| Type | librlp | alloy-rlp | ethrex-rlp | parity-rlp | vs alloy | vs ethrex |
|------|--------|-----------|------------|------------|----------|-----------|
| `SimpleStruct` (2 hashes + u64) | 18.8 ns | 20.6 ns | 196 ns | 100 ns | 1.09x | **10.4x** |
| `Transaction` (9 fields) | 38.7 ns | 36.2 ns | 235 ns | — | 0.94x | **6.06x** |
| `BlockHeader` (16 fields) | **52.0 ns** | 66.2 ns | 365 ns | — | **1.28x** | **7.03x** |
| Large payload (24 KB) | 364 ns | 361 ns | 405 ns | — | 0.99x | **1.11x** |
| 1000 transactions, one at a time | 31.9 µs | 34.1 µs | 232 µs | — | 1.07x | **7.28x** |
| 1000 transactions, reusing a buffer | 18.7 µs | — | — | — | — | — |

Removing `unsafe` made structs with 1 to 4 KB of byte payload slower to encode. By the ratio of the
median times, a `Transaction` is 19% slower with 1 KB of data (75.0 ns against 62.9 ns) and 16% slower
with 4 KB (139.7 ns against 120.1 ns). By the median of the paired ratios, it is 16% and 12% slower. The
benchmark is this one:

```sh
cargo bench -p rlp-bench --bench encode -- encode/transaction_with_data
```

It did not exist at `8fa6a81`, so it was added to that build for the paired comparison. Each run used the
options above and the full name of one size, such as `--exact encode/transaction_with_data/1024`.

#### Decode

| Type | librlp | alloy-rlp | ethrex-rlp | parity-rlp | vs alloy | vs ethrex |
|------|--------|-----------|------------|------------|----------|-----------|
| `SimpleStruct` | 8.11 ns | **5.81 ns** | 44.0 ns | 69.9 ns | 0.72x | **5.42x** |
| `Transaction` | 40.1 ns | **33.3 ns** | 116 ns | — | 0.83x | **2.91x** |
| `BlockHeader` | 76.5 ns | **53.3 ns** | 256 ns | — | 0.70x | **3.35x** |

#### Primitives

| Type | Op | librlp | alloy-rlp | ethrex-rlp | parity-rlp |
|------|----|--------|-----------|------------|------------|
| `u64` | encode | 19.7 ns | 20.3 ns | 26.2 ns | 66.5 ns |
| `u64` | decode | **2.24 ns** | 3.59 ns | 9.40 ns | — |
| `[u8; 32]` | encode | 18.2 ns | 18.2 ns | 55.9 ns | — |
| `[u8; 32]` | decode | **1.67 ns** | 2.37 ns | 3.09 ns | — |
| `Vec<u8>` 1 KB | encode | 44.8 ns | 47.1 ns | 94.8 ns | — |
| `Vec<u8>` 1 KB | decode | 52.7 ns | 50.2 ns | 52.5 ns | — |

#### Lazy Decoding (RlpRef)

| Benchmark | Time | Notes |
|-----------|------|-------|
| Single field access | 5.91 ns | Parse header + skip to field |
| Full struct decode (librlp) | 36.3 ns | For comparison |
| Full struct decode (alloy) | 27.8 ns | For comparison |
| Iterate all items | 34.5 ns | Header-only scan |

#### Nested Lists

| Type | librlp | alloy-rlp | vs alloy |
|------|--------|-----------|----------|
| `Vec<Transaction>` (100 items) encode | **2.48 µs** | 3.59 µs | **1.45x** |

alloy-rlp is faster at decoding structs.

<details>
<summary>How</summary>

- **No `unsafe` code** — both crates have `#![forbid(unsafe_code)]`, so every write and read is checked. The rest of this list is how that stays fast
- **One buffer, sized once** — `to_rlp()` and `encode_into()` reserve the exact length. Lists of up to 1 KiB are then written through a slice of that length, which needs no capacity check for each field. Longer ones are appended field by field, because filling the slice with zeros first would cost more
- **Compile-time `ENCODED_LEN`** — the derive macro const-folds field lengths at compile time. Only dynamic-length fields are measured at runtime
- **Integers without a heap allocation** — the bytes of a `ruint` integer are written straight from its limbs
- **Zero-copy `RlpRef`** — parses only RLP headers without copying payload data. Field access skips over preceding items at header-scan speed
- **Single-pass `RlpBuf`** — for enums and manual implementations. It records where each list starts, computes headers after all payload data is written, and assembles the final output in one linear pass
- **Inlining** — `#[inline]` on the small functions that cross crate boundaries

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
librlp = { version = "0.1", features = ["librlp-derive"] }  # the feature is for the derive macros
```

Take the macros from this feature and not from `librlp-derive` directly: `librlp` needs one exact
version of it.

```rust
use librlp::{RlpDecode, RlpEncode}; // the traits and the derive macros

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

To implement `RlpEncode` by hand, make `encoded_length` exact, and `ENCODED_LEN` too if you set it. If
the length is wrong, encoding a derived struct, a tuple or an `encode_list_to_rlp` list that holds the
value panics. Derived enums, `encode_list` and whatever else is written to an `RlpBuf` take the header
from the bytes written instead. Only derived structs use `ENCODED_LEN`.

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
cargo test --workspace                    # all tests; `benches` turns on `ruint`, also for librlp
cargo test --workspace --all-features     # all tests, all features
cargo test -p librlp                      # librlp with its default features alone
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

A PR that changes `crates/` or `verification/` also runs **Verification**: the Lean proofs that the codec
follows the RLP specification of [EthLib](https://github.com/ethereum/EthLib), and a differential test
of the two.

[docs/verification.md](docs/verification.md) lists what the tests and the proofs guarantee, and what
they do not. [verification/README.md](verification/README.md) describes the theorems.
[RELEASE.md](RELEASE.md) describes how releases are made.

## License

Licensed under either of

- [Apache License, Version 2.0](LICENSE-APACHE)
- [MIT License](LICENSE-MIT)

at your option.
