# librlp

[![CI](https://github.com/lambdaclass/librlp/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/lambdaclass/librlp/actions/workflows/ci.yml)
[![Verification](https://github.com/lambdaclass/librlp/actions/workflows/verification.yml/badge.svg?branch=main)](https://github.com/lambdaclass/librlp/actions/workflows/verification.yml)
[![Lean 4 proofs: 652 theorems](https://img.shields.io/badge/Lean_4_proofs-652_theorems-blue)](./verification/README.md)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT_OR_Apache--2.0-blue)](./LICENSE-MIT)
[![Rust edition 2024](https://img.shields.io/badge/Rust-edition_2024-orange)](./Cargo.toml)
[![Safe Rust: forbid(unsafe_code)](https://img.shields.io/badge/safe_Rust-%23!%5Bforbid%28unsafe__code%29%5D-success)](./crates/librlp/src/lib.rs)

librlp is an [RLP](https://ethereum.org/en/developers/docs/data-structures-and-encoding/rlp/) codec in safe `no_std + alloc` Rust that encodes integers, byte strings, tuples and derived structs with a single allocation, and reads single fields through `RlpRef`, a zero-copy view that parses only headers. Lean 4 proofs show, for every input and not only for tested ones, that a translation of the core codec encodes and decodes what Ethereum's [EthLib](https://github.com/ethereum/EthLib) specification says, up to a 1 GiB payload limit.

[At a Glance](#at-a-glance) · [Why librlp?](#why-librlp) · [Benchmarks](#benchmarks) · [Key Features](#key-features) · [Try It Locally](#try-it-locally) · [Verification](#correctness-safety--formal-verification) · [Further Reading](#further-reading)

## At a Glance

| Metric | Result | Context |
|---|---|---|
| Struct encoding vs `alloy-rlp` | **1.28×** faster on `BlockHeader`, within noise on smaller structs | 52.0 ns vs 66.2 ns |
| Struct encoding vs `ethrex-rlp` | **6.1×–10.4×** faster | `BlockHeader`: 52.0 ns vs 365 ns |
| Struct decoding vs `alloy-rlp` | 0.70×–0.83×: `alloy-rlp` is faster | `BlockHeader`: 76.5 ns vs 53.3 ns |
| Struct decoding vs `ethrex-rlp` | **2.9×–5.4×** faster | `BlockHeader`: 76.5 ns vs 256 ns |
| Lazy access with `RlpRef` | 5.91 ns for the first field of a `Transaction` | Decoding all of it: 36.3 ns, or 27.8 ns with `alloy-rlp` |
| `unsafe` code | None, by `#![forbid(unsafe_code)]` | Both library crates (`librlp` and `librlp-derive`) |
| Targets | `no_std + alloc` | CI checks each feature on `thumbv7m-none-eabi` |
| Lean 4 proofs | 652 theorems, no `sorry` | Against EthLib; the count includes helper lemmas |
| 3-way differential test | 5,471,562 comparisons, 0 mismatches | librlp, its Lean model and EthLib |
| Official vectors | 26 of 26 `invalidRLPTest` and 57 of 59 `ttWrongRLP` rejected | The other 2 are well-formed RLP |
| Miri and fuzzing | 64-bit and 32-bit `usize`; 7 fuzz targets | On every pull request |

## Why librlp?

Ethereum hashes RLP bytes, so a value must have exactly one encoding: a client that accepts a second one can disagree with the rest about which blocks are valid. RLP is also on the hot path of blocks and transactions, where a temporary buffer per list, or a full decode to read one field, is wasted work. librlp handles each of these in one place:

- **Sized once:** [`encode.rs`](./crates/librlp/src/encode.rs) computes the exact length first, so the output never grows or moves.
- **Read on demand:** [`lazy.rs`](./crates/librlp/src/lazy.rs) skips from header to header and decodes only the item you ask for.
- **Headers last:** [`buf.rs`](./crates/librlp/src/buf.rs) builds lists whose length is not known in advance, without a buffer per list.
- **One place for framing rules:** [`header.rs`](./crates/librlp/src/header.rs) rejects non-canonical prefixes for every decoder and for `RlpRef`.

### How It Compares Architecturally

| | librlp | [`alloy-rlp`](https://github.com/alloy-rs/rlp) v0.3.17 | [`ethrex-rlp`](https://github.com/lambdaclass/ethrex) v9.0.0 | [`parity-rlp`](https://github.com/paritytech/parity-common) v0.6.1 |
|---|---|---|---|---|
| Encoding strategy | Length first, then fields into a slice or `Vec` | Length first, then fields through `dyn BufMut` | Fields into a temporary buffer per list, then header and copy | Fields into `BytesMut`; long list headers shift the payload |
| Lazy header-only decoding | `RlpRef`: nth item, iterator or count, without allocating | `Header::decode_raw`: splits a list into a `Vec` of raw items | `Decoder`: raw items, in order | `Rlp`: nth item, with a cached offset |
| `unsafe` in its own source | Forbidden by the compiler | Yes, such as unchecked slicing in the header decoder | One `unsafe impl BufMut` that counts bytes | None, but not forbidden |
| Formal verification | Lean 4, against EthLib | None in the crate | None in the crate | None in the crate |
| `no_std + alloc` | Yes | Yes | No | Yes |
| **Production mileage / struct decode speed** | Pre-release / 76.5 ns `BlockHeader` | **Broadest, across Rust Ethereum clients / 53.3 ns** | The ethrex client / 256 ns | The `rlp` crate of `parity-common` / 69.9 ns `SimpleStruct` (benchmark decoder allocates twice; librlp: 8.11 ns) |

## Benchmarks

Apple M3 Max, macOS, Rust 1.99.1. Each time is the median of 10 runs alternated with `8fa6a81` (the last build with `unsafe`), taking the fastest Criterion sample of each run. One run of one benchmark is this command:

```sh
cargo bench -p rlp-bench --bench comparison -- --noplot --warm-up-time 0.05 --measurement-time 0.12 --sample-size 20 --nresamples 1000 --exact encode/transaction/librlp
```

The laptop was in use, and the same code differed by up to 8.5% between two builds, so only differences of 10% or more are in bold. A ratio is the other library's time over librlp's, from the medians before rounding: above 1× librlp is faster. The [fixtures](./benches/benches/comparison.rs) are small: transactions carry no `data`, and the `logs_bloom` of `BlockHeader` is a `[u8; 32]`. In the nested list `alloy-rlp`, and in the large payload (24 KB) and 1 KB encodes `ethrex-rlp`, write to a `Vec` that starts empty, so their times include growing it. The `parity-rlp` struct decoder is written in the benchmark (`benches/benches/comparison.rs`) and copies each hash through a `Vec`, so its 69.9 ns time includes two heap allocations.

**Encode**

| Type | librlp | alloy-rlp | ethrex-rlp | parity-rlp | vs alloy | vs ethrex |
|---|---|---|---|---|---|---|
| `SimpleStruct` (2 hashes + `u64`) | 18.8 ns | 20.6 ns | 196 ns | 100 ns | 1.09× | **10.4×** |
| `Transaction` (9 fields) | 38.7 ns | 36.2 ns | 235 ns | — | 0.94× | **6.06×** |
| `BlockHeader` (16 fields) | **52.0 ns** | 66.2 ns | 365 ns | — | **1.28×** | **7.03×** |
| Large payload (24 KB) | 364 ns | 361 ns | 405 ns | — | 0.99× | **1.11×** |
| 1,000 transactions, one at a time | 31.9 µs | 34.1 µs | 232 µs | — | 1.07× | **7.28×** |
| 1,000 transactions, reusing a buffer (`encode_into`) | 18.7 µs | — | — | — | — | — |

**Decode**

| Type | librlp | alloy-rlp | ethrex-rlp | parity-rlp | vs alloy | vs ethrex |
|---|---|---|---|---|---|---|
| `SimpleStruct` | 8.11 ns | **5.81 ns** | 44.0 ns | 69.9 ns | 0.72× | **5.42×** |
| `Transaction` | 40.1 ns | **33.3 ns** | 116 ns | — | 0.83× | **2.91×** |
| `BlockHeader` | 76.5 ns | **53.3 ns** | 256 ns | — | 0.70× | **3.35×** |

**Primitives**

| Type | Operation | librlp | alloy-rlp | ethrex-rlp | parity-rlp |
|---|---|---|---|---|---|
| `u64` | encode | 19.7 ns | 20.3 ns | 26.2 ns | 66.5 ns |
| `u64` | decode | **2.24 ns** | 3.59 ns | 9.40 ns | — |
| `[u8; 32]` | encode | 18.2 ns | 18.2 ns | 55.9 ns | — |
| `[u8; 32]` | decode | **1.67 ns** | 2.37 ns | 3.09 ns | — |
| `Vec<u8>` 1 KB | encode | 44.8 ns | 47.1 ns | 94.8 ns | — |
| `Vec<u8>` 1 KB | decode | 52.7 ns | 50.2 ns | 52.5 ns | — |

**Lazy decoding (`RlpRef`) of a `Transaction`**

| Operation | Time |
|---|---|
| Decode the first field only | 5.91 ns |
| Iterate over all items, without decoding them | 34.5 ns |
| Decode the full struct, for comparison (benchmark reads only `tx.nonce` after decoding) | 36.3 ns (librlp), 27.8 ns (`alloy-rlp`) |

**Nested lists**

| Type | librlp | alloy-rlp | vs alloy |
|---|---|---|---|
| `Vec<Transaction>` (100 items), encode | **2.48 µs** | 3.59 µs | **1.45×** |

**Honest takeaways:**

- **Where librlp leads:** encoding `BlockHeader` (1.28× vs `alloy-rlp`, 7.03× vs `ethrex-rlp`) and lists of 100 transactions (1.45× vs `alloy-rlp`, where `alloy-rlp` grows an empty `Vec`); decoding `u64` and `[u8; 32]`; and reading the first field (5.91 ns, against 36.3 ns or 27.8 ns for the full struct; `RlpRef::get` is O(n) in field index). On structs, encoding is 6.1×–10.4× and decoding 2.9×–5.4× the speed of `ethrex-rlp`.
- **Where `alloy-rlp` leads:** decoding structs, where librlp runs at 0.70×–0.83× its speed: 5.81 ns vs 8.11 ns for `SimpleStruct`, 33.3 ns vs 40.1 ns for `Transaction` and 53.3 ns vs 76.5 ns for `BlockHeader`. Its `Transaction` encoding is 36.2 ns vs 38.7 ns, which is within noise. It is also far more widely used in production, across Rust Ethereum clients.
- **Buffer reuse (librlp only):** Reusing a Vec via encode_into takes librlp from 31.9 µs to 18.7 µs for 1,000 transactions; the other libraries were not measured this way.
- **Zero-`unsafe` trade-off (1–4 KB payloads):** encoding a `Transaction` with that much data is slower than in `8fa6a81`, the last version with `unsafe`: 75.0 ns vs 62.9 ns at 1 KB (+19% by medians, +16% paired) and 139.7 ns vs 120.1 ns at 4 KB (+16% and +12%). Safe code must zero-fill a slice before writing fields to it. Over 1 KiB that costs more than it saves, so longer lists are appended field by field. The benchmark, added to the old version for this comparison, is `cargo bench -p rlp-bench --bench encode -- encode/transaction_with_data`.

## Key Features

- **One exactly sized buffer.** `to_rlp()` allocates once, and `encode_into()` reuses your `Vec`. The derive sums the constant `ENCODED_LEN` of fixed-size fields, which the compiler folds, and measures only the others at run time. Derived enums, tuples/structs holding one, and `std::net` addresses go through `RlpBuf` and allocate more.
- **Zero-copy `RlpRef`.** `get`, `iter` and `item_count` return or count borrowed slices of the input. Reaching an item reads the headers before it and no payloads.
- **Single-pass `RlpBuf`.** For enums and manual implementations: it records where each list starts, and `finish()` writes headers and data to the output in one linear pass.
- **Canonical decoding.** A decoder accepts one encoding per value, as Appendix B of the [Yellow Paper](https://ethereum.github.io/yellowpaper/paper.pdf) defines it, and names the fault in any other (table below).
- **Derives, integrations and `no_std`.** Derives for structs and enums, optional support for Ethereum type crates, and no required runtime dependencies.

| Rejected input | Example | Error |
|---|---|---|
| A single byte below `0x80` with a prefix | `81 05` | `NonCanonicalSingleByte` |
| A length below 56 in the long form | `b8 01 ff` | `NonCanonicalSize` |
| A length, or an integer, with a leading zero | `b9 00 40 …`, `82 00 42` | `LeadingZero` |
| Fewer bytes than declared, also inside a list | `c1 83 …` | `InputTooShort` |
| A list with more items than the type has | `c3 01 02 03` for `(u64, u64)` | `ListLengthMismatch` |
| Bytes after the item, in `decode_exact` | `05 00` | `TrailingBytes` |
| A payload over 1 GiB | a header that declares one | `PayloadTooLarge` |

| Derive attribute | Goes on | Effect |
|---|---|---|
| `#[rlp(trailing)]` | struct | Trailing `Option` fields are left out when `None`; only `Option` fields can follow the first one |
| `#[rlp(skip)]` | struct field | Not encoded; `Default` on decode. Ignored on enum fields and in wrappers |
| `#[rlp(wrapper)]` | struct | A single-field struct is encoded as its field |
| `#[rlp(discriminant = N)]` | enum variant | Required, and different in each variant |

- **Core types:** `bool`, `()`, `u8` to `u128`, `usize`, `[u8; N]`, `Vec<u8>`, `String`, `Cow` and `Box` of `[u8]` or `str`, `Option<T>` and tuples of 2 to 5 items; `&[u8]`, `&str` and `Arc<[u8]>` encode only. Lists of other types go through `encode_list_to_rlp` and `decode_list`, since `Vec<T>` has no blanket implementation.
- **Features:** `std` (default: `std::error::Error` and `std::net` addresses), `librlp-derive`, `bytes`, `alloy` (`alloy-primitives`), `ethereum-types`, `ruint`, `arrayvec` and `smallvec`.

## Try It Locally

librlp is not on crates.io yet. `main` is version `0.1`, and Cargo can take it from GitHub:

```toml
[dependencies]
librlp = { git = "https://github.com/lambdaclass/librlp", version = "0.1", features = ["librlp-derive"] }
```

For `no_std + alloc` targets:

```toml
[dependencies]
librlp = { git = "https://github.com/lambdaclass/librlp", version = "0.1", default-features = false, features = ["librlp-derive"] }
```

To pin the [`v1.0.0-rc.1`](https://github.com/lambdaclass/librlp/releases/tag/v1.0.0-rc.1) pre-release, replace `version = "0.1"` with `tag = "v1.0.0-rc.1"`. Take the derives from the `librlp-derive` feature and not from that crate directly: the generated code calls internals of `librlp`, which therefore requires one exact version of it.

```rust
use librlp::{RlpDecode, RlpEncode, RlpError, RlpRef, decode_exact};

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
struct Transaction {
    nonce: u64,
    to: [u8; 20],
    value: u128,
    data: Vec<u8>,
}

fn main() -> Result<(), RlpError> {
    let tx = Transaction { nonce: 7, to: [0xAA; 20], value: 1_000_000, data: vec![0x60, 0x80] };
    let encoded = tx.to_rlp();

    // Decode one item, and leave the bytes after it in `buf`.
    let mut buf: &[u8] = &encoded;
    assert_eq!(Transaction::decode(&mut buf)?, tx);
    assert!(buf.is_empty());

    // Decode a whole message: bytes after the item are an error.
    assert_eq!(decode_exact::<Transaction>(&encoded)?, tx);

    // Encode many values into one buffer. Each call replaces what it holds.
    let mut out = Vec::new();
    for item in [&tx, &tx] {
        item.encode_into(&mut out);
        assert_eq!(out, encoded);
    }

    // Read the third field without decoding the others.
    let value: u128 = RlpRef::new(&encoded)?.get(2)?.decode()?;
    assert_eq!(value, tx.value);
    Ok(())
}
```

From a clone, run the bundled examples, such as [`lazy_decoding`](./examples/src/bin/lazy_decoding.rs), and the benchmarks:

```sh
cargo run -p rlp-examples --bin basic_types    # or: structs, lists, lazy_decoding
cargo bench --bench comparison                 # vs alloy-rlp, ethrex-rlp and parity-rlp
```

| Crate | What it holds |
|---|---|
| [`librlp`](./crates/librlp/Cargo.toml) | `RlpEncode`, `RlpDecode`, `RlpRef`, `RlpBuf`, `Header` and `RlpError` |
| [`librlp-derive`](./crates/librlp-derive/Cargo.toml) | The `RlpEncode` and `RlpDecode` derive macros, re-exported by the `librlp-derive` feature |

## Correctness, Safety & Formal Verification

- **No `unsafe`.** `#![forbid(unsafe_code)]` is in both library crates: [`librlp`](./crates/librlp/src/lib.rs) and [`librlp-derive`](./crates/librlp-derive/src/lib.rs).
- **Lean 4 proofs.** [Charon](https://github.com/AeneasVerif/charon) and [Aeneas](https://github.com/AeneasVerif/aeneas) translate `crates/librlp` to Lean, and [652 theorems](./verification/README.md) relate that translation to `Serialization/Rlp` of EthLib at [`2c11494`](https://github.com/ethereum/EthLib/tree/2c11494f57d605d7ddc25a3675cee10f4a921e63/EthLib/Serialization/Rlp). They cover headers, `u8` to `u128`, `usize`, `ruint::Uint`, `Address`, `B256`, `B512` and `Bloom` of `alloy`, the hash types and `U256` of `ethereum-types`, `Ipv4Addr`, `Ipv6Addr` and `IpAddr`, `Bytes`, `BytesMut`, `SmallVec` and `ArrayVec` of bytes, `bool`, `()`, byte strings, `Option`, tuples (2–5), lists, `RlpBuf`, `RlpRef`, and the code derived for 5 example types: `SimpleStruct`, `TxLike`, `OptionalTrailing`, `Wrapper` and `TaggedEnum`. `leanchecker` gives every compiled module to Lean's kernel again, and [`check_axioms.py`](./verification/scripts/check_axioms.py) checks that the theorems use no `sorry` and only Lean's three standard axioms.
- **3-way differential test.** librlp, its Lean model and EthLib agree on 5,471,562 comparisons over more than 450,000 distinct inputs, with 0 mismatches. The inputs include every one of up to 2 bytes, for every type.
- **Official vectors.** All 26 [`invalidRLPTest`](./crates/librlp/tests/vectors/invalidRLPTest.json) vectors of `ethereum/tests` are rejected for their exact fault. 57 of the 59 `ttWrongRLP` transactions are rejected too, 7 of them checked for their exact fault; the other 2 are well-formed RLP with a wrong signature or chain ID.
- **Exhaustive boundaries.** [`canonical.rs`](./crates/librlp/tests/canonical.rs) compares librlp with a reference codec on every input of up to 2 bytes, on every string of up to 4 bytes that sit on a prefix boundary, and on every way to write each length up to 300.
- **Miri.** CI runs the tests with 64-bit and 32-bit `usize`. They also pass on big-endian `s390x`, which was checked locally and is not in CI.
- **Fuzzing.** 7 libFuzzer targets: `roundtrip`, `decode_arbitrary`, `differential` (vs `alloy-rlp` and `ethrex-rlp`), `canonical`, `rlpref`, `cross_lib_roundtrip` and `struct_roundtrip`.
- **Planted bugs.** Bugs planted one at a time in the Rust code and in the Lean model made the tests, the differential test or the proofs fail. In [`wrong_lengths.rs`](./crates/librlp/tests/wrong_lengths.rs), 7 of the 13 tests show undefined behavior under Miri on `8fa6a81`.

```sh
cargo test --workspace
cargo test -p librlp --no-default-features
cargo +nightly miri test -p librlp --all-features --lib --tests
make fuzz-quick                                  # needs nightly and cargo-fuzz
(cd verification/lean && lake exe cache get)     # once; needs elan
make -C verification proofs
make -C verification difftest
```

### Known Limitations & Trusted Base

1. **1 GiB payloads.** Decoders reject a larger payload with `PayloadTooLarge`. This bounds what untrusted input can ask for; the Yellow Paper allows any payload below 2^64 bytes, and the encoders write them.
2. **`Some` of an empty value.** `Some(0u64)`, `Some(false)` and `Some(vec![])` encode to `0x80`, as `None` does, and decode as `None`. An `Option` of a fixed-size hash or address round-trips.
3. **`RlpRef` checks late.** `new` checks the outer header, and the items of a list are checked only when read. It ignores bytes after the item; `new_exact` rejects them.
4. **Manual `RlpEncode` implementations.** `encoded_length` must be exact (and `ENCODED_LEN` too for derived structs, the only callers that use it); if wrong, a derived struct, a tuple, or `encode_list_to_rlp` panics rather than writing a wrong header.
5. **What the proofs cover.** The theorems are about the translation, with 64-bit `usize` and allocation that never fails. Charon, Aeneas, `rustc`, Lean's kernel and EthLib are trusted. The proofs leave out `Cow`, `Box` and `Arc`, `decode_list_with`, `RlpBuf::list`, `RlpRef::items`, and the derive macros themselves. [verification/README.md](./verification/README.md) has the full list, and [docs/verification.md](./docs/verification.md) lists what the tests leave open.

## Further Reading

- [Proofs and differential test](./verification/README.md): theorems, trusted base, and how to run them
- [Guarantees and gaps](./docs/verification.md): what each test holds, the bugs it catches, and what is not covered
- [Architecture](./docs/architecture.md): crates and data flow
- [Technical design](./docs/technical-design.md): traits, errors, and where each decoding rule is checked
- [Releasing](./RELEASE.md): how candidates are built, attested and promoted
- [Contributing](./CONTRIBUTING.md): checks to run before a pull request

## License

Licensed under either the [MIT License](./LICENSE-MIT) or the [Apache License, Version 2.0](./LICENSE-APACHE), at your option.
