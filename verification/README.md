# Verification: librlp and EthLib

Lean 4 proofs that librlp encodes and decodes what the RLP specification of
[EthLib](https://github.com/ethereum/EthLib) says, and a differential test that runs both on the
same inputs.

[Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate the Rust code of
`crates/librlp` to Lean. The theorems are about that translation, which is in
`lean/Librlp/Code/`. EthLib defines the encoding as Appendix B of the Yellow Paper does, and proves
that its decoder accepts exactly the outputs of its encoder.

There are 652 theorems in `lean/Librlp/Proofs/`, counting the helper lemmas. All of them are in
`lean/Axioms.lean`, and use no axioms but the three standard ones of Lean (`propext`,
`Classical.choice` and `Quot.sound`): no `sorry`, and no `native_decide`. Two more helper lemmas,
`usizeBytes_val` and `beBytes_length`, are in `lean/Librlp/StdModel.lean` and not in that list. The
models of `usize::to_be_bytes` and `U256::to_big_endian` use them, so the checks of the axioms of
`Usize.encodes` and `PrimitiveU256.encodes` cover them.

## What is proved

A theorem `f x ⦃ r => P r ⦄` says that the Rust function `f` returns on the input `x`, without a
panic, and that `P` holds for its result `r`.

### Headers and lengths

| Function | What the theorem says | Theorem |
|---|---|---|
| `Header::decode` | For every input, it returns the kind and the payload length that EthLib reads, and leaves the input after the header. If EthLib rejects the header, it returns the error for that fault and leaves the input as it was. It never panics | `header_decode.spec` |
| | It accepts the header of every item of at most 1 GiB that EthLib encodes | `header_decode.item` |
| | It rejects a payload over 1 GiB with `PayloadTooLarge`, whether the payload is there or not | `header_decode.too_large` |
| | It rejects a single byte below `0x80` with a prefix, a length with a leading zero, and a length below 56 in the long form, each with its own error | `header_decode.single_byte`, `.leading_zero`, `.short_length` |
| `Header::encode_to` | It writes EthLib's prefix for that kind and length, and changes nothing after it | `encode_to.spec` |
| `write_list_header` | It appends EthLib's prefix of a list | `write_list_header.spec` |
| `string_header_len`, `list_header_len`, `string_header_len_for_slice` | Each is the length of that prefix, which is 0 for a single byte below `0x80` in the last one | `string_header_len.spec`, … |
| `byte_length`, `decode_length` | The number of bytes of a length, and the length that some bytes hold | `byte_length.spec`, `decode_length.spec` |
| `add_len`, `check_list_end` | The sum, if it fits in a `usize`. `check_list_end` returns if the two lengths are equal, and panics if not | `add_len.spec`, `check_list_end.spec`, `check_list_end_ne` |

### Types

| Statement | What it says |
|---|---|
| `X.encodes` | For every value that EthLib encodes, all the ways to encode it agree with EthLib: `encode`, `encode_to_vec`, `encode_to_slice`, `to_rlp` and `encode_into` write exactly EthLib's bytes, and `encoded_length` and `ENCODED_LEN` are the number of those bytes. None of them panics if the bytes fit in a `usize` and, for `encode_to_slice`, in the slice. A `Vec` of the model holds up to `usize::MAX` bytes, and one of Rust only `isize::MAX`: see [Limits](#limits) |
| `X.decodes` | For every input, `decode` returns a value exactly if the input starts with EthLib's encoding of an item that holds that value and has a payload of at most 1 GiB. It leaves the bytes after that item. In any other case it returns an error. It never panics |
| `Decodes.decode_exact` | For every type with the property above, `decode_exact` is EthLib's typed decoder, up to 1 GiB: it accepts the same inputs, with the same values |
| `X.roundtrip` | Decoding the output of `to_rlp` gives the value back |
| `X.canonical` | Whatever `decode_exact` accepts is what `to_rlp` writes for the value. So two different inputs never decode to the same value (`decode_injective`) |

The five hold for:

- `bool`, `()`, `u8`, `u16`, `u32`, `u64`, `u128` and `usize`
- `Address`, `B256`, `B512` and `Bloom` of `alloy`, with the codec of `[u8; N]`
- `ruint::Uint<BITS, LIMBS>`, the `U256` of `alloy` among them. The round trip and canonicity
  assume the number of limbs that `ruint` asks for (`LimbsFit`), and the round trip `BITS ≤ 2²⁰`.
  `uint256_eq_ethlib` proves that `Uint<256, 4>` has EthLib's codec of `U256`
- `[u8; N]` for every `N`, `Vec<u8>` and `String`
- with the feature `std`: `Ipv4Addr` and `Ipv6Addr`, with the codec of `[u8; 4]` and `[u8; 16]`, and
  `IpAddr`, a byte string of 4 or 16 bytes, read back by its length
- with `bytes`: `Bytes` and `BytesMut`, and with `smallvec`: `SmallVec<A>` of bytes, whatever its
  inline capacity. All three have the codec of `Vec<u8>`
- with `ethereum-types`: `H32`, `H64`, `H128`, `H160`, `H256`, `H264`, `H512`, `H520` and `Bloom`,
  with the codec of `[u8; N]`, and `U256`, with EthLib's codec of `U256` through its value
- with `arrayvec`: `ArrayVec<u8, N>`, a byte string of at most `N` bytes. Its decoder panics in
  `ArrayVec::new` if `N` is `2³²` or more on a 64-bit target, so the theorems of its decoder assume
  that `N` is below
- `Option<T>` and tuples of 2 to 5 items, for any types inside that have the properties
- the types of `crates/librlp/src/verif_example.rs`, on the code that the derives generate:
  `SimpleStruct`, `TxLike`, `OptionalTrailing`, `Wrapper` and `TaggedEnum`

`&[u8]`, `str` and `&T` only have an encoder, so only the first one applies to them.

Round trips have conditions where the value can be too large or ambiguous:

- The encoding, with its header, must have at most 1 GiB. The decoder has that limit for the payload
  alone, so the theorems leave out the last few values below it. For `[u8; N]` the condition is
  `N + 9 ≤ 2³⁰`, and it is the same for the length of a `Vec<u8>`, a `String`, a `Bytes`, a
  `BytesMut`, a `SmallVec` or an `ArrayVec`. For the length of the data it is `+ 100` in
  `TaggedEnum` and `+ 200` in `TxLike`.
- `Option<T>` round-trips if the codec of `T` is lawful and `T` never writes the empty byte string.
  `Some(0u64)` is written as `None` is, and decodes as `None` (`Option.some_zero`).
- Tuples and lists round-trip if the codecs of their items are lawful (`Lawful`): an item holds a
  value exactly when it is the item of that value. That of `Option<u64>` is not, so there is no
  round-trip theorem for `(Option<u64>, u64)` or `Vec<Option<u64>>`.
- `OptionalTrailing` round-trips unless `base_fee` is `Some(0)` and `withdrawals_root` is present,
  for the same reason as `Some(0u64)` (`optionalTrailing_not_lawful`).

### Lists

| Function | What the theorem says | Theorem |
|---|---|---|
| `encode_list`, `encode_list_to_rlp` | They write EthLib's list of the items | `encode_list.spec`, `encode_list_to_rlp.spec` |
| `encode_short_list` | It appends the encoding if it has at most 1024 bytes, and otherwise changes nothing and says so | `encode_short_list.spec` |
| `decode_list` | It accepts exactly the lists whose items all decode, and returns them in order. No item reads past the end of the list | `decode_list.decodes` |
| `decode_list_payload` | It returns the bytes of the list, and leaves those after it | `decode_list_payload.spec` |
| `check_list_consumed` | It accepts exactly an empty rest | `check_list_consumed.spec` |
| both ways | `decode_list` reads back what `encode_list_to_rlp` writes, if the codec of the items is lawful and the encoding has at most 1 GiB. So a list with a `Some(0u64)` does not round-trip | `list_roundtrip` |
| | Whatever `decode_list` accepts is what `encode_list_to_rlp` writes, if that holds for the items (`Canonical`) | `list_canonicality` |

### `RlpBuf`

| Function | What the theorem says | Theorem |
|---|---|---|
| `new`, `put_u8`, `put_bytes` | An empty buffer, and the bytes appended to the output | `new.spec`, `put_u8.spec`, `put_bytes.spec` |
| `begin_list`, `end_list` | The bytes written between the two get the prefix of a list in front, at any depth. `end_list` panics if no list is open | `begin_list.spec`, `end_list.spec`, `end_list_none` |
| `finish` | It returns the bytes written. It never returns if a list is open | `finish.spec`, `finish_open` |
| all of them | Writing any tree of items with these calls gives EthLib's encoding of the tree | `buf_item` |

### `RlpRef`

| Function | What the theorem says | Theorem |
|---|---|---|
| `new`, `new_exact` | `new` accepts exactly what `Header::decode` accepts, and gives the same error for the rest. `new_exact` accepts an item only if nothing follows it | `ref_new.spec`, `ref_new_exact.spec` |
| `as_bytes` | The payload of a byte string, and an error for a list | `ref_as_bytes.spec` |
| `item_count`, `get` | The number of items of a list, and the encoding of each one. On a payload that is not well formed, the theorems say where each of them stops | `ref_item_count.spec`, `ref_item_count.items`, `ref_get.spec`, `ref_get.items` |
| `RlpIter::next` | It gives the next item, or an error if there is none at that place. The iteration ends at the end of the list, or after an error | `iter_next.spec` |
| `decode` | The same as `decode_exact` on the bytes of the item | `ref_decode.spec` |

### What to read to check the statements

The statements only mean what their definitions say. These are short, and nothing else has to be
read:

- `lean/Librlp/Spec.lean`: the RLP form of each Rust type. It uses EthLib's codec where there is
  one. EthLib has none for `u128`, `usize`, `()`, strings, tuples, `IpAddr`, `ArrayVec` and the
  derived types.
- `byte`, `u8` and `byteArray` in `lean/Librlp/StdModel.lean`: the bytes of Rust as those of Lean,
  and back. `Spec.lean` and the theorems use them.
- `ArrayVec`, `limbsValue` and `limbsOf` in `lean/Librlp/StdModel.lean`: an `ArrayVec` as its
  items, at most `CAP` of them, and a `U256` as the value of its limbs and back, through which
  `Spec.lean` gives it EthLib's codec.
- These definitions of `lean/Librlp/Proofs/`:

| File | Definitions |
|---|---|
| `Defs.lean` | `Encodes`, `Decodes`, `DecodePost` and `ExactPost` |
| `RoundTrip.lean` | `RoundTrips`, `IsCanonical`, `Fits`, and `dataLength` for `TaggedEnum` |
| `Lawful.lean` | `Lawful` and `Canonical` |
| `Enc.lean` | `Enc`, which is EthLib's `encode` on a list of bytes, `EncAll`, the same for some items one after another, and `payloadSize`. `hdr`, `strEnc` and `isLow` write a header and a byte string: `lengthPrefix_eq` and `enc_bytes` prove that they do what EthLib does |
| `Bytes.lean` | `digits`, `beValue` and `ofNat8`, the big-endian digits of a number |
| `Features.lean` | `u256Digits`, the digits of a `U256` as a slice |
| `Payload.lean` | `maxPayload` and `ListPayloadPost` |
| `HeaderDecode.lean` | `HeadPost` and `headL`, with its parts `finishL` and `longL`: `head_eq` proves that `headL` is the `head` of `Spec.lean`. `Matches` and `lengthL` for `decode_length` |
| `Lists.lean` | `itemsOf` |
| `Buf.lean` | `Appends`, with `seg` and `Within`, `Room`, `IsNew` and `Opened` |
| `Items.lean` | `isListItem`, and `writeItem` with `writeItems` |
| `Lazy.lean` | `frame`, `Framed`, `raws`, `Frames` and `RefPost` |

## Differences from the specification

The proofs and the differential test found no other difference between librlp and EthLib than these:

- **1 GiB.** librlp rejects a payload over 2³⁰ bytes. RLP allows any payload below 2⁶⁴ bytes, and
  the encoders of librlp write them.
- **`Option` of an ambiguous type.** EthLib has no codec for `Option α` if a value of `α` is the
  empty byte string. librlp accepts any `Option<T>`, with the effect above. Where EthLib has a
  codec, it is the one used here (`option_eq_ethlib`).

That EthLib follows the Yellow Paper is not proved here, and cannot be: the paper is not written in
Lean. Its `encodeBytes`, `lengthPrefix`, `encode`, `joinEncodings` and `toScalar` were read against
`R_b`, `BE`, `R_l`, `s` and the scalars of
[Appendix B](https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex),
case by case, and they are the same. The vectors of `ethereum/tests` also agree.

## Limits

- **A proof about the model is not a proof about the binary.** Charon, Aeneas, `rustc` and the
  compiler back end are trusted. The differential test is the evidence that the model behaves as the
  compiled code does.
- **`usize`.** The model is of a 64-bit target. The theorems of `usize::decode` assume it, since the
  width is a constant in the code. The others hold for a `usize` of 32 or 64 bits.
- **Which error.** `Header::decode` and `RlpRef::new` are proved to return the right error. The other
  decoders are proved to fail when they should, but not with which error. The tests of
  `crates/librlp` check those, and the differential test checks that the model returns the same.
- **Memory.** In the model an allocation never fails, and a vector has no capacity. It holds up to
  `usize::MAX` items, but a `Vec` of Rust stops at `isize::MAX` bytes. For an output between the two
  the theorems say that librlp returns, but the compiled code panics. Only a 32-bit target can get
  there, at 2 GiB.
- **Text of the errors.** Aeneas does not model formatting, so the text of a formatted message is
  empty in the model.
- **The derive macros** are not verified. The theorems are about the code that they generate for the
  five types above.
- **Not translated:** `decode_list_with`, `RlpBuf::list`, `RlpRef::items` and the `Debug`
  implementations. The first two take a closure, and the third collects borrowed items.
- **Translated, without theorems:** `RlpEncode` and `RlpDecode` of `Cow`, `Box` and `Arc`, which
  call those of the type inside; `RlpBuf::len`, `RlpBuf::is_empty` and `RlpBuf::default`;
  `RlpRef::is_list`, `RlpRef::is_bytes`, `RlpRef::payload` and `RlpRef::iter`; `Display` of the
  errors; and the derived `Clone`, `Copy`, `PartialEq` and `Eq`. `DiffTest.lean` does not run the
  model of any of them: see [what the differential test leaves out](#differential-test).
  `RlpBuf::with_capacity` only has the theorem of `new`, which calls it with 0.
- **Not in the model:** the implementation of `std::error::Error` for `RlpError`, behind `std`,
  which `make extract` leaves out. With `ruint`, `alloy`'s `U64`, `U128` and `U256` use the codec of
  `ruint`, so the codec of `alloy` that replaces it without `ruint` is not in the model.
- **The types behind features** are modelled by what librlp reads of them. `Bytes`, `BytesMut` and
  `SmallVec` are their bytes, as a `Vec<u8>`: how they share them or keep them inline is left out.
  An `ArrayVec` is its items, and a `U256` its four limbs.

## What is trusted

- Lean's kernel, its three standard axioms, and the builds of Mathlib that `lake exe cache get`
  downloads
- Charon and Aeneas, with the Lean library that models `core` and `alloc`
- EthLib as the specification, and the definitions listed above
- The models of 4 types and 29 functions of `core` and `alloc` that Aeneas does not have, such as
  `String::from_utf8`, `Vec::clear`, `Vec::reserve`, `Iterator::position` and `Ipv4Addr::octets`.
  They are definitions and not axioms, in `scripts/complete_externals.py` and
  `lean/Librlp/StdModel.lean`. `usize::to_be_bytes`, which Aeneas leaves out, is in the second file
  too. So are `byte`, `u8` and `byteArray`, the conversions of bytes that `Spec.lean` and the
  theorems use
- The models of `ruint::Uint` and of the 4 functions of `ruint` that librlp calls: `ZERO`,
  `as_limbs`, `byte_len` and `try_from_be_slice`. They are definitions in the same two files
- The models of the 6 functions of `alloy-primitives` that librlp calls: `new` and `as_slice` of
  `FixedBytes`, and `new` and `deref` of `Address` and `Bloom`. Charon translates the three types
  as `[u8; N]`, so the models pass the array on. They are in `scripts/complete_externals.py`
- The models of 5 types and 30 functions of `bytes`, `smallvec`, `arrayvec` and
  `ethereum-types` that librlp uses, at the versions of `Cargo.lock`: `as_ref` and `From` of `Bytes`
  and `BytesMut`, `as_slice` and `from_slice` of `SmallVec`, `new`, `try_extend_from_slice` and
  `as_slice` of `ArrayVec`, `to_big_endian`, `zero` and `from_big_endian` of `U256`, and `from` and
  `as_bytes` of the 9 hash types, which Charon translates as `[u8; N]`. They are definitions in the
  same two files. `scripts/complete_externals.py` makes the model of each type reducible, as Aeneas
  makes the type aliases that it translates
- The two changes that `scripts/patch_funs.py` makes to the output of Aeneas, which Lean does not
  accept as it is. One writes some names in full. The other replaces an implementation that refers
  to itself, and the theorems of `lean/Librlp/Proofs/Model.lean` prove that this does not change the
  result

## Running it

Lean comes with [elan](https://github.com/leanprover/elan), and `lean/lean-toolchain` has its
version. The first time, get the dependencies:

```sh
cd lean && lake exe cache get
```

Then, in this directory:

| Command | What it does |
|---|---|
| `make proofs` | Builds the proofs, checks every compiled module again with `leanchecker`, and checks the list of theorems and their axioms |
| `make difftest` | Runs librlp, its Lean model and EthLib on the same inputs. It needs Rust |
| `make test-scripts` | Tests the check of the axioms. It only needs Python |
| `make extract` | Translates the Rust code again. It needs Charon and Aeneas, which can be given as `CHARON=…` and `AENEAS=…` |

| Tool | Version |
|---|---|
| Lean | 4.37.0 |
| Charon | 0.1.343, `bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9` |
| Aeneas | `5a1b6eb7abc81e3ec82724c23a4b027d5b7c0a91` |
| EthLib | `2c11494f57d605d7ddc25a3675cee10f4a921e63` |

This Aeneas asks for Lean 4.37.1. Its Lean library builds unchanged with 4.37.0, which EthLib and
its Mathlib use, so that is the version here.

### After a change to the Rust code

The model is committed, so the proofs do not see a change to `crates/`. Run `make extract` and then
`make proofs`. CI does not translate the code: it runs `make difftest`, which fails if the model and
the new code behave differently on its inputs. A change with the same behavior passes, and leaves
the model out of date.

After adding or removing a theorem, write the list again and review the difference:

```sh
python3 -I scripts/check_axioms.py --list lean/Librlp/Proofs > lean/Axioms.lean
```

## The checks, and what they catch

**The theorems.** `make proofs` fails if a theorem of `lean/Librlp/Proofs`, or of a folder inside
it, is not in `lean/Axioms.lean` or the other way around, if one appears twice, if Lean reports
another theorem than the one listed, or if one uses another axiom. `scripts/check_axioms.py` also
rejects what could hide a theorem from that list or avoid the kernel, such as `private theorem`,
`run_cmd`, `Lean.addDecl` or `debug.skipKernelTC`, in those files and in `Spec.lean` and
`StdModel.lean`. It does not read `lean/Librlp/Code/`. `scripts/test_check_axioms.py` holds an
example of each fault. Lean reports no axioms for a false theorem that was added without the kernel,
so `leanchecker` reads the compiled modules and gives every declaration to the kernel again. It
rejects such a theorem.

**Bugs planted in the model.** Each was made alone in a copy of `lean/Librlp/Code/Funs.lean`. The
model still compiled, and the proofs failed:

- 55 accepted in the long form, a prefix accepted before a byte below `0x80`, and a limit of 2 GiB
- the short form written for 56 bytes
- a leading zero accepted in an integer
- the bytes left in a list ignored
- a final `0x80` read as an absent field in `OptionalTrailing`
- the headers of nested lists not counted in `RlpBuf`

**Bugs planted in librlp.** Each was made alone in a copy of `crates/librlp`, and the differential
test reported mismatches, where it reports none without the bug:

- 55 accepted in the long form, and a prefix accepted before the byte `0x7f`
- a leading zero accepted in an integer of up to two bytes
- the short form written for 56 bytes by `Header::encode_to`
- the headers of nested lists not counted in `RlpBuf`

## Differential test

`difftest/` sends each input to librlp, to the compiled Lean model and to EthLib, and compares the
values, the bytes left and the encodings. A call that fails must fail in all three. librlp and the
model must also return the same error, and so must EthLib for headers. The inputs are:

| Inputs | Comparisons |
|---|---|
| every input of up to 2 bytes, for every type, a header and an `RlpRef` | 4,408,131 |
| random values of every type, and changes to their encodings | 416,000 |
| every string of 3 or 4 bytes that sit next to a limit of the format | 336,000 |
| random trees of items, and changes to their encodings | 96,000 |
| headers alone, with lengths up to 2⁶⁴ − 1 | 81,040 |
| each way to write the lengths 0 to 2, 54 to 57, 254 to 257 and 1024, with a payload that is right or off by one, for every type, a header and an `RlpRef` | 99,294 |
| the same for 65535 and 65536, but only for a header, a `String` and an `RlpRef` | 554 |
| programs of calls to `RlpBuf`, with the lists closed or not | 26,845 |
| the vectors of `ethereum/tests`, for every type | 7,638 |
| values that no encoding decodes to, such as `Some(0)` before a present field | 60 |

That is 5,471,562 comparisons, on more than 450,000 distinct inputs, without a mismatch.

The types are all those above, `Uint` with 0, 12, 256 and 512 bits, `Address`, `B256`, `B512` and
`Bloom` of `alloy`, the hash types and `U256` of `ethereum-types`, `Ipv4Addr`, `Ipv6Addr` and
`IpAddr`, `Bytes`, `BytesMut`, `SmallVec<[u8; 8]>`, and `ArrayVec<u8, N>` for `N` of 0, 4 and 56.
`a_wrong_answer_is_a_mismatch` changes the answer of each side, and checks that the test reports it.

What it leaves out:

- **`RlpIter::next` and `RlpRef::decode`** have theorems, but `DiffTest.lean` does not run their
  models. The Rust side only checks that `RlpRef::items` and `RlpRef::iter` give as many items as
  `item_count` says.
- **`RlpRef::is_list`, `is_bytes`, `payload` and `iter`** have no theorems, and `DiffTest.lean`
  does not run their models: it reads the fields `list` and `payload` of the model. The Rust side
  compares what `is_list` and `payload` give with those fields, and checks that `is_bytes` is the
  opposite of `is_list`.
- **`RlpBuf::len`, `is_empty` and `default`** have no theorems, and no side calls them. The
  tests of `crates/librlp` do.
- **`Cow`, `Box` and `Arc`**, which have no theorems either.
- **Payloads of 1024 bytes with many items.** The model of a slice is slow, and takes too long on
  lists of a thousand items. At that length the payload is always one byte string that fills it, and
  the others are not compared at all.
- **The model around 64 KiB.** It only runs `Header::decode`, on the 4 canonical headers, with the
  whole payload and with one byte less. EthLib runs on every header and `String`, and on an `RlpRef`
  if its payload is one byte string that fills it.

## Files

```
Makefile
lean/
  Librlp/Code/          the translation of crates/librlp, as `make extract` writes it
  Librlp/StdModel.lean  models of functions of core and alloc
  Librlp/Spec.lean      the RLP form of each type, in EthLib
  Librlp/Proofs/        the proofs
  Axioms.lean           every theorem, with its axioms
  DiffTest.lean         the executable for the differential test
scripts/                changes to the output of Aeneas, and the check of the axioms
difftest/               the differential test
```
