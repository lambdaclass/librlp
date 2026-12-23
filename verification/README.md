# Verification: librlp and EthLib

Lean 4 proofs that librlp encodes and decodes what the RLP specification of
[EthLib](https://github.com/ethereum/EthLib) says, and a differential test that runs both on the
same inputs.

[Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate the Rust code of
`crates/librlp` to Lean. The theorems are about that translation, which is in
`lean/Librlp/Code/`. EthLib defines the encoding as Appendix B of the Yellow Paper does, and proves
that its decoder accepts exactly the outputs of its encoder.

There are 505 theorems, counting the helper lemmas. All of them are in `lean/Axioms.lean`, and use no
axioms but the three standard ones of Lean (`propext`, `Classical.choice` and `Quot.sound`): no
`sorry`, and no `native_decide`.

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
| `X.encodes` | For every value that EthLib encodes, all the ways to encode it agree with EthLib: `encode`, `encode_to_vec`, `encode_to_slice`, `to_rlp` and `encode_into` write exactly EthLib's bytes, and `encoded_length` and `ENCODED_LEN` are the number of those bytes. None of them panics if the bytes fit in a `usize` and, for `encode_to_slice`, in the slice |
| `X.decodes` | For every input, `decode` returns a value exactly if the input starts with EthLib's encoding of an item that holds that value and has a payload of at most 1 GiB. It leaves the bytes after that item. In any other case it returns an error. It never panics |
| `Decodes.decode_exact` | For every type with the property above, `decode_exact` is EthLib's typed decoder, up to 1 GiB: it accepts the same inputs, with the same values |
| `X.roundtrip` | Decoding the output of `to_rlp` gives the value back |
| `X.canonical` | Whatever `decode_exact` accepts is what `to_rlp` writes for the value. So two different inputs never decode to the same value (`decode_injective`) |

The five hold for:

- `bool`, `()`, `u8`, `u16`, `u32`, `u64`, `u128` and `usize`
- `[u8; N]` for every `N`, `Vec<u8>` and `String`
- `Option<T>` and tuples of 2 to 5 items, for any types inside that have the properties
- the types of `crates/librlp/src/verif_example.rs`, on the code that the derives generate:
  `SimpleStruct`, `TxLike`, `OptionalTrailing`, `Wrapper` and `TaggedEnum`

`&[u8]`, `str` and `&T` only have an encoder, so only the first one applies to them.

Round trips have conditions where the value can be too large or ambiguous:

- Byte strings, and structures with them, must stay under 1 GiB, which is the limit of the decoder.
- `Option<T>` round-trips if `T` never writes the empty byte string. `Some(0u64)` is written as
  `None` is, and decodes as `None` (`Option.some_zero`).
- `OptionalTrailing` round-trips unless `base_fee` is `Some(0)` and `withdrawals_root` is present,
  for the same reason (`optionalTrailing_not_lawful`).

### Lists

| Function | What the theorem says | Theorem |
|---|---|---|
| `encode_list`, `encode_list_to_rlp` | They write EthLib's list of the items | `encode_list.spec`, `encode_list_to_rlp.spec` |
| `encode_short_list` | It appends the encoding if it has at most 1024 bytes, and otherwise changes nothing and says so | `encode_short_list.spec` |
| `decode_list` | It accepts exactly the lists whose items all decode, and returns them in order. No item reads past the end of the list | `decode_list.decodes` |
| `decode_list_payload` | It returns the bytes of the list, and leaves those after it | `decode_list_payload.spec` |
| `check_list_consumed` | It accepts exactly an empty rest | `check_list_consumed.spec` |
| both ways | `decode_list` reads back what `encode_list_to_rlp` writes, and accepts nothing else | `list_roundtrip`, `list_canonicality` |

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
  one. EthLib has none for `u128`, `usize`, `()`, strings, tuples and the derived types.
- `Encodes`, `Decodes`, `DecodePost` and `ExactPost` in `lean/Librlp/Proofs/Defs.lean`
- `Enc`, which is EthLib's `encode` on a list of bytes, and `payloadSize`, `maxPayload`, `Appends`
  and `Room`
- `RoundTrips`, `IsCanonical` and `Fits` in `lean/Librlp/Proofs/RoundTrip.lean`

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
- **Memory.** In the model an allocation never fails, and a vector has no capacity.
- **Text of the errors.** Aeneas does not model formatting, so the text of a formatted message is
  empty in the model.
- **The derive macros** are not verified. The theorems are about the code that they generate for the
  five types above.
- **Not translated:** `decode_list_with`, `RlpBuf::list`, `RlpRef::items` and the `Debug`
  implementations. The first two take a closure, and the third collects borrowed items.
- **Translated, without theorems:** `RlpEncode` and `RlpDecode` of `Cow`, `Box` and `Arc`, which
  call those of the type inside, and `Display` of the errors.
- **Not in the model:** the implementations behind features, such as those of `alloy`, `ruint` and
  `bytes`.

## What is trusted

- Lean's kernel, its three standard axioms, and the builds of Mathlib that `lake exe cache get`
  downloads
- Charon and Aeneas, with the Lean library that models `core` and `alloc`
- EthLib as the specification, and the definitions listed above
- The models of 2 types and 22 functions of `core` and `alloc` that Aeneas does not have, such as
  `String::from_utf8`, `Vec::clear` and `Vec::reserve`. They are definitions and not axioms, in
  `scripts/complete_externals.py` and `lean/Librlp/StdModel.lean`. `usize::to_be_bytes`, which Aeneas
  leaves out, is in the second file too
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
| Lean | 4.35.0 |
| Charon | 0.1.315, `454586e9b770231e66d2062993e632dfc06463e2` |
| Aeneas | `5a392f4b80a4d0d05abc240eb2a7fa70622a9a35` |
| EthLib | `cdd16763847e2a6cf52f01128cc1ce618a8c516c` |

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

**The theorems.** `make proofs` fails if a theorem of `lean/Librlp/Proofs` is not in
`lean/Axioms.lean` or the other way around, if one appears twice, if Lean reports another theorem
than the one listed, or if one uses another axiom. `scripts/check_axioms.py` also rejects what could
hide a theorem from that list or avoid the kernel, such as `private theorem`, `run_cmd` or
`debug.skipKernelTC`. `scripts/test_check_axioms.py` holds an example of each fault. Lean reports no
axioms for a false theorem that was added without the kernel, so `leanchecker` reads the compiled
modules and gives every declaration to the kernel again. It rejects such a theorem.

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
| every input of up to 2 bytes, for every type, a header and an `RlpRef` | 2,631,720 |
| every string of 3 or 4 bytes that sit next to a limit of the format | 336,000 |
| random values of every type, and changes to their encodings | 243,200 |
| random trees of items, and changes to their encodings | 96,000 |
| headers alone, with lengths up to 2⁶⁴ − 1 | 81,040 |
| each way to write the lengths 0 to 2, 54 to 57, 254 to 257 and 1024, with a payload that is right or off by one | 59,280 |
| the same around 65535 and 65536 | 554 |
| programs of calls to `RlpBuf`, with the lists closed or not | 26,845 |
| the vectors of `ethereum/tests`, for every type | 4,560 |
| values that no encoding decodes to, such as `Some(0)` before a present field | 60 |

That is 3,479,259 comparisons, without a mismatch.

The types are all those above. `a_wrong_answer_is_a_mismatch` changes the answer of each side, and
checks that the test reports it. The Lean model takes seconds on a slice of 64 KiB, so on those
inputs it only runs `Header::decode`, on the canonical ones, and EthLib runs on all.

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
