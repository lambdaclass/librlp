# Verification

What librlp guarantees, which tests hold it, and which wrong implementations they catch.

The source is Appendix B of the Yellow Paper, Shanghai version, in
[`Paper.tex` at `efc5f9a`](https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex).
It defines only the encoding, so a decoder must accept exactly the outputs of the encoder.
EthLib proves this for an executable specification, in
[`Serialization/Rlp` at `762332b`](https://github.com/ethereum/EthLib/tree/762332b7c3775b69d6207a2823232f6b5464044e/EthLib/Serialization/Rlp),
and the order of checks here follows its `readHead`.

## Guarantees

Each bug in the last column was planted alone, and the tests of its row failed. Tests without a
path are in the module that they check.

| Guarantee | Held by | Bugs that it catches |
|---|---|---|
| A single byte below `0x80` has no prefix, for every decoder and for `RlpRef` | `reject_prefixed_single_low_byte`, `ref_rejects_prefixed_single_low_byte`, `tests/canonical.rs`, `tests/ethereum_tests.rs` | the check removed from `Header::decode` |
| A length is minimal: no leading zero, and at least 56 in the long form | `every_length_form_matches_the_reference`, `invalid_vectors_are_rejected_for_their_fault` | leading zeros accepted; 55 accepted in the long form |
| An item reads only the bytes of its list | `tests/containment.rs`, with a probe that records the bytes it is given | items read from the whole input, with the length checked afterwards |
| A list holds exactly its items | `a_list_must_hold_exactly_its_fields`, `typed_decoders_accept_exactly_what_they_encode` | bytes left in the list ignored |
| Whole-message decoding ends with the item | `decode_exact_rejects_trailing_bytes`, `ref_new_exact_rejects_trailing_bytes`, `ref_decode_must_consume_the_item` | trailing bytes ignored, in each of the three |
| An integer has no leading zero and fits its type | `uint_boundaries`, `reject_leading_zero`, `tests/transactions.rs` | leading zeros accepted; the same for `ruint`; one byte too many accepted, for the built-in integers |
| Whatever a type decodes, it encodes to the same bytes, and it decodes whatever it encodes | `typed_decoders_accept_exactly_what_they_encode`, `decode_list_accepts_exactly_what_encode_list_writes`, the `canonical`, `rlpref` and `differential` fuzz targets | the prefixed single byte; a final `0x80` read as `None` in a trailing struct |
| Every encoding path writes the same bytes, and `encoded_length` of them | `encode_all_ways` in `tests/common`, `ruint_long_form`, `integers_encode_alike_on_every_path` | the short form for a `ruint` integer over 55 bytes |
| `ruint` widths that are not whole bytes work | `ruint_partial_byte_width` | the width rounded down |
| Headers of nested lists count towards the lists around them, in order | `nested_lists_across_the_long_form_boundary`, `sibling_lists_with_data_and_empty_sublists` | headers sorted by offset |
| Lengths never wrap | `*_overflows_panics`, `header_lens_that_overflow_panic` | wrapping additions |
| An unclosed list is an error | `finish_with_an_open_list_panics`, `finish_with_an_open_outer_list_panics` | the list dropped |
| `string_header_len` is the length that `encode_to` writes | `header_lens_match_encode_to`, `string_header_len_values` | 0 for one byte |
| The derives reject types whose encoding is ambiguous | `a_required_field_cannot_follow_an_optional_one`, `discriminants_are_distinct` | either check removed |
| Each feature builds without `std` | the `no_std Check` job | |

`tests/canonical.rs` does not sample its inputs. It compares librlp with a reference codec, by
result and by fault, on every input of up to 2 bytes, on every string of up to 4 bytes from the 20
that sit on a prefix boundary, and on every way to write each length up to 300, 65535 and 65536,
with a payload that is right or off by one. It then checks that every fault was seen.

The `differential` fuzz target compares librlp with alloy-rlp, which was written independently. Both
must accept the same bytes, read the same value from them and leave the same rest.

CI runs the test suite under Miri with 64-bit and 32-bit `usize`. It also passes under Miri on a
big-endian target, `s390x`, which was checked locally and is not part of CI. Miri runs a smaller set
of inputs.

## Vectors

[`crates/librlp/tests/vectors`](../crates/librlp/tests/vectors) holds the `RLPTests` and
`ttWrongRLP` of `ethereum/tests`. Each of the 26 vectors of `invalidRLPTest` must fail for the exact
fault that its name describes. Of the 59 `ttWrongRLP` transactions, 57 are rejected: 7 are checked
for their specific fault, a leading zero in an integer, and 50 only for being rejected. The other
two, `TRANSCT_rvalue_TooShort` and `tr201506052141PYTHON`, are well-formed RLP whose signature or
chain ID is wrong.

## Deliberate differences from the Yellow Paper

- A payload over 1 GiB is rejected with `PayloadTooLarge`. RLP allows any payload below 2^64 bytes,
  and the encoder writes them.
- `RlpDecode::decode` and `RlpRef::new` leave the bytes after the item to the caller.
- `RlpRef` checks the items of a list when they are read. A value of this type does not mean that
  the whole tree is valid.

## Not covered

- **`encoded_length` and `ENCODED_LEN` of a manual `RlpEncode` implementation.** `encode_into`, and
  the `to_rlp` of a derived struct, trust them to size the buffer that `encode_unchecked` fills. A
  safe implementation whose `encoded_length` returns less than it writes causes a write out of
  bounds. So does one whose `ENCODED_LEN` is too small, even if its `encoded_length` is correct:
  when a field's type has `Some(n)`, the derive macro uses `n` directly and never calls
  `encoded_length`, so the `to_rlp` and `encode_into` of the derived struct write out of bounds.
- **`Some` of an empty value.** `Some(0u64)`, `Some(false)` and `Some(vec![])` encode as `None`
  does, and decode as `None`. In a trailing struct this happens only before a later field that is
  present. EthLib rules this out in the type of the codec, with `NeverEmpty`.
- **Attributes in the wrong place.** `#[rlp(skip)]` on a field of an enum variant or of a wrapper,
  and `#[rlp(trailing)]` on an enum or a wrapper, are ignored without an error.
- **Lengths near the limit.** No test holds a payload of 1 GiB. The limit is tested on the header.
- **A shared misreading.** The reference codec and librlp were written from the same text. The
  vectors and the comparison with alloy-rlp do not depend on it, but alloy-rlp is compared only on
  integers, `bool`, byte strings and lists of integers, not on derived types.
- **Proofs.** No theorem covers this code. The proofs of EthLib are about its own specification.
