# Technical design

## Trait design

### RlpEncode -- infallible encoding

```rust
pub trait RlpEncode {
    fn encode_into(&self, buf: &mut Vec<u8>);
    fn to_rlp(&self) -> Vec<u8>;  // default impl
}
```

**Rationale: encoding is infallible.** By the time a Rust value exists, it is always valid RLP input. `encode_into` writes directly into a caller-provided buffer, avoiding per-field allocations.

`to_rlp` provides a convenience wrapper that allocates a new buffer.

### RlpDecode -- fallible decoding

```rust
pub trait RlpDecode: Sized {
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError>;
}
```

**Rationale: decoding is fallible.** Untrusted input can violate any constraint: wrong length, invalid prefix, truncated data. Every decode returns `Result`.

`decode` takes `&mut &[u8]` -- it advances the slice past consumed bytes. This enables sequential field decoding without manual offset tracking.

## RLP encoding rules

### Single values

| Value | Encoding |
|-------|----------|
| Single byte 0x00..0x7f | Byte itself |
| String 0-55 bytes | `(0x80 + len)` ++ data |
| String >55 bytes | `(0xb7 + len_of_len)` ++ len_bytes ++ data |
| List, payload 0-55 bytes | `(0xc0 + payload_len)` ++ payload |
| List, payload >55 bytes | `(0xf7 + len_of_len)` ++ len_bytes ++ payload |

### Integer encoding

Integers are encoded as big-endian with leading zeros stripped:
- `0` → `0x80` (empty string)
- `1` → `0x01` (single byte)
- `127` → `0x7f` (single byte)
- `128` → `0x81 0x80` (short string, 1 byte)
- `1024` → `0x82 0x04 0x00` (short string, 2 bytes)

### Struct encoding

Structs are encoded as RLP lists. Each field is encoded in declaration order, and the results are concatenated as the list payload:

```
struct { a: u64, b: Vec<u8>, c: bool }
  → list( encode(a) ++ encode(b) ++ encode(c) )
```

## Encoding strategy: backpatching

librlp uses a single-pass backpatching strategy for list encoding:

```
1. Reserve space for the list header (max 9 bytes for header)
2. Encode each field sequentially into the buffer
3. Compute actual payload length
4. Write the correct header into reserved space
5. Shift payload if header was shorter than reserved space
```

This avoids the two-pass approach (first compute total length, then encode) used by alloy-rlp. The tradeoff is a potential `memmove` for the shift, but in practice the shift is rare (only when the header is shorter than the max reservation, which is most items).

### Comparison with alloy-rlp's two-pass approach

| Aspect | librlp (backpatch) | alloy-rlp (two-pass) |
|--------|-------------------|---------------------|
| Passes over data | 1 | 2 (length + encode) |
| Extra trait method | None | `length()` on every type |
| Derive complexity | Simpler | Must derive `length()` too |
| Memory overhead | Max 9 bytes wasted per list | None |

## Lazy decoding with RlpRef

`RlpRef` provides zero-copy lazy access to RLP-encoded data:

```rust
let r = RlpRef::new(bytes)?;     // parse outer header only
let field = r.get(3)?;            // skip to 4th field (header-only)
let value: u64 = field.decode()?; // decode only this field
```

### How it works

1. `RlpRef::new()` reads the outer list header, stores a reference to the payload slice.
2. `get(n)` iterates through n item headers (reading type + length, skipping payload bytes), then returns an `RlpRef` pointing at the nth item.
3. `decode()` reads the actual payload bytes and deserializes.

Cost of accessing field N: O(N) header reads (a few bytes each), regardless of payload sizes.

## Error handling

### RlpError

A flat enum with descriptive variants:

| Variant | Cause |
|---------|-------|
| `InputTooShort` | The input, or the list around the item, ends before the item does |
| `LeadingZero` | A length or an integer starts with a zero byte |
| `NonCanonicalSize` | A length below 56 is written in the long form |
| `NonCanonicalSingleByte` | A byte below `0x80` has a prefix |
| `Overflow` | An integer does not fit its type |
| `UnexpectedList`, `UnexpectedString` | The item is of the other kind |
| `ListLengthMismatch` | A list holds more bytes than its items take |
| `TrailingBytes` | Bytes follow the item, in `decode_exact`, `RlpRef::new_exact` or `RlpRef::decode` |
| `PayloadTooLarge` | A payload is over the 1 GiB limit of the library |
| `IndexOutOfBounds` | `RlpRef::get` past the last item |
| `Custom` | Any other mismatch with the type, such as a wrong length for `[u8; N]` |

### Where each rule is checked

| Rule | Checked by | So it holds for |
|------|------------|-----------------|
| The framing of one item, and that its payload is present | `Header::decode` | every decoder and `RlpRef` |
| No item reads past the end of its list, and nothing is left in it | `decode_list_payload`, then `check_list_consumed` | tuples, derived structs and enums |
| | `decode_list_payload`, then a loop until nothing is left | `decode_list` |
| | `decode_list_with`, which is made of the first two | decoders written by hand |
| No bytes follow the item | `decode_exact` | whole messages, and `RlpRef::decode` |

`RlpDecode::decode` reads from a stream, so it leaves the bytes after the item to the caller.

## Comparison with other RLP libraries

| Aspect | librlp | alloy-rlp | parity-rlp | ethrex-rlp |
|--------|--------|-----------|------------|------------|
| Encoding strategy | Backpatch | Two-pass | Stream | BufMut |
| Derive macros | Yes | Yes | No | No |
| Lazy decoding | RlpRef | No | Rlp (eager) | No |
| no_std | Yes | Yes | No | No |
| Zero dependencies | Yes (core) | Yes (core) | No | No |
| Canonical checks | Yes | Partial | No | No |
