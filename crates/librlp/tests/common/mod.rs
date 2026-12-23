//! A reference RLP codec written from Appendix B of the Yellow Paper, and the same operations
//! through librlp's own API.
//!
//! The reference shares no code with librlp. Its decoder follows the order of checks of
//! `EthLib/Serialization/Rlp/Decode.lean`, so the two must agree on the fault too.

#![allow(dead_code)]

use librlp::{RlpBuf, RlpEncode, RlpError, RlpRef};

/// The set `T` of Appendix B: a byte string or a list of items.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item {
    Bytes(Vec<u8>),
    List(Vec<Item>),
}

/// Why the reference decoder rejects an input.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Fault {
    InputTooShort,
    LeadingZeroInLength,
    LongFormForShortLength,
    SingleByteWithPrefix,
    TrailingBytes,
}

/// `BE(n)`: big-endian, with no leading zero byte.
pub fn be(n: u128) -> Vec<u8> {
    let bytes = n.to_be_bytes();
    let zeros = bytes.iter().take_while(|&&b| b == 0).count();
    bytes[zeros..].to_vec()
}

/// `R_b` for a byte string and `R_l` for a list.
pub fn reference_encode(item: &Item) -> Vec<u8> {
    let (offset, payload) = match item {
        Item::Bytes(x) if x.len() == 1 && x[0] < 128 => return x.clone(),
        Item::Bytes(x) => (128, x.clone()),
        Item::List(items) => (192, items.iter().flat_map(reference_encode).collect()),
    };
    let mut out = if payload.len() < 56 {
        vec![offset + payload.len() as u8]
    } else {
        let length = be(payload.len() as u128);
        [vec![offset + 55 + length.len() as u8], length].concat()
    };
    out.extend(payload);
    out
}

/// The item that `input` encodes. It accepts exactly the outputs of [`reference_encode`].
pub fn reference_decode(input: &[u8]) -> Result<Item, Fault> {
    let (item, rest) = reference_item(input)?;
    if rest.is_empty() {
        Ok(item)
    } else {
        Err(Fault::TrailingBytes)
    }
}

fn reference_item(input: &[u8]) -> Result<(Item, &[u8]), Fault> {
    let (&first, rest) = input.split_first().ok_or(Fault::InputTooShort)?;
    let (is_list, length, rest) = match first {
        0..=127 => return Ok((Item::Bytes(vec![first]), rest)),
        128..=183 => (false, u128::from(first - 128), rest),
        184..=191 => long_length(false, usize::from(first - 183), rest)?,
        192..=247 => (true, u128::from(first - 192), rest),
        248..=255 => long_length(true, usize::from(first - 247), rest)?,
    };
    if length > rest.len() as u128 {
        return Err(Fault::InputTooShort);
    }
    let (mut payload, rest) = rest.split_at(length as usize);
    if !is_list {
        if payload.len() == 1 && payload[0] < 128 {
            return Err(Fault::SingleByteWithPrefix);
        }
        return Ok((Item::Bytes(payload.to_vec()), rest));
    }
    let mut items = Vec::new();
    while !payload.is_empty() {
        let (item, after) = reference_item(payload)?;
        items.push(item);
        payload = after;
    }
    Ok((Item::List(items), rest))
}

fn long_length(is_list: bool, k: usize, rest: &[u8]) -> Result<(bool, u128, &[u8]), Fault> {
    if rest.len() < k {
        return Err(Fault::InputTooShort);
    }
    let (digits, rest) = rest.split_at(k);
    if digits[0] == 0 {
        return Err(Fault::LeadingZeroInLength);
    }
    let length = digits
        .iter()
        .fold(0, |acc, &digit| 256 * acc + u128::from(digit));
    if length < 56 {
        return Err(Fault::LongFormForShortLength);
    }
    Ok((is_list, length, rest))
}

/// The encoding of `item` by librlp.
pub fn encode(item: &Item) -> Vec<u8> {
    fn write(item: &Item, buf: &mut RlpBuf) {
        match item {
            Item::Bytes(bytes) => bytes.encode(buf),
            Item::List(items) => buf.list(|buf| items.iter().for_each(|item| write(item, buf))),
        }
    }
    let mut buf = RlpBuf::new();
    write(item, &mut buf);
    buf.finish()
}

/// The item that `input` encodes, read by librlp down to the last nested item.
pub fn decode(input: &[u8]) -> Result<Item, RlpError> {
    fn read(item: RlpRef<'_>) -> Result<Item, RlpError> {
        if item.is_list() {
            let items = item.iter()?.map(|item| read(item?));
            Ok(Item::List(items.collect::<Result<_, _>>()?))
        } else {
            Ok(Item::Bytes(item.as_bytes()?.to_vec()))
        }
    }
    // The items come before the trailing bytes, as in the reference.
    let item = read(RlpRef::new(input)?)?;
    RlpRef::new_exact(input)?;
    Ok(item)
}

/// The reference fault that a librlp error stands for.
///
/// librlp caps a payload at 1 GiB. No input here is that long, so for the reference such a
/// length is one that the input does not hold.
pub fn fault(error: &RlpError) -> Fault {
    match error {
        RlpError::InputTooShort | RlpError::PayloadTooLarge { .. } | RlpError::Overflow => {
            Fault::InputTooShort
        }
        RlpError::LeadingZero => Fault::LeadingZeroInLength,
        RlpError::NonCanonicalSize => Fault::LongFormForShortLength,
        RlpError::NonCanonicalSingleByte => Fault::SingleByteWithPrefix,
        RlpError::TrailingBytes { .. } => Fault::TrailingBytes,
        other => panic!("not a framing error: {other}"),
    }
}

/// The encoding of `value`, checked to be the same through every encoding entry point.
pub fn encode_all_ways<T: RlpEncode + ?Sized>(value: &T) -> Vec<u8> {
    let encoded = value.to_rlp();
    assert_eq!(value.encoded_length(), encoded.len(), "encoded_length");

    let mut buf = RlpBuf::new();
    value.encode(&mut buf);
    assert_eq!(buf.finish(), encoded, "encode");

    let mut out = vec![0xEE];
    value.encode_to_vec(&mut out);
    assert_eq!(out[1..], encoded, "encode_to_vec");

    value.encode_into(&mut out);
    assert_eq!(out, encoded, "encode_into");

    // One spare byte: a write past `encoded_length()` would change it.
    let mut out = vec![0xEE; encoded.len() + 1];
    // SAFETY: `out` holds more than `encoded_length()` bytes, as checked above.
    let written = unsafe { value.encode_unchecked(out.as_mut_ptr()) };
    assert_eq!(written, encoded.len(), "encode_unchecked length");
    assert_eq!(out.pop(), Some(0xEE), "encode_unchecked wrote too much");
    assert_eq!(out, encoded, "encode_unchecked");
    encoded
}

/// Bytes that sit on the boundaries of the prefix ranges.
pub const BOUNDARY_BYTES: [u8; 20] = [
    0x00, 0x01, 0x37, 0x38, 0x7F, 0x80, 0x81, 0x82, 0xB7, 0xB8, 0xB9, 0xBF, 0xC0, 0xC1, 0xC2, 0xC3,
    0xF7, 0xF8, 0xF9, 0xFF,
];

/// Calls `check` on every string of up to 4 boundary bytes. Miri is slow, so it gets strings of
/// up to 3 bytes over the bytes that still reach every typed decoder.
pub fn for_each_boundary_string(check: &mut impl FnMut(&[u8])) {
    if cfg!(miri) {
        for_each_string(&[0x00, 0x01, 0x80, 0x81, 0xC1, 0xC2, 0xFF], 3, check);
    } else {
        for_each_string(&BOUNDARY_BYTES, 4, check);
    }
}

/// Calls `check` on every string over `alphabet` of up to `max_len` bytes.
pub fn for_each_string(alphabet: &[u8], max_len: usize, check: &mut impl FnMut(&[u8])) {
    fn extend(alphabet: &[u8], left: usize, input: &mut Vec<u8>, check: &mut impl FnMut(&[u8])) {
        check(input);
        if left > 0 {
            for &byte in alphabet {
                input.push(byte);
                extend(alphabet, left - 1, input, check);
                input.pop();
            }
        }
    }
    extend(alphabet, max_len, &mut Vec::new(), check);
}
