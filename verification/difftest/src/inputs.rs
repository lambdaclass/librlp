//! Inputs: random values, RLP with chosen faults, and items.

/// SplitMix64, so that every run has the same inputs.
pub struct Rng(pub u64);

impl Rng {
    pub fn draw(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.draw() % n as u64) as usize
    }

    /// A byte, half of the time one that is special somewhere in RLP.
    pub fn byte(&mut self) -> u8 {
        if self.below(2) == 0 {
            SPECIAL[self.below(SPECIAL.len())]
        } else {
            self.draw() as u8
        }
    }

    pub fn bytes(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| self.byte()).collect()
    }

    /// A length, half of the time one where the header or the way to write a list changes: at 56
    /// and 256 bytes, and at 1024 for lists that are written through a slice.
    pub fn length(&mut self) -> usize {
        const EDGES: [usize; 13] = [0, 1, 2, 54, 55, 56, 57, 254, 255, 256, 257, 1015, 1024];
        if self.below(2) == 0 {
            EDGES[self.below(EDGES.len())] + self.below(3)
        } else {
            self.below(70)
        }
    }
}

/// The bytes on both sides of every range of the first byte, and some small ones.
pub const SPECIAL: [u8; 20] = [
    0x00, 0x01, 0x02, 0x37, 0x38, 0x7E, 0x7F, 0x80, 0x81, 0x82, 0xB7, 0xB8, 0xB9, 0xBF, 0xC0, 0xC1,
    0xF7, 0xF8, 0xF9, 0xFF,
];

/// A few changes to an encoding, most of which make it invalid.
pub fn mutations(encoding: &[u8], rng: &mut Rng) -> Vec<Vec<u8>> {
    let mut all = vec![encoding.to_vec()];
    // Bytes after the item, and an item that ends early.
    all.push([encoding, &[rng.byte()]].concat());
    all.push(encoding[..rng.below(encoding.len())].to_vec());
    // Another byte somewhere, and another first byte.
    let mut other = encoding.to_vec();
    other[rng.below(encoding.len())] = rng.byte();
    all.push(other);
    let mut other = encoding.to_vec();
    other[0] = other[0].wrapping_add([1, 2, 8, 0x40, 0xFF][rng.below(5)]);
    all.push(other);
    // A byte removed or added.
    let mut other = encoding.to_vec();
    other.remove(rng.below(encoding.len()));
    all.push(other);
    let mut other = encoding.to_vec();
    other.insert(rng.below(encoding.len() + 1), rng.byte());
    all.push(other);
    // In a list of one item.
    all.push([&header(0xC0, encoding.len(), 0)[..], encoding].concat());
    all
}

/// The header of `len` bytes, with `zeros` leading zeros in the length. With 0 it is the canonical
/// one.
pub fn header(offset: u8, len: usize, zeros: usize) -> Vec<u8> {
    if len < 56 && zeros == 0 {
        return vec![offset + len as u8];
    }
    long_header(offset, len, zeros)
}

/// A header in the long form, whatever the length.
pub fn long_header(offset: u8, len: usize, zeros: usize) -> Vec<u8> {
    let be = len.to_be_bytes();
    let digits = &be[be.iter().position(|b| *b != 0).unwrap_or(be.len() - 1)..];
    let size = digits.len() + zeros;
    [&[offset + 55 + size as u8][..], &vec![0; zeros], digits].concat()
}

/// The encoding of a byte string that takes `len` bytes, or `len` bytes if none does.
pub fn one_string(len: usize) -> Vec<u8> {
    let sizes = 1..=len.min(9);
    let encoded = sizes.map(|k| [header(0x80, len - k, 0), vec![0xFE; len - k]].concat());
    encoded
        .into_iter()
        .find(|e| e.len() == len)
        .unwrap_or(vec![0xFE; len])
}

/// The encoding of a random tree of items.
pub fn item(rng: &mut Rng, depth: usize) -> Vec<u8> {
    if depth == 0 || rng.below(2) == 0 {
        let len = if rng.below(8) == 0 {
            rng.length()
        } else {
            rng.below(5)
        };
        let bytes = rng.bytes(len);
        return match bytes[..] {
            [b] if b < 0x80 => bytes,
            _ => [header(0x80, len, 0), bytes].concat(),
        };
    }
    let payload: Vec<u8> = (0..rng.below(5))
        .flat_map(|_| item(rng, depth - 1))
        .collect();
    [header(0xC0, payload.len(), 0), payload].concat()
}
