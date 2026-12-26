//! The types that are compared, under the names of the table `types` in `DiffTest.lean`.

use librlp::verif_example::{OptionalTrailing, SimpleStruct, TaggedEnum, TxLike, Wrapper};
use librlp::{
    RlpBuf, RlpDecode, RlpEncode, RlpError, decode_exact, decode_list, encode_list,
    encode_list_to_rlp,
};

use crate::inputs::Rng;
use crate::{Request, error, hex, result};

/// A type, by the name it has in Lean.
pub struct Ty {
    pub name: &'static str,
    request: fn(&str, &[u8]) -> Request,
    sample: fn(&mut Rng) -> Vec<u8>,
}

impl Ty {
    /// `t`: `decode_exact`, `decode` and the encoding of the value, for some input.
    pub fn request(&self, input: &[u8]) -> Request {
        (self.request)(self.name, input)
    }

    /// The encoding of a random value.
    pub fn sample(&self, rng: &mut Rng) -> Vec<u8> {
        (self.sample)(rng)
    }
}

/// How to print a value, encode it in every way and make a random one.
trait Case: RlpDecode {
    fn show(&self) -> String;
    fn encoding(&self) -> Vec<u8>;
    fn random(rng: &mut Rng) -> Self;
}

/// The six methods of [`RlpEncode`] and `ENCODED_LEN`, which must agree.
pub fn all_ways<T: RlpEncode + ?Sized>(x: &T) -> Vec<u8> {
    const BEFORE: [u8; 3] = [0x5A, 0xA5, 0x00];
    let bytes = x.to_rlp();
    let mut buf = RlpBuf::new();
    x.encode(&mut buf);
    assert_eq!(buf.finish(), bytes, "encode");
    let mut out = BEFORE.to_vec();
    x.encode_to_vec(&mut out);
    assert_eq!(out, [&BEFORE, &bytes[..]].concat(), "encode_to_vec");
    let mut out = [&vec![0xEE; bytes.len()][..], &BEFORE].concat();
    assert_eq!(x.encode_to_slice(&mut out), bytes.len(), "encode_to_slice");
    assert_eq!(out, [&bytes[..], &BEFORE].concat(), "encode_to_slice");
    let mut out = BEFORE.to_vec();
    x.encode_into(&mut out);
    assert_eq!(out, bytes, "encode_into");
    assert_eq!(x.encoded_length(), bytes.len(), "encoded_length");
    bytes
}

fn standard<T: RlpEncode>(x: &T) -> Vec<u8> {
    let bytes = all_ways(x);
    assert!(
        T::ENCODED_LEN.is_none_or(|n| n == bytes.len()),
        "ENCODED_LEN"
    );
    bytes
}

fn request<T: Case>(name: &str, input: &[u8]) -> Request {
    let exact = decode_exact::<T>(input);
    let mut rest = input;
    let prefix = T::decode(&mut rest);
    let encoding = prefix.as_ref().map_or("-".into(), |x| hex(&x.encoding()));
    // EthLib has other errors than librlp, so only that it rejects is compared.
    let spec_exact = exact
        .as_ref()
        .map_or("Err".into(), |x| format!("Ok({})", x.show()));
    let (model_prefix, spec_prefix) = match &prefix {
        Ok(x) => {
            let shown = format!("Ok({}) {}", x.show(), rest.len());
            (shown.clone(), shown)
        }
        Err(e) => (format!("Err({})", error(e)), "Err".into()),
    };
    Request {
        line: format!("t {name} {}", hex(input)),
        model: vec![result(exact, |x| x.show()), model_prefix, encoding.clone()],
        spec: vec![spec_exact, spec_prefix, encoding],
    }
}

fn ty<T: Case>(name: &'static str) -> Ty {
    Ty {
        name,
        request: request::<T>,
        sample: |rng| T::random(rng).encoding(),
    }
}

macro_rules! uints {
    ($($ty:ty),*) => {$(
        impl Case for $ty {
            fn show(&self) -> String {
                self.to_string()
            }
            fn encoding(&self) -> Vec<u8> {
                standard(self)
            }
            /// Every length in bits is as likely.
            fn random(rng: &mut Rng) -> Self {
                let bits = rng.below(<$ty>::BITS as usize + 1) as u32;
                let any = (u128::from(rng.draw()) << 64 | u128::from(rng.draw())) as $ty;
                any.checked_shr(<$ty>::BITS - bits).unwrap_or(0)
            }
        }
    )*};
}

uints!(u8, u16, u32, u64, u128, usize);

impl<const BITS: usize, const LIMBS: usize> Case for ruint::Uint<BITS, LIMBS> {
    fn show(&self) -> String {
        self.to_string()
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(rng: &mut Rng) -> Self {
        let mut x = Self::ZERO;
        for _ in 0..LIMBS {
            x = (x << 64) | Self::wrapping_from(rng.draw());
        }
        x >> (BITS - rng.below(BITS + 1))
    }
}

impl Case for bool {
    fn show(&self) -> String {
        self.to_string()
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(rng: &mut Rng) -> Self {
        rng.below(2) == 1
    }
}

impl Case for () {
    fn show(&self) -> String {
        "()".into()
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(_: &mut Rng) -> Self {}
}

fn bytes(b: &[u8]) -> String {
    format!("0x{}", hex(b))
}

impl<const N: usize> Case for [u8; N] {
    fn show(&self) -> String {
        bytes(self)
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(rng: &mut Rng) -> Self {
        std::array::from_fn(|_| rng.byte())
    }
}

/// The fixed-size byte strings of `alloy-primitives`, which librlp writes as `[u8; N]`.
macro_rules! alloy_fixed_case {
    ($($ty:ty),*) => {
        $(
            impl Case for $ty {
                fn show(&self) -> String {
                    bytes(self.as_slice())
                }
                fn encoding(&self) -> Vec<u8> {
                    standard(self)
                }
                fn random(rng: &mut Rng) -> Self {
                    <$ty>::new(Case::random(rng))
                }
            }
        )*
    };
}

alloy_fixed_case!(
    alloy_primitives::Address,
    alloy_primitives::B256,
    alloy_primitives::B512,
    alloy_primitives::Bloom
);

/// The fixed-size byte strings of `ethereum-types`, which librlp writes as `[u8; N]`.
macro_rules! hash_case {
    ($($ty:ty),*) => {
        $(
            impl Case for $ty {
                fn show(&self) -> String {
                    bytes(self.as_bytes())
                }
                fn encoding(&self) -> Vec<u8> {
                    standard(self)
                }
                fn random(rng: &mut Rng) -> Self {
                    Self(Case::random(rng))
                }
            }
        )*
    };
}

hash_case!(
    ethereum_types::H32,
    ethereum_types::H64,
    ethereum_types::H128,
    ethereum_types::H160,
    ethereum_types::H256,
    ethereum_types::H264,
    ethereum_types::H512,
    ethereum_types::H520,
    ethereum_types::Bloom
);

impl Case for ethereum_types::U256 {
    fn show(&self) -> String {
        self.to_string()
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    /// Every length in bits is as likely.
    fn random(rng: &mut Rng) -> Self {
        let any = Self([rng.draw(), rng.draw(), rng.draw(), rng.draw()]);
        any >> (256 - rng.below(257))
    }
}

impl Case for std::net::Ipv4Addr {
    fn show(&self) -> String {
        bytes(&self.octets())
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(rng: &mut Rng) -> Self {
        <[u8; 4]>::random(rng).into()
    }
}

impl Case for std::net::Ipv6Addr {
    fn show(&self) -> String {
        bytes(&self.octets())
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(rng: &mut Rng) -> Self {
        <[u8; 16]>::random(rng).into()
    }
}

impl Case for std::net::IpAddr {
    fn show(&self) -> String {
        match self {
            Self::V4(a) => format!("V4({})", a.show()),
            Self::V6(a) => format!("V6({})", a.show()),
        }
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(rng: &mut Rng) -> Self {
        if rng.below(2) == 0 {
            Self::V4(Case::random(rng))
        } else {
            Self::V6(Case::random(rng))
        }
    }
}

/// Holds at most `N` bytes, so every length up to `N` is as likely.
impl<const N: usize> Case for arrayvec::ArrayVec<u8, N> {
    fn show(&self) -> String {
        bytes(self)
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(rng: &mut Rng) -> Self {
        let len = rng.below(N + 1);
        rng.bytes(len).into_iter().collect()
    }
}

impl Case for Vec<u8> {
    fn show(&self) -> String {
        bytes(self)
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(rng: &mut Rng) -> Self {
        let len = rng.length();
        rng.bytes(len)
    }
}

impl Case for bytes::Bytes {
    fn show(&self) -> String {
        bytes(self)
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(rng: &mut Rng) -> Self {
        Vec::<u8>::random(rng).into()
    }
}

impl Case for bytes::BytesMut {
    fn show(&self) -> String {
        bytes(self)
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(rng: &mut Rng) -> Self {
        Self::from(&Vec::<u8>::random(rng)[..])
    }
}

impl Case for smallvec::SmallVec<[u8; 8]> {
    fn show(&self) -> String {
        bytes(self)
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(rng: &mut Rng) -> Self {
        Self::from_vec(Vec::<u8>::random(rng))
    }
}

impl Case for String {
    fn show(&self) -> String {
        bytes(self.as_bytes())
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(rng: &mut Rng) -> Self {
        const LIMITS: [u32; 4] = [0x80, 0x800, 0x1_0000, 0x11_0000];
        let one = |rng: &mut Rng| loop {
            let limit = LIMITS[rng.below(4)];
            if let Some(c) = char::from_u32(rng.draw() as u32 % limit) {
                return c;
            }
        };
        (0..rng.below(40)).map(|_| one(rng)).collect()
    }
}

/// `&[u8]`, read as `Vec<u8>`.
struct AsSlice(Vec<u8>);

/// `str`, read as `String`.
struct AsStr(String);

/// `Vec<T>` as `encode_list` and `decode_list` do it.
struct List<T>(Vec<T>);

macro_rules! newtype {
    ($name:ident, $inner:ty, |$x:ident| $encoding:expr) => {
        impl RlpDecode for $name {
            fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
                RlpDecode::decode(buf).map(Self)
            }
        }
        impl Case for $name {
            fn show(&self) -> String {
                self.0.show()
            }
            fn encoding(&self) -> Vec<u8> {
                let $x = &self.0;
                $encoding
            }
            fn random(rng: &mut Rng) -> Self {
                Self(<$inner>::random(rng))
            }
        }
    };
}

newtype!(AsSlice, Vec<u8>, |x| standard(&&x[..]));
newtype!(AsStr, String, |x| all_ways(x.as_str()));

impl<T: RlpDecode> RlpDecode for List<T> {
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        decode_list(buf).map(Self)
    }
}

impl<T: Case + RlpEncode> Case for List<T> {
    fn show(&self) -> String {
        format!(
            "[{}]",
            self.0.iter().map(T::show).collect::<Vec<_>>().join(", ")
        )
    }
    fn encoding(&self) -> Vec<u8> {
        let bytes = encode_list_to_rlp(&self.0);
        let mut buf = RlpBuf::new();
        encode_list(&self.0, &mut buf);
        assert_eq!(buf.finish(), bytes, "encode_list");
        bytes
    }
    fn random(rng: &mut Rng) -> Self {
        Self((0..rng.below(12)).map(|_| T::random(rng)).collect())
    }
}

impl<T: Case + RlpEncode> Case for Option<T> {
    fn show(&self) -> String {
        self.as_ref()
            .map_or("None".into(), |x| format!("Some({})", x.show()))
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(rng: &mut Rng) -> Self {
        (rng.below(4) > 0).then(|| T::random(rng))
    }
}

macro_rules! tuple {
    ($($field:tt $ty:ident),+) => {
        impl<$($ty: Case + RlpEncode),+> Case for ($($ty,)+) {
            fn show(&self) -> String {
                format!("({})", [$(self.$field.show()),+].join(", "))
            }
            fn encoding(&self) -> Vec<u8> {
                standard(self)
            }
            fn random(rng: &mut Rng) -> Self {
                ($($ty::random(rng),)+)
            }
        }
    };
}

tuple!(0 A, 1 B);
tuple!(0 A, 1 B, 2 C);
tuple!(0 A, 1 B, 2 C, 3 D);
tuple!(0 A, 1 B, 2 C, 3 D, 4 E);

macro_rules! structure {
    ($name:ident, $($field:ident),+) => {
        impl Case for $name {
            fn show(&self) -> String {
                format!("({})", [$(self.$field.show()),+].join(", "))
            }
            fn encoding(&self) -> Vec<u8> {
                standard(self)
            }
            fn random(rng: &mut Rng) -> Self {
                Self { $($field: Case::random(rng)),+ }
            }
        }
    };
}

structure!(SimpleStruct, hash1, hash2, value);
structure!(TxLike, nonce, gas_limit, to, value, data, y_parity, r, s);
structure!(OptionalTrailing, number, base_fee, withdrawals_root);

impl Case for Wrapper {
    fn show(&self) -> String {
        self.0.show()
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(rng: &mut Rng) -> Self {
        Self(Case::random(rng))
    }
}

impl Case for TaggedEnum {
    fn show(&self) -> String {
        match self {
            Self::Empty => "Empty".into(),
            Self::Transfer(amount, to) => format!("Transfer({amount}, {})", to.show()),
            Self::Call { gas, data } => format!("Call({gas}, {})", data.show()),
        }
    }
    fn encoding(&self) -> Vec<u8> {
        standard(self)
    }
    fn random(rng: &mut Rng) -> Self {
        match rng.below(3) {
            0 => Self::Empty,
            1 => Self::Transfer(Case::random(rng), Case::random(rng)),
            _ => Self::Call {
                gas: Case::random(rng),
                data: Case::random(rng),
            },
        }
    }
}

pub fn all() -> Vec<Ty> {
    vec![
        ty::<bool>("bool"),
        ty::<()>("unit"),
        ty::<u8>("u8"),
        ty::<u16>("u16"),
        ty::<u32>("u32"),
        ty::<u64>("u64"),
        ty::<u128>("u128"),
        ty::<usize>("usize"),
        ty::<ruint::Uint<0, 0>>("u0"),
        ty::<ruint::Uint<12, 1>>("u12"),
        ty::<ruint::Uint<256, 4>>("u256"),
        ty::<ruint::Uint<512, 8>>("u512"),
        ty::<alloy_primitives::Address>("address"),
        ty::<alloy_primitives::B256>("b256h"),
        ty::<alloy_primitives::B512>("b512h"),
        ty::<alloy_primitives::Bloom>("bloom"),
        ty::<ethereum_types::H32>("h32"),
        ty::<ethereum_types::H64>("h64"),
        ty::<ethereum_types::H128>("h128"),
        ty::<ethereum_types::H160>("h160"),
        ty::<ethereum_types::H256>("h256"),
        ty::<ethereum_types::H264>("h264"),
        ty::<ethereum_types::H512>("h512"),
        ty::<ethereum_types::H520>("h520"),
        ty::<ethereum_types::Bloom>("eth_bloom"),
        ty::<ethereum_types::U256>("eth_u256"),
        ty::<std::net::Ipv4Addr>("ipv4"),
        ty::<std::net::Ipv6Addr>("ipv6"),
        ty::<std::net::IpAddr>("ip"),
        ty::<[u8; 0]>("b0"),
        ty::<[u8; 1]>("b1"),
        ty::<[u8; 2]>("b2"),
        ty::<[u8; 20]>("b20"),
        ty::<[u8; 32]>("b32"),
        ty::<[u8; 55]>("b55"),
        ty::<[u8; 56]>("b56"),
        ty::<[u8; 64]>("b64"),
        ty::<[u8; 256]>("b256"),
        ty::<Vec<u8>>("vec"),
        ty::<AsSlice>("slice"),
        ty::<bytes::Bytes>("bytes"),
        ty::<bytes::BytesMut>("bytes_mut"),
        ty::<smallvec::SmallVec<[u8; 8]>>("smallvec"),
        ty::<arrayvec::ArrayVec<u8, 0>>("arrayvec0"),
        ty::<arrayvec::ArrayVec<u8, 4>>("arrayvec4"),
        ty::<arrayvec::ArrayVec<u8, 56>>("arrayvec56"),
        ty::<String>("string"),
        ty::<AsStr>("str"),
        ty::<Option<u64>>("opt_u64"),
        ty::<Option<[u8; 20]>>("opt_b20"),
        ty::<Option<()>>("opt_unit"),
        ty::<Option<(u8, u8)>>("opt_pair"),
        ty::<(u64, Vec<u8>)>("pair"),
        ty::<((), (u8, bool))>("nested"),
        ty::<(u8, [u8; 1], Vec<u8>)>("triple"),
        ty::<(u16, u128, String, bool)>("tuple4"),
        ty::<(u64, u8, Vec<u8>, (), bool)>("tuple5"),
        ty::<List<u64>>("list_u64"),
        ty::<List<Vec<u8>>>("list_vec"),
        ty::<List<(u8, Vec<u8>)>>("list_pair"),
        ty::<SimpleStruct>("simple"),
        ty::<TxLike>("tx"),
        ty::<OptionalTrailing>("trailing"),
        ty::<Wrapper>("wrapper"),
        ty::<TaggedEnum>("enum"),
    ]
}

fn optional<T>(x: Option<T>, show: impl FnOnce(T) -> String) -> String {
    x.map_or("-".into(), show)
}

/// `o`: the encoding of an `Option<u64>`.
pub fn option(x: Option<u64>) -> Request {
    let line = format!("o {}", optional(x, |n| n.to_string()));
    Request::same(line, hex(&standard(&x)))
}

/// `e`: the encoding of an [`OptionalTrailing`].
pub fn trailing(x: &OptionalTrailing) -> Request {
    let fee = optional(x.base_fee, |n| n.to_string());
    let root = optional(x.withdrawals_root, |r| hex(&r));
    Request::same(format!("e {} {fee} {root}", x.number), hex(&standard(x)))
}
