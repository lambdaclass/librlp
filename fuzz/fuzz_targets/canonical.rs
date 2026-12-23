#![no_main]

use libfuzzer_sys::fuzz_target;
use librlp::{RlpDecode, RlpEncode, decode_list, encode_list_to_rlp};
use librlp_derive::{RlpDecode, RlpEncode};

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
#[rlp(trailing)]
struct Trailing {
    required: u64,
    opt1: Option<u64>,
    opt2: Option<[u8; 20]>,
    opt3: Option<bool>,
}

#[derive(Debug, PartialEq, RlpEncode, RlpDecode)]
enum Choice {
    #[rlp(discriminant = 0)]
    Unit,
    #[rlp(discriminant = 1)]
    Named { nested: (u64, Vec<u8>), last: u8 },
}

fuzz_target!(|data: &[u8]| {
    // For each type: if decode succeeds, re-encode must produce identical bytes,
    // and re-decode must succeed and match.
    macro_rules! canonical_check {
        ($ty:ty) => {{
            let mut buf = data;
            if let Ok(val) = <$ty as RlpDecode>::decode(&mut buf) {
                let consumed = data.len() - buf.len();
                let re_encoded = <$ty as RlpEncode>::to_rlp(&val);
                assert_eq!(
                    &data[..consumed],
                    re_encoded.as_slice(),
                    "canonical violation for {}",
                    stringify!($ty)
                );

                let mut buf2: &[u8] = &re_encoded;
                let val2 = <$ty as RlpDecode>::decode(&mut buf2).unwrap();
                assert_eq!(val, val2, "roundtrip mismatch for {}", stringify!($ty));
            }
        }};
    }

    canonical_check!(u8);
    canonical_check!(u16);
    canonical_check!(u32);
    canonical_check!(u64);
    canonical_check!(u128);
    canonical_check!(bool);
    canonical_check!(Vec<u8>);
    canonical_check!(String);
    canonical_check!([u8; 20]);
    canonical_check!([u8; 32]);
    canonical_check!(Option<[u8; 20]>);
    canonical_check!((u64, Vec<u8>));
    canonical_check!((Vec<u8>, (u64, bool), Vec<u8>));
    canonical_check!(Trailing);
    canonical_check!(Choice);

    let mut buf = data;
    if let Ok(items) = decode_list::<Vec<u8>>(&mut buf) {
        let consumed = data.len() - buf.len();
        assert_eq!(&data[..consumed], encode_list_to_rlp(&items));
    }
});
