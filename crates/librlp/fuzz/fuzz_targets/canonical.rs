#![no_main]

use libfuzzer_sys::fuzz_target;
use librlp::{RlpDecode, RlpEncode};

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
});
