#![forbid(unsafe_code)]

extern crate proc_macro;

mod decode;
mod encode;
mod utils;

use proc_macro::TokenStream;
use syn::{DeriveInput, parse_macro_input};

#[proc_macro_derive(RlpEncode, attributes(rlp))]
pub fn derive_rlp_encode(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    encode::derive(&input)
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

#[proc_macro_derive(RlpDecode, attributes(rlp))]
pub fn derive_rlp_decode(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    decode::derive(&input)
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

#[cfg(test)]
mod tests {
    use syn::{DeriveInput, parse_quote};

    /// The error of both derives, which must reject an input alike.
    fn error(input: &DeriveInput) -> Option<String> {
        let encode = crate::encode::derive(input).err().map(|e| e.to_string());
        let decode = crate::decode::derive(input).err().map(|e| e.to_string());
        assert_eq!(encode, decode);
        encode
    }

    #[test]
    fn a_required_field_cannot_follow_an_optional_one() {
        let message =
            "in a #[rlp(trailing)] struct, every field after an `Option` must be an `Option`";
        let gap: DeriveInput = parse_quote! {
            #[rlp(trailing)]
            struct Gap { a: u64, b: Option<u64>, c: u64 }
        };
        assert_eq!(error(&gap).as_deref(), Some(message));
        let gap: DeriveInput = parse_quote! {
            #[rlp(trailing)]
            struct Gap(Option<u64>, u64, Option<u64>);
        };
        assert_eq!(error(&gap).as_deref(), Some(message));

        // A skipped field has no encoding, so it can be anywhere.
        let skipped: DeriveInput = parse_quote! {
            #[rlp(trailing)]
            struct Skipped { a: Option<u64>, #[rlp(skip)] b: u64, c: Option<u64> }
        };
        assert_eq!(error(&skipped), None);
        // Without `trailing`, an optional field always has an item.
        let fixed: DeriveInput = parse_quote! {
            struct Fixed { a: Option<u64>, b: u64 }
        };
        assert_eq!(error(&fixed), None);
    }

    #[test]
    fn discriminants_are_distinct() {
        let duplicate: DeriveInput = parse_quote! {
            enum Duplicate {
                #[rlp(discriminant = 1)]
                A,
                #[rlp(discriminant = 2)]
                B,
                #[rlp(discriminant = 0x1)]
                C,
            }
        };
        assert_eq!(
            error(&duplicate).as_deref(),
            Some("duplicate discriminant 1")
        );
        let distinct: DeriveInput = parse_quote! {
            enum Distinct {
                #[rlp(discriminant = 1)]
                A,
                #[rlp(discriminant = 2)]
                B,
            }
        };
        assert_eq!(error(&distinct), None);
    }

    #[test]
    fn a_variant_without_a_discriminant_is_an_error() {
        let missing: DeriveInput = parse_quote! {
            enum Missing { A }
        };
        let message = "enum variants must have #[rlp(discriminant = N)]";
        assert_eq!(error(&missing).as_deref(), Some(message));
    }
}
