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
