use proc_macro2::TokenStream;
use quote::quote;
use syn::{Data, DeriveInput, Fields};

use crate::utils::*;

pub fn derive(input: &DeriveInput) -> syn::Result<TokenStream> {
    match &input.data {
        Data::Struct(data) => derive_struct(input, &data.fields),
        Data::Enum(data) => derive_enum(input, data),
        Data::Union(_) => Err(syn::Error::new_spanned(
            input,
            "RlpDecode cannot be derived for unions",
        )),
    }
}

fn derive_struct(input: &DeriveInput, fields: &Fields) -> syn::Result<TokenStream> {
    let container_attrs = parse_container_attrs(&input.attrs)?;
    let name = &input.ident;

    let bound: syn::Path = syn::parse_quote!(librlp::RlpDecode);
    let generics = add_trait_bounds(&input.generics, &bound);
    let (impl_generics, ty_generics, where_clause) = generics.split_for_impl();

    if container_attrs.wrapper {
        return derive_struct_wrapper(name, fields, &impl_generics, &ty_generics, where_clause);
    }

    let field_list: Vec<_> = match fields {
        Fields::Named(f) => f.named.iter().collect(),
        Fields::Unnamed(f) => f.unnamed.iter().collect(),
        Fields::Unit => vec![],
    };

    let mut decode_stmts = Vec::new();
    let mut field_names = Vec::new();

    for (i, field) in field_list.iter().enumerate() {
        let field_attrs = parse_field_attrs(&field.attrs)?;
        let fname = field_name_ident(field, i);
        field_names.push(fname.clone());

        if field_attrs.skip {
            decode_stmts.push(quote! {
                let #fname = Default::default();
            });
        } else if container_attrs.trailing && is_option_type(&field.ty) {
            decode_stmts.push(quote! {
                let #fname = if __started_len - buf.len() < __payload_length {
                    if buf.first() == Some(&0x80) {
                        *buf = &buf[1..];
                        None
                    } else {
                        Some(librlp::RlpDecode::decode(buf)?)
                    }
                } else {
                    None
                };
            });
        } else {
            decode_stmts.push(quote! {
                let #fname = librlp::RlpDecode::decode(buf)?;
            });
        }
    }

    let construct = match fields {
        Fields::Named(_) => {
            let names: Vec<_> = field_list
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    let real_name = f.ident.as_ref().unwrap();
                    let local_name = field_name_ident(f, i);
                    if real_name == &local_name {
                        quote! { #real_name }
                    } else {
                        quote! { #real_name: #local_name }
                    }
                })
                .collect();
            quote! { #name { #(#names),* } }
        }
        Fields::Unnamed(_) => {
            quote! { #name(#(#field_names),*) }
        }
        Fields::Unit => {
            quote! { #name }
        }
    };

    Ok(quote! {
        impl #impl_generics librlp::RlpDecode for #name #ty_generics #where_clause {
            #[inline]
            fn decode(buf: &mut &[u8]) -> Result<Self, librlp::RlpError> {
                let __header = librlp::Header::decode(buf)?;
                if !__header.list {
                    return Err(librlp::RlpError::UnexpectedString);
                }
                let __started_len = buf.len();
                let __payload_length = __header.payload_length;

                #(#decode_stmts)*

                let __consumed = __started_len - buf.len();
                if __consumed != __payload_length {
                    return Err(librlp::RlpError::ListLengthMismatch {
                        expected: __payload_length,
                        got: __consumed,
                    });
                }

                Ok(#construct)
            }
        }
    })
}

fn derive_struct_wrapper(
    name: &syn::Ident,
    fields: &Fields,
    impl_generics: &syn::ImplGenerics,
    ty_generics: &syn::TypeGenerics,
    where_clause: Option<&syn::WhereClause>,
) -> syn::Result<TokenStream> {
    let field_count = match fields {
        Fields::Named(f) => f.named.len(),
        Fields::Unnamed(f) => f.unnamed.len(),
        Fields::Unit => 0,
    };
    if field_count != 1 {
        return Err(syn::Error::new_spanned(
            name,
            "#[rlp(wrapper)] requires exactly one field",
        ));
    }

    let construct = match fields {
        Fields::Named(f) => {
            let ident = f.named.first().unwrap().ident.as_ref().unwrap();
            quote! { #name { #ident: inner } }
        }
        Fields::Unnamed(_) => quote! { #name(inner) },
        _ => unreachable!(),
    };

    Ok(quote! {
        impl #impl_generics librlp::RlpDecode for #name #ty_generics #where_clause {
            #[inline]
            fn decode(buf: &mut &[u8]) -> Result<Self, librlp::RlpError> {
                let inner = librlp::RlpDecode::decode(buf)?;
                Ok(#construct)
            }
        }
    })
}

fn derive_enum(input: &DeriveInput, data: &syn::DataEnum) -> syn::Result<TokenStream> {
    let name = &input.ident;

    let bound: syn::Path = syn::parse_quote!(librlp::RlpDecode);
    let generics = add_trait_bounds(&input.generics, &bound);
    let (impl_generics, ty_generics, where_clause) = generics.split_for_impl();

    let mut match_arms = Vec::new();

    for variant in &data.variants {
        let variant_attrs = parse_variant_attrs(&variant.attrs)?;
        let disc = variant_attrs.discriminant;
        let variant_ident = &variant.ident;

        match &variant.fields {
            Fields::Unit => {
                match_arms.push(quote! {
                    #disc => Ok(#name::#variant_ident),
                });
            }
            Fields::Named(fields) => {
                let decode_fields: Vec<_> = fields
                    .named
                    .iter()
                    .map(|f| {
                        let fname = f.ident.as_ref().unwrap();
                        quote! { #fname: librlp::RlpDecode::decode(buf)? }
                    })
                    .collect();

                match_arms.push(quote! {
                    #disc => Ok(#name::#variant_ident { #(#decode_fields),* }),
                });
            }
            Fields::Unnamed(fields) => {
                let decode_fields: Vec<_> = (0..fields.unnamed.len())
                    .map(|_| quote! { librlp::RlpDecode::decode(buf)? })
                    .collect();

                match_arms.push(quote! {
                    #disc => Ok(#name::#variant_ident(#(#decode_fields),*)),
                });
            }
        }
    }

    Ok(quote! {
        impl #impl_generics librlp::RlpDecode for #name #ty_generics #where_clause {
            #[inline]
            fn decode(buf: &mut &[u8]) -> Result<Self, librlp::RlpError> {
                let __header = librlp::Header::decode(buf)?;
                if !__header.list {
                    return Err(librlp::RlpError::UnexpectedString);
                }
                let __started_len = buf.len();
                let __payload_length = __header.payload_length;

                let __discriminant: u64 = librlp::RlpDecode::decode(buf)?;

                let __result = match __discriminant {
                    #(#match_arms)*
                    other => Err(librlp::RlpError::Custom({
                        extern crate alloc;
                        alloc::format!("unknown discriminant: {}", other)
                    })),
                }?;

                let __consumed = __started_len - buf.len();
                if __consumed != __payload_length {
                    return Err(librlp::RlpError::ListLengthMismatch {
                        expected: __payload_length,
                        got: __consumed,
                    });
                }

                Ok(__result)
            }
        }
    })
}
