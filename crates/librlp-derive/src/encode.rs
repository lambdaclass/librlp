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
            "RlpEncode cannot be derived for unions",
        )),
    }
}

fn derive_struct(input: &DeriveInput, fields: &Fields) -> syn::Result<TokenStream> {
    let container_attrs = parse_container_attrs(&input.attrs)?;
    let name = &input.ident;

    let bound: syn::Path = syn::parse_quote!(librlp::RlpEncode);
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

    let has_trailing = container_attrs.trailing;
    if has_trailing {
        check_trailing(&field_list)?;
    }

    // Build encode_to_vec statements, encoded_length statements, and RlpBuf encode statements.
    // For const folding: split length computation into compile-time (ENCODED_LEN) and runtime parts.
    let mut encode_vec_stmts = Vec::new();
    let mut encode_unchecked_stmts = Vec::new();
    let mut length_stmts = Vec::new();
    let mut const_length_stmts = Vec::new();
    let mut encode_buf_stmts = Vec::new();

    for (i, field) in field_list.iter().enumerate() {
        let attrs = parse_field_attrs(&field.attrs)?;
        if attrs.skip {
            continue;
        }

        let accessor = field_ident(field, i);

        if has_trailing && is_option_type(&field.ty) {
            let later_some_checks: Vec<_> = field_list[i + 1..]
                .iter()
                .enumerate()
                .filter(|(_, f)| {
                    is_option_type(&f.ty)
                        && !parse_field_attrs(&f.attrs).map(|a| a.skip).unwrap_or(false)
                })
                .map(|(_, f)| {
                    let j = field_list
                        .iter()
                        .position(|ff| std::ptr::eq(*ff, *f))
                        .unwrap();
                    let acc = field_ident(f, j);
                    quote! { #acc.is_some() }
                })
                .collect();

            // Optional fields are always dynamic — no const folding
            if later_some_checks.is_empty() {
                encode_vec_stmts.push(quote! {
                    if let Some(ref val) = #accessor {
                        librlp::RlpEncode::encode_to_vec(val, out);
                    }
                });
                encode_unchecked_stmts.push(quote! {
                    if let Some(ref val) = #accessor {
                        __pos += val.encode_unchecked(__out.add(__pos));
                    }
                });
                length_stmts.push(quote! {
                    if let Some(ref val) = #accessor {
                        __payload = librlp::encode::add_len(__payload, librlp::RlpEncode::encoded_length(val));
                    }
                });
                encode_buf_stmts.push(quote! {
                    if let Some(ref val) = #accessor {
                        librlp::RlpEncode::encode(val, buf);
                    }
                });
            } else {
                encode_vec_stmts.push(quote! {
                    if let Some(ref val) = #accessor {
                        librlp::RlpEncode::encode_to_vec(val, out);
                    } else if #(#later_some_checks)||* {
                        out.push(0x80);
                    }
                });
                let later_checks_clone = later_some_checks.clone();
                encode_unchecked_stmts.push(quote! {
                    if let Some(ref val) = #accessor {
                        __pos += val.encode_unchecked(__out.add(__pos));
                    } else if #(#later_checks_clone)||* {
                        *__out.add(__pos) = 0x80;
                        __pos += 1;
                    }
                });
                length_stmts.push(quote! {
                    if let Some(ref val) = #accessor {
                        __payload = librlp::encode::add_len(__payload, librlp::RlpEncode::encoded_length(val));
                    } else if #(#later_some_checks)||* {
                        __payload = librlp::encode::add_len(__payload, 1);
                    }
                });
                encode_buf_stmts.push(quote! {
                    if let Some(ref val) = #accessor {
                        librlp::RlpEncode::encode(val, buf);
                    } else if #(#later_some_checks)||* {
                        buf.put_u8(0x80);
                    }
                });
            }
        } else {
            let field_ty = &field.ty;

            // Const folding: if ENCODED_LEN is Some(n), add n at compile time
            const_length_stmts.push(quote! {
                __payload = librlp::encode::add_len(
                    __payload,
                    match <#field_ty as librlp::RlpEncode>::ENCODED_LEN {
                        Some(n) => n,
                        None => 0,
                    },
                );
            });

            // Dynamic: only call encoded_length() for fields without ENCODED_LEN
            length_stmts.push(quote! {
                if <#field_ty as librlp::RlpEncode>::ENCODED_LEN.is_none() {
                    __payload = librlp::encode::add_len(__payload, librlp::RlpEncode::encoded_length(&#accessor));
                }
            });

            encode_vec_stmts.push(quote! {
                librlp::RlpEncode::encode_to_vec(&#accessor, out);
            });
            encode_unchecked_stmts.push(quote! {
                __pos += librlp::RlpEncode::encode_unchecked(&#accessor, __out.add(__pos));
            });
            encode_buf_stmts.push(quote! {
                librlp::RlpEncode::encode(&#accessor, buf);
            });
        }
    }

    Ok(quote! {
        const _: () = {
            extern crate alloc;
            use alloc::vec::Vec;

            impl #impl_generics librlp::RlpEncode for #name #ty_generics #where_clause {
                const ENCODED_LEN: Option<usize> = None;

                #[inline]
                fn encode(&self, buf: &mut librlp::RlpBuf) {
                    buf.begin_list();
                    #(#encode_buf_stmts)*
                    buf.end_list();
                }

                #[inline]
                fn encoded_length(&self) -> usize {
                    let mut __payload: usize = 0;
                    #(#const_length_stmts)*
                    #(#length_stmts)*
                    librlp::encode::add_len(librlp::Header::list_header_len(__payload), __payload)
                }

                #[inline]
                fn encode_to_vec(&self, out: &mut Vec<u8>) {
                    let mut __payload: usize = 0;
                    #(#const_length_stmts)*
                    #(#length_stmts)*
                    librlp::encode::write_list_header(__payload, out);
                    #(#encode_vec_stmts)*
                }

                #[inline]
                unsafe fn encode_unchecked(&self, __out: *mut u8) -> usize {
                    let mut __payload: usize = 0;
                    #(#const_length_stmts)*
                    #(#length_stmts)*
                    let mut __pos = librlp::encode::write_list_header_unchecked(__payload, __out);
                    #(#encode_unchecked_stmts)*
                    __pos
                }

                #[inline]
                fn to_rlp(&self) -> Vec<u8> {
                    let mut __payload: usize = 0;
                    #(#const_length_stmts)*
                    #(#length_stmts)*
                    let __total = librlp::encode::add_len(librlp::Header::list_header_len(__payload), __payload);
                    let mut __out = Vec::with_capacity(__total);
                    unsafe {
                        let __written = librlp::RlpEncode::encode_unchecked(self, __out.as_mut_ptr());
                        debug_assert_eq!(__written, __total);
                        __out.set_len(__written);
                    }
                    __out
                }
            }
        };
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

    let accessor = match fields {
        Fields::Named(f) => {
            let ident = f.named.first().unwrap().ident.as_ref().unwrap();
            quote! { self.#ident }
        }
        Fields::Unnamed(_) => quote! { self.0 },
        _ => unreachable!(),
    };

    Ok(quote! {
        const _: () = {
            extern crate alloc;
            use alloc::vec::Vec;

            impl #impl_generics librlp::RlpEncode for #name #ty_generics #where_clause {
                #[inline]
                fn encode(&self, buf: &mut librlp::RlpBuf) {
                    librlp::RlpEncode::encode(&#accessor, buf);
                }

                #[inline]
                fn encoded_length(&self) -> usize {
                    librlp::RlpEncode::encoded_length(&#accessor)
                }

                #[inline]
                fn encode_to_vec(&self, out: &mut Vec<u8>) {
                    librlp::RlpEncode::encode_to_vec(&#accessor, out);
                }

                #[inline]
                unsafe fn encode_unchecked(&self, out: *mut u8) -> usize {
                    librlp::RlpEncode::encode_unchecked(&#accessor, out)
                }
            }
        };
    })
}

fn derive_enum(input: &DeriveInput, data: &syn::DataEnum) -> syn::Result<TokenStream> {
    let name = &input.ident;

    let bound: syn::Path = syn::parse_quote!(librlp::RlpEncode);
    let generics = add_trait_bounds(&input.generics, &bound);
    let (impl_generics, ty_generics, where_clause) = generics.split_for_impl();

    let mut encode_arms = Vec::new();
    let mut length_arms = Vec::new();

    for (variant, disc) in data.variants.iter().zip(parse_discriminants(data)?) {
        let variant_ident = &variant.ident;

        match &variant.fields {
            Fields::Unit => {
                encode_arms.push(quote! {
                    #name::#variant_ident => {
                        buf.begin_list();
                        librlp::RlpEncode::encode(&(#disc as u64), buf);
                        buf.end_list();
                    }
                });
                length_arms.push(quote! {
                    #name::#variant_ident => {
                        let __payload = librlp::RlpEncode::encoded_length(&(#disc as u64));
                        librlp::encode::add_len(librlp::Header::list_header_len(__payload), __payload)
                    }
                });
            }
            Fields::Named(fields) => {
                let field_names: Vec<_> = fields
                    .named
                    .iter()
                    .map(|f| f.ident.as_ref().unwrap())
                    .collect();
                let encode_fields: Vec<_> = field_names
                    .iter()
                    .map(|n| quote! { librlp::RlpEncode::encode(#n, buf); })
                    .collect();
                let length_fields: Vec<_> = field_names
                    .iter()
                    .map(|n| quote! { let __payload = librlp::encode::add_len(__payload, librlp::RlpEncode::encoded_length(#n)); })
                    .collect();

                encode_arms.push(quote! {
                    #name::#variant_ident { #(#field_names),* } => {
                        buf.begin_list();
                        librlp::RlpEncode::encode(&(#disc as u64), buf);
                        #(#encode_fields)*
                        buf.end_list();
                    }
                });
                length_arms.push(quote! {
                    #name::#variant_ident { #(#field_names),* } => {
                        let __payload = librlp::RlpEncode::encoded_length(&(#disc as u64));
                        #(#length_fields)*
                        librlp::encode::add_len(librlp::Header::list_header_len(__payload), __payload)
                    }
                });
            }
            Fields::Unnamed(fields) => {
                let field_names: Vec<_> = (0..fields.unnamed.len())
                    .map(|i| syn::Ident::new(&format!("f{i}"), proc_macro2::Span::call_site()))
                    .collect();
                let encode_fields: Vec<_> = field_names
                    .iter()
                    .map(|n| quote! { librlp::RlpEncode::encode(#n, buf); })
                    .collect();
                let length_fields: Vec<_> = field_names
                    .iter()
                    .map(|n| quote! { let __payload = librlp::encode::add_len(__payload, librlp::RlpEncode::encoded_length(#n)); })
                    .collect();

                encode_arms.push(quote! {
                    #name::#variant_ident(#(#field_names),*) => {
                        buf.begin_list();
                        librlp::RlpEncode::encode(&(#disc as u64), buf);
                        #(#encode_fields)*
                        buf.end_list();
                    }
                });
                length_arms.push(quote! {
                    #name::#variant_ident(#(#field_names),*) => {
                        let __payload = librlp::RlpEncode::encoded_length(&(#disc as u64));
                        #(#length_fields)*
                        librlp::encode::add_len(librlp::Header::list_header_len(__payload), __payload)
                    }
                });
            }
        }
    }

    Ok(quote! {
        const _: () = {
            extern crate alloc;

            impl #impl_generics librlp::RlpEncode for #name #ty_generics #where_clause {
                #[inline]
                fn encode(&self, buf: &mut librlp::RlpBuf) {
                    match self {
                        #(#encode_arms)*
                    }
                }

                #[inline]
                fn encoded_length(&self) -> usize {
                    match self {
                        #(#length_arms)*
                    }
                }
            }
        };
    })
}
