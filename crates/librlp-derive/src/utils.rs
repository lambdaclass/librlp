use syn::{Attribute, DataEnum, Field, Lit, Type, Variant};

/// Parsed `#[rlp(...)]` attributes on a struct/enum.
#[derive(Default)]
pub struct ContainerAttrs {
    pub trailing: bool,
    pub wrapper: bool,
}

/// Parsed `#[rlp(...)]` attributes on a field.
#[derive(Default)]
pub struct FieldAttrs {
    pub skip: bool,
}

pub fn parse_container_attrs(attrs: &[Attribute]) -> syn::Result<ContainerAttrs> {
    let mut result = ContainerAttrs::default();
    for attr in attrs {
        if !attr.path().is_ident("rlp") {
            continue;
        }
        attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("trailing") {
                result.trailing = true;
                Ok(())
            } else if meta.path.is_ident("wrapper") {
                result.wrapper = true;
                Ok(())
            } else {
                Err(meta.error("unknown rlp attribute"))
            }
        })?;
    }
    Ok(result)
}

pub fn parse_field_attrs(attrs: &[Attribute]) -> syn::Result<FieldAttrs> {
    let mut result = FieldAttrs::default();
    for attr in attrs {
        if !attr.path().is_ident("rlp") {
            continue;
        }
        attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("skip") {
                result.skip = true;
                Ok(())
            } else {
                Err(meta.error("unknown rlp field attribute"))
            }
        })?;
    }
    Ok(result)
}

/// Reads `#[rlp(discriminant = N)]` of every variant, in order. Each must have its own value.
///
/// Two variants with one discriminant would encode alike, and both decode as the first one.
pub fn parse_discriminants(data: &DataEnum) -> syn::Result<Vec<u64>> {
    let mut discriminants = Vec::new();
    for variant in &data.variants {
        let discriminant = parse_discriminant(variant)?;
        if discriminants.contains(&discriminant) {
            return Err(syn::Error::new_spanned(
                variant,
                format!("duplicate discriminant {discriminant}"),
            ));
        }
        discriminants.push(discriminant);
    }
    Ok(discriminants)
}

fn parse_discriminant(variant: &Variant) -> syn::Result<u64> {
    let mut discriminant = None;
    for attr in &variant.attrs {
        if !attr.path().is_ident("rlp") {
            continue;
        }
        attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("discriminant") {
                let value = meta.value()?;
                let lit: Lit = value.parse()?;
                match lit {
                    Lit::Int(lit_int) => {
                        discriminant = Some(lit_int.base10_parse::<u64>()?);
                        Ok(())
                    }
                    _ => Err(meta.error("discriminant must be an integer")),
                }
            } else {
                Err(meta.error("unknown rlp variant attribute"))
            }
        })?;
    }
    discriminant.ok_or_else(|| {
        syn::Error::new_spanned(variant, "enum variants must have #[rlp(discriminant = N)]")
    })
}

/// Checks that in a `#[rlp(trailing)]` struct only optional fields follow an optional field.
///
/// An omitted field shifts the ones after it, so a required field could be read as the
/// optional one before it.
pub fn check_trailing(fields: &[&Field]) -> syn::Result<()> {
    let mut seen_optional = false;
    for field in fields {
        if parse_field_attrs(&field.attrs)?.skip {
            continue;
        }
        if is_option_type(&field.ty) {
            seen_optional = true;
        } else if seen_optional {
            return Err(syn::Error::new_spanned(
                field,
                "in a #[rlp(trailing)] struct, every field after an `Option` must be an `Option`",
            ));
        }
    }
    Ok(())
}

/// Check if a type looks like `Option<T>`.
pub fn is_option_type(ty: &Type) -> bool {
    if let Type::Path(type_path) = ty
        && let Some(segment) = type_path.path.segments.last()
    {
        return segment.ident == "Option";
    }
    false
}

/// Get the field accessor for named vs unnamed fields.
pub fn field_ident(field: &syn::Field, index: usize) -> proc_macro2::TokenStream {
    match &field.ident {
        Some(name) => quote::quote! { self.#name },
        None => {
            let idx = syn::Index::from(index);
            quote::quote! { self.#idx }
        }
    }
}

/// Get the field name for named fields, or `field_N` for unnamed.
pub fn field_name_ident(field: &syn::Field, index: usize) -> syn::Ident {
    match &field.ident {
        Some(name) => name.clone(),
        None => syn::Ident::new(&format!("field_{index}"), proc_macro2::Span::call_site()),
    }
}

/// Add `T: Bound` for each generic type parameter.
pub fn add_trait_bounds(generics: &syn::Generics, bound: &syn::Path) -> syn::Generics {
    let mut generics = generics.clone();
    for param in &mut generics.params {
        if let syn::GenericParam::Type(ref mut type_param) = *param {
            type_param
                .bounds
                .push(syn::TypeParamBound::Trait(syn::TraitBound {
                    paren_token: None,
                    modifier: syn::TraitBoundModifier::None,
                    lifetimes: None,
                    path: bound.clone(),
                }));
        }
    }
    generics
}
