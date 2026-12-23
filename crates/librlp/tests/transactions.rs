//! `TransactionTests/ttWrongRLP` of `ethereum/tests`, read as a legacy transaction.
//!
//! These are complete messages with one fault each, so they go through the derived decoder, the
//! integers, the optional recipient and the check for trailing bytes at once.
#![cfg(all(feature = "ruint", feature = "librlp-derive"))]

mod common;

use common::{encode_all_ways, reference_decode};
use librlp::{RlpDecode, RlpEncode, RlpError, decode_exact};
use ruint::aliases::U256;
use serde_json::{Map, Value};

#[derive(Debug, RlpEncode, RlpDecode)]
struct Transaction {
    nonce: U256,
    gas_price: U256,
    gas_limit: U256,
    /// Empty for a contract creation.
    to: Option<[u8; 20]>,
    value: U256,
    data: Vec<u8>,
    v: U256,
    r: U256,
    s: U256,
}

/// The transactions that are well-formed RLP. Their fault is in the signature.
const WELL_FORMED: [&str; 2] = ["TRANSCT_rvalue_TooShort", "tr201506052141PYTHON"];

#[test]
fn transactions_with_wrong_rlp_are_rejected() {
    let cases: Map<String, Value> =
        serde_json::from_str(include_str!("vectors/ttWrongRLP.json")).unwrap();
    assert_eq!(cases.len(), 59);

    let mut well_formed = Vec::new();
    for (name, case) in &cases {
        let digits = case["txbytes"]
            .as_str()
            .unwrap()
            .strip_prefix("0x")
            .unwrap();
        let bytes: Vec<u8> = (0..digits.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&digits[i..i + 2], 16).unwrap())
            .collect();
        let decoded = decode_exact::<Transaction>(&bytes);
        let exceptions = case["exceptions"].to_string();
        if let Ok(transaction) = &decoded {
            assert!(!exceptions.contains("RLP"), "{name}: {exceptions}");
            assert_eq!(encode_all_ways(transaction), bytes, "{name}");
            well_formed.push(name.as_str());
        }
        // A leading zero in an integer is a fault of its type, so the bytes are still RLP.
        let is_scalar_fault = [
            "NONCE\"",
            "GASPRICE",
            "GASLIMIT\"",
            "VALUE",
            "ZEROS_R",
            "ZEROS_S",
        ]
        .iter()
        .any(|field| exceptions.contains(field))
            && exceptions.contains("LEADING_ZEROS");
        if is_scalar_fault {
            assert!(reference_decode(&bytes).is_ok(), "{name}");
            assert_eq!(decoded.unwrap_err(), RlpError::LeadingZero, "{name}");
        }
    }
    assert_eq!(well_formed, WELL_FORMED);
}
