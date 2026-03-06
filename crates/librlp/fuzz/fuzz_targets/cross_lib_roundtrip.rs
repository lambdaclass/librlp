#![no_main]

use arbitrary::Arbitrary;
use libfuzzer_sys::fuzz_target;

#[derive(Debug, Clone, Arbitrary)]
struct FuzzInput {
    val_u64: u64,
    flag: bool,
    bytes: Vec<u8>,
    hash20: [u8; 20],
    hash32: [u8; 32],
    text: String,
}

fuzz_target!(|input: FuzzInput| {
    // --- u64 ---
    {
        // librlp encode -> alloy decode
        let encoded = librlp::RlpEncode::to_rlp(&input.val_u64);
        let mut buf: &[u8] = &encoded;
        let decoded = <u64 as alloy_rlp::Decodable>::decode(&mut buf).unwrap();
        assert_eq!(input.val_u64, decoded);

        // alloy encode -> librlp decode
        let mut encoded = Vec::new();
        alloy_rlp::Encodable::encode(&input.val_u64, &mut encoded);
        let mut buf: &[u8] = &encoded;
        let decoded = <u64 as librlp::RlpDecode>::decode(&mut buf).unwrap();
        assert_eq!(input.val_u64, decoded);
    }

    // --- bool ---
    {
        let encoded = librlp::RlpEncode::to_rlp(&input.flag);
        let mut buf: &[u8] = &encoded;
        let decoded = <bool as alloy_rlp::Decodable>::decode(&mut buf).unwrap();
        assert_eq!(input.flag, decoded);

        let mut encoded = Vec::new();
        alloy_rlp::Encodable::encode(&input.flag, &mut encoded);
        let mut buf: &[u8] = &encoded;
        let decoded = <bool as librlp::RlpDecode>::decode(&mut buf).unwrap();
        assert_eq!(input.flag, decoded);
    }

    // --- Vec<u8> / Bytes ---
    {
        let encoded = librlp::RlpEncode::to_rlp(&input.bytes);
        let mut buf: &[u8] = &encoded;
        let decoded = <alloy_rlp::Bytes as alloy_rlp::Decodable>::decode(&mut buf).unwrap();
        assert_eq!(input.bytes.as_slice(), decoded.as_ref());

        let mut encoded = Vec::new();
        alloy_rlp::Encodable::encode(&input.bytes.as_slice(), &mut encoded);
        let mut buf: &[u8] = &encoded;
        let decoded = <Vec<u8> as librlp::RlpDecode>::decode(&mut buf).unwrap();
        assert_eq!(input.bytes, decoded);
    }

    // --- [u8; 20] ---
    {
        let encoded = librlp::RlpEncode::to_rlp(&input.hash20);
        let mut buf: &[u8] = &encoded;
        let decoded = <[u8; 20] as alloy_rlp::Decodable>::decode(&mut buf).unwrap();
        assert_eq!(input.hash20, decoded);

        let mut encoded = Vec::new();
        alloy_rlp::Encodable::encode(&input.hash20, &mut encoded);
        let mut buf: &[u8] = &encoded;
        let decoded = <[u8; 20] as librlp::RlpDecode>::decode(&mut buf).unwrap();
        assert_eq!(input.hash20, decoded);
    }

    // --- [u8; 32] ---
    {
        let encoded = librlp::RlpEncode::to_rlp(&input.hash32);
        let mut buf: &[u8] = &encoded;
        let decoded = <[u8; 32] as alloy_rlp::Decodable>::decode(&mut buf).unwrap();
        assert_eq!(input.hash32, decoded);

        let mut encoded = Vec::new();
        alloy_rlp::Encodable::encode(&input.hash32, &mut encoded);
        let mut buf: &[u8] = &encoded;
        let decoded = <[u8; 32] as librlp::RlpDecode>::decode(&mut buf).unwrap();
        assert_eq!(input.hash32, decoded);
    }

    // --- String ---
    {
        let encoded = librlp::RlpEncode::to_rlp(&input.text);
        let mut buf: &[u8] = &encoded;
        let decoded = <String as alloy_rlp::Decodable>::decode(&mut buf).unwrap();
        assert_eq!(input.text, decoded);

        let mut encoded = Vec::new();
        alloy_rlp::Encodable::encode(&input.text, &mut encoded);
        let mut buf: &[u8] = &encoded;
        let decoded = <String as librlp::RlpDecode>::decode(&mut buf).unwrap();
        assert_eq!(input.text, decoded);
    }
});
