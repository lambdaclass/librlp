#![no_main]

use arbitrary::Arbitrary;
use ethrex_rlp::encode::RLPEncode;
use libfuzzer_sys::fuzz_target;

#[derive(Debug, Clone, Arbitrary)]
struct FuzzInput {
    val_u8: u8,
    val_u16: u16,
    val_u32: u32,
    val_u64: u64,
    val_u128: u128,
    bytes: Vec<u8>,
    flag: bool,
    hash20: [u8; 20],
    hash32: [u8; 32],
    text: String,
    // Struct-level fields
    struct_nonce: u64,
    struct_flag: bool,
    struct_data: Vec<u8>,
    struct_hash: [u8; 32],
}

fuzz_target!(|input: FuzzInput| {
    // ---- u8 encode ----
    {
        let librlp = librlp::RlpEncode::to_rlp(&input.val_u8);
        let mut alloy = Vec::new();
        alloy_rlp::Encodable::encode(&input.val_u8, &mut alloy);
        let ethrex = input.val_u8.encode_to_vec();
        assert_eq!(librlp, alloy, "u8 mismatch (librlp vs alloy) for {}", input.val_u8);
        assert_eq!(librlp, ethrex, "u8 mismatch (librlp vs ethrex) for {}", input.val_u8);
    }

    // ---- u16 encode ----
    {
        let librlp = librlp::RlpEncode::to_rlp(&input.val_u16);
        let mut alloy = Vec::new();
        alloy_rlp::Encodable::encode(&input.val_u16, &mut alloy);
        let ethrex = input.val_u16.encode_to_vec();
        assert_eq!(librlp, alloy, "u16 mismatch (librlp vs alloy) for {}", input.val_u16);
        assert_eq!(librlp, ethrex, "u16 mismatch (librlp vs ethrex) for {}", input.val_u16);
    }

    // ---- u32 encode ----
    {
        let librlp = librlp::RlpEncode::to_rlp(&input.val_u32);
        let mut alloy = Vec::new();
        alloy_rlp::Encodable::encode(&input.val_u32, &mut alloy);
        let ethrex = input.val_u32.encode_to_vec();
        assert_eq!(librlp, alloy, "u32 mismatch (librlp vs alloy) for {}", input.val_u32);
        assert_eq!(librlp, ethrex, "u32 mismatch (librlp vs ethrex) for {}", input.val_u32);
    }

    // ---- u64 encode ----
    {
        let librlp = librlp::RlpEncode::to_rlp(&input.val_u64);
        let mut alloy = Vec::new();
        alloy_rlp::Encodable::encode(&input.val_u64, &mut alloy);
        let ethrex = input.val_u64.encode_to_vec();
        assert_eq!(librlp, alloy, "u64 mismatch (librlp vs alloy) for {}", input.val_u64);
        assert_eq!(librlp, ethrex, "u64 mismatch (librlp vs ethrex) for {}", input.val_u64);
    }

    // ---- u128 encode ----
    {
        let librlp = librlp::RlpEncode::to_rlp(&input.val_u128);
        let mut alloy = Vec::new();
        alloy_rlp::Encodable::encode(&input.val_u128, &mut alloy);
        let ethrex = input.val_u128.encode_to_vec();
        assert_eq!(librlp, alloy, "u128 mismatch (librlp vs alloy) for {}", input.val_u128);
        assert_eq!(librlp, ethrex, "u128 mismatch (librlp vs ethrex) for {}", input.val_u128);
    }

    // ---- bool encode ----
    {
        let librlp = librlp::RlpEncode::to_rlp(&input.flag);
        let mut alloy = Vec::new();
        alloy_rlp::Encodable::encode(&input.flag, &mut alloy);
        let ethrex = input.flag.encode_to_vec();
        assert_eq!(librlp, alloy, "bool mismatch (librlp vs alloy) for {}", input.flag);
        assert_eq!(librlp, ethrex, "bool mismatch (librlp vs ethrex) for {}", input.flag);
    }

    // ---- bytes encode ----
    {
        let librlp = librlp::RlpEncode::to_rlp(&input.bytes);
        let mut alloy = Vec::new();
        alloy_rlp::Encodable::encode(&input.bytes.as_slice(), &mut alloy);
        let mut ethrex = Vec::new();
        input.bytes.as_slice().encode(&mut ethrex);
        assert_eq!(librlp, alloy, "bytes mismatch (librlp vs alloy) len={}", input.bytes.len());
        assert_eq!(librlp, ethrex, "bytes mismatch (librlp vs ethrex) len={}", input.bytes.len());
    }

    // ---- [u8; 20] encode ----
    {
        let librlp = librlp::RlpEncode::to_rlp(&input.hash20);
        let mut alloy = Vec::new();
        alloy_rlp::Encodable::encode(&input.hash20, &mut alloy);
        let ethrex = input.hash20.encode_to_vec();
        assert_eq!(librlp, alloy, "[u8;20] mismatch (librlp vs alloy)");
        assert_eq!(librlp, ethrex, "[u8;20] mismatch (librlp vs ethrex)");
    }

    // ---- [u8; 32] encode ----
    {
        let librlp = librlp::RlpEncode::to_rlp(&input.hash32);
        let mut alloy = Vec::new();
        alloy_rlp::Encodable::encode(&input.hash32, &mut alloy);
        let ethrex = input.hash32.encode_to_vec();
        assert_eq!(librlp, alloy, "[u8;32] mismatch (librlp vs alloy)");
        assert_eq!(librlp, ethrex, "[u8;32] mismatch (librlp vs ethrex)");
    }

    // ---- String encode (librlp vs alloy) ----
    {
        let librlp = librlp::RlpEncode::to_rlp(&input.text);
        let mut alloy = Vec::new();
        alloy_rlp::Encodable::encode(&input.text, &mut alloy);
        assert_eq!(librlp, alloy, "String mismatch (librlp vs alloy) for {:?}", input.text);
    }

    // ---- Struct-level encode comparison ----
    // Encode a struct with mixed fields: (u64, bool, Vec<u8>, [u8;32])
    // All three libs should produce identical RLP list encoding.
    {
        let mut librlp_buf = librlp::RlpBuf::new();
        librlp_buf.list(|buf| {
            librlp::RlpEncode::encode(&input.struct_nonce, buf);
            librlp::RlpEncode::encode(&input.struct_flag, buf);
            librlp::RlpEncode::encode(&input.struct_data, buf);
            librlp::RlpEncode::encode(&input.struct_hash, buf);
        });
        let librlp = librlp_buf.finish();

        let mut alloy_payload = Vec::new();
        alloy_rlp::Encodable::encode(&input.struct_nonce, &mut alloy_payload);
        alloy_rlp::Encodable::encode(&input.struct_flag, &mut alloy_payload);
        alloy_rlp::Encodable::encode(&input.struct_data.as_slice(), &mut alloy_payload);
        alloy_rlp::Encodable::encode(&input.struct_hash, &mut alloy_payload);
        let mut alloy = Vec::new();
        alloy_rlp::Header { list: true, payload_length: alloy_payload.len() }.encode(&mut alloy);
        alloy.extend_from_slice(&alloy_payload);

        use alloy_rlp::bytes::{BufMut, Bytes};
        let ethrex_data = Bytes::from(input.struct_data.clone());
        let mut ethrex = Vec::new();
        ethrex_rlp::structs::Encoder::new(&mut ethrex as &mut dyn BufMut)
            .encode_field(&input.struct_nonce)
            .encode_field(&input.struct_flag)
            .encode_field(&ethrex_data)
            .encode_field(&input.struct_hash)
            .finish();

        assert_eq!(librlp, alloy, "struct mismatch (librlp vs alloy)");
        assert_eq!(librlp, ethrex, "struct mismatch (librlp vs ethrex)");
    }

    // ---- Decode agreement: feed arbitrary bytes, compare decode results ----
    // If both libs decode successfully, they must produce the same value.
    {
        let raw = &input.bytes;

        // u64 decode agreement
        {
            let librlp_result: Result<u64, _> = {
                let mut buf: &[u8] = raw;
                <u64 as librlp::RlpDecode>::decode(&mut buf)
            };
            let alloy_result: Result<u64, _> = {
                let mut buf: &[u8] = raw;
                <u64 as alloy_rlp::Decodable>::decode(&mut buf)
            };
            if let (Ok(a), Ok(b)) = (&librlp_result, &alloy_result) {
                assert_eq!(a, b, "u64 decode disagreement for {:?}", raw);
            }
        }

        // bool decode agreement
        {
            let librlp_result: Result<bool, _> = {
                let mut buf: &[u8] = raw;
                <bool as librlp::RlpDecode>::decode(&mut buf)
            };
            let alloy_result: Result<bool, _> = {
                let mut buf: &[u8] = raw;
                <bool as alloy_rlp::Decodable>::decode(&mut buf)
            };
            if let (Ok(a), Ok(b)) = (&librlp_result, &alloy_result) {
                assert_eq!(a, b, "bool decode disagreement for {:?}", raw);
            }
        }

        // Vec<u8> decode agreement
        {
            let librlp_result: Result<Vec<u8>, _> = {
                let mut buf: &[u8] = raw;
                <Vec<u8> as librlp::RlpDecode>::decode(&mut buf)
            };
            let alloy_result: Result<alloy_rlp::Bytes, _> = {
                let mut buf: &[u8] = raw;
                <alloy_rlp::Bytes as alloy_rlp::Decodable>::decode(&mut buf)
            };
            if let (Ok(a), Ok(b)) = (&librlp_result, &alloy_result) {
                assert_eq!(a.as_slice(), b.as_ref(), "Vec<u8> decode disagreement for {:?}", raw);
            }
        }

        // [u8; 32] decode agreement
        {
            let librlp_result: Result<[u8; 32], _> = {
                let mut buf: &[u8] = raw;
                <[u8; 32] as librlp::RlpDecode>::decode(&mut buf)
            };
            let alloy_result: Result<[u8; 32], _> = {
                let mut buf: &[u8] = raw;
                <[u8; 32] as alloy_rlp::Decodable>::decode(&mut buf)
            };
            if let (Ok(a), Ok(b)) = (&librlp_result, &alloy_result) {
                assert_eq!(a, b, "[u8;32] decode disagreement for {:?}", raw);
            }
        }
    }
});
