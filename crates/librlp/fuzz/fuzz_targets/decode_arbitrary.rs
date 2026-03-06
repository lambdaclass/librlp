#![no_main]

use libfuzzer_sys::fuzz_target;
use librlp::RlpDecode;

fuzz_target!(|data: &[u8]| {
    // Try decoding as various types — must not panic
    let _ = u8::decode(&mut &*data);
    let _ = u16::decode(&mut &*data);
    let _ = u32::decode(&mut &*data);
    let _ = u64::decode(&mut &*data);
    let _ = u128::decode(&mut &*data);
    let _ = bool::decode(&mut &*data);
    let _ = Vec::<u8>::decode(&mut &*data);
    let _ = String::decode(&mut &*data);
    let _ = <[u8; 32]>::decode(&mut &*data);
    let _ = <(u64, u64)>::decode(&mut &*data);

    // Try RlpRef — must not panic
    if let Ok(r) = librlp::RlpRef::new(data) {
        let _ = r.is_list();
        let _ = r.is_bytes();
        let _ = r.payload();
        if r.is_list() {
            let _ = r.item_count();
            if let Ok(iter) = r.iter() {
                for item in iter {
                    let _ = item;
                }
            }
        }
    }
});
