#![no_main]

use libfuzzer_sys::fuzz_target;
use librlp::RlpRef;

fuzz_target!(|data: &[u8]| {
    let r = match RlpRef::new(data) {
        Ok(r) => r,
        Err(_) => return,
    };

    // Exercise all RlpRef APIs — must not panic
    let _ = r.is_list();
    let _ = r.is_bytes();
    let _ = r.payload();

    if r.is_bytes() {
        let _ = r.as_bytes();
        let _ = r.decode::<u64>();
        let _ = r.decode::<Vec<u8>>();
        let _ = r.decode::<bool>();
    }

    if r.is_list() {
        let _ = r.item_count();
        let _ = r.get(0);
        let _ = r.get(1);
        let _ = r.get(100);

        if let Ok(items) = r.items() {
            for item in &items {
                let _ = item.is_list();
                let _ = item.payload();
                if item.is_bytes() {
                    let _ = item.decode::<u64>();
                }
                if item.is_list() {
                    let _ = item.item_count();
                    if let Ok(iter) = item.iter() {
                        for sub in iter {
                            let _ = sub;
                        }
                    }
                }
            }
        }

        if let Ok(iter) = r.iter() {
            for item in iter {
                let _ = item;
            }
        }
    }
});
