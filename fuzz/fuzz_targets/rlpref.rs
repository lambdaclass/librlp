#![no_main]

use libfuzzer_sys::fuzz_target;
use librlp::{RlpBuf, RlpEncode, RlpError, RlpRef};

/// Writes `item` again from what `RlpRef` reports, down to the last nested item.
fn write(item: RlpRef<'_>, buf: &mut RlpBuf, depth: usize) -> Result<(), RlpError> {
    if item.is_bytes() {
        item.as_bytes()?.encode(buf);
        return Ok(());
    }
    if depth == 0 {
        return Err(RlpError::Custom("too deep".into()));
    }
    let items = item.items()?;
    buf.begin_list();
    let result = items
        .into_iter()
        .try_for_each(|item| write(item, buf, depth - 1));
    buf.end_list();
    result
}

fuzz_target!(|data: &[u8]| {
    let r = match RlpRef::new(data) {
        Ok(r) => r,
        Err(_) => return,
    };

    // Whatever reads to the end must be the canonical encoding of what was read.
    let mut buf = RlpBuf::new();
    if write(r, &mut buf, 64).is_ok() {
        let encoded = buf.finish();
        assert_eq!(encoded, data[..encoded.len()]);
        assert_eq!(RlpRef::new_exact(data).is_ok(), encoded.len() == data.len());
    }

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
