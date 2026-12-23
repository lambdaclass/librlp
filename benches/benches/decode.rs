use std::hint::black_box;

use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use librlp::{RlpDecode, RlpEncode, RlpRef};
use rlp_bench::fixtures;

fn decode_primitives(c: &mut Criterion) {
    let mut group = c.benchmark_group("decode/primitives");
    let u64_enc = 0x1234_5678_9abc_def0u64.to_rlp();
    let bool_enc = true.to_rlp();
    let hash_enc = [0xAA_u8; 32].to_rlp();

    group.bench_function("u64", |b| {
        b.iter(|| {
            let mut buf: &[u8] = black_box(&u64_enc);
            black_box(u64::decode(&mut buf).unwrap())
        })
    });
    group.bench_function("bool", |b| {
        b.iter(|| {
            let mut buf: &[u8] = black_box(&bool_enc);
            black_box(bool::decode(&mut buf).unwrap())
        })
    });
    group.bench_function("bytes32", |b| {
        b.iter(|| {
            let mut buf: &[u8] = black_box(&hash_enc);
            black_box(<[u8; 32]>::decode(&mut buf).unwrap())
        })
    });
    group.finish();
}

fn decode_vec_bytes(c: &mut Criterion) {
    let mut group = c.benchmark_group("decode/vec_bytes");
    for &size in &[64, 1_024, 24_000] {
        let data: Vec<u8> = vec![0xAB; size];
        let encoded = data.to_rlp();
        group.throughput(Throughput::Bytes(size as u64));
        group.bench_with_input(BenchmarkId::from_parameter(size), &encoded, |b, enc| {
            b.iter(|| {
                let mut buf: &[u8] = black_box(enc);
                black_box(Vec::<u8>::decode(&mut buf).unwrap())
            });
        });
    }
    group.finish();
}

fn decode_structs(c: &mut Criterion) {
    let mut group = c.benchmark_group("decode/structs");
    let ss_enc = fixtures::pre_encode(&fixtures::simple_struct());
    let tx_enc = fixtures::pre_encode(&fixtures::transaction());
    let bh_enc = fixtures::pre_encode(&fixtures::block_header());

    group.bench_function("simple_struct", |b| {
        b.iter(|| {
            let mut buf: &[u8] = black_box(&ss_enc);
            black_box(fixtures::SimpleStruct::decode(&mut buf).unwrap())
        })
    });
    group.bench_function("transaction", |b| {
        b.iter(|| {
            let mut buf: &[u8] = black_box(&tx_enc);
            black_box(fixtures::Transaction::decode(&mut buf).unwrap())
        })
    });
    group.bench_function("block_header", |b| {
        b.iter(|| {
            let mut buf: &[u8] = black_box(&bh_enc);
            black_box(fixtures::BlockHeader::decode(&mut buf).unwrap())
        })
    });
    group.finish();
}

fn decode_lazy(c: &mut Criterion) {
    let mut group = c.benchmark_group("decode/lazy");
    let tx_enc = fixtures::pre_encode(&fixtures::transaction());

    group.bench_function("single_field_rlpref", |b| {
        b.iter(|| {
            let r = RlpRef::new(black_box(&tx_enc)).unwrap();
            let nonce: u64 = r.get(0).unwrap().decode().unwrap();
            black_box(nonce)
        })
    });
    group.bench_function("single_field_full_decode", |b| {
        b.iter(|| {
            let mut buf: &[u8] = black_box(&tx_enc);
            let tx = fixtures::Transaction::decode(&mut buf).unwrap();
            black_box(tx.nonce)
        })
    });
    group.bench_function("iterate_rlpref", |b| {
        b.iter(|| {
            let r = RlpRef::new(black_box(&tx_enc)).unwrap();
            let mut count = 0u64;
            for item in r.iter().unwrap() {
                black_box(item.unwrap());
                count += 1;
            }
            black_box(count)
        })
    });
    group.finish();
}

criterion_group!(
    benches,
    decode_primitives,
    decode_vec_bytes,
    decode_structs,
    decode_lazy,
);
criterion_main!(benches);
