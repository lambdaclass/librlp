use std::hint::black_box;

use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use librlp::RlpEncode;
use rlp_bench::fixtures;
use ruint::aliases::U256;

fn encode_primitives(c: &mut Criterion) {
    let mut group = c.benchmark_group("encode/primitives");
    group.bench_function("bool", |b| b.iter(|| black_box(true).to_rlp()));
    group.bench_function("u8", |b| b.iter(|| black_box(0xABu8).to_rlp()));
    group.bench_function("u64", |b| {
        b.iter(|| black_box(0x1234_5678_9abc_def0u64).to_rlp())
    });
    group.finish();
}

fn encode_byte_arrays(c: &mut Criterion) {
    let mut group = c.benchmark_group("encode/byte_arrays");
    let b20 = [0xabu8; 20];
    let b32 = [0xabu8; 32];
    group.bench_function("bytes20", |b| b.iter(|| black_box(&b20).to_rlp()));
    group.bench_function("bytes32", |b| b.iter(|| black_box(&b32).to_rlp()));
    group.finish();
}

fn encode_vec_bytes(c: &mut Criterion) {
    let mut group = c.benchmark_group("encode/vec_bytes");
    for &size in &[64, 1_024, 24_000] {
        let data: Vec<u8> = vec![0xAB; size];
        group.throughput(Throughput::Bytes(size as u64));
        group.bench_with_input(BenchmarkId::from_parameter(size), &data, |b, data| {
            b.iter(|| black_box(data).to_rlp());
        });
    }
    group.finish();
}

fn encode_structs(c: &mut Criterion) {
    let mut group = c.benchmark_group("encode/structs");
    let ss = fixtures::simple_struct();
    let tx = fixtures::transaction();
    let bh = fixtures::block_header();
    group.bench_function("simple_struct", |b| b.iter(|| black_box(&ss).to_rlp()));
    group.bench_function("transaction", |b| b.iter(|| black_box(&tx).to_rlp()));
    group.bench_function("block_header", |b| b.iter(|| black_box(&bh).to_rlp()));
    group.finish();
}

fn encode_transaction_with_data(c: &mut Criterion) {
    let mut group = c.benchmark_group("encode/transaction_with_data");
    for &size in &[100, 1_024, 4_096, 24_000] {
        let mut tx = fixtures::transaction();
        tx.data = vec![0xAB; size];
        group.throughput(Throughput::Bytes(size as u64));
        group.bench_with_input(BenchmarkId::from_parameter(size), &tx, |b, tx| {
            b.iter(|| black_box(tx).to_rlp());
        });
    }
    group.finish();
}

fn encode_ruint(c: &mut Criterion) {
    let mut group = c.benchmark_group("encode/ruint");
    for (name, value) in [
        ("zero", U256::ZERO),
        ("one_ether", U256::from(10u64.pow(18))),
        ("max", U256::MAX),
    ] {
        group.bench_function(name, |b| b.iter(|| black_box(&value).to_rlp()));
    }
    group.finish();
}

fn encode_list(c: &mut Criterion) {
    let mut group = c.benchmark_group("encode/list");
    group.sample_size(20);
    for &n in &[10, 100, 1_000] {
        let txs = fixtures::make_transactions(n);
        group.bench_with_input(BenchmarkId::from_parameter(n), &txs, |b, txs| {
            b.iter(|| black_box(librlp::encode_list_to_rlp(black_box(txs))));
        });
    }
    group.finish();
}

fn encode_reuse_buffer(c: &mut Criterion) {
    let mut group = c.benchmark_group("encode/reuse_buffer");
    let tx = fixtures::transaction();
    group.bench_function("to_rlp", |b| b.iter(|| black_box(&tx).to_rlp()));
    group.bench_function("encode_into", |b| {
        let mut buf = Vec::new();
        b.iter(|| {
            buf.clear();
            librlp::RlpEncode::encode_into(black_box(&tx), &mut buf);
            black_box(&buf);
        });
    });
    group.finish();
}

criterion_group!(
    benches,
    encode_primitives,
    encode_byte_arrays,
    encode_vec_bytes,
    encode_structs,
    encode_transaction_with_data,
    encode_ruint,
    encode_list,
    encode_reuse_buffer,
);
criterion_main!(benches);
