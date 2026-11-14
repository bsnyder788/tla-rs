//! Criterion micro/meso benchmarks. Several mirror the upstream JMH benchmarks
//! in `test-benchmark/` (FP64Benchmark, SetOfFcnsBenchmark,
//! EnumerateSubsetBenchmark, SetEnumValueBenchmark) so numbers can be compared
//! with Java; the `model_check/*` group runs whole specs in-process.

use criterion::{black_box, criterion_group, criterion_main, BenchmarkId, Criterion};
use std::path::PathBuf;
use std::sync::Arc;
use tlc::fp64::Fp64;
use tlc::value::{LazySet, Value};

fn fp64(c: &mut Criterion) {
    let fp = Fp64::new(0);
    c.bench_function("fp64/extend_long_x1000", |b| {
        b.iter(|| {
            let mut x = fp.new_fp();
            for i in 0..1000u64 {
                x = fp.extend_long(x, black_box(i));
            }
            x
        })
    });
    let rec = Value::record(
        (0..16)
            .map(|i| {
                (
                    tlc::value::intern(&format!("f{}", i)),
                    Value::Interval(0, i),
                )
            })
            .collect(),
    );
    c.bench_function("fp64/fingerprint_record16", |b| {
        b.iter(|| rec.fingerprint(&fp, fp.new_fp()).unwrap())
    });
}

fn values(c: &mut Criterion) {
    c.bench_function("value/set_normalize_10k", |b| {
        b.iter(|| {
            let v: Vec<Value> = (0..10_000).rev().map(Value::Int).collect();
            Value::set_from(black_box(v)).unwrap()
        })
    });
    let mut g = c.benchmark_group("value/enumerate");
    for n in [4, 6, 8] {
        g.bench_with_input(
            BenchmarkId::new("set_of_fcns_[1..n->0..2]", n),
            &n,
            |b, &n| {
                b.iter(|| {
                    let s = Value::Lazy(Arc::new(LazySet::SetOfFcns(
                        Value::Interval(1, n),
                        Value::Interval(0, 2),
                    )));
                    s.to_set_vec().unwrap().len()
                })
            },
        );
        g.bench_with_input(BenchmarkId::new("subset_1..2n", n), &n, |b, &n| {
            b.iter(|| {
                let s = Value::Lazy(Arc::new(LazySet::Subset(Value::Interval(1, 2 * n))));
                s.to_set_vec().unwrap().len()
            })
        });
    }
    g.finish();
}

fn spec_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../benchmarks/specs")
        .join(format!("{}.tla", name))
}

fn model_check(c: &mut Criterion) {
    let mut g = c.benchmark_group("model_check");
    g.sample_size(10);
    for name in ["Hanoi", "Philosophers", "Counter2D", "TwoPhase"] {
        g.bench_function(name, |b| {
            b.iter(|| {
                tlc::mp::begin_capture();
                let mut opts = tlc::driver::Options::new(spec_path(name));
                opts.check_deadlock = false;
                let code = tlc::driver::run(&opts);
                tlc::mp::end_capture();
                assert_eq!(code, 0);
            })
        });
    }
    g.finish();
}

criterion_group!(benches, fp64, values, model_check);
criterion_main!(benches);
