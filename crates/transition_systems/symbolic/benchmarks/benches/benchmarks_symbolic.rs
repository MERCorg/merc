use criterion::Criterion;
use criterion::criterion_group;
use criterion::criterion_main;

mod reachability_benchmarks;
mod saturation_backends;

criterion_group!(
    name = benches;
    config = Criterion::default().sample_size(10);
    targets = reachability_benchmarks::bench_wms,
        reachability_benchmarks::bench_szymanski,
        saturation_backends::bench_saturation_backends,
);
criterion_main!(benches);
