//! Compares saturation on the OxiDD and Sylvan backends, with one and four threads. The Sylvan cases need
//! the `sylvan` feature.
//!
//! Every sample creates the backend in the untimed setup, and drops it untimed afterwards. For OxiDD that is a
//! fresh manager, so no sample benefits from the operation cache of an earlier one. Sylvan keeps one global
//! instance for the whole process, started with the configuration of its first backend: its samples share the
//! node table and operation cache, and every Sylvan case runs with the worker count of the first one. Keep that in
//! mind when comparing; run a single case with a filter for clean Sylvan numbers.

use std::fs::File;
use std::path::Path;
use std::path::PathBuf;

use criterion::BatchSize;
use criterion::BenchmarkId;
use criterion::Criterion;

use merc_symbolic::ExplorationStrategy;
use merc_symbolic::LDD_CACHE_CAPACITY;
use merc_symbolic::LDD_NODE_CAPACITY;
use merc_symbolic::LddBackend;
use merc_symbolic::ReachabilityOptions;
use merc_symbolic::reachability_with_options;
use merc_symbolic::read_sylvan;
use merc_symbolic::read_symbolic_lts;
use merc_utilities::Timing;

/// Path to a checked-in example, relative to the workspace root.
fn example(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../examples")
        .join(name)
}

/// The inputs: `.sym` files learn their relations during saturation, `.ldd` files have them pregenerated.
const INPUTS: &[&str] = &[
    "lts/WMS.sym",
    "lts/Szymanski_3-bit_lin_wait_alt.sym",
    "ldd/anderson.6.ldd",
    "ldd/blocks.3.ldd",
    "ldd/schedule_world.3.ldd",
];

/// Times saturation on `input` with backends that `make` creates; the reachable states are returned, so that
/// they are dropped outside the measurement together with the backend.
fn bench_backend<B: LddBackend, M: Fn() -> B>(
    c: &mut Criterion,
    input: &str,
    backend_name: &str,
    threads: usize,
    make: M,
) {
    let path = example(input);
    let options = ReachabilityOptions {
        strategy: ExplorationStrategy::Saturation,
        ..ReachabilityOptions::default()
    };
    let mut group = c.benchmark_group(format!("saturation_{input}"));
    group.bench_function(BenchmarkId::new(backend_name, threads), |b| {
        b.iter_batched(
            &make,
            |backend| {
                let timing = Timing::new();
                let states = if input.ends_with(".ldd") {
                    let lts = read_sylvan(&backend, &mut File::open(&path).unwrap()).unwrap();
                    reachability_with_options(&backend, &lts, &options, &timing)
                        .unwrap()
                        .states
                } else {
                    let lts = read_symbolic_lts(&backend, File::open(&path).unwrap()).unwrap();
                    reachability_with_options(&backend, &lts, &options, &timing)
                        .unwrap()
                        .states
                };
                (states, backend)
            },
            BatchSize::LargeInput,
        );
    });
    group.finish();
}

pub fn bench_saturation_backends(c: &mut Criterion) {
    for input in INPUTS {
        for threads in [1, 4] {
            bench_backend(c, input, "oxidd", threads, || {
                oxidd::ldd::new_manager(LDD_NODE_CAPACITY, LDD_CACHE_CAPACITY, threads as u32)
            });
            #[cfg(feature = "sylvan")]
            bench_backend(c, input, "sylvan", threads, || {
                merc_symbolic::SylvanBackend::new(&merc_sylvan::SylvanConfig {
                    workers: threads as u32,
                    memory_cap: 1 << 30,
                    ..Default::default()
                })
            });
        }
    }
}
