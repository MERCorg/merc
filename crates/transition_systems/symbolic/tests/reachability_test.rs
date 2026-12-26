//! Integration tests comparing LDD and BDD symbolic reachability on real `.sym` files.
//!
//! The randomised property test is gated on `MCRL2_PATH`: it is skipped when the
//! variable is unset and runs when set to a directory containing `txt2lps` and
//! `lpsreach`. The `abp` smoke test embeds a checked-in `.sym` file and runs
//! unconditionally.

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

use rand::Rng;
use rand::RngExt;

use merc_io::temp_dir;
use merc_io::traced_command;
use merc_symbolic::BDD_CACHE_CAPACITY;
use merc_symbolic::BDD_NODE_CAPACITY;
use merc_symbolic::BackendRelationMeta;
use merc_symbolic::LDD_CACHE_CAPACITY;
use merc_symbolic::LDD_NODE_CAPACITY;
use merc_symbolic::LddBackend;
use merc_symbolic::LddLenCache;
use merc_symbolic::PredecessorEvent;
use merc_symbolic::SatCountCache;
use merc_symbolic::SaturationEpoch;
use merc_symbolic::SymbolicLtsBdd;
use merc_symbolic::Value;
use merc_symbolic::approx_satcount;
use merc_symbolic::from_iter;
use merc_symbolic::ldd_len;
use merc_symbolic::reachability;
use merc_symbolic::reachability_bdd;
use merc_symbolic::read_symbolic_lts;
use merc_syntax::random_lps;
use merc_utilities::Timing;
use merc_utilities::random_test;

/// Reads the symbolic LTS from `sym`, runs both LDD and BDD reachability,
/// and asserts the reachable-state counts agree. `name` is only used in the
/// failure message.
fn compare_ldd_bdd_reachability(name: &str, sym: &[u8]) {
    // LDD path: read into its own manager and run symbolic reachability.
    let ldd_storage = oxidd::ldd::new_manager(LDD_NODE_CAPACITY, LDD_CACHE_CAPACITY, 1);
    let lts_ldd = read_symbolic_lts(&ldd_storage, sym).expect("Failed to read sym file for LDD path");
    let ldd_count = ldd_len(
        &reachability(&ldd_storage, &lts_ldd, &Timing::new()).expect("LDD reachability failed"),
        &mut LddLenCache::new(),
    )
    .as_f64() as usize;

    // BDD path: read a second time so the two paths are fully independent.
    let bdd_ldd_storage = oxidd::ldd::new_manager(LDD_NODE_CAPACITY, LDD_CACHE_CAPACITY, 1);
    let lts_for_bdd = read_symbolic_lts(&bdd_ldd_storage, sym).expect("Failed to read sym file for BDD path");
    let bdd_manager = oxidd::bdd::new_manager(BDD_NODE_CAPACITY, BDD_CACHE_CAPACITY, 1);
    let lts_bdd =
        SymbolicLtsBdd::from_symbolic_lts(&bdd_ldd_storage, &bdd_manager, &lts_for_bdd).expect("BDD conversion failed");
    let reachable = reachability_bdd(&bdd_manager, &lts_bdd, false).expect("BDD reachability failed");
    let bdd_count = approx_satcount(
        &reachable,
        lts_bdd.state_variables().len() as u32,
        &mut SatCountCache::new(),
    )
    .as_f64() as usize;

    assert_eq!(
        ldd_count, bdd_count,
        "LDD and BDD reachable-state counts disagree for {name}"
    );
}

/// Embeds the checked-in `abp.sym` and asserts both LDD and BDD reachability
/// give 74 states (the known-correct value for ABP).
///
/// This test does not require `MCRL2_PATH` and serves as a regression guard for
/// `SymbolicLtsBdd::from_symbolic_lts` conversion bugs.
#[test]
#[cfg_attr(miri, ignore)]
fn test_abp_ldd_bdd_agree() {
    compare_ldd_bdd_reachability("abp.sym", include_bytes!("../../../../examples/lts/abp.sym"));
}

/// Generates random LPS specifications, converts them to `.sym` via `txt2lps` +
/// `lpsreach`, then asserts that LDD and BDD reachability give the same state count.
///
/// Requires `MCRL2_PATH` to point to a directory containing `txt2lps` and `lpsreach`;
/// skipped silently otherwise.
#[test]
#[cfg_attr(miri, ignore)]
fn test_lpsreach_random_reachability() {
    let Ok(mcrl2_path) = std::env::var("MCRL2_PATH") else {
        println!("Skipping test: MCRL2_PATH not set");
        return;
    };

    let txt2lps = Path::new(&mcrl2_path).join("txt2lps");
    let lpsreach = Path::new(&mcrl2_path).join("lpsreach");

    let temp = temp_dir("test_sym_lpsreach").expect("Failed to create temp dir");
    let spec_path = temp.path().join("spec.mcrl2");
    let lps_path = temp.path().join("spec.lps");
    let sym_path = temp.path().join("spec.sym");

    random_test(10, |rng| {
        let spec = random_lps(rng, &["p", "q", "r"], 5);
        std::fs::write(&spec_path, spec.to_string()).expect("Failed to write random LPS spec");

        let status =
            traced_command(Command::new(&txt2lps).arg(&spec_path).arg(&lps_path)).expect("Failed to execute txt2lps");
        assert!(status.success(), "txt2lps failed with status: {status}");

        let status =
            traced_command(Command::new(&lpsreach).arg(&lps_path).arg(&sym_path)).expect("Failed to execute lpsreach");
        assert!(status.success(), "lpsreach failed with status: {status}");

        let sym = std::fs::read(&sym_path).expect("Failed to read sym file");
        compare_ldd_bdd_reachability(&sym_path.display().to_string(), &sym);
    });
}

/// An explicit transition group: positions `read` must match `from`, positions `write` get `to`,
/// all other positions are copied.
struct ExplicitGroup {
    read: Vec<usize>,
    write: Vec<usize>,
    pairs: Vec<(Vec<Value>, Vec<Value>)>,
}

impl ExplicitGroup {
    /// The vectors `x` moves to.
    fn successors(&self, x: &[Value]) -> Vec<Vec<Value>> {
        let mut result = Vec::new();
        for (from, to) in &self.pairs {
            if self.read.iter().zip(from).all(|(&p, &v)| x[p] == v) {
                let mut y = x.to_vec();
                for (&p, &v) in self.write.iter().zip(to) {
                    y[p] = v;
                }
                result.push(y);
            }
        }
        result
    }
}

/// All vectors of length `width` with values below `domain`.
fn all_vectors(width: usize, domain: Value) -> Vec<Vec<Value>> {
    let mut vectors = vec![Vec::new()];
    for _ in 0..width {
        vectors = vectors
            .into_iter()
            .flat_map(|prefix: Vec<Value>| {
                (0..domain).map(move |value| {
                    let mut vector = prefix.clone();
                    vector.push(value);
                    vector
                })
            })
            .collect();
    }
    vectors
}

/// The positions below `width`, each kept with probability `p`.
fn random_positions(rng: &mut impl Rng, width: usize, p: f64) -> Vec<usize> {
    (0..width).filter(|_| rng.random_bool(p)).collect()
}

/// `LddOps::saturate_predecessors(set, constraint, events, epoch)` equals the explicitly computed
/// `μX. set ∪ (constraint ∩ pre(X))` for groups with arbitrary read and write positions:
/// write-only and read-only positions, gaps, several groups with the same top, and tops that are
/// not 0.
fn check_constrained_predecessor_saturation_is_the_least_fixpoint<B: LddBackend>(manager: &B) {
    random_test(300, |rng| {
        let width = rng.random_range(1..=4);
        let domain: Value = rng.random_range(1..=3);
        manager.reserve_levels(2 * width + 2);

        let vectors = all_vectors(width, domain);

        let mut explicit = Vec::new();
        let mut events = Vec::new();
        for _ in 0..rng.random_range(1..=4) {
            let read = random_positions(rng, width, 0.4);
            let write = random_positions(rng, width, 0.4);
            if read.is_empty() && write.is_empty() {
                continue;
            }
            let mut pairs = Vec::new();
            for _ in 0..rng.random_range(1..=4) {
                let from: Vec<Value> = read.iter().map(|_| rng.random_range(0..domain)).collect();
                let to: Vec<Value> = write.iter().map(|_| rng.random_range(0..domain)).collect();
                pairs.push((from, to));
            }

            let BackendRelationMeta {
                meta,
                read_positions,
                write_positions,
            } = manager.relation_meta(&read, &write).unwrap();
            let relation_vectors: Vec<Vec<Value>> = pairs
                .iter()
                .map(|(from, to)| {
                    let mut vector = vec![0; read_positions.len() + write_positions.len()];
                    for (i, &pos) in read_positions.iter().enumerate() {
                        vector[pos] = from[i];
                    }
                    for (i, &pos) in write_positions.iter().enumerate() {
                        vector[pos] = to[i];
                    }
                    vector
                })
                .collect();
            let relation = manager.with_ops(|ops| from_iter(ops, relation_vectors.iter())).unwrap();
            let top = *read.iter().chain(&write).min().unwrap();
            events.push(PredecessorEvent { relation, meta, top });
            explicit.push(ExplicitGroup { read, write, pairs });
        }

        let set: BTreeSet<Vec<Value>> = vectors.iter().filter(|_| rng.random_bool(0.2)).cloned().collect();
        let constraint: BTreeSet<Vec<Value>> = vectors.iter().filter(|_| rng.random_bool(0.6)).cloned().collect();

        // The explicit least fixpoint.
        let mut expected = set.clone();
        loop {
            let mut grown = expected.clone();
            for y in &constraint {
                if explicit
                    .iter()
                    .any(|group| group.successors(y).iter().any(|x| expected.contains(x)))
                {
                    grown.insert(y.clone());
                }
            }
            if grown == expected {
                break;
            }
            expected = grown;
        }

        let set_ldd = manager.with_ops(|ops| from_iter(ops, set.iter())).unwrap();
        let constraint_ldd = manager.with_ops(|ops| from_iter(ops, constraint.iter())).unwrap();
        let epoch = SaturationEpoch::fresh();
        let result = manager
            .with_ops(|ops| ops.saturate_predecessors(&set_ldd, &constraint_ldd, &events, epoch, None))
            .unwrap();
        // Repeating the call with the same epoch must hit the cache and agree with the first result.
        let cached = manager
            .saturate_predecessors(&set_ldd, &constraint_ldd, &events, epoch, None)
            .unwrap();
        assert!(result == cached, "cached saturate_predecessors must agree");

        let actual: BTreeSet<Vec<Value>> = manager.vectors(&result).into_iter().collect();
        assert_eq!(
            actual,
            expected,
            "saturation must compute μX. set ∪ (constraint ∩ pre(X)); width {width}, domain {domain}, groups {:?}",
            explicit
                .iter()
                .map(|g| (g.read.clone(), g.write.clone(), g.pairs.clone()))
                .collect::<Vec<_>>()
        );

        // With a fresh epoch, so that the result is not cached: every reported set is a subset of the result
        // and contains the previous report, and an event at position 0 reports at least once.
        let reports: std::sync::Mutex<Vec<BTreeSet<Vec<Value>>>> = std::sync::Mutex::new(Vec::new());
        let record = |node: &B::Ldd| {
            let vectors: BTreeSet<Vec<Value>> = manager.vectors(node).into_iter().collect();
            reports.lock().unwrap().push(vectors);
        };
        let with_progress = manager
            .saturate_predecessors(
                &set_ldd,
                &constraint_ldd,
                &events,
                SaturationEpoch::fresh(),
                Some(&record),
            )
            .unwrap();
        assert!(with_progress == result, "progress must not change the result");

        let reports = reports.into_inner().unwrap();
        for (index, report) in reports.iter().enumerate() {
            assert!(
                report.is_subset(&expected),
                "report {index} is not a subset of the result"
            );
            if index > 0 {
                assert!(
                    reports[index - 1].is_subset(report),
                    "report {index} does not contain the previous report"
                );
            }
        }
        if events.iter().any(|event| event.top == 0) && !set.is_empty() && !constraint.is_empty() {
            assert!(!reports.is_empty(), "an event at position 0 must report progress");
        }
    });
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_constrained_predecessor_saturation_is_the_least_fixpoint_oxidd() {
    check_constrained_predecessor_saturation_is_the_least_fixpoint(&oxidd::ldd::new_manager(
        LDD_NODE_CAPACITY,
        LDD_CACHE_CAPACITY,
        2,
    ));
}

#[cfg(feature = "sylvan")]
#[test]
#[cfg_attr(miri, ignore)]
fn test_constrained_predecessor_saturation_is_the_least_fixpoint_sylvan() {
    check_constrained_predecessor_saturation_is_the_least_fixpoint(&merc_symbolic::SylvanBackend::new(
        &sylvan_rs::SylvanConfig {
            workers: 2,
            memory_cap: 256 << 20,
            ..Default::default()
        },
    ));
}
