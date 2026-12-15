//! Tests the reductions and comparisons against the definitions of the equivalences on small random LTSs, and against
//! mCRL2's `ltsconvert`.

use std::collections::BTreeSet;
use std::fs::File;
use std::path::Path;
use std::process::Command;

use log::info;
use merc_collections::BlockIndex;
use merc_collections::IndexedPartition;
use merc_lts::LTS;
use merc_lts::LabelIndex;
use merc_lts::LabelledTransitionSystem;
use merc_lts::StateIndex;
use merc_lts::TransitionLabel;
use merc_lts::mutate_lts;
use merc_lts::random_lts;
use merc_lts::reachable_lts;
use merc_lts::read_mcrl2_aut;
use merc_lts::write_mcrl2_aut;
use merc_reduction::DistinguishingFormula;
use merc_reduction::Equivalence;
use merc_reduction::Partition;
use merc_reduction::compare_lts;
use merc_reduction::diverges;
use merc_reduction::quotient_lts_block;
use merc_reduction::quotient_lts_naive;
use merc_reduction::reduce_lts;
use merc_reduction::strong_bisim_sigref;
use merc_utilities::Timing;
use merc_utilities::random_test;
use rand::RngExt;

/// Compares our reduction against mCRL2's `ltsconvert` on random inputs.
fn test_mcrl2_sigref_vs_ltsconvert(name: &str, equivalence: Equivalence, argument: &str) {
    let Ok(mcrl2_path) = std::env::var("MCRL2_PATH") else {
        println!("Skipping test: MCRL2_PATH not set");
        return;
    };

    let ltsconvert = Path::new(&mcrl2_path).join("ltsconvert");

    // Write the random LTS to a temp file for ltsconvert to process.
    let temp_dir = tempfile::tempdir().unwrap();
    let input_path = temp_dir.path().join("input.aut");
    let output_path = temp_dir.path().join("output.aut");

    random_test(100, |rng| {
        let files = merc_io::DumpFiles::new(name);

        // ltsconvert only works on the reachable part, so restrict our random LTS as well.
        let lts = reachable_lts(&random_lts::<String, _>(rng, 10, 3));
        info!(
            "Generated random LTS with {} states and {} transitions",
            lts.num_of_states(),
            lts.num_of_transitions()
        );

        let mut input_file = File::create(&input_path).unwrap();
        write_mcrl2_aut(&mut input_file, &lts).unwrap();
        files.dump("input.aut", |writer| write_mcrl2_aut(writer, &lts)).unwrap();

        let status = Command::new(&ltsconvert)
            .arg(format!("-e{}", argument))
            .arg(&input_path)
            .arg(&output_path)
            .status()
            .expect("Failed to run ltsconvert");
        assert!(status.success(), "ltsconvert failed with status: {status}");

        let ltsconvert_reduced = read_mcrl2_aut(File::open(&output_path).unwrap()).unwrap();

        let timing = Timing::new();
        let our_reduced = reduce_lts(lts, equivalence, false, &timing);

        files
            .dump("reduced.aut", |writer| write_mcrl2_aut(writer, &our_reduced))
            .unwrap();
        files
            .dump("ltsconvert_reduced.aut", |writer| {
                write_mcrl2_aut(writer, &ltsconvert_reduced)
            })
            .unwrap();

        assert_eq!(
            our_reduced.num_of_states(),
            ltsconvert_reduced.num_of_states(),
            "Number of states differs",
        );
        assert_eq!(
            our_reduced.num_of_transitions(),
            ltsconvert_reduced.num_of_transitions(),
            "Number of transitions differs",
        );

        assert!(
            compare_lts(
                Equivalence::StrongBisim,
                our_reduced,
                ltsconvert_reduced,
                false,
                false,
                &timing
            )
            .0,
            "The reduced LTSs are not strongly bisimilar"
        );
    });
}

#[test]
#[cfg_attr(miri, ignore)] // Miri is too slow
fn test_mcrl2_branching_bisim_sigref_vs_ltsconvert() {
    test_mcrl2_sigref_vs_ltsconvert(
        "test_mcrl2_branching_bisim_sigref_vs_ltsconvert",
        Equivalence::BranchingBisim,
        "branching-bisim",
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Miri is too slow
fn test_mcrl2_divergence_preserving_branching_bisim_sigref_vs_ltsconvert() {
    test_mcrl2_sigref_vs_ltsconvert(
        "test_mcrl2_divergence_preserving_branching_bisim_sigref_vs_ltsconvert",
        Equivalence::BranchingBisimDivergencePreserving,
        "dpbranching-bisim",
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Miri is too slow
fn test_mcrl2_strong_bisim_sigref_vs_ltsconvert() {
    test_mcrl2_sigref_vs_ltsconvert(
        "test_mcrl2_strong_bisim_sigref_vs_ltsconvert",
        Equivalence::StrongBisim,
        "bisim",
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Miri is too slow
fn test_mcrl2_weak_bisim_sigref_vs_ltsconvert() {
    test_mcrl2_sigref_vs_ltsconvert(
        "test_mcrl2_weak_bisim_sigref_vs_ltsconvert",
        Equivalence::WeakBisimSigref,
        "weak-bisim",
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Miri is too slow
fn test_mcrl2_divergence_preserving_weak_bisim_sigref_vs_ltsconvert() {
    test_mcrl2_sigref_vs_ltsconvert(
        "test_mcrl2_divergence_preserving_weak_bisim_sigref_vs_ltsconvert",
        Equivalence::WeakBisimSigrefDivergencePreserving,
        "dpweak-bisim",
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Miri is too slow
fn test_mcrl2_weak_bisimulation_vs_ltsconvert() {
    test_mcrl2_sigref_vs_ltsconvert(
        "test_mcrl2_weak_bisimulation_vs_ltsconvert",
        Equivalence::WeakBisim,
        "weak-bisim",
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Miri is too slow
fn test_mcrl2_divergence_preserving_weak_bisimulation_vs_ltsconvert() {
    test_mcrl2_sigref_vs_ltsconvert(
        "test_mcrl2_divergence_preserving_weak_bisimulation_vs_ltsconvert",
        Equivalence::WeakBisimDivergencePreserving,
        "dpweak-bisim",
    );
}

/// The bisimulations that [Equivalence] distinguishes, besides the preservation of divergence.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Strong,
    Branching,
    Weak,
}

/// Every algorithm, with the bisimulation that it computes and whether that preserves divergence.
const EQUIVALENCES: [(Equivalence, Kind, bool); 14] = [
    (Equivalence::StrongBisim, Kind::Strong, false),
    (Equivalence::StrongBisimNaive, Kind::Strong, false),
    (Equivalence::BranchingBisim, Kind::Branching, false),
    (Equivalence::BranchingBisimNaive, Kind::Branching, false),
    (Equivalence::BranchingBisimDivergencePreserving, Kind::Branching, true),
    (
        Equivalence::BranchingBisimDivergencePreservingNaive,
        Kind::Branching,
        true,
    ),
    (Equivalence::WeakBisim, Kind::Weak, false),
    (Equivalence::WeakBisimParallel, Kind::Weak, false),
    (Equivalence::WeakBisimSigref, Kind::Weak, false),
    (Equivalence::WeakBisimSigrefNaive, Kind::Weak, false),
    (Equivalence::WeakBisimDivergencePreserving, Kind::Weak, true),
    (Equivalence::WeakBisimParallelDivergencePreserving, Kind::Weak, true),
    (Equivalence::WeakBisimSigrefDivergencePreserving, Kind::Weak, true),
    (Equivalence::WeakBisimSigrefNaiveDivergencePreserving, Kind::Weak, true),
];

/// Returns `closure[s][t]` iff `s` reaches `t` with zero or more tau transitions.
fn tau_closure<L: LTS>(lts: &L) -> Vec<Vec<bool>> {
    let n = lts.num_of_states();
    let mut closure = vec![vec![false; n]; n];
    for s in lts.iter_states() {
        closure[s][s] = true;
        for t in lts.outgoing_transitions(s).filter(|t| lts.is_hidden_label(t.label)) {
            closure[s][t.to] = true;
        }
    }
    for k in 0..n {
        for s in 0..n {
            for t in 0..n {
                closure[s][t] |= closure[s][k] && closure[k][t];
            }
        }
    }
    closure
}

/// Returns for every state whether it lies on a cycle of tau transitions.
fn on_tau_cycle<L: LTS>(lts: &L, closure: &[Vec<bool>]) -> Vec<bool> {
    lts.iter_states()
        .map(|s| {
            lts.outgoing_transitions(s)
                .any(|t| lts.is_hidden_label(t.label) && closure[t.to][s])
        })
        .collect()
}

/// Returns `related[s][t]` iff `s` and `t` are bisimilar, as the largest symmetric relation in which every step of a
/// state is matched by its related states.
///
/// Divergence is preserved, as in explicit divergence-preserving bisimilarity, by giving every state on a tau cycle a
/// visible self-loop.
fn bisimilar<L: LTS>(lts: &L, kind: Kind, preserve_divergence: bool) -> Vec<Vec<bool>> {
    let n = lts.num_of_states();
    let closure = tau_closure(lts);

    // The steps of every state, in which tau is `None`.
    let mut steps: Vec<Vec<(Option<usize>, usize)>> = lts
        .iter_states()
        .map(|s| {
            lts.outgoing_transitions(s)
                .map(|t| ((!lts.is_hidden_label(t.label)).then_some(t.label.value()), t.to.value()))
                .collect()
        })
        .collect();
    if preserve_divergence {
        for (s, diverges) in on_tau_cycle(lts, &closure).into_iter().enumerate() {
            if diverges {
                steps[s].push((Some(lts.num_of_labels()), s));
            }
        }
    }

    // Whether t matches every step of s.
    let simulates = |related: &[Vec<bool>], s: usize, t: usize| {
        let reachable = |from: usize| (0..n).filter(|&to| closure[from][to]).collect::<Vec<_>>();
        steps[s].iter().all(|&(a, s2)| match kind {
            Kind::Strong => steps[t].iter().any(|&(b, t2)| a == b && related[s2][t2]),
            // t =tau*=> t1 -a-> t2 with s R t1 and s2 R t2, or a is tau and s2 R t.
            Kind::Branching => {
                (a.is_none() && related[s2][t])
                    || reachable(t)
                        .into_iter()
                        .any(|t1| related[s][t1] && steps[t1].iter().any(|&(b, t2)| a == b && related[s2][t2]))
            }
            // t =tau*=> t1 -a-> t2 =tau*=> t3 with s2 R t3, or a is tau and t =tau*=> t3 with s2 R t3.
            Kind::Weak => {
                let related_after = |t2: usize| reachable(t2).into_iter().any(|t3| related[s2][t3]);
                (a.is_none() && related_after(t))
                    || (a.is_some()
                        && reachable(t)
                            .into_iter()
                            .any(|t1| steps[t1].iter().any(|&(b, t2)| a == b && related_after(t2))))
            }
        })
    };

    let mut related = vec![vec![true; n]; n];
    let mut changed = true;
    while changed {
        changed = false;
        for s in 0..n {
            for t in 0..s {
                if related[s][t] && !(simulates(&related, s, t) && simulates(&related, t, s)) {
                    related[s][t] = false;
                    related[t][s] = false;
                    changed = true;
                }
            }
        }
    }
    related
}

/// Asserts that the quotient of `lts` is equivalent to it, that no two states of the quotient are equivalent, and that
/// no transition of the quotient can be removed.
fn assert_reduces(lts: &LabelledTransitionSystem<String>, equivalence: Equivalence, kind: Kind, divergence: bool) {
    for preprocess in [false, true] {
        let reduced = reduce_lts(lts.clone(), equivalence, preprocess, &Timing::new());

        let (merged, reduced_initial) = lts.clone().merge_disjoint(&reduced);
        let related = bisimilar(&merged, kind, divergence);
        assert!(
            related[merged.initial_state_index()][reduced_initial],
            "{equivalence:?} (preprocess {preprocess}): the quotient is not equivalent to the input"
        );

        for (p, related) in related.iter().enumerate().skip(lts.num_of_states()) {
            assert!(
                !related[lts.num_of_states()..p].contains(&true),
                "{equivalence:?} (preprocess {preprocess}): state {p} of the quotient is equivalent to an earlier one"
            );
        }

        let transitions: Vec<_> = reduced
            .iter_states()
            .flat_map(|s| reduced.outgoing_transitions(s).map(move |t| (s, t.label, t.to)))
            .collect();
        for removed in &transitions {
            let smaller = LabelledTransitionSystem::new(
                reduced.initial_state_index(),
                Some(reduced.num_of_states()),
                || transitions.iter().filter(|t| *t != removed).copied(),
                reduced.labels().to_vec(),
            );
            let related = bisimilar(&reduced.clone().merge_disjoint(&smaller).0, kind, divergence);
            assert!(
                reduced
                    .iter_states()
                    .any(|s| !related[s][reduced.num_of_states() + s.value()]),
                "{equivalence:?} (preprocess {preprocess}): transition {removed:?} of the quotient is redundant"
            );
        }
    }
}

/// Every reduction yields an equivalent LTS without equivalent states or redundant transitions.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_random_reduce_matches_definition() {
    random_test(100, |rng| {
        let lts = random_lts::<String, _>(rng, 10, 3);
        for (equivalence, kind, divergence) in EQUIVALENCES {
            assert_reduces(&lts, equivalence, kind, divergence);
        }
    });
}

/// All algorithms for the same equivalence give the same reduction, also for LTSs that are too large for [bisimilar].
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_random_reductions_agree() {
    random_test(20, |rng| {
        let lts = random_lts::<String, _>(rng, 100, 3);
        let mut reductions: Vec<(Kind, bool, LabelledTransitionSystem<String>)> = Vec::new();
        for (equivalence, kind, divergence) in EQUIVALENCES {
            for preprocess in [false, true] {
                let timing = Timing::new();
                let reduced = reduce_lts(lts.clone(), equivalence, preprocess, &timing);
                let Some((_, _, expected)) = reductions.iter().find(|(k, d, _)| (*k, *d) == (kind, divergence)) else {
                    reductions.push((kind, divergence, reduced));
                    continue;
                };

                assert_eq!(reduced.num_of_states(), expected.num_of_states(), "{equivalence:?}");
                assert_eq!(
                    reduced.num_of_transitions(),
                    expected.num_of_transitions(),
                    "{equivalence:?}"
                );
                let strong = Equivalence::StrongBisim;
                let (equal, _) = compare_lts(strong, reduced, expected.clone(), false, false, &timing);
                assert!(
                    equal,
                    "{equivalence:?} (preprocess {preprocess}) gives another reduction"
                );
            }
        }
    });
}

/// Eliminating tau loops removes the tau self-loops of the representatives, and nothing else.
#[test]
fn test_quotient_lts_block_eliminates_tau_loops() {
    let transitions = [(0, 0, 0), (0, 1, 1), (1, 1, 1)]
        .map(|(from, label, to)| (StateIndex::new(from), LabelIndex::new(label), StateIndex::new(to)));
    let lts = LabelledTransitionSystem::new(
        StateIndex::new(0),
        None,
        || transitions.iter().copied(),
        vec![String::tau_label(), "a".to_string()],
    );

    let (lts, partition) = strong_bisim_sigref(lts, &Timing::new());
    for (eliminate, expected) in [(false, [vec![0, 1], vec![1]]), (true, [vec![1], vec![1]])] {
        let quotient = quotient_lts_block::<_, false>(&lts, &partition, eliminate);
        assert_eq!(quotient.num_of_states(), 2);
        // The labels of the block of state 0, and of that of state 1.
        for (state, expected) in expected.into_iter().enumerate() {
            let block = partition.block_number(StateIndex::new(state));
            let mut labels: Vec<usize> = quotient
                .outgoing_transitions(StateIndex::new(*block))
                .map(|t| t.label.value())
                .collect();
            labels.sort();
            assert_eq!(labels, expected);
        }
    }
}

/// An LTS on which the five equivalences all differ.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_reduce_distinguishes_equivalences() {
    let (tau, a, b, c) = (0, 1, 2, 3);
    let transitions = [
        // State 0 has an inert tau to 1, of which 2 diverges and 3 is a deadlock.
        (0, tau, 1),
        (1, a, 2),
        (1, b, 3),
        (2, tau, 2),
        // c.(b + tau.a) and c.(b + tau.a) + c.a are weakly, but not branching, bisimilar.
        (4, c, 5),
        (5, b, 3),
        (5, tau, 6),
        (6, a, 3),
        (7, c, 5),
        (7, c, 6),
    ]
    .map(|(from, label, to)| (StateIndex::new(from), LabelIndex::new(label), StateIndex::new(to)));
    let lts = LabelledTransitionSystem::new(
        StateIndex::new(0),
        None,
        || transitions.iter().cloned(),
        vec![String::tau_label(), "a".to_string(), "b".to_string(), "c".to_string()],
    );

    for (equivalence, kind, divergence) in EQUIVALENCES {
        let expected = match (kind, divergence) {
            (Kind::Strong, _) => 8,
            (Kind::Branching, true) => 7,
            (Kind::Branching, false) | (Kind::Weak, true) => 6,
            (Kind::Weak, false) => 5,
        };
        let reduced = reduce_lts(lts.clone(), equivalence, false, &Timing::new());
        assert_eq!(reduced.num_of_states(), expected, "{equivalence:?}");
        assert_reduces(&lts, equivalence, kind, divergence);
    }
}

/// Two LTSs are equivalent iff their initial states are bisimilar.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_random_compare_matches_definition() {
    let mut verdicts = [0; 2];
    random_test(100, |rng| {
        let left = random_lts::<String, _>(rng, 10, 3);
        let num_of_mutations = rng.random_range(0..3);
        let mut right = mutate_lts(&left, rng, num_of_mutations).unwrap();
        if rng.random() {
            // Often yields an LTS that is equivalent modulo this equivalence, but not modulo a finer one.
            let (equivalence, _, _) = EQUIVALENCES[rng.random_range(0..EQUIVALENCES.len())];
            right = reduce_lts(right, equivalence, false, &Timing::new());
        }
        let (merged, right_initial) = left.clone().merge_disjoint(&right);

        for (equivalence, kind, divergence) in EQUIVALENCES {
            let expected = bisimilar(&merged, kind, divergence)[merged.initial_state_index()][right_initial];
            verdicts[usize::from(expected)] += 1;
            for preprocess in [false, true] {
                let timing = Timing::new();
                let (result, _) = compare_lts(equivalence, left.clone(), right.clone(), preprocess, false, &timing);
                assert_eq!(result, expected, "{equivalence:?} (preprocess {preprocess})");
            }
        }
    });
    assert!(!verdicts.contains(&0), "both verdicts must occur: {verdicts:?}");
}

/// Returns true iff `formula` holds in `state`.
fn holds<L: LTS>(lts: &L, state: StateIndex, formula: &DistinguishingFormula<L::Label>) -> bool {
    match formula {
        DistinguishingFormula::Diamond { label, conjuncts } => lts
            .outgoing_transitions(state)
            .any(|t| lts.labels()[t.label] == *label && conjuncts.iter().all(|c| holds(lts, t.to, c))),
        DistinguishingFormula::Negate(inner) => !holds(lts, state, inner),
    }
}

/// The counter example is a formula that holds in the left LTS, but not in the right one.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_random_counter_example_distinguishes() {
    let mut num_of_formulas = 0;
    random_test(100, |rng| {
        let left = random_lts::<String, _>(rng, 10, 3);
        let right = mutate_lts(&left, rng, 2).unwrap();

        let timing = Timing::new();
        let equivalence = Equivalence::StrongBisimNaive;
        let (equivalent, formula) = compare_lts(equivalence, left.clone(), right.clone(), false, true, &timing);

        assert_eq!(equivalent, formula.is_none());
        if let Some(formula) = formula {
            num_of_formulas += 1;
            assert!(holds(&left, left.initial_state_index(), &formula), "{formula}");
            assert!(!holds(&right, right.initial_state_index(), &formula), "{formula}");
        }
    });
    assert!(num_of_formulas > 0, "some LTSs must differ");
}

#[test]
fn test_diverges() {
    // State 0 reaches the tau cycle of 1 and 2 by a tau transition and 3 only by a visible one. State 4 reaches the
    // deadlock 6 along two paths.
    let transitions = [
        (0, 0, 1),
        (1, 0, 2),
        (2, 0, 1),
        (3, 1, 0),
        (4, 0, 5),
        (4, 0, 6),
        (5, 0, 6),
    ]
    .map(|(from, label, to)| (StateIndex::new(from), LabelIndex::new(label), StateIndex::new(to)));
    let lts = LabelledTransitionSystem::new(
        StateIndex::new(0),
        None,
        || transitions.iter().copied(),
        vec![String::tau_label(), "a".to_string()],
    );

    let diverging: Vec<bool> = lts.iter_states().map(|s| diverges(&lts, s)).collect();
    assert_eq!(diverging, [true, true, true, false, false, false, false]);
}

/// A state diverges iff it reaches a tau cycle with tau transitions.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_random_diverges() {
    random_test(100, |rng| {
        // Hiding more labels yields states that are reached by several tau paths.
        let lts = random_lts::<String, _>(rng, 30, 3).relabel_merge(
            |label| {
                if label == "a" {
                    String::tau_label()
                } else {
                    label.clone()
                }
            },
            true,
        );
        let closure = tau_closure(&lts);
        let on_cycle = on_tau_cycle(&lts, &closure);
        for s in lts.iter_states() {
            let expected = lts.iter_states().any(|t| closure[s][t] && on_cycle[t]);
            assert_eq!(diverges(&lts, s), expected, "state {s}");
        }
    });
}

/// The quotient has a state per block, and a transition `[s] -a-> [t]` for every `s -a-> t` except for the tau
/// transitions within a block that are eliminated.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_random_quotient_lts_naive() {
    random_test(100, |rng| {
        let lts = random_lts::<String, _>(rng, 20, 3);

        // The first states fill the blocks in order, so that no block is empty.
        let num_of_blocks = rng.random_range(1..=lts.num_of_states());
        let blocks: Vec<BlockIndex> = (0..lts.num_of_states())
            .map(|s| {
                BlockIndex::new(if s < num_of_blocks {
                    s
                } else {
                    rng.random_range(0..num_of_blocks)
                })
            })
            .collect();
        let partition = IndexedPartition::with_partition(blocks.clone(), num_of_blocks);

        for (eliminate_inert_taus, eliminate_tau_loops) in [(false, false), (false, true), (true, false), (true, true)]
        {
            let quotient = &quotient_lts_naive(&lts, &partition, eliminate_inert_taus, eliminate_tau_loops);

            let mut expected = BTreeSet::new();
            for s in lts.iter_states() {
                for t in lts.outgoing_transitions(s) {
                    let inert = lts.is_hidden_label(t.label) && blocks[s] == blocks[t.to];
                    let eliminate = if s == t.to {
                        eliminate_tau_loops
                    } else {
                        eliminate_inert_taus
                    };
                    if !(inert && eliminate) {
                        expected.insert((blocks[s].value(), &lts.labels()[t.label], blocks[t.to].value()));
                    }
                }
            }

            let result: BTreeSet<_> = quotient
                .iter_states()
                .flat_map(|p| {
                    quotient
                        .outgoing_transitions(p)
                        .map(move |t| (p.value(), &quotient.labels()[t.label], t.to.value()))
                })
                .collect();
            assert_eq!(
                result, expected,
                "inert {eliminate_inert_taus}, loops {eliminate_tau_loops}"
            );
            assert_eq!(quotient.num_of_transitions(), expected.len());
            assert_eq!(quotient.num_of_states(), num_of_blocks);
            assert_eq!(*quotient.initial_state_index(), *blocks[lts.initial_state_index()]);
        }
    });
}
