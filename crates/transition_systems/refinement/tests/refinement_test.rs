//! Tests the refinement checks, and their counter examples, against the definitions of the refinement relations on small
//! random LTSs.

use std::collections::BTreeSet;
use std::collections::VecDeque;

use merc_lts::LTS;
use merc_lts::LabelledTransitionSystem;
use merc_lts::StateIndex;
use merc_lts::mutate_lts;
use merc_lts::random_lts;
use merc_reduction::diverges;
use merc_refinement::CounterExample;
use merc_refinement::ExplorationStrategy;
use merc_refinement::RefinementType;
use merc_refinement::refines;
use merc_utilities::Timing;
use merc_utilities::random_test;
use rand::RngExt;

type Lts = LabelledTransitionSystem<String>;

/// Returns `states` with every state that they reach by tau transitions.
fn tau_closure(lts: &Lts, states: BTreeSet<StateIndex>) -> BTreeSet<StateIndex> {
    let mut todo: Vec<StateIndex> = states.iter().copied().collect();
    let mut result = states;
    while let Some(state) = todo.pop() {
        for t in lts.outgoing_transitions(state) {
            if lts.is_hidden_label(t.label) && result.insert(t.to) {
                todo.push(t.to);
            }
        }
    }
    result
}

/// Returns the states that `trace` reaches from `state`, also by tau transitions in between when `weak`.
fn after(lts: &Lts, state: StateIndex, trace: &[String], weak: bool) -> BTreeSet<StateIndex> {
    let close = |states| if weak { tau_closure(lts, states) } else { states };
    trace.iter().fold(close(BTreeSet::from([state])), |states, label| {
        close(step(lts, &states, label))
    })
}

/// Returns the states that a single transition with the given label reaches from `states`.
fn step(lts: &Lts, states: &BTreeSet<StateIndex>, label: &String) -> BTreeSet<StateIndex> {
    states
        .iter()
        .flat_map(|s| lts.outgoing_transitions(*s))
        .filter(|t| lts.labels()[t.label] == *label)
        .map(|t| t.to)
        .collect()
}

/// Returns the labels that the stable `state` offers, and `None` for an unstable state.
fn stable_offers(lts: &Lts, state: StateIndex) -> Option<BTreeSet<&String>> {
    lts.outgoing_transitions(state)
        .map(|t| (!lts.is_hidden_label(t.label)).then(|| &lts.labels()[t.label]))
        .collect()
}

/// Decides whether `impl_state` refines `spec_state`, by exploring all pairs of an implementation state and the set of
/// all specification states that are reached by the same trace.
fn naive_refines(
    impl_lts: &Lts,
    impl_state: StateIndex,
    spec_lts: &Lts,
    spec_state: StateIndex,
    refinement: RefinementType,
) -> bool {
    let weak = refinement != RefinementType::Trace;
    let initial = (impl_state, after(spec_lts, spec_state, &[], weak));
    let mut visited = BTreeSet::from([initial.clone()]);
    let mut todo = VecDeque::from([initial]);
    while let Some((state, spec_states)) = todo.pop_front() {
        // Every refusal set of `state` is one of a stable specification state.
        let refusals_included = || {
            stable_offers(impl_lts, state).is_none_or(|offers| {
                spec_states
                    .iter()
                    .any(|t| stable_offers(spec_lts, *t).is_some_and(|spec_offers| spec_offers.is_subset(&offers)))
            })
        };

        let valid = match refinement {
            RefinementType::Trace | RefinementType::Weaktrace => true,
            RefinementType::StableFailures => refusals_included(),
            RefinementType::FailuresDivergences => {
                if spec_states.iter().any(|t| diverges(spec_lts, *t)) {
                    // Anything is allowed after a divergence of the specification.
                    continue;
                }
                !diverges(impl_lts, state) && refusals_included()
            }
            // Every set of futures that is impossible in `state` is impossible in a specification state, which is the
            // case iff the traces of that specification state are traces of `state`.
            RefinementType::ImpossibleFutures => spec_states
                .iter()
                .any(|t| naive_refines(spec_lts, *t, impl_lts, state, RefinementType::Weaktrace)),
        };
        if !valid {
            return false;
        }

        for t in impl_lts.outgoing_transitions(state) {
            let next = if weak && impl_lts.is_hidden_label(t.label) {
                spec_states.clone()
            } else {
                let next = step(spec_lts, &spec_states, &impl_lts.labels()[t.label]);
                if weak { tau_closure(spec_lts, next) } else { next }
            };
            if next.is_empty() {
                return false;
            }
            if visited.insert((t.to, next.clone())) {
                todo.push_back((t.to, next));
            }
        }
    }
    true
}

/// Asserts that the trace of `counter_example` leads to a state of the implementation with a property that no state of
/// the specification has after the same trace, and that the refinement forbids this.
fn assert_counter_example(
    impl_lts: &Lts,
    spec_lts: &Lts,
    refinement: RefinementType,
    counter_example: &CounterExample<String>,
) {
    let trace = match (refinement, counter_example) {
        (RefinementType::Trace, CounterExample::Trace(trace)) => trace,
        (RefinementType::Trace, _) | (_, CounterExample::Trace(_)) => {
            panic!("a strong trace only distinguishes strong traces")
        }
        (_, CounterExample::WeakTrace(trace))
        | (
            RefinementType::StableFailures | RefinementType::FailuresDivergences,
            CounterExample::StableFailures(trace, _),
        )
        | (RefinementType::FailuresDivergences, CounterExample::Divergence(trace))
        | (RefinementType::ImpossibleFutures, CounterExample::ImpossibleFutures(trace, _)) => trace,
        _ => panic!("the counter example is not one for {refinement:?}"),
    };
    if refinement == RefinementType::FailuresDivergences {
        // Anything is allowed after a divergence of the specification.
        for length in 0..=trace.len() {
            assert!(
                after(spec_lts, spec_lts.initial_state_index(), &trace[..length], true)
                    .into_iter()
                    .all(|state| !diverges(spec_lts, state)),
                "the specification diverges along {trace:?}"
            );
        }
    }

    let assert_distinguishes = |trace: &[String], weak: bool, property: &dyn Fn(&Lts, StateIndex) -> bool| {
        let occurs = |lts: &Lts| {
            after(lts, lts.initial_state_index(), trace, weak)
                .into_iter()
                .any(|state| property(lts, state))
        };
        assert!(
            occurs(impl_lts),
            "{trace:?} is no counter example in the implementation"
        );
        assert!(!occurs(spec_lts), "{trace:?} is also possible in the specification");
    };

    match counter_example {
        CounterExample::Trace(trace) => assert_distinguishes(trace, false, &|_, _| true),
        CounterExample::WeakTrace(trace) => assert_distinguishes(trace, true, &|_, _| true),
        CounterExample::StableFailures(trace, refusal) => assert_distinguishes(trace, true, &|lts, state| {
            stable_offers(lts, state).is_some_and(|offers| refusal.iter().all(|label| !offers.contains(label)))
        }),
        CounterExample::Divergence(trace) => assert_distinguishes(trace, true, &|lts, state| diverges(lts, state)),
        CounterExample::ImpossibleFutures(trace, futures) => assert_distinguishes(trace, true, &|lts, state| {
            futures.iter().all(|future| after(lts, state, future, true).is_empty())
        }),
    }
}

/// The checks agree with the definition for every strategy, with and without preprocessing, and a failing check gives a
/// valid counter example.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_random_refines_matches_definition() {
    for refinement in [
        RefinementType::Trace,
        RefinementType::Weaktrace,
        RefinementType::StableFailures,
        RefinementType::FailuresDivergences,
        RefinementType::ImpossibleFutures,
    ] {
        let mut verdicts = [0; 2];
        random_test(500, |rng| {
            let spec = random_lts::<String, _>(rng, 8, 3);
            let num_of_mutations = rng.random_range(0..3);
            let implementation = mutate_lts(&spec, rng, num_of_mutations).unwrap();

            let expected = naive_refines(
                &implementation,
                implementation.initial_state_index(),
                &spec,
                spec.initial_state_index(),
                refinement,
            );
            verdicts[usize::from(expected)] += 1;

            for strategy in [ExplorationStrategy::BFS, ExplorationStrategy::DFS] {
                for preprocess in [false, true] {
                    for with_counter_example in [false, true] {
                        let (result, counter_example) = refines(
                            implementation.clone(),
                            spec.clone(),
                            refinement,
                            strategy,
                            preprocess,
                            with_counter_example,
                            &mut Timing::new(),
                        );
                        assert_eq!(
                            result, expected,
                            "{refinement:?} {strategy:?} (preprocess {preprocess}, counter example {with_counter_example})"
                        );
                        assert_eq!(counter_example.is_some(), with_counter_example && !result);
                        if let Some(counter_example) = counter_example {
                            assert_counter_example(&implementation, &spec, refinement, &counter_example);
                        }
                    }
                }
            }
        });
        assert!(
            !verdicts.contains(&0),
            "{refinement:?}: both verdicts must occur: {verdicts:?}"
        );
    }
}
