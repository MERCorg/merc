mod common;

use common::bes::bes;
use common::bes::explore;
use common::bes::instantiation;
use common::bes::may;
use common::bes::must;
use common::bes::names;
use common::bes::nat;
use common::paper::apply;
use common::paper::mapping;
use common::paper::paper_example;
use merc_collections::VecBag;
use merc_data::DataExpression;
use merc_data::SortExpression;
use merc_evidence::EvidenceTransition;
use merc_evidence::evidence_lts;
use merc_evidence::solve_with_evidence;
use merc_lts::LTS;
use merc_lts::LtsAction;
use merc_lts::LtsBuilderMem;
use merc_lts::LtsMultiAction;
use merc_pbes::CounterExampleKind;
use merc_pbes::FixpointSymbol;
use merc_pbes::Pbes;
use merc_pbes::PbesExpression;
use merc_pbes::PropositionalVariableInstantiation;
use merc_sabre::InnermostRewriter;
use merc_sabre::RewriteEngine;
use merc_sabre::RewriteSpecification;
use merc_utilities::MercError;
use merc_utilities::optimized_conjunction;
use merc_utilities::optimized_disjunction;
use merc_vpg::Player;

/// `[true]<true>true` on the LTS `s0 -a-> s1 -a-> s1` and `s0 -b-> s2`, where `s2` is a deadlock.
/// The property fails, and the counterexample is the `b` transition into the deadlock; the `a`
/// transition is not part of it.
#[test]
fn test_counterexample() {
    let pbes = bes(
        vec![
            (
                FixpointSymbol::Nu,
                "X0",
                optimized_conjunction([
                    must(instantiation("Y1"), "Zpos_0_a_01", "Zneg_0_a_01"),
                    must(instantiation("Y2"), "Zpos_1_b_02", "Zneg_1_b_02"),
                ]),
            ),
            (
                FixpointSymbol::Nu,
                "Y1",
                may(PbesExpression::true_constant(), "Zpos_2_a_11", "Zneg_2_a_11"),
            ),
            (FixpointSymbol::Nu, "Y2", PbesExpression::false_constant()),
        ],
        &[
            "Zpos_0_a_01",
            "Zpos_1_b_02",
            "Zpos_2_a_11",
            "Zneg_0_a_01",
            "Zneg_1_b_02",
            "Zneg_2_a_11",
        ],
    );

    let evidence = solve_with_evidence(&pbes, explore).unwrap();
    assert_eq!(evidence.winner, Player::Odd);
    assert_eq!(names(&evidence.instantiations), ["Zneg_1_b_02"]);
}

/// `<true>true` on the LTS `s0 -a-> s1` and `s0 -b-> s2`. The property holds, and the witness is a
/// single one of the two transitions.
#[test]
fn test_witness() {
    let pbes = bes(
        vec![(
            FixpointSymbol::Nu,
            "X0",
            optimized_disjunction([
                may(PbesExpression::true_constant(), "Zpos_0_a_01", "Zneg_0_a_01"),
                may(PbesExpression::true_constant(), "Zpos_1_b_02", "Zneg_1_b_02"),
            ]),
        )],
        &["Zpos_0_a_01", "Zpos_1_b_02", "Zneg_0_a_01", "Zneg_1_b_02"],
    );

    let evidence = solve_with_evidence(&pbes, explore).unwrap();
    assert_eq!(evidence.winner, Player::Even);
    assert_eq!(evidence.instantiations.len(), 1);
    assert_eq!(
        CounterExampleKind::from_name(evidence.instantiations[0].name().value()),
        Some(CounterExampleKind::Positive)
    );
}

/// `mu X. [true]X` (every run terminates) on `s0 -a-> s0` and `s0 -b-> s1`. The property fails
/// because of the `a` loop, so the counterexample is that loop, and not the `b` transition into
/// the deadlock `s1`.
#[test]
fn test_counterexample_loop() {
    let pbes = bes(
        vec![
            (
                FixpointSymbol::Mu,
                "X0",
                optimized_conjunction([
                    must(instantiation("X0"), "Zpos_0_a_00", "Zneg_0_a_00"),
                    must(instantiation("X1"), "Zpos_1_b_01", "Zneg_1_b_01"),
                ]),
            ),
            (FixpointSymbol::Mu, "X1", PbesExpression::true_constant()),
        ],
        &["Zpos_0_a_00", "Zpos_1_b_01", "Zneg_0_a_00", "Zneg_1_b_01"],
    );

    let evidence = solve_with_evidence(&pbes, explore).unwrap();
    assert_eq!(evidence.winner, Player::Odd);
    assert_eq!(names(&evidence.instantiations), ["Zneg_0_a_00"]);
}

/// `nu X. [true]X && <true>true`, deadlock freedom, on the self-loop `s0 -a-> s0`. The property
/// holds, and the witness is the loop, reached again through the `nu` variable.
#[test]
fn test_witness_self_loop() {
    let pbes = bes(
        vec![(
            FixpointSymbol::Nu,
            "X0",
            optimized_conjunction([
                must(instantiation("X0"), "Zpos_0_a_00", "Zneg_0_a_00"),
                may(PbesExpression::true_constant(), "Zpos_0_a_00", "Zneg_0_a_00"),
            ]),
        )],
        &["Zpos_0_a_00", "Zneg_0_a_00"],
    );

    let evidence = solve_with_evidence(&pbes, explore).unwrap();
    assert_eq!(evidence.winner, Player::Even);
    assert_eq!(names(&evidence.instantiations), ["Zpos_0_a_00"]);
}

#[test]
fn test_no_counter_example_information() {
    let pbes = bes(vec![(FixpointSymbol::Nu, "X", PbesExpression::true_constant())], &[]);
    assert!(solve_with_evidence(&pbes, explore).is_err());
}

/// An explorer whose second phase reaches an instantiation that the first phase did not explore,
/// as happens when the two phases rewrite to different normal forms, is reported.
#[test]
fn test_unexplored_instantiation_is_reported() {
    let pbes = bes(
        vec![(
            FixpointSymbol::Nu,
            "X0",
            may(PbesExpression::true_constant(), "Zpos_0_a_01", "Zneg_0_a_01"),
        )],
        &["Zpos_0_a_01", "Zneg_0_a_01"],
    );

    let error = solve_with_evidence(&pbes, |pbes, guide| {
        let game = explore(pbes, guide)?;
        if let Some(guide) = guide {
            guide.retained(&PropositionalVariableInstantiation::new("X1", &[]));
        }
        Ok(game)
    })
    .expect_err("the unexplored instantiation must be reported");
    assert!(error.to_string().contains("X1"), "unexpected error: {error}");
}

#[test]
fn test_evidence_transition() {
    let instantiation = PropositionalVariableInstantiation::new("Zneg_3_send", &[nat("0"), nat("7"), nat("1")]);
    let transition = EvidenceTransition::from_instantiation(&instantiation, 1).unwrap();
    assert_eq!(transition.summand, 3);
    assert_eq!(transition.source, [nat("0")]);
    assert_eq!(transition.action_arguments, [nat("7")]);
    assert_eq!(transition.target, [nat("1")]);

    // Too few arguments for two process parameters.
    assert!(EvidenceTransition::from_instantiation(&instantiation, 2).is_err());
}

/// Without process parameters, every argument belongs to the multi-action.
#[test]
fn test_evidence_transition_without_parameters() {
    let instantiation = PropositionalVariableInstantiation::new("Zpos_0_a_b", &[nat("1"), nat("2")]);
    let transition = EvidenceTransition::from_instantiation(&instantiation, 0).unwrap();
    assert!(transition.source.is_empty());
    assert_eq!(transition.action_arguments, [nat("1"), nat("2")]);
    assert!(transition.target.is_empty());
}

/// A wrong number of process parameters is detected when it leaves too few arguments, or when the
/// source and target states it implies differ in the sort of a parameter.
#[test]
fn test_evidence_transition_with_wrong_parameter_count() {
    let boolean = |value: &str| -> DataExpression {
        merc_data::DataFunctionSymbol::with_sort(value, SortExpression::bool().copy()).into()
    };

    // Two parameters of sorts Nat and Bool, without action arguments: (0, true) to (1, false).
    let instantiation =
        PropositionalVariableInstantiation::new("Zpos_0_a", &[nat("0"), boolean("true"), nat("1"), boolean("false")]);
    assert!(EvidenceTransition::from_instantiation(&instantiation, 2).is_ok());

    // Read with one parameter, the source state is `0: Nat` and the target state `false: Bool`.
    let error = EvidenceTransition::from_instantiation(&instantiation, 1)
        .expect_err("the source and target states differ in sort");
    assert!(error.to_string().contains("sort"), "unexpected error: {error}");

    // Three parameters leave too few arguments.
    assert!(EvidenceTransition::from_instantiation(&instantiation, 3).is_err());
}

/// Only the transitions reachable from the initial state end up in the evidence LTS, labelled by the
/// multi-action of their summand applied to their action arguments.
#[test]
fn test_evidence_lts() {
    let transition = |summand, source: &str, argument: &str, target: &str| EvidenceTransition {
        summand,
        source: vec![nat(source)],
        action_arguments: vec![nat(argument)],
        target: vec![nat(target)],
    };
    let transitions = [
        transition(0, "0", "7", "1"),
        transition(1, "1", "8", "2"),
        transition(0, "5", "9", "6"),
    ];
    let label = |transition: &EvidenceTransition| -> Result<LtsMultiAction<LtsAction>, MercError> {
        let action = LtsAction::new(
            ["a", "b"][transition.summand].to_string(),
            vec![SortExpression::nat()],
            transition.action_arguments.clone(),
        );
        Ok(LtsMultiAction::new(VecBag::from_iter([action])))
    };

    let lts = evidence_lts(
        &transitions,
        &[nat("0")],
        label,
        LtsBuilderMem::new(Vec::new(), Vec::new()),
    )
    .unwrap();
    assert_eq!(lts.num_of_states(), 3);
    assert_eq!(lts.num_of_transitions(), 2);
    let mut labels: Vec<String> = lts
        .labels()
        .iter()
        .filter(|label| !label.is_tau_label())
        .map(ToString::to_string)
        .collect();
    labels.sort();
    assert_eq!(labels, ["a(7)", "b(8)"]);

    // An empty evidence is a single state, without any check of the initial state.
    let lts = evidence_lts(&[], &[nat("0")], label, LtsBuilderMem::new(Vec::new(), Vec::new())).unwrap();
    assert_eq!(lts.num_of_states(), 1);
}

/// An initial state that no evidence transition starts in, for example one that is not in the
/// normal form of the rewriter, is an error instead of a silently empty LTS.
#[test]
fn test_evidence_lts_initial_state_not_found() {
    let transitions = [EvidenceTransition {
        summand: 0,
        source: vec![nat("1")],
        action_arguments: Vec::new(),
        target: vec![nat("2")],
    }];
    let Err(error) = evidence_lts(
        &transitions,
        &[nat("one")],
        |_| Ok("a".to_string()),
        LtsBuilderMem::new(Vec::new(), Vec::new()),
    ) else {
        panic!("the initial state is not a source");
    };
    assert!(error.to_string().contains("initial state"), "unexpected error: {error}");
}

/// `X(1)` holds: `n = 2` leads to `X(3)`, which falls through to `Y(3)`, a `nu` loop. The witness
/// is the step from 1 to 3 and the loop on 3; the step from 1 to 2 is not needed.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_witness_paper_example() {
    let pbes = paper_example(FixpointSymbol::Nu);
    let evidence = solve_with_evidence(&pbes, explore).unwrap();
    assert_eq!(evidence.winner, Player::Even);

    let [one, _, three] = values(&pbes);
    assert_eq!(
        evidence.instantiations,
        [
            PropositionalVariableInstantiation::new("Zpos_0_", &[one, three.clone()]),
            PropositionalVariableInstantiation::new("Zpos_1_", &[three.clone(), three]),
        ]
    );
}

/// With `mu` for `Y` the loop on 3 no longer holds, so `X(1)` is false. The counterexample
/// consists of both steps from 1, as the opponent may take either, and the failing loop on 3; the
/// state 2 has no steps and `is_three(2)` fails without any transition.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_counterexample_paper_example() {
    let pbes = paper_example(FixpointSymbol::Mu);
    let evidence = solve_with_evidence(&pbes, explore).unwrap();
    assert_eq!(evidence.winner, Player::Odd);

    let [one, two, three] = values(&pbes);
    let mut instantiations: Vec<String> = evidence.instantiations.iter().map(ToString::to_string).collect();
    instantiations.sort();
    let mut expected: Vec<String> = [
        PropositionalVariableInstantiation::new("Zneg_0_", &[one.clone(), two]),
        PropositionalVariableInstantiation::new("Zneg_0_", &[one, three.clone()]),
        PropositionalVariableInstantiation::new("Zneg_1_", &[three.clone(), three]),
    ]
    .iter()
    .map(ToString::to_string)
    .collect();
    expected.sort();
    assert_eq!(instantiations, expected);
}

/// The values 1, 2 and 3 of the paper example, in the normal form of its rewriter.
fn values(pbes: &Pbes) -> [DataExpression; 3] {
    let data = &pbes.data_specification;
    let mut rewriter = InnermostRewriter::new(&RewriteSpecification::from_data_specification(data));
    let one: DataExpression = mapping(data, "one").into();
    let two = apply(data, "next", &[one.clone(), one.clone()]);
    let three: DataExpression = mapping(data, "three").into();
    [one, two, three].map(|value| rewriter.rewrite(&value))
}
