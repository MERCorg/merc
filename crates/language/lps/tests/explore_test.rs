//! Explores linear processes without using the mCRL2 toolset.
//!
//! The tests on the examples of `examples/mCRL2` need the toolset to linearise them: they read
//! `MCRL2_PATH`, which should point at a directory containing `mcrl22lps` and `lps2lts`, and are
//! skipped when it is not set. The expected sizes are those that `lps2lts` finds.

use std::fs::File;
use std::ops::ControlFlow;
use std::path::Path;
use std::path::PathBuf;
use std::process::Command;

use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::SortExpression;
use merc_explore::CachingStrategy;
use merc_explore::ExplorationStrategy;
use merc_explore::LPS;
use merc_explore::Summand;
use merc_io::temp_dir;
use merc_io::traced_command;
use merc_lps::AppliedLpsTransformation;
use merc_lps::CfgLinearProcessSpecification;
use merc_lps::DataRewriter;
use merc_lps::EXPLICIT_LPS_PREPROCESSING;
use merc_lps::ExplicitLinearProcessSpecification;
use merc_lps::InnerDataRewriter;
use merc_lps::LinearProcessSpecification;
use merc_lps::LpsMultiActionLabel;
use merc_lps::LpsTransformation;
use merc_lps::LpsWellTypedError;
use merc_lps::RewriterKind;
use merc_lps::TransformedLps;
use merc_lps::explore_lps_explicit;
use merc_lps::explore_lps_explicit_parallel;
use merc_lps::explore_lps_symbolic;
use merc_lps::read_lps;
use merc_lps::transformations::eliminate_constant_parameters;
use merc_lps::transformations::instantiate_global_variables;
use merc_lps::transformations::one_point_rule_rewrite;
use merc_lps::transformations::remove_unused_parameters;
use merc_lps::transformations::resolve_name_clashes;
use merc_lps::transformations::simplify;
use merc_lps::write_lps;
use merc_lts::LTS;
use merc_lts::LtsBuilderMem;
use merc_lts::MutexLtsBuilder;
use merc_lts::read_mcrl2_aut;
use merc_process::ProcessSpecification;
use merc_reduction::Equivalence;
use merc_reduction::compare_lts;
use merc_symbolic::LDD_CACHE_CAPACITY;
use merc_symbolic::LDD_NODE_CAPACITY;
use merc_symbolic::LddLenCache;
use merc_symbolic::ReachabilityOptions;
use merc_symbolic::SymbolicLpsOptions;
use merc_symbolic::ldd_len;
use merc_syntax::random_boolean_lps;
use merc_utilities::MercError;
use merc_utilities::Timing;
use merc_utilities::random_test;
use rand::Rng;
use rand::RngExt;
use rand::seq::SliceRandom;
use test_case::test_case;

/// An example of `examples/mCRL2`, linearised by `mcrl22lps`.
struct Mcrl2Example {
    tools: PathBuf,
    lps_path: PathBuf,
    lps: LinearProcessSpecification,
    // Keeps the linearised example until the test is done.
    _directory: tempfile::TempDir,
}

impl Mcrl2Example {
    /// Linearises `example`, a path relative to `examples/mCRL2`, or returns `None` when
    /// `MCRL2_PATH` is not set.
    fn linearise(example: &str) -> Option<Self> {
        let Some(tools) = std::env::var_os("MCRL2_PATH") else {
            println!("Skipping test: MCRL2_PATH not set");
            return None;
        };
        let tools = PathBuf::from(tools);

        let source = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../examples/mCRL2")
            .join(example);
        let directory = temp_dir("merc_lps_explore_test").unwrap();
        let lps_path = directory.path().join("example.lps");
        run(&tools.join("mcrl22lps"), &[&source, &lps_path]);

        let lps = read_lps(File::open(&lps_path).unwrap()).unwrap();
        Some(Mcrl2Example {
            tools,
            lps_path,
            lps,
            _directory: directory,
        })
    }

    /// The number of states and transitions that `lps2lts` finds.
    fn lps2lts(&self) -> (usize, usize) {
        let aut_path = self.lps_path.with_extension("aut");
        run(&self.tools.join("lps2lts"), &[&self.lps_path, &aut_path]);
        let lts = read_mcrl2_aut(File::open(&aut_path).unwrap()).unwrap();
        (lts.num_of_states(), lts.num_of_transitions())
    }

    /// The example with its global variables instantiated.
    fn instantiated(&self) -> LinearProcessSpecification {
        instantiate_global_variables(self.lps.clone()).unwrap().0
    }
}

/// A rewriter of the default kind for the data expressions of `lps`, which explorers can share.
fn inner_rewriter(lps: &LinearProcessSpecification) -> InnerDataRewriter {
    InnerDataRewriter::new(RewriterKind::default(), &lps.data_specification).unwrap()
}

/// The LPS that `text` denotes, which is in linear form.
fn lps(text: &str) -> LinearProcessSpecification {
    LinearProcessSpecification::from_text(text).unwrap_or_else(|error| panic!("{error} in\n{text}"))
}

/// The variable `name: Bool`.
fn boolean(name: &str) -> DataVariable {
    DataVariable::with_sort(name, SortExpression::bool().copy())
}

/// As [inner_rewriter], for a single thread.
fn rewriter(lps: &LinearProcessSpecification) -> DataRewriter {
    inner_rewriter(lps).into()
}

/// Applies `transformations` to `lps`, with a rewriter for it.
fn transform(
    lps: &LinearProcessSpecification,
    transformations: &[LpsTransformation],
) -> Result<TransformedLps, MercError> {
    TransformedLps::new(lps, &inner_rewriter(lps), transformations)
}

/// Runs `tool` with the given arguments, and fails when it does not succeed.
fn run(tool: &Path, arguments: &[&Path]) {
    let status = traced_command(Command::new(tool).args(arguments))
        .unwrap_or_else(|error| panic!("Failed to execute {}: {error}", tool.display()));
    assert!(status.success(), "{} failed with status: {status}", tool.display());
}

fn builder() -> LtsBuilderMem<LpsMultiActionLabel> {
    LtsBuilderMem::new(Vec::new(), Vec::new())
}

#[test_case("academic/abp/abp.mcrl2" ; "alternating bit protocol")]
#[test_case("academic/mutex_models/Petersons/Petersons_spec.mcrl2" ; "numbers on left hand sides")]
#[test_case("academic/mutex_models/Mutex-naive/Mutex-naive_spec.mcrl2" ; "naive mutex")]
#[test_case("academic/mutex_models/Improved-mutex-naive/Improved-mutex-naive_spec.mcrl2" ; "improved naive mutex")]
#[test_case("academic/dining/dining3_seq.mcrl2" ; "dining philosophers")]
#[test_case("academic/hopcroft/hopcroft.mcrl2" ; "hopcroft")]
#[test_case("academic/scheduler/scheduler.mcrl2" ; "scheduler")]
#[test_case("academic/tree/tree.mcrl2" ; "tree")]
#[test_case("academic/producer_consumer/producer_consumer.mcrl2" ; "producer consumer")]
#[test_case("language/divide2_10.mcrl2" ; "divide")]
#[test_case("language/delta.mcrl2" ; "deadlock")]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_mcrl2_explore_explicit(example: &str) {
    let Some(example) = Mcrl2Example::linearise(example) else {
        return;
    };
    let expected = example.lps2lts();

    let lps = example.instantiated();
    let rewriter = inner_rewriter(&lps);

    for (caching, control_flow) in [
        (CachingStrategy::None, false),
        (CachingStrategy::None, true),
        (CachingStrategy::Local, false),
    ] {
        let lts = explore_lps_explicit(
            &mut builder(),
            &lps,
            &rewriter,
            EXPLICIT_LPS_PREPROCESSING,
            caching,
            ExplorationStrategy::Dfs,
            control_flow,
            &Timing::new(),
        )
        .unwrap();

        assert_eq!(
            (lts.num_of_states(), lts.num_of_transitions()),
            expected,
            "{caching:?}, control flow {control_flow}"
        );
    }
}

#[test_case("academic/abp/abp.mcrl2" ; "alternating bit protocol")]
#[test_case("academic/dining/dining3_seq.mcrl2" ; "dining philosophers")]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_mcrl2_explore_parallel(example: &str) {
    let Some(example) = Mcrl2Example::linearise(example) else {
        return;
    };
    let (_, transitions) = example.lps2lts();

    let lps = example.instantiated();

    // The state indices of a parallel exploration are sparse, so only the transitions are counted.
    let lts = explore_lps_explicit_parallel(
        &mut MutexLtsBuilder::new(builder()),
        &lps,
        &inner_rewriter(&lps),
        EXPLICIT_LPS_PREPROCESSING,
        CachingStrategy::None,
        2,
        false,
        false,
        &Timing::new(),
    )
    .unwrap();

    assert_eq!(lts.num_of_transitions(), transitions);
}

#[test_case("academic/abp/abp.mcrl2" ; "alternating bit protocol")]
#[test_case("academic/dining/dining3_seq.mcrl2" ; "dining philosophers")]
#[cfg_attr(miri, ignore)] // oxidd does not work with miri.
fn test_mcrl2_explore_symbolic(example: &str) {
    let Some(example) = Mcrl2Example::linearise(example) else {
        return;
    };
    let (states, _) = example.lps2lts();

    let lps = example.instantiated();
    let storage = oxidd::ldd::new_manager(LDD_NODE_CAPACITY, LDD_CACHE_CAPACITY, 1);
    let result = explore_lps_symbolic(
        &storage,
        &lps,
        &inner_rewriter(&lps),
        EXPLICIT_LPS_PREPROCESSING,
        &SymbolicLpsOptions::default(),
        &ReachabilityOptions::default(),
        &Timing::new(),
        |_, _| ControlFlow::Continue(()),
    )
    .unwrap();

    assert_eq!(
        ldd_len(&result.states, &mut LddLenCache::new()).exact(),
        Some(states as _)
    );
}

/// An example that can be explored without preparing it, and whose constants can be put back.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_mcrl2_transformed_lps_has_the_same_state_space() {
    let Some(example) = Mcrl2Example::linearise("academic/abp/abp.mcrl2") else {
        return;
    };
    let expected = example.lps2lts();
    let lps = example.instantiated();

    let transformed = transform(&lps, EXPLICIT_LPS_PREPROCESSING).unwrap();
    assert!(!transformed.sigma().is_empty());
    let plain = transformed.to_lps();
    plain.check_well_typed().unwrap();

    for control_flow in [false, true] {
        assert_eq!(explore(&lps, &[], control_flow).unwrap(), expected);
        assert_eq!(explore(&plain, &[], control_flow).unwrap(), expected);
        // Preparing an LPS that was already prepared keeps the state space as well.
        assert_eq!(
            explore(&plain, EXPLICIT_LPS_PREPROCESSING, control_flow).unwrap(),
            expected
        );
    }
}

/// A variable that is already called like the first constant must not be captured by it.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_mcrl2_replaced_constants_do_not_clash() {
    let Some(example) = Mcrl2Example::linearise("academic/abp/abp.mcrl2") else {
        return;
    };

    let mut lps = example.instantiated();
    let parameter = DataVariable::with_sort("@rewr_var0", lps.process_parameters[0].sort());
    lps.process_parameters.push(parameter.clone());
    lps.initial_state.push(lps.initial_state[0].clone());
    for summand in &mut lps.action_summands {
        summand.next_state.push(None);
    }

    let lps = transform(&lps, EXPLICIT_LPS_PREPROCESSING).unwrap();
    let constants = lps.sigma();
    assert!(!constants.is_empty());
    assert!(
        constants
            .variables()
            .iter()
            .all(|variable| variable.name() != "@rewr_var0"),
        "a constant reuses the name of a process parameter"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_mcrl2_global_variables_must_be_instantiated() {
    let Some(example) = Mcrl2Example::linearise("academic/abp/abp.mcrl2") else {
        return;
    };

    assert!(!example.lps.global_variables.is_empty());
    let error = explore(&example.lps, &[], false).expect_err("global variables have no value");
    assert!(error.to_string().contains("global variables"), "{error}");
    for transformations in [
        EXPLICIT_LPS_PREPROCESSING,
        &[LpsTransformation::InstantiateGlobalVariables],
    ] {
        assert_eq!(
            explore(&example.lps, transformations, false).unwrap(),
            example.lps2lts()
        );
    }
}

/// Explores `lps` after applying `transformations`, returning the number of states and transitions.
fn explore(
    lps: &LinearProcessSpecification,
    transformations: &[LpsTransformation],
    control_flow: bool,
) -> Result<(usize, usize), MercError> {
    let lts = explore_lps_explicit(
        &mut builder(),
        lps,
        &inner_rewriter(lps),
        transformations,
        CachingStrategy::None,
        ExplorationStrategy::Dfs,
        control_flow,
        &Timing::new(),
    )?;
    Ok((lts.num_of_states(), lts.num_of_transitions()))
}

/// The summation variable is the same term as the parameter and hence shadows it. Without
/// preprocessing nothing renames it.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_summation_variable_shadows_parameter() {
    let lps = lps("act a; proc P(d: Bool) = sum d: Bool . d -> a . P(d = d); init P(false);");
    for control_flow in [false, true] {
        assert_eq!(explore(&lps, &[], control_flow).unwrap(), (2, 2));
    }
}

/// The one-point rule eliminates the summation variable `d`, and not the parameter that it shadows.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_one_point_rule_on_a_shadowing_variable() {
    let lps = lps("sort D = struct c1 | c2;
         act a;
         proc P(d: D) = sum d: D . (d == c1) -> a . P(d = d);
         init P(c2);");

    let (eliminated, _) = one_point_rule_rewrite(lps.clone(), &mut rewriter(&lps));
    assert!(eliminated.action_summands[0].summation_variables.is_empty());
    let next_state = eliminated.action_summands[0].next_state[0].as_ref();
    assert_eq!(next_state.expect("d is assigned").to_string(), "c1");
    assert_eq!(explore(&eliminated, &[], false).unwrap(), (2, 2));

    for transformations in [&[], EXPLICIT_LPS_PREPROCESSING] {
        assert_eq!(explore(&lps, transformations, false).unwrap(), (2, 2));
    }
}

/// The constant `!true` is put back next to a binder whose body has a free variable.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_constants_are_put_back_next_to_a_binder() {
    let lps = |constant: &str| {
        lps(&format!(
            "act a;
             proc P(p: Bool) = (p == {constant} && exists x: Bool . x == p) -> a . P();
             init P(false);"
        ))
    };

    let transformed = transform(&lps("!true"), EXPLICIT_LPS_PREPROCESSING).unwrap();
    assert_eq!(transformed.sigma().values(), [DataExpression::bool_literal(false)]);
    assert_eq!(
        transformed.to_lps().action_summands[0].condition,
        lps("false").action_summands[0].condition
    );
}

/// The order in which a summand lists its variables does not influence the order of its transitions.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_order_of_summation_variables_does_not_matter() {
    let labels = |variables: &str| {
        let lps = lps(&format!(
            "sort D = struct d1 | d2 | d3;
             act a: D # Bool;
             proc P(p: Bool) = sum {variables} . a(x, b) . P();
             init P(false);"
        ));
        let rewriter = inner_rewriter(&lps);
        let lps = ExplicitLinearProcessSpecification::new(&lps, &rewriter, EXPLICIT_LPS_PREPROCESSING).unwrap();
        let mut context = lps.create_context();
        let mut labels = Vec::new();
        lps.summands()[0]
            .enumerate(&mut context, &lps.initial_state(), |label, _| {
                labels.push(label.to_string());
                Ok(())
            })
            .unwrap();
        labels
    };

    let listed = labels("x: D, b: Bool");
    assert_eq!(listed.len(), 6);
    assert_eq!(listed, labels("b: Bool, x: D"));
}

/// The summation variable `d` and the parameter `p` shadow the global variables of the same name, so
/// only `g` in the initial state is instantiated.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_instantiating_global_variables_preserves_bound_variables() {
    let lps = lps("act a;
         glob d, p, g: Bool;
         proc P(p: Bool) = sum d: Bool . d -> a . P(p = p);
         init P(g);");
    let summand = lps.action_summands[0].clone();

    let (instantiated, assignments) = instantiate_global_variables(lps).unwrap();
    assert!(instantiated.global_variables.is_empty());
    assert_eq!(instantiated.action_summands[0], summand);
    assert_eq!(instantiated.initial_state, vec![assignments.values()[2].clone()]);
    assert_eq!(explore(&instantiated, &[], false).unwrap(), (1, 1));
}

/// In `t(n+1) = f(t(n), t(n))` over `t(0) = f(p, g(c))` only `g(c)` is a closed application, and
/// there are `n + 2` distinct open applications but `2^(n+1)` in the tree the term unfolds to. That
/// tree is also the size of the text, so `t(n)` is built from the terms for `t(0)`.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_replacing_constants_keeps_shared_terms_shared() {
    let with_next_state = |value: &str| {
        lps(&format!(
            "sort D;
             cons c: D;
             map f: D # D -> D; g: D -> D;
             act a;
             proc P(p: D) = a . P(p = {value});
             init P(c);"
        ))
    };
    let next_state = |lps: &LinearProcessSpecification| -> DataExpression {
        lps.action_summands[0].next_state[0].clone().expect("p is assigned")
    };

    let mut lps = with_next_state("f(p, g(c))");
    let closed = next_state(&with_next_state("g(c)"));
    let f = next_state(&lps).data_head().protect();
    let p = lps.process_parameters[0].clone();
    let term = |leaf: DataExpression| {
        let mut t: DataExpression = DataApplication::with_args(&f, &[p.clone().into(), leaf]).into();
        for _ in 0..64 {
            t = DataApplication::with_args(&f, &[t.clone(), t]).into();
        }
        t
    };
    lps.action_summands[0].next_state = vec![Some(term(closed.clone()))];

    let original = lps.action_summands[0].clone();
    let lps = transform(&lps, EXPLICIT_LPS_PREPROCESSING).unwrap();

    let assignments = lps.sigma();
    assert_eq!(assignments.len(), 1);
    assert_eq!(assignments.values()[0], closed);
    assert_eq!(
        lps.lps().action_summands[0].next_state[0],
        Some(term(assignments.variables()[0].clone().into()))
    );
    assert_eq!(lps.to_lps().action_summands[0], original);
}

/// An unassigned parameter keeps its value although a summation variable has the same name.
#[test_case(&[] ; "as given")]
#[test_case(EXPLICIT_LPS_PREPROCESSING ; "prepared")]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_unassigned_parameter_is_not_captured_by_a_summation_variable(transformations: &[LpsTransformation]) {
    let lps = lps("act a; proc P(d: Bool) = sum d: Bool . d -> a . P(); init P(false);");

    let mut bytes = Vec::new();
    write_lps(&lps, &mut bytes).unwrap();
    let lps = read_lps(&bytes[..]).unwrap();
    assert_eq!(explore(&lps, transformations, false).unwrap(), (1, 1));
}

/// The equality in the condition is about the summation variable, not about the parameter.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_control_flow_pruning_respects_shadowing() {
    let lps = lps("act a; proc P(d: Bool) = sum d: Bool . (d == true) -> a . P(d = false); init P(false);");
    assert!(lps.has_name_clashes());
    let (resolved, _) = resolve_name_clashes(lps.clone());
    assert!(!resolved.has_name_clashes());

    for control_flow in [false, true] {
        assert_eq!(explore(&lps, &[], control_flow).unwrap(), (1, 1));
    }
}

/// An LPS over the constants `d1` and `d2`, for which only `equations` decide equality.
fn lps_over_two_constants(equations: &str) -> LinearProcessSpecification {
    lps(&format!(
        "sort D;
         map d1, d2: D;
         {equations}
         act a;
         proc P(d: D) = (d == d1) -> a . P(d = d1);
         init P(d2);"
    ))
}

/// With these equations `==` is coarser than syntactic equality: `d1` and `d2` are the same location
/// of the control flow parameter `d`.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_control_flow_pruning_respects_user_defined_equality() {
    let lps = lps_over_two_constants("eqn d1 == d2 = true; d2 == d1 = true;");
    let rewriter = inner_rewriter(&lps);
    let cfg = CfgLinearProcessSpecification::new(&lps, &rewriter, &[]).unwrap();
    assert_eq!(cfg.control_flow_parameters(), [0]);

    for control_flow in [false, true] {
        assert_eq!(explore(&lps, &[], control_flow).unwrap(), (2, 2));
    }
}

/// Without equations, `d1 == d2` does not rewrite to `true` or `false`, so the locations of `d` are
/// unknown and `d` is not a control flow parameter.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_undecided_locations_are_not_control_flow() {
    let lps = lps_over_two_constants("");
    let rewriter = inner_rewriter(&lps);
    let cfg = CfgLinearProcessSpecification::new(&lps, &rewriter, &[]).unwrap();
    assert!(cfg.control_flow_parameters().is_empty());
}

/// A random LPS over at most three Boolean parameters, see [random_boolean_lps].
fn random_lps<R: Rng>(rng: &mut R) -> LinearProcessSpecification {
    let spec = random_boolean_lps(rng, &["p", "q", "r"], 3);
    LinearProcessSpecification::from_specification(&ProcessSpecification::from_untyped(spec).unwrap()).unwrap()
}

/// A transformation that maps an LPS to a strongly bisimilar LPS.
type Transformation = (
    &'static str,
    fn(LinearProcessSpecification) -> LinearProcessSpecification,
);

/// The transformations of an LPS without global variables.
const TRANSFORMATIONS: [Transformation; 6] = [
    ("simplify", simplify),
    ("eliminate_constant_parameters", |lps| {
        let mut rewriter = rewriter(&lps);
        eliminate_constant_parameters(lps, &mut rewriter).0
    }),
    ("remove_unused_parameters", |lps| remove_unused_parameters(lps).0),
    ("resolve_name_clashes", |lps| resolve_name_clashes(lps).0),
    ("one_point_rule_rewrite", |lps| {
        let mut rewriter = rewriter(&lps);
        one_point_rule_rewrite(lps, &mut rewriter).0
    }),
    ("prepare", |lps| {
        transform(&lps, EXPLICIT_LPS_PREPROCESSING).unwrap().to_lps()
    }),
];

/// The transformations, in a random order and combination, give an LPS that is strongly bisimilar to
/// the input, also when summation variables shadow parameters, and the explorer finds the same
/// behaviour when it applies the usual or random transformations itself, and prunes the summands with
/// the control flow or not. An unused global variable is added at random, which
/// [simplify] removes so that the result can be explored.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_random_transformations_preserve_strong_bisimilarity() {
    // Every exploration builds a rewriter for the completed data specification, which takes
    // seconds in a debug build.
    let iterations = if cfg!(debug_assertions) { 3 } else { 50 };
    random_test(iterations, |rng| {
        let input = random_lps(rng);

        let mut transformations = TRANSFORMATIONS.to_vec();
        transformations.shuffle(rng);
        transformations.truncate(rng.random_range(1..=3));
        let mut result = input.clone();
        if rng.random_bool(0.3) {
            result.global_variables = vec![boolean("g")];
            result = simplify(result);
        }
        for (_, transformation) in &transformations {
            result = transformation(result);
        }
        let names: Vec<&str> = transformations.iter().map(|(name, _)| *name).collect();

        let explore = |lps: &LinearProcessSpecification, transformations: &[LpsTransformation], control_flow: bool| {
            explore_lps_explicit(
                &mut builder(),
                lps,
                &inner_rewriter(lps),
                transformations,
                CachingStrategy::None,
                ExplorationStrategy::Dfs,
                control_flow,
                &Timing::new(),
            )
            .unwrap()
        };
        let expected = explore(&input, &[], false);
        for prepare in [EXPLICIT_LPS_PREPROCESSING, &random_preprocessing(rng)] {
            let control_flow = rng.random();
            let (bisimilar, _) = compare_lts(
                Equivalence::StrongBisim,
                expected.clone(),
                explore(&result, prepare, control_flow),
                false,
                false,
                &Timing::new(),
            );
            assert!(
                bisimilar,
                "{names:?} with {prepare:?} and control flow {control_flow} gives an LPS that is not strongly bisimilar to\n{input}\nresult\n{result}"
            );
        }
    });
}

/// Some transformations in a random order, possibly followed by replacing the constants.
fn random_preprocessing<R: Rng>(rng: &mut R) -> Vec<LpsTransformation> {
    let mut result = vec![
        LpsTransformation::InstantiateGlobalVariables,
        LpsTransformation::OnePointRuleRewrite,
        LpsTransformation::Simplify,
        LpsTransformation::EliminateConstantParameters,
        LpsTransformation::RemoveUnusedParameters,
        LpsTransformation::OrderSummandVariables,
    ];
    result.shuffle(rng);
    result.truncate(rng.random_range(0..=result.len()));
    if rng.random() {
        result.push(LpsTransformation::ReplaceConstantsByVariables);
    }
    result
}

/// Every transformation records what it did.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_transformations_are_recorded() {
    let lps = lps("act a;
         glob g: Bool;
         proc P(p, q, r: Bool) = sum p, s: Bool . (s == r) -> a . P(r = !s);
         init P(g, true, false);");

    let list = [
        LpsTransformation::InstantiateGlobalVariables,
        LpsTransformation::OnePointRuleRewrite,
        LpsTransformation::Simplify,
        LpsTransformation::EliminateConstantParameters,
        LpsTransformation::RemoveUnusedParameters,
        LpsTransformation::OrderSummandVariables,
        LpsTransformation::ReplaceConstantsByVariables,
    ];
    let transformed = transform(&lps, &list).unwrap();
    let applied = transformed.transformations();
    assert_eq!(applied.iter().map(|applied| applied.kind()).collect::<Vec<_>>(), list);

    assert_eq!(transformed.renamings().len(), 1);
    assert_eq!(transformed.renamings()[0].len(), 1);
    assert_eq!(transformed.renamings()[0][0].1, boolean("p"));

    let AppliedLpsTransformation::InstantiateGlobalVariables { assignments } = &applied[0] else {
        panic!("the global variables are instantiated first");
    };
    assert_eq!(assignments.variables(), [boolean("g")]);
    let AppliedLpsTransformation::OnePointRuleRewrite(eliminations) = &applied[1] else {
        panic!("the one-point rule is applied second");
    };
    assert_eq!(eliminations.summand_origin, [0]);
    assert_eq!(eliminations.eliminated[0].variables(), [boolean("s")]);
    assert_eq!(eliminations.eliminated[0].values(), [boolean("r").into()]);
    let AppliedLpsTransformation::EliminateConstantParameters { assignments } = &applied[3] else {
        panic!("the constant parameters are eliminated fourth");
    };
    assert_eq!(assignments.variables(), [boolean("p"), boolean("q")]);
    // With `s` replaced by `r`, the parameter `r` is only read to compute its own next value.
    let AppliedLpsTransformation::RemoveUnusedParameters { removed } = &applied[4] else {
        panic!("the unused parameters are removed fifth");
    };
    assert_eq!(*removed, [boolean("r")]);
    assert!(transformed.lps().process_parameters.is_empty());
}

/// A list is rejected when a transformation is applied before one that it needs, or after the
/// constants have been replaced.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_transformations_in_a_wrong_order_are_rejected() {
    let lps = lps("act a; glob g: Bool; proc P(p: Bool) = (p == g) -> a . P(); init P(false);");

    for (list, expected) in [
        (vec![], "before the exploration"),
        (
            vec![
                LpsTransformation::OnePointRuleRewrite,
                LpsTransformation::InstantiateGlobalVariables,
            ],
            "before the one-point rule",
        ),
        (
            vec![
                LpsTransformation::InstantiateGlobalVariables,
                LpsTransformation::ReplaceConstantsByVariables,
                LpsTransformation::ReplaceConstantsByVariables,
            ],
            "after the constants are replaced",
        ),
    ] {
        let error = transform(&lps, &list).err().expect("the order is wrong");
        assert!(error.to_string().contains(expected), "{error}");
    }
}

/// The condition fixes `n`, and `m` does not occur. Both have infinitely many values, so the LPS can
/// only be explored because the explorer eliminates them.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_preparation_eliminates_variables_of_infinite_sorts() {
    let lps = lps("act a; proc P(p: Nat) = sum n, m: Nat . (n == p) -> a . P(p = n); init P(0);");

    let transformed = transform(&lps, EXPLICIT_LPS_PREPROCESSING).unwrap();
    assert!(transformed.lps().action_summands[0].summation_variables.is_empty());
    assert_eq!(explore(&lps, EXPLICIT_LPS_PREPROCESSING, false).unwrap(), (1, 1));

    let kept = transform(&lps, &[]).unwrap();
    assert_eq!(kept.lps().action_summands[0].summation_variables.len(), 2);
}

/// Every violation of a condition of [LinearProcessSpecification::check_well_typed] is reported. The
/// type checker rejects the text of such an LPS, so a well typed one is changed.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_ill_typed_lps_is_rejected() {
    let [p, d, undeclared] = ["p", "d", "undeclared"].map(boolean);
    let well_typed = lps("act a; proc P(p: Bool) = sum d: Bool . d -> a . P(p = d); init P(false);");
    well_typed.check_well_typed().unwrap();

    let number = DataExpression::from(DataVariable::with_sort("n", SortExpression::nat().copy()));
    let check = |change: &dyn Fn(&mut LinearProcessSpecification)| {
        let mut lps = well_typed.clone();
        change(&mut lps);
        lps.check_well_typed().expect_err("the LPS is not well typed")
    };

    assert!(matches!(
        check(&|lps| lps.action_summands[0].summation_variables.push(d.clone())),
        LpsWellTypedError::DuplicateVariable { .. }
    ));
    assert!(matches!(
        check(&|lps| lps.global_variables = vec![d.clone(), d.clone()]),
        LpsWellTypedError::DuplicateVariable { .. }
    ));
    assert!(matches!(
        check(&|lps| lps.action_summands[0].condition = undeclared.clone().into()),
        LpsWellTypedError::UndeclaredVariable { .. }
    ));
    assert!(
        matches!(
            check(&|lps| lps.initial_state = vec![p.clone().into()]),
            LpsWellTypedError::UndeclaredVariable { .. }
        ),
        "a parameter is not in scope in the initial state"
    );
    assert!(matches!(
        check(&|lps| lps.action_labels.clear()),
        LpsWellTypedError::UndeclaredAction { .. }
    ));
    assert!(matches!(
        check(&|lps| lps.action_summands[0].next_state.clear()),
        LpsWellTypedError::WrongNumberOfValues { .. }
    ));
    assert!(matches!(
        check(&|lps| {
            lps.action_summands[0].summation_variables =
                vec![DataVariable::with_sort("n", SortExpression::nat().copy())];
            lps.action_summands[0].condition = number.clone();
        }),
        LpsWellTypedError::SortMismatch { .. }
    ));
}

/// The parameter `p` is constant and `q` only feeds itself, so both are removed.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_constant_and_unused_parameters_are_removed() {
    let lps = lps("act a: Bool; proc P(p, q: Bool) = p -> a(p) . P(q = !q); init P(true, false);");

    let mut rewriter = rewriter(&lps);
    let (result, constants) = eliminate_constant_parameters(lps, &mut rewriter);
    assert_eq!(constants.variables(), [boolean("p")]);
    let (result, unused) = remove_unused_parameters(result);
    assert_eq!(unused, [boolean("q")]);
    assert!(result.process_parameters.is_empty());
    assert_eq!(explore(&result, &[], false).unwrap(), (1, 1));
}

/// Explores a process that counts to `LAST` in steps of one, or of two from an even number, where a
/// quantifier decides whether a number is even, and compares it with the same process that uses the
/// remainder instead. All threads share the rewriter that decides the quantifier.
#[test_case(RewriterKind::Innermost ; "innermost")]
#[test_case(RewriterKind::Jitty ; "jitty")]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_quantifier_in_condition(kind: RewriterKind) {
    const LAST: usize = 12;

    let process = |even: &str| {
        lps(&format!(
            "act a;
             proc P(n: Nat) = sum b: Bool . (n < {LAST} && (b || {even})) -> a . P(n = if(b, n + 1, n + 2));
             init P(0);"
        ))
    };
    let rewriter = |lps: &LinearProcessSpecification| InnerDataRewriter::new(kind, &lps.data_specification).unwrap();
    let explore_sequential = |lps: &LinearProcessSpecification, rewriter: &InnerDataRewriter| {
        explore_lps_explicit(
            &mut builder(),
            lps,
            rewriter,
            EXPLICIT_LPS_PREPROCESSING,
            CachingStrategy::None,
            ExplorationStrategy::Dfs,
            false,
            &Timing::new(),
        )
        .unwrap()
    };

    // The numbers 0 to LAST are reachable: the last one with a step is odd, so it steps to LAST.
    let states = LAST + 1;
    let transitions = LAST + LAST / 2;

    let remainder = process("n mod 2 == 0");
    let expected = explore_sequential(&remainder, &rewriter(&remainder));
    assert_eq!(
        (expected.num_of_states(), expected.num_of_transitions()),
        (states, transitions)
    );
    let assert_expected = |lts| {
        let (bisimilar, _) = compare_lts(
            Equivalence::StrongBisim,
            expected.clone(),
            lts,
            false,
            false,
            &Timing::new(),
        );
        assert!(bisimilar, "the quantifier and the remainder give different processes");
    };

    let condition = process("exists k: Nat . k <= n && n == 2 * k");
    let rewriter = rewriter(&condition);
    let lts = explore_sequential(&condition, &rewriter);
    assert_eq!((lts.num_of_states(), lts.num_of_transitions()), (states, transitions));
    assert_expected(lts);
    for threads in [1, 4] {
        // The state indices of a parallel exploration are sparse, so only the transitions are counted.
        let lts = explore_lps_explicit_parallel(
            &mut MutexLtsBuilder::new(builder()),
            &condition,
            &rewriter,
            EXPLICIT_LPS_PREPROCESSING,
            CachingStrategy::None,
            threads,
            false,
            false,
            &Timing::new(),
        )
        .unwrap();
        assert_eq!(lts.num_of_transitions(), transitions, "{threads} thread(s)");
        assert_expected(lts);
    }
}
