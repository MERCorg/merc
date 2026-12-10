//! Explores linear processes without using the mCRL2 toolset.
//!
//! The tests on the examples of `examples/mCRL2` need the toolset to linearise them: they read
//! `MCRL2_PATH`, which should point at a directory containing `mcrl22lps` and `lps2lts`, and are
//! skipped when it is not set. The expected sizes are those that `lps2lts` finds.

use std::any::Any;
use std::fs::File;
use std::ops::ControlFlow;
use std::panic::AssertUnwindSafe;
use std::panic::catch_unwind;
use std::path::Path;
use std::path::PathBuf;
use std::process::Command;

use merc_aterm::ATermString;
use merc_data::BasicSort;
use merc_data::DataApplication;
use merc_data::DataEquation;
use merc_data::DataExpression;
use merc_data::DataFunctionSymbol;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_data::SortArrow;
use merc_data::SortExpression;
use merc_explore::CachingStrategy;
use merc_explore::ExplorationStrategy;
use merc_io::temp_dir;
use merc_io::traced_command;
use merc_lps::Action;
use merc_lps::ActionLabel;
use merc_lps::ActionSummand;
use merc_lps::CfgLinearProcessSpecification;
use merc_lps::DEFAULT_PREPROCESSING;
use merc_lps::LinearProcessSpecification;
use merc_lps::LpsMultiActionLabel;
use merc_lps::LpsTransformation;
use merc_lps::MultiAction;
use merc_lps::TransformedLps;
use merc_lps::explore_lps_explicit;
use merc_lps::explore_lps_explicit_parallel;
use merc_lps::explore_lps_symbolic;
use merc_lps::preprocess;
use merc_lps::read_lps;
use merc_lps::transformations::AppliedTransformation;
use merc_lps::transformations::instantiate_global_variables;
use merc_lps::transformations::resolve_name_clashes;
use merc_lps::write_lps;
use merc_lts::LTS;
use merc_lts::LtsBuilderMem;
use merc_lts::MutexLtsBuilder;
use merc_lts::read_mcrl2_aut;
use merc_reduction::Equivalence;
use merc_reduction::compare_lts;
use merc_symbolic::LDD_CACHE_CAPACITY;
use merc_symbolic::LDD_NODE_CAPACITY;
use merc_symbolic::LddLenCache;
use merc_symbolic::ReachabilityOptions;
use merc_symbolic::SymbolicLpsOptions;
use merc_symbolic::ldd_len;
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

    /// The example with the transformations of [DEFAULT_PREPROCESSING] applied.
    fn preprocessed(&self) -> TransformedLps {
        preprocess(TransformedLps::new(&self.lps).unwrap(), DEFAULT_PREPROCESSING).unwrap()
    }
}

/// Runs `tool` with the given arguments, and fails when it does not succeed.
fn run(tool: &Path, arguments: &[&Path]) {
    let status = traced_command(Command::new(tool).args(arguments))
        .unwrap_or_else(|error| panic!("Failed to execute {}: {error}", tool.display()));
    assert!(status.success(), "{} failed with status: {status}", tool.display());
}

/// The message of a caught panic.
fn panic_message(payload: Box<dyn Any + Send>) -> String {
    match payload.downcast::<String>() {
        Ok(message) => *message,
        Err(payload) => payload
            .downcast_ref::<&str>()
            .map_or_else(String::new, |message| message.to_string()),
    }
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

    for (caching, control_flow) in [
        (CachingStrategy::None, false),
        (CachingStrategy::None, true),
        (CachingStrategy::Local, false),
    ] {
        let lts = explore_lps_explicit(
            &mut builder(),
            example.preprocessed(),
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

    // The state indices of a parallel exploration are sparse, so only the transitions are counted.
    let lts = explore_lps_explicit_parallel(
        &mut MutexLtsBuilder::new(builder()),
        example.preprocessed(),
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

    let storage = oxidd::ldd::new_manager(LDD_NODE_CAPACITY, LDD_CACHE_CAPACITY, 1);
    let result = explore_lps_symbolic(
        &storage,
        example.preprocessed(),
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

#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_mcrl2_preprocess_records_transformations() {
    let Some(example) = Mcrl2Example::linearise("academic/abp/abp.mcrl2") else {
        return;
    };
    let expected = example.lps2lts();

    let lps = example.preprocessed();
    let kinds: Vec<LpsTransformation> = lps.transformations().iter().map(AppliedTransformation::kind).collect();
    assert_eq!(kinds, DEFAULT_PREPROCESSING);

    // Applying the transformations again records them again, and keeps the state space the same.
    let again = preprocess(lps, DEFAULT_PREPROCESSING).unwrap();
    assert_eq!(again.transformations().len(), 2 * DEFAULT_PREPROCESSING.len());
    for control_flow in [false, true] {
        assert_eq!(explore(again.clone(), control_flow).unwrap(), expected);
    }
}

/// A variable that is already called like the first constant must not be captured by it.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_mcrl2_replaced_constants_do_not_clash() {
    let Some(example) = Mcrl2Example::linearise("academic/abp/abp.mcrl2") else {
        return;
    };

    let mut lps = example.lps;
    let parameter = DataVariable::with_sort("@rewr_var0", lps.process_parameters[0].sort());
    lps.process_parameters.push(parameter.clone());
    lps.initial_state.push(lps.initial_state[0].clone());
    for summand in &mut lps.action_summands {
        summand.next_state.push(None);
    }

    let lps = preprocess(TransformedLps::new(&lps).unwrap(), DEFAULT_PREPROCESSING).unwrap();
    let constants = lps.constant_assignments();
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
#[cfg_attr(not(debug_assertions), ignore)] // The shape of the LPS is only checked in debug builds.
fn test_mcrl2_one_point_rule_requires_instantiated_global_variables() {
    let Some(example) = Mcrl2Example::linearise("academic/abp/abp.mcrl2") else {
        return;
    };

    let lps = TransformedLps::new(&example.lps).unwrap();
    let payload = catch_unwind(AssertUnwindSafe(|| {
        lps.transform(LpsTransformation::OnePointRuleRewrite)
    }))
    .err()
    .expect("the one point rule should check that there are no global variables");
    assert!(panic_message(payload).contains("requires the global variables to be instantiated"));
}

#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_mcrl2_global_variables_are_not_explored() {
    let Some(example) = Mcrl2Example::linearise("academic/abp/abp.mcrl2") else {
        return;
    };

    assert!(!example.lps.global_variables.is_empty());
    let result = explore(TransformedLps::new(&example.lps).unwrap(), false);
    assert!(result.is_err());
}

/// Explores `lps` as given, returning the number of states and transitions.
fn explore(lps: TransformedLps, control_flow: bool) -> Result<(usize, usize), MercError> {
    let lts = explore_lps_explicit(
        &mut builder(),
        lps,
        CachingStrategy::None,
        ExplorationStrategy::Dfs,
        control_flow,
        &Timing::new(),
    )?;
    Ok((lts.num_of_states(), lts.num_of_transitions()))
}

/// The LPS `act a; proc P(parameter) = summand; init P(initial);` over `data_specification`.
fn single_summand(
    data_specification: Mcrl2DataSpecification,
    parameter: DataVariable,
    summand: (Vec<DataVariable>, DataExpression, Option<DataExpression>),
    initial: DataExpression,
) -> LinearProcessSpecification {
    let label = ActionLabel::new(ATermString::new("a"), Vec::new());
    let (summation_variables, condition, value) = summand;
    LinearProcessSpecification {
        data_specification,
        action_labels: vec![label.clone()],
        global_variables: Vec::new(),
        process_parameters: vec![parameter],
        action_summands: vec![ActionSummand::new(
            summation_variables,
            condition,
            MultiAction::untimed(vec![Action::new(label, Vec::new())]),
            vec![value],
        )],
        deadlock_summands: Vec::new(),
        initial_state: vec![initial],
    }
}

/// `proc P(d: Bool) = sum d: Bool. d -> a . P(d = d); init P(false);`, where the summation variable
/// is the same term as the parameter and hence shadows it. Without preprocessing nothing renames it.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_summation_variable_shadows_parameter() {
    let d = DataVariable::with_sort("d", SortExpression::bool().copy());
    let value = DataExpression::from(d.clone());
    let lps = single_summand(
        Mcrl2DataSpecification::default(),
        d.clone(),
        (vec![d], value.clone(), Some(value)),
        DataExpression::bool_literal(false),
    );

    for control_flow in [false, true] {
        assert_eq!(
            explore(TransformedLps::new(&lps).unwrap(), control_flow).unwrap(),
            (2, 2)
        );
    }
}

/// `glob d, p, g: Bool; proc P(p: Bool) = sum d: Bool. d -> a . P(p = p); init P(g);`, in which the
/// summation variable `d` and the parameter `p` shadow the global variables of the same name, so
/// only `g` in the initial state is instantiated.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_instantiating_global_variables_preserves_bound_variables() {
    let bool_sort = SortExpression::bool();
    let variable = |name: &str| DataVariable::with_sort(name, bool_sort.copy());
    let (d, p, g) = (variable("d"), variable("p"), variable("g"));
    let data_specification = Mcrl2DataSpecification::new(
        Vec::new(),
        Vec::new(),
        vec![
            DataFunctionSymbol::with_sort("false", bool_sort.copy()),
            DataFunctionSymbol::with_sort("true", bool_sort.copy()),
        ],
        Vec::new(),
        Vec::new(),
    );

    let mut lps = single_summand(
        data_specification.clone(),
        p.clone(),
        (vec![d.clone()], d.clone().into(), Some(p.clone().into())),
        g.clone().into(),
    );
    lps.global_variables = vec![d.clone(), p.clone(), g];
    let summand = lps.action_summands[0].clone();

    let (instantiated, assignments) = instantiate_global_variables(lps, &data_specification).unwrap();
    assert!(instantiated.global_variables.is_empty());
    assert_eq!(instantiated.action_summands[0], summand);
    assert_eq!(instantiated.initial_state, vec![assignments.values()[2].clone()]);
    assert_eq!(
        explore(TransformedLps::new(&instantiated).unwrap(), false).unwrap(),
        (1, 1)
    );
}

/// In `t(n+1) = f(t(n), t(n))` over `t(0) = f(p, g(c))` only `g(c)` is a closed application, and
/// there are `n + 2` distinct open applications but `2^(n+1)` in the tree the term unfolds to.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_replacing_constants_keeps_shared_terms_shared() {
    let basic = BasicSort::new("D");
    let sort: SortExpression = basic.clone().into();
    let c = DataFunctionSymbol::with_sort("c", sort.copy());
    let g_sort: SortExpression = SortArrow::new(std::slice::from_ref(&sort), &sort).into();
    let f_sort: SortExpression = SortArrow::new(&[sort.clone(), sort.clone()], &sort).into();
    let g = DataFunctionSymbol::with_sort("g", g_sort.copy());
    let f = DataFunctionSymbol::with_sort("f", f_sort.copy());
    let p = DataVariable::with_sort("p", sort.copy());

    let depth = 64;
    let closed: DataExpression = DataApplication::with_args(&g, &[DataExpression::from(c.clone())]).into();
    let term = |leaf: DataExpression| {
        let mut t: DataExpression = DataApplication::with_args(&f, &[p.clone().into(), leaf]).into();
        for _ in 0..depth {
            t = DataApplication::with_args(&f, &[t.clone(), t]).into();
        }
        t
    };

    let lps = single_summand(
        Mcrl2DataSpecification::new(
            vec![basic],
            Vec::new(),
            vec![c.clone()],
            vec![f.clone(), g.clone()],
            Vec::new(),
        ),
        p.clone(),
        (
            Vec::new(),
            DataExpression::bool_literal(true),
            Some(term(closed.clone())),
        ),
        c.into(),
    );
    let lps = TransformedLps::new(&lps)
        .unwrap()
        .transform(LpsTransformation::ReplaceConstantsByVariables)
        .unwrap();

    let assignments = lps.constant_assignments();
    assert_eq!(assignments.len(), 1);
    assert_eq!(assignments.values()[0], closed);
    assert_eq!(
        lps.lps().action_summands[0].next_state[0],
        Some(term(assignments.variables()[0].clone().into()))
    );
}

/// `proc P(d: Bool) = sum d: Bool. d -> a . P(); init P(false);`, in which the unassigned parameter
/// keeps its value although a summation variable has the same name.
#[test_case(false ; "as given")]
#[test_case(true ; "preprocessed")]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_unassigned_parameter_is_not_captured_by_a_summation_variable(with_preprocessing: bool) {
    let d = DataVariable::with_sort("d", SortExpression::bool().copy());
    let lps = single_summand(
        Mcrl2DataSpecification::default(),
        d.clone(),
        (vec![d.clone()], d.into(), None),
        DataExpression::bool_literal(false),
    );

    let mut bytes = Vec::new();
    write_lps(&lps, &mut bytes).unwrap();
    let mut lps = TransformedLps::new(&read_lps(&bytes[..]).unwrap()).unwrap();
    if with_preprocessing {
        lps = preprocess(lps, DEFAULT_PREPROCESSING).unwrap();
    }
    assert_eq!(explore(lps, false).unwrap(), (1, 1));
}

/// `proc P(d: Bool) = sum d: Bool. (d == true) -> a . P(d = false); init P(false);`, in which the
/// equality is about the summation variable, not about the parameter.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_control_flow_pruning_respects_shadowing() {
    let d = DataVariable::with_sort("d", SortExpression::bool().copy());
    let condition = DataExpression::equal(
        &SortExpression::bool(),
        &d.clone().into(),
        &DataExpression::bool_literal(true),
    );
    let lps = single_summand(
        Mcrl2DataSpecification::default(),
        d.clone(),
        (vec![d], condition, Some(DataExpression::bool_literal(false))),
        DataExpression::bool_literal(false),
    );
    assert!(lps.has_name_clashes());
    let (resolved, _) = resolve_name_clashes(lps.clone());
    assert!(!resolved.has_name_clashes());

    for control_flow in [false, true] {
        assert_eq!(
            explore(TransformedLps::new(&lps).unwrap(), control_flow).unwrap(),
            (1, 1)
        );
    }
}

/// `sort D; map a, b: D; proc P(d: D) = (d == a) -> a . P(d = a); init P(b);`, with the equations
/// `a == b = true; b == a = true;` when `equality` holds.
fn lps_over_two_constants(equality: bool) -> LinearProcessSpecification {
    let basic = BasicSort::new("D");
    let sort: SortExpression = basic.clone().into();
    let a = DataFunctionSymbol::with_sort("a", sort.copy());
    let b = DataFunctionSymbol::with_sort("b", sort.copy());
    let (a_value, b_value): (DataExpression, DataExpression) = (a.clone().into(), b.clone().into());
    let equations = if equality {
        vec![
            DataEquation::new(
                &[],
                None,
                DataExpression::equal(&sort, &a_value, &b_value),
                DataExpression::bool_literal(true),
            ),
            DataEquation::new(
                &[],
                None,
                DataExpression::equal(&sort, &b_value, &a_value),
                DataExpression::bool_literal(true),
            ),
        ]
    } else {
        Vec::new()
    };

    let d = DataVariable::with_sort("d", sort.copy());
    single_summand(
        Mcrl2DataSpecification::new(vec![basic], Vec::new(), Vec::new(), vec![a, b], equations),
        d.clone(),
        (
            Vec::new(),
            DataExpression::equal(&sort, &d.into(), &a_value),
            Some(a_value.clone()),
        ),
        b_value,
    )
}

/// With the equations `a == b = true; b == a = true;`, `==` is coarser than syntactic equality: `a`
/// and `b` are the same location of the control flow parameter `d`.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_control_flow_pruning_respects_user_defined_equality() {
    let lps = lps_over_two_constants(true);
    let cfg = CfgLinearProcessSpecification::new(TransformedLps::new(&lps).unwrap()).unwrap();
    assert_eq!(cfg.control_flow_parameters(), [0]);

    for control_flow in [false, true] {
        assert_eq!(
            explore(TransformedLps::new(&lps).unwrap(), control_flow).unwrap(),
            (2, 2)
        );
    }
}

/// Without equations, `a == b` does not rewrite to `true` or `false`, so the locations of `d` are
/// unknown and `d` is not a control flow parameter.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_undecided_locations_are_not_control_flow() {
    let lps = lps_over_two_constants(false);
    let cfg = CfgLinearProcessSpecification::new(TransformedLps::new(&lps).unwrap()).unwrap();
    assert!(cfg.control_flow_parameters().is_empty());
}

/// The names of the Boolean variables of the generated LPSs, which are both process parameters
/// and summation variables, so that a summation variable can shadow a parameter.
const NAMES: [&str; 3] = ["a", "b", "c"];

/// The variable `NAMES[index]`.
fn boolean(index: usize) -> DataVariable {
    DataVariable::with_sort(NAMES[index], SortExpression::bool().copy())
}

/// A random Boolean data expression over the variables of [NAMES] at the positions in `scope`.
fn random_data<R: Rng>(rng: &mut R, scope: &[usize]) -> DataExpression {
    let atom = |rng: &mut R| -> DataExpression {
        if scope.is_empty() || rng.random_bool(0.3) {
            DataExpression::bool_literal(rng.random_bool(0.5))
        } else {
            boolean(scope[rng.random_range(0..scope.len())]).into()
        }
    };
    match rng.random_range(0..6) {
        0 => DataExpression::negation(&atom(rng)),
        1 => DataExpression::and(&atom(rng), &atom(rng)),
        2 => DataExpression::or(&atom(rng), &atom(rng)),
        3 => DataExpression::equal(&SortExpression::bool(), &atom(rng), &atom(rng)),
        _ => atom(rng),
    }
}

/// A random LPS over Boolean parameters, with actions `a(Bool)` and `b`. The next values are
/// often constants or keep the parameter, so that parameters are constant or only feed
/// themselves.
fn random_bool_lps<R: Rng>(rng: &mut R) -> LinearProcessSpecification {
    let a = ActionLabel::new(ATermString::new("a"), vec![SortExpression::bool()]);
    let b = ActionLabel::new(ATermString::new("b"), Vec::new());
    let parameters: Vec<usize> = (0..NAMES.len()).filter(|_| rng.random_bool(0.7)).collect();

    let action_summands = (0..rng.random_range(1..=3))
        .map(|_| {
            let summation: Vec<usize> = (0..NAMES.len()).filter(|_| rng.random_bool(0.25)).collect();
            let mut scope = parameters.clone();
            scope.extend(&summation);
            let condition = random_data(rng, &scope);
            let action = if rng.random_bool(0.5) {
                Action::new(a.clone(), vec![random_data(rng, &scope)])
            } else {
                Action::new(b.clone(), Vec::new())
            };
            let next_state = parameters
                .iter()
                .map(|parameter| match rng.random_range(0..5) {
                    0 => None,
                    1 => Some(DataExpression::bool_literal(rng.random_bool(0.8))),
                    2 => Some(boolean(*parameter).into()),
                    _ => Some(random_data(rng, &scope)),
                })
                .collect();
            ActionSummand::new(
                summation.iter().map(|index| boolean(*index)).collect(),
                condition,
                MultiAction::untimed(vec![action]),
                next_state,
            )
        })
        .collect();

    LinearProcessSpecification {
        data_specification: Mcrl2DataSpecification::default(),
        action_labels: vec![a, b],
        global_variables: Vec::new(),
        process_parameters: parameters.iter().map(|index| boolean(*index)).collect(),
        action_summands,
        deadlock_summands: Vec::new(),
        initial_state: parameters
            .iter()
            .map(|_| DataExpression::bool_literal(rng.random_bool(0.5)))
            .collect(),
    }
}

/// The parameter and variable transformations, in a random order and combination, give an LPS
/// that is strongly bisimilar to the input. An unused global variable is added at random, which
/// [LpsTransformation::RemoveUnusedGlobalVariables] removes so that the result can be explored.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_random_parameter_transformations_preserve_strong_bisimilarity() {
    // Every exploration builds a rewriter for the completed data specification, which takes
    // seconds in a debug build, so the number of iterations is small.
    random_test(20, |rng| {
        let input = random_bool_lps(rng);

        let mut transformations = vec![
            LpsTransformation::RemoveUnusedSummationVariables,
            LpsTransformation::EliminateConstantParameters,
            LpsTransformation::RemoveUnusedParameters,
        ];
        transformations.shuffle(rng);
        transformations.truncate(rng.random_range(1..=3));
        let mut transformed = input.clone();
        if rng.random_bool(0.3) {
            transformed.global_variables = vec![DataVariable::with_sort("g", SortExpression::bool().copy())];
            transformations.insert(0, LpsTransformation::RemoveUnusedGlobalVariables);
        }
        let result = preprocess(TransformedLps::new(&transformed).unwrap(), &transformations).unwrap();
        let result_lps = result.lps().clone();

        let explore = |lps: TransformedLps| {
            explore_lps_explicit(
                &mut builder(),
                lps,
                CachingStrategy::None,
                ExplorationStrategy::Dfs,
                false,
                &Timing::new(),
            )
            .unwrap()
        };
        let (bisimilar, _) = compare_lts(
            Equivalence::StrongBisim,
            explore(TransformedLps::new(&input).unwrap()),
            explore(result),
            false,
            false,
            &Timing::new(),
        );
        assert!(
            bisimilar,
            "{transformations:?} gives an LPS that is not strongly bisimilar to\n{input}\nresult\n{result_lps}"
        );
    });
}

/// `proc P(a: Bool, b: Bool) = a -> a(a) . P(b = !b); init P(true, false);`: `a` is constant and `b`
/// only feeds itself, so both are removed.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_constant_and_unused_parameters_are_removed() {
    let (a, b) = (boolean(0), boolean(1));
    let label = ActionLabel::new(ATermString::new("a"), vec![SortExpression::bool()]);
    let lps = LinearProcessSpecification {
        data_specification: Mcrl2DataSpecification::default(),
        action_labels: vec![label.clone()],
        global_variables: Vec::new(),
        process_parameters: vec![a.clone(), b.clone()],
        action_summands: vec![ActionSummand::new(
            Vec::new(),
            a.clone().into(),
            MultiAction::untimed(vec![Action::new(label, vec![a.clone().into()])]),
            vec![None, Some(DataExpression::negation(&b.clone().into()))],
        )],
        deadlock_summands: Vec::new(),
        initial_state: vec![DataExpression::bool_literal(true), DataExpression::bool_literal(false)],
    };

    let result = preprocess(
        TransformedLps::new(&lps).unwrap(),
        &[
            LpsTransformation::EliminateConstantParameters,
            LpsTransformation::RemoveUnusedParameters,
        ],
    )
    .unwrap();
    assert!(result.lps().process_parameters.is_empty());
    assert_eq!(explore(result, false).unwrap(), (1, 1));
}
