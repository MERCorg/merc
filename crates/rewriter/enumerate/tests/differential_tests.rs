//! [`Enumerator`] and [`NaiveEnumerator`] must agree on the same result set for
//! the same goal.

use std::ops::ControlFlow;

use ahash::AHashSet;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_enumerate::EnumerationPlans;
use merc_enumerate::Enumerator;
use merc_enumerate::EnumeratorFrame;
use merc_enumerate::FreshVariableGenerator;
use merc_enumerate::NaiveEnumerator;
use merc_enumerate::Outcome;
use merc_lowering::lower_data_specification;
use merc_sabre::BoundRewriter;
use merc_sabre::InnerRewriter;
use merc_sabre::InnermostRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre::Rewriter;
use merc_syntax::DataExpr;
use merc_syntax::DataExprBinaryOp;
use merc_syntax::IdDecl;
use merc_syntax::Sort;
use merc_syntax::SortExpressionKind;
use merc_syntax::UntypedDataSpecification;
use merc_typecheck::DataSpecification;
use merc_unsafety::NoCloneArc;
use merc_utilities::Span;
use merc_utilities::random_test;
use rand::RngExt;
use rand::rngs::StdRng;

const PRELUDE: &str = "
    sort D;
    cons dzero: D;
         dsucc: D -> D;
    map lt: D # D -> Bool;
        eq: D # D -> Bool;
    var x, y: D;
    eqn lt(x, dzero) = false;
        lt(dzero, dsucc(y)) = true;
        lt(dsucc(x), dsucc(y)) = lt(x, y);
        eq(dzero, dzero) = true;
        eq(dsucc(x), dzero) = false;
        eq(dzero, dsucc(y)) = false;
        eq(dsucc(x), dsucc(y)) = eq(x, y);
        dzero == dzero = true;
        dsucc(x) == dzero = false;
        dzero == dsucc(y) = false;
        dsucc(x) == dsucc(y) = x == y;
";

fn lower(source: &str) -> Mcrl2DataSpecification {
    lower_untyped(UntypedDataSpecification::parse(source).unwrap())
}

fn lower_untyped(untyped: UntypedDataSpecification) -> Mcrl2DataSpecification {
    lower_data_specification(&DataSpecification::from_untyped(untyped).unwrap())
}

/// Returns the variables and the right-hand side of the equation that defines the mapping `name`.
fn goal(spec: &Mcrl2DataSpecification, name: &str) -> (Vec<DataVariable>, DataExpression) {
    let equation = spec
        .equations()
        .iter()
        .find(|equation| {
            let lhs = equation.lhs().protect();
            lhs.try_data_function_symbol()
                .is_some_and(|symbol| symbol.name().value() == name)
        })
        .unwrap_or_else(|| panic!("no equation for {name}"));
    (equation.variables().to_vec(), equation.rhs().protect())
}

/// `lt(lhs, rhs)`, `eq(lhs, rhs)` or `lhs == rhs`.
///
/// `==` is included because it is the shape the one-point rule keys on: it
/// survives normalisation while its argument is still free (`D` has no
/// built-in equality equations, so [`PRELUDE`] supplies them), yet decides on
/// ground terms.
fn random_clause(rng: &mut StdRng, lhs: DataExpr, rhs: DataExpr) -> DataExpr {
    match rng.random_range(0..3) {
        0 => DataExpr::call("lt", vec![lhs, rhs]),
        1 => DataExpr::call("eq", vec![lhs, rhs]),
        _ => DataExpr::binary(DataExprBinaryOp::Equal, lhs, rhs),
    }
}

/// Generates a goal over the given variables, and the largest numeral in it.
///
/// Every variable has a clause that relates it to a numeral, so that the goal is provably decidable
/// within a known bound: `lt(x, dzero) = false` holds regardless of how `x` is later instantiated, so
/// a clause with bound `k` can never contribute a solution beyond `k`, and `eq`/`==` pin their
/// variable outright. A clause that relates two *different* variables, e.g. `lt(var0, var1)`, only
/// ever removes solutions and cannot make the goal unbounded.
fn random_goal(rng: &mut StdRng, variables: &[IdDecl]) -> (DataExpr, u32) {
    const MAX_BOUND: u32 = 8;

    let names: Vec<DataExpr> = variables.iter().map(|v| DataExpr::id(v.identifier.as_str())).collect();
    let mut max_bound = 0;
    let mut clauses = Vec::new();
    for name in &names {
        let bound = rng.random_range(0..=MAX_BOUND);
        max_bound = max_bound.max(bound);
        let numeral = (0..bound).fold(DataExpr::id("dzero"), |numeral, _| {
            DataExpr::call("dsucc", vec![numeral])
        });
        clauses.push(random_clause(rng, name.clone(), numeral));
    }
    if let [left, right] = names.as_slice()
        && rng.random_bool(0.5)
    {
        clauses.push(random_clause(rng, left.clone(), right.clone()));
    }

    let goal = clauses
        .into_iter()
        .reduce(|lhs, rhs| DataExpr::binary(DataExprBinaryOp::Conj, lhs, rhs))
        .expect("every goal has a variable");
    (goal, max_bound)
}

/// Generates `count` goals over one or two variables of sort `D`, each with its variables and its
/// largest numeral. One specification declares all of them, since type checking it takes the most
/// time.
fn random_goals(rng: &mut StdRng, count: usize) -> Vec<(Vec<DataVariable>, DataExpression, u32)> {
    let mut untyped = UntypedDataSpecification::parse(PRELUDE).unwrap();
    let mut bounds = Vec::new();
    for index in 0..count {
        let variables: Vec<IdDecl> = (0..rng.random_range(1..=2))
            .map(|i| {
                IdDecl::new(
                    format!("var{i}"),
                    SortExpressionKind::Reference("D".to_string()).into(),
                    Span::default(),
                )
            })
            .collect();
        let (body, max_bound) = random_goal(rng, &variables);
        untyped.define(
            &format!("goal{index}"),
            variables,
            SortExpressionKind::Simple(Sort::Bool).into(),
            body,
        );
        bounds.push(max_bound);
    }

    let spec = lower_untyped(untyped);
    bounds
        .into_iter()
        .enumerate()
        .map(|(index, max_bound)| {
            let (variables, body) = goal(&spec, &format!("goal{index}"));
            (variables, body, max_bound)
        })
        .collect()
}

/// Runs both an [`Enumerator`] and a [`NaiveEnumerator`] over the goal `body`,
/// whose largest numeral is `max_bound` (against fixed, shared
/// rewriters/`plans`), and asserts they find the same solution set.
///
/// The three [`InnermostRewriter`]s are built once, outside `random_test`'s
/// loop: `InnermostRewriter::new` compiles a `SetAutomaton` over every
/// equation `spec` carries, including the whole lowered built-in library, so
/// rebuilding one per goal dominates the test's runtime.
fn check_goal(
    (vars, body, max_bound): &(Vec<DataVariable>, DataExpression, u32),
    plans: &mut NoCloneArc<EnumerationPlans>,
    enumerator_rewriter: &InnermostRewriter,
    enumerator_context: &mut <InnermostRewriter as InnerRewriter>::Context,
    naive_rewriter: &mut BoundRewriter<'_, InnermostRewriter>,
    checker: &mut BoundRewriter<'_, InnermostRewriter>,
) {
    let enumerator = Enumerator::new(
        plans.share(),
        FreshVariableGenerator::new("v", vars.iter().map(|v| v.name().to_string())),
    );
    let mut enumerator_results: AHashSet<Vec<DataExpression>> = AHashSet::new();
    let outcome = enumerator.enumerate(
        &enumerator.create_context(),
        &mut EnumeratorFrame::default(),
        enumerator_rewriter,
        enumerator_context,
        vars,
        body,
        |_context, solution| -> ControlFlow<()> {
            enumerator_results.insert(solution.values().to_vec());
            ControlFlow::Continue(())
        },
    );
    assert!(
        matches!(outcome, Outcome::Exhausted),
        "Enumerator: {outcome:?}, goal: {body}"
    );

    let mut naive = NaiveEnumerator::new(naive_rewriter, plans, max_bound + 1);
    let naive_results = naive.enumerate_all(vars, body);

    assert_eq!(
        enumerator_results, naive_results,
        "Enumerator and NaiveEnumerator disagree on goal `{body}`"
    );

    // Sanity-check the rewriter itself: every reported Enumerator solution
    // really does satisfy the goal when substituted back in, independent of
    // both enumerators' own bookkeeping.
    for solution in &enumerator_results {
        let mut sigma = ahash::HashMap::default();
        for (variable, value) in vars.iter().zip(solution) {
            sigma.insert(variable.clone(), value.clone());
        }
        assert_eq!(
            checker.rewrite_with(body, &sigma),
            DataExpression::bool_literal(true),
            "reported solution {solution:?} does not satisfy `{body}`"
        );
    }
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_enumerator_agrees_with_naive_enumerator() {
    let spec = lower(PRELUDE);
    let rewrite_spec = RewriteSpecification::from_data_specification(&spec);
    let mut plans = NoCloneArc::new(EnumerationPlans::build(&spec));
    let enumerator_rewriter = InnermostRewriter::new(&rewrite_spec);
    let mut enumerator_rewriter_context = enumerator_rewriter.create_context();
    let naive_rewriter = InnermostRewriter::new(&rewrite_spec);
    let mut naive_rewriter_context = naive_rewriter.create_context();
    let checker = InnermostRewriter::new(&rewrite_spec);
    let mut checker_context = checker.create_context();

    random_test(4, |rng| {
        for goal in random_goals(rng, 50) {
            check_goal(
                &goal,
                &mut plans,
                &enumerator_rewriter,
                &mut enumerator_rewriter_context,
                &mut BoundRewriter::new(&naive_rewriter, &mut naive_rewriter_context),
                &mut BoundRewriter::new(&checker, &mut checker_context),
            );
        }
    });
}

/// A specific goal worth pinning down explicitly, on top of the random
/// coverage above.
#[test]
#[cfg_attr(miri, ignore)]
fn test_enumerator_agrees_with_naive_enumerator_on_an_unsatisfiable_goal() {
    let spec = lower(PRELUDE);
    let rewrite_spec = RewriteSpecification::from_data_specification(&spec);
    let mut plans = NoCloneArc::new(EnumerationPlans::build(&spec));

    let goals = lower(&format!(
        "{PRELUDE} map goal: D -> Bool; var n: D; eqn goal(n) = n == dsucc(dzero) && lt(n, dzero);"
    ));
    let (vars, body) = goal(&goals, "goal");

    let enumerator_rewriter = InnermostRewriter::new(&rewrite_spec);
    let mut enumerator_rewriter_context = enumerator_rewriter.create_context();
    let enumerator = Enumerator::new(
        plans.share(),
        FreshVariableGenerator::new("v", vars.iter().map(|v| v.name().to_string())),
    );
    let mut enumerator_results: AHashSet<Vec<DataExpression>> = AHashSet::new();
    let outcome = enumerator.enumerate(
        &enumerator.create_context(),
        &mut EnumeratorFrame::default(),
        &enumerator_rewriter,
        &mut enumerator_rewriter_context,
        &vars,
        &body,
        |_context, solution| -> ControlFlow<()> {
            enumerator_results.insert(solution.values().to_vec());
            ControlFlow::Continue(())
        },
    );
    assert!(matches!(outcome, Outcome::Exhausted), "{outcome:?}");
    assert!(enumerator_results.is_empty(), "{enumerator_results:?}");

    let naive_rewriter = InnermostRewriter::new(&rewrite_spec);
    let mut naive_rewriter_context = naive_rewriter.create_context();
    let mut naive_rewriter = BoundRewriter::new(&naive_rewriter, &mut naive_rewriter_context);
    let mut naive = NaiveEnumerator::new(&mut naive_rewriter, &plans, 3);
    assert_eq!(naive.enumerate_all(&vars, &body), enumerator_results);
}
