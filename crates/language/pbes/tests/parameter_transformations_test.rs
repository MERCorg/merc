//! The transformations that keep the solution of a PBES: the parameter transformations of
//! `merc_equations`, and the conversion to standard recursive form.
//!
//! The random tests check that the transformations keep the solution, which a small solver
//! computes for PBESs whose parameters and quantified variables are Booleans.
//!
//! The tests with `mcrl2` in their name compare with the toolset, and are skipped when
//! `MCRL2_PATH` is not set:
//!
//! - parameter elimination removes the parameters that `pbesparelm` removes;
//! - constant elimination removes at least the parameters that `pbesconstelm` removes without
//!   `--compute-conditions`, since it also ignores the instantiations whose guard is `false`;
//!
//! and both keep the solution by `pbessolve`.

use std::collections::HashMap;
use std::collections::HashSet;
use std::convert::Infallible;
use std::fs::File;
use std::ops::ControlFlow;
use std::path::Path;
use std::path::PathBuf;
use std::process::Command;
use std::rc::Rc;

use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_data::SortExpression;
use merc_data::is_bool_literal;
use merc_equations::EquationIndex;
use merc_equations::ParameterIndex;
use merc_equations::ParameterisedSystem;
use merc_equations::eliminate_constant_parameters;
use merc_equations::instantiate_global_variables;
use merc_equations::remove_unused_global_variables;
use merc_equations::remove_unused_parameters;
use merc_explore::ExplorationStrategy;
use merc_io::temp_dir;
use merc_io::traced_command;
use merc_pbes::EXPLICIT_PBES_PREPROCESSING;
use merc_pbes::FixpointSymbol;
use merc_pbes::IndexedPbes;
use merc_pbes::Pbes;
use merc_pbes::PbesEquation;
use merc_pbes::PbesExpression;
use merc_pbes::PbesFold;
use merc_pbes::PbesKind;
use merc_pbes::PbesShadowingError;
use merc_pbes::PbesSpecification;
use merc_pbes::PbesTransformation;
use merc_pbes::PropositionalVariable;
use merc_pbes::PropositionalVariableInstantiation;
use merc_pbes::TransformedPbes;
use merc_pbes::explore_pbes;
use merc_pbes::fold_pbes_expr;
use merc_pbes::is_simple_expression;
use merc_pbes::is_srf;
use merc_pbes::one_point_rule_rewrite;
use merc_pbes::pbes_to_pre_srf;
use merc_pbes::pbes_to_srf;
use merc_pbes::quantifiers_inside;
use merc_pbes::read_pbes;
use merc_pbes::simplify_pbes;
use merc_pbes::simplify_srf_pbes;
use merc_pbes::write_pbes;
use merc_rewriter::InnerDataRewriter;
use merc_rewriter::RewriterKind;
use merc_sabre::BoundRewriter;
use merc_sabre::InnerRewriter;
use merc_sabre::InnermostRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre::Rewriter;
use merc_sabre::utilities::VecSubstitution;
use merc_syntax::BooleanPbesConfig;
use merc_syntax::random_boolean_pbes;
use merc_utilities::TermTraverse;
use merc_utilities::Timing;
use merc_utilities::random_test;
use merc_vpg::PG;
use merc_vpg::Player;
use merc_vpg::solve_zielonka;
use rand::Rng;
use rand::RngExt;
use rand::seq::SliceRandom;
use test_case::test_case;

/// The names of the Boolean variables of the generated PBESs, which are both parameters and
/// quantified variables, so that a quantifier can shadow a parameter.
const NAMES: [&str; 4] = ["a", "b", "c", "d"];

/// The names of the equations of the generated PBESs. The last one is a counter-example variable,
/// which pre-SRF keeps in conditions.
const EQUATIONS: [&str; 3] = ["X0", "X1", "Zneg_2_"];

/// The number of valuations of the variables of [NAMES].
const VALUATIONS: usize = 1 << NAMES.len();

/// The variable `NAMES[index]`.
fn variable(index: usize) -> DataVariable {
    DataVariable::with_sort(NAMES[index], SortExpression::bool().copy())
}

/// The bit of `variable` in a valuation, or no bit for a variable that is not in [NAMES]. The
/// solver then does not distinguish its values, and fails on a data expression that reads it.
fn bit(variable: &DataVariable) -> usize {
    let name = variable.name().to_string();
    NAMES
        .iter()
        .position(|candidate| *candidate == name)
        .map_or(0, |position| 1 << position)
}

/// The valuation of `parameters` that `w` gives, with the other variables `false`.
fn restrict(w: usize, parameters: &[DataVariable]) -> usize {
    w & parameters.iter().map(bit).fold(0, |mask, bit| mask | bit)
}

fn instantiation(name: &str, arguments: &[DataExpression]) -> PbesExpression {
    PropositionalVariableInstantiation::new(name, arguments).into()
}

fn equation(symbol: FixpointSymbol, name: &str, parameters: &[DataVariable], formula: PbesExpression) -> PbesEquation {
    PbesEquation::new(symbol, PropositionalVariable::new(name, parameters), formula)
}

fn pbes(equations: Vec<PbesEquation>, initial: &[DataExpression]) -> Pbes {
    Pbes::new(
        Mcrl2DataSpecification::default(),
        Vec::new(),
        equations,
        PropositionalVariableInstantiation::new("X0", initial),
    )
}

/// The PBES that `text` describes.
#[track_caller]
fn parse(text: &str) -> Pbes {
    Pbes::from_text(text).unwrap_or_else(|error| panic!("{text}\nis a valid PBES: {error}"))
}

/// A random PBES of [random_boolean_pbes] with up to three equations, named by [EQUATIONS], over
/// the Boolean variables of [NAMES], lowered to terms. If `normalised`, the formulas have no `!` and
/// `=>` outside of data expressions, and no quantifier that shadows a variable.
fn random_pbes<R: Rng>(rng: &mut R, normalised: bool) -> Pbes {
    let config = BooleanPbesConfig {
        variables: &NAMES,
        equations: &EQUATIONS,
        depth: 3,
        normalised,
    };
    let spec = PbesSpecification::from_untyped(random_boolean_pbes(rng, &config))
        .expect("the PBESs of random_boolean_pbes type check");
    Pbes::from_specification(&spec)
}

/// A Boolean equation system formula, over the variables `(equation, valuation)`.
enum Bes {
    Constant(bool),
    Variable(usize, usize),
    Not(Rc<Bes>),
    And(Rc<Bes>, Rc<Bes>),
    Or(Rc<Bes>, Rc<Bes>),
}

impl Bes {
    /// The value of the formula, its depth is bounded by the generated formulas.
    fn evaluate(&self, values: &[Vec<bool>]) -> bool {
        match self {
            Bes::Constant(value) => *value,
            Bes::Variable(equation, valuation) => values[*equation][*valuation],
            Bes::Not(body) => !body.evaluate(values),
            Bes::And(lhs, rhs) => lhs.evaluate(values) && rhs.evaluate(values),
            Bes::Or(lhs, rhs) => lhs.evaluate(values) || rhs.evaluate(values),
        }
    }
}

/// The right-hand side of every instance `X(w)` of an equation of a PBES, and its fixpoint symbol.
struct Instances {
    symbols: Vec<FixpointSymbol>,
    /// The parameters of every equation.
    parameters: Vec<Vec<DataVariable>>,
    /// The formula of every equation at every valuation of [NAMES].
    formulas: Vec<Vec<Rc<Bes>>>,
}

impl Instances {
    /// Solves the blocks from `block` on, with the values of the earlier ones fixed, by
    /// computing the nested fixpoints by approximation.
    fn solve(&self, block: usize, values: &mut Vec<Vec<bool>>) {
        if block == self.formulas.len() {
            return;
        }
        values[block] = vec![self.symbols[block] == FixpointSymbol::Nu; VALUATIONS];
        loop {
            self.solve(block + 1, values);
            let next: Vec<bool> = (0..VALUATIONS)
                .map(|w| self.formulas[block][restrict(w, &self.parameters[block])].evaluate(values))
                .collect();
            if next == values[block] {
                return;
            }
            values[block] = next;
        }
    }
}

/// The complete data specification for the Boolean operations of the generated PBESs.
fn bool_data_specification() -> Mcrl2DataSpecification {
    parse("pbes nu X0(a: Bool) = val((a && !a) == (a || a)); init X0(true);").data_specification
}

/// A rewriter for [bool_data_specification]. Completing the data specification and building the
/// rewriter dominates the time of a test, so it is done once.
fn bool_rewriter() -> InnermostRewriter {
    InnermostRewriter::new(&RewriteSpecification::from_data_specification(
        &bool_data_specification(),
    ))
}

/// The solution of the initial instantiation of `pbes`, which [random_pbes] generates or a
/// transformation produces from one, with a [bool_rewriter].
fn solution(pbes: &Pbes, rewriter: &mut BoundRewriter<'_, InnermostRewriter>) -> bool {
    let mut evaluate = |expression: &DataExpression, w: usize| -> bool {
        let sigma: VecSubstitution = (0..NAMES.len())
            .map(|index| (variable(index), DataExpression::bool_literal(w & (1 << index) != 0)))
            .collect();
        let value = rewriter.rewrite_with(expression, &sigma);
        assert!(
            is_bool_literal(&value, true) || is_bool_literal(&value, false),
            "{expression} rewrites to {value}"
        );
        is_bool_literal(&value, true)
    };

    let index: HashMap<String, usize> = pbes
        .equations
        .iter()
        .enumerate()
        .map(|(index, equation)| (equation.variable.name().value().to_string(), index))
        .collect();
    let parameters: Vec<Vec<DataVariable>> = pbes
        .equations
        .iter()
        .map(|equation| equation.variable.parameters().iter().collect())
        .collect();
    let every = |f: &mut dyn FnMut(usize) -> Bes| -> Vec<Rc<Bes>> { (0..VALUATIONS).map(|w| Rc::new(f(w))).collect() };
    let pointwise = |lhs: &[Rc<Bes>], rhs: &[Rc<Bes>], f: fn(Rc<Bes>, Rc<Bes>) -> Bes| -> Vec<Rc<Bes>> {
        lhs.iter()
            .zip(rhs)
            .map(|(lhs, rhs)| Rc::new(f(lhs.clone(), rhs.clone())))
            .collect()
    };
    // `Q d. φ` at `w` combines `φ` at `w` with every value of `d`.
    let quantify = |variables: Vec<DataVariable>, body: &[Rc<Bes>], f: fn(Rc<Bes>, Rc<Bes>) -> Bes| -> Vec<Rc<Bes>> {
        let mask = variables.iter().map(bit).fold(0, |mask, bit| mask | bit);
        (0..VALUATIONS)
            .map(|w| {
                let mut values = (0..VALUATIONS)
                    .filter(|s| s & !mask == 0)
                    .map(|s| body[(w & !mask) | s].clone());
                let first = values.next().expect("the empty assignment");
                values.fold(first, |result, value| Rc::new(f(result, value)))
            })
            .collect()
    };

    let mut cache = HashMap::new();
    let formulas = pbes
        .equations
        .iter()
        .map(|equation| {
            fold_pbes_expr(
                &equation.formula.copy(),
                &mut cache,
                |_, node: PbesFold<'_, Vec<Rc<Bes>>>| match node {
                    PbesFold::True => every(&mut |_| Bes::Constant(true)),
                    PbesFold::False => every(&mut |_| Bes::Constant(false)),
                    PbesFold::Data(data) => every(&mut |w| Bes::Constant(evaluate(&data.protect(), w))),
                    PbesFold::Instantiation(instantiation) => {
                        let target = index[instantiation.name().value()];
                        let arguments: Vec<DataExpression> = instantiation.arguments().iter().collect();
                        every(&mut |w| {
                            let valuation = parameters[target]
                                .iter()
                                .zip(&arguments)
                                .filter(|(_, argument)| evaluate(argument, w))
                                .fold(0, |valuation, (parameter, _)| valuation | bit(parameter));
                            Bes::Variable(target, valuation)
                        })
                    }
                    PbesFold::Not(body) => body.iter().map(|body| Rc::new(Bes::Not(body.clone()))).collect(),
                    PbesFold::And(lhs, rhs) => pointwise(&lhs, &rhs, Bes::And),
                    PbesFold::Or(lhs, rhs) => pointwise(&lhs, &rhs, Bes::Or),
                    PbesFold::Imp(lhs, rhs) => {
                        let negated: Vec<Rc<Bes>> = lhs.iter().map(|lhs| Rc::new(Bes::Not(lhs.clone()))).collect();
                        pointwise(&negated, &rhs, Bes::Or)
                    }
                    PbesFold::Forall(variables, body) => quantify(variables.iter().collect(), &body, Bes::And),
                    PbesFold::Exists(variables, body) => quantify(variables.iter().collect(), &body, Bes::Or),
                },
            )
        })
        .collect();

    let instances = Instances {
        symbols: pbes.equations.iter().map(|equation| equation.symbol).collect(),
        parameters: parameters.clone(),
        formulas,
    };
    let mut values = vec![Vec::new(); pbes.equations.len()];
    instances.solve(0, &mut values);

    let initial = index[pbes.initial_state.name().value()];
    let valuation = parameters[initial]
        .iter()
        .zip(pbes.initial_state.arguments().iter())
        .filter(|(_, argument)| evaluate(argument, 0))
        .fold(0, |valuation, (parameter, _)| valuation | bit(parameter));
    values[initial][valuation]
}

/// Applies constant elimination to `pbes`, with a [bool_rewriter].
fn eliminate_constants(pbes: Pbes, rewriter: &mut BoundRewriter<'_, InnermostRewriter>) -> (Pbes, usize) {
    let mut system = IndexedPbes::new(pbes).expect("The PBES is well formed");
    let eliminated = eliminate_constant_parameters(&mut system, rewriter);
    (system.into_pbes(), eliminated.iter().map(VecSubstitution::len).sum())
}

/// Applies parameter elimination to `pbes`.
fn remove_unused(pbes: Pbes) -> (Pbes, usize) {
    let mut system = IndexedPbes::new(pbes).expect("The PBES is well formed");
    let removed = remove_unused_parameters(&mut system);
    (system.into_pbes(), removed.iter().map(Vec::len).sum())
}

/// Constant and parameter elimination, alone and in both orders, keep the solution of the
/// initial instantiation, and give a PBES whose instantiations match the equations.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_random_parameter_transformations_keep_the_solution() {
    let inner = bool_rewriter();
    let mut context = inner.create_context();
    let mut rewriter = BoundRewriter::new(&inner, &mut context);
    random_test(300, |rng| {
        let input = random_pbes(rng, false);
        let expected = solution(&input, &mut rewriter);

        let (constants, _) = eliminate_constants(input.clone(), &mut rewriter);
        let (unused, _) = remove_unused(input.clone());
        let (constants_then_unused, _) = remove_unused(constants.clone());
        let (unused_then_constants, _) = eliminate_constants(unused.clone(), &mut rewriter);
        for (what, result) in [
            ("constant elimination", constants),
            ("parameter elimination", unused),
            ("constant then parameter elimination", constants_then_unused),
            ("parameter then constant elimination", unused_then_constants),
        ] {
            assert!(
                IndexedPbes::new(result.clone()).is_ok(),
                "{what} gives an ill formed PBES:\n{result}"
            );
            assert_eq!(
                solution(&result, &mut rewriter),
                expected,
                "{what} changes the solution of\n{input}\ninto\n{result}"
            );
        }
    });
}

/// The number of quantified variables in the formulas of `pbes`, per distinct quantifier.
fn quantified_variables(pbes: &Pbes) -> usize {
    let mut count = 0;
    let mut visited = HashSet::new();
    for equation in &pbes.equations {
        let _: Option<Infallible> = equation.formula.copy().visit_distinct(&mut visited, |_, kind| {
            if let PbesKind::Forall(variables, _) | PbesKind::Exists(variables, _) = kind {
                count += variables.iter().count();
            }
            ControlFlow::Continue(())
        });
    }
    count
}

/// The one-point rule keeps the solution of the initial instantiation, also when quantifiers
/// shadow other variables.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_random_one_point_rule_keeps_the_solution() {
    let inner = bool_rewriter();
    let mut context = inner.create_context();
    let mut rewriter = BoundRewriter::new(&inner, &mut context);
    random_test(1000, |rng| {
        let input = random_pbes(rng, false);
        let result = one_point_rule_rewrite(&input, &mut rewriter);
        assert!(
            IndexedPbes::new(result.clone()).is_ok(),
            "the one-point rule gives an ill formed PBES:\n{result}"
        );
        assert_eq!(
            solution(&result, &mut rewriter),
            solution(&input, &mut rewriter),
            "the one-point rule changes the solution of\n{input}\ninto\n{result}"
        );
    });
}

/// Simplifying and moving quantifiers inwards keep the solution of the initial instantiation.
/// Nothing is left to simplify or to move afterwards.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_random_quantifier_transformations_keep_the_solution() {
    let inner = bool_rewriter();
    let mut context = inner.create_context();
    let mut rewriter = BoundRewriter::new(&inner, &mut context);
    random_test(1000, |rng| {
        let input = random_pbes(rng, false);
        let expected = solution(&input, &mut rewriter);
        let simplified = simplify_pbes(&input);
        let inside = quantifiers_inside(&simplified);
        for (what, result) in [
            ("simplifying", &simplified),
            ("moving quantifiers inwards", &inside),
            (
                "moving quantifiers inwards without simplifying",
                &quantifiers_inside(&input),
            ),
        ] {
            assert_eq!(
                solution(result, &mut rewriter),
                expected,
                "{what} changes the solution of\n{input}\ninto\n{result}"
            );
        }

        for (what, result) in [
            ("simplify", simplify_pbes(&inside)),
            ("quantifiers_inside", quantifiers_inside(&inside)),
        ] {
            for (before, after) in inside.equations.iter().zip(&result.equations) {
                assert_eq!(before.formula, after.formula, "{what} changes the result for\n{input}");
            }
        }
    });
}

/// The winner of the parity game of a PBES is its solution, whichever transformations the explorer
/// applies, also after transforming its quantifiers. Putting the constants of the prepared PBES back
/// gives a PBES with the same solution.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_random_exploration_agrees_with_the_solution() {
    let inner = bool_rewriter();
    let mut context = inner.create_context();
    let mut rewriter = BoundRewriter::new(&inner, &mut context);

    // The generated PBESs only use Boolean operations, so the explorations can share a rewriter.
    let data_specification = bool_data_specification();
    let shared = InnerDataRewriter::new(RewriterKind::default(), &data_specification).unwrap();

    let iterations = if cfg!(debug_assertions) { 20 } else { 100 };
    random_test(iterations, |rng| {
        let mut input = random_pbes(rng, false);
        input.data_specification = data_specification.clone();
        let expected = solution(&input, &mut rewriter);
        let (name, pbes) = match rng.random_range(0..4) {
            0 => ("nothing", input.clone()),
            1 => ("simplify", simplify_pbes(&input)),
            2 => ("quantifiers_inside", quantifiers_inside(&input)),
            _ => ("one_point_rule", one_point_rule_rewrite(&input, &mut rewriter)),
        };
        let prepared =
            TransformedPbes::new(&pbes, &shared, EXPLICIT_PBES_PREPROCESSING).expect("the PBES is well formed");
        assert_eq!(
            solution(&prepared.to_pbes(), &mut rewriter),
            expected,
            "preparing changes the solution of\n{pbes}"
        );

        let mut random = vec![
            PbesTransformation::InstantiateGlobalVariables,
            PbesTransformation::Simplify,
            PbesTransformation::QuantifiersInside,
            PbesTransformation::OnePointRuleRewrite,
            PbesTransformation::OrderQuantifiedVariables,
        ];
        random.shuffle(rng);
        random.truncate(rng.random_range(0..=random.len()));
        if rng.random() {
            random.push(PbesTransformation::ReplaceConstantsByVariables);
        }

        for transformations in [&[], EXPLICIT_PBES_PREPROCESSING, &random] {
            let game = explore_pbes(
                &pbes,
                &shared,
                transformations,
                None,
                ExplorationStrategy::Bfs,
                &Timing::new(),
            )
            .unwrap_or_else(|error| panic!("{error}, for\n{pbes}"));
            let (winning, _) = solve_zielonka(&game, false);
            assert_eq!(
                winning[Player::Even.to_index()][*game.initial_vertex()],
                expected,
                "with {name} and {transformations:?}, the game of\n{pbes}\nhas another solution than\n{input}"
            );
        }
    });
}

/// Both quantifiers become a quantifier over one variable, and with the conjunct or disjunct that
/// fixes `b` as well, none is left.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_one_point_rule_eliminates_variables() {
    let inner = bool_rewriter();
    let mut context = inner.create_context();
    let mut rewriter = BoundRewriter::new(&inner, &mut context);

    for (guard, remaining) in [("a == b", 1), ("a == b && b == c", 0)] {
        for formula in [
            format!("exists a, b: Bool . val({guard}) && X0(b, a)"),
            format!("forall a, b: Bool . val(!({guard})) || X0(b, a)"),
        ] {
            let input = parse(&format!("pbes nu X0(c, d: Bool) = {formula}; init X0(true, false);"));
            let result = one_point_rule_rewrite(&input, &mut rewriter);
            assert_eq!(quantified_variables(&result), remaining, "for {input}\ninto {result}");
        }
    }
}

/// The value of the outer `a` is not used for the inner one, and a value that a quantifier in the
/// body would capture is not used at all.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_one_point_rule_respects_binders() {
    let rewriter = bool_rewriter();
    let mut context = rewriter.create_context();
    let mut rewriter = BoundRewriter::new(&rewriter, &mut context);
    let captured = "exists a: Bool . val(a == b) && (forall b: Bool . X0(a, b))";
    for (formula, expected) in [
        (
            "exists a: Bool . (val(a == b) && X0(a, c)) && (forall a: Bool . X0(a, c))",
            "X0(b, c) && (forall a: Bool . X0(a, c))",
        ),
        (captured, captured),
    ] {
        let input = |formula: &str| parse(&format!("pbes nu X0(b, c: Bool) = {formula}; init X0(true, true);"));
        let result = one_point_rule_rewrite(&input(formula), &mut rewriter);
        assert_eq!(result.equations, input(expected).equations, "for {formula}");
    }
}

/// The conversions to (pre-)SRF keep the solution of the initial instantiation, also when the
/// result is made total. Conditions contain no propositional variables, except that those of
/// pre-SRF may contain counter-example variables, but not under a negation.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_random_srf_keeps_the_solution() {
    let inner = bool_rewriter();
    let mut context = inner.create_context();
    let mut rewriter = BoundRewriter::new(&inner, &mut context);
    random_test(300, |rng| {
        let input = random_pbes(rng, true);
        let expected = solution(&input, &mut rewriter);

        for merge in [false, true] {
            for pre in [false, true] {
                let srf = if pre {
                    pbes_to_pre_srf(&input, merge)
                } else {
                    pbes_to_srf(&input, merge)
                }
                .expect("the PBES is normalised and well typed");
                let result = srf.to_pbes();
                let context = format!("pre-SRF = {pre}, merge = {merge}:\n{input}\ngives\n{result}");

                for summand in srf.equations().flat_map(|equation| equation.summands()) {
                    assert!(is_simple_expression(&summand.condition().copy(), pre), "{context}");
                }
                for equation in &result.equations {
                    let negated = equation.formula.copy().any(|node| match node.kind() {
                        PbesKind::Not(body) => !is_simple_expression(&body, false),
                        _ => false,
                    });
                    assert!(!negated, "{context}");
                }
                if !pre {
                    let simplified = simplify_srf_pbes(&srf).to_pbes();
                    assert_eq!(simplified.to_string(), result.to_string(), "not simplified: {context}");
                }
                result
                    .check_well_typed()
                    .unwrap_or_else(|error| panic!("{error}: {context}"));
                match result.check_no_shadowing() {
                    Ok(()) => assert!(
                        pre || is_srf(&result).expect("the result has no shadowing"),
                        "{context}"
                    ),
                    // TODO: a condition that is moved below a quantifier can repeat its variable.
                    Err(PbesShadowingError::Quantifier { .. }) if merge => {}
                    Err(error) => panic!("{error}: {context}"),
                }
                assert_eq!(solution(&result, &mut rewriter), expected, "{context}");

                let mut total = srf;
                total.make_total();
                for equation in total.equations() {
                    let applicable = equation.summands().iter().any(|summand| {
                        summand.parameters().is_empty() && matches!(summand.condition().kind(), PbesKind::True)
                    });
                    assert!(applicable, "not total: {context}");
                }
                assert_eq!(solution(&total.to_pbes(), &mut rewriter), expected, "total: {context}");
            }
        }
    });
}

/// The parameter `a` takes both values, the one through `X1`, which has no parameters, so constant
/// elimination keeps it.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_parameter_reached_through_an_equation_without_parameters_is_not_constant() {
    let input = parse("pbes nu X0 = X1 && X2(true); nu X1 = X2(false); nu X2(a: Bool) = val(a); init X0;");

    let inner = bool_rewriter();
    let mut context = inner.create_context();
    let mut rewriter = BoundRewriter::new(&inner, &mut context);
    let (result, eliminated) = eliminate_constants(input.clone(), &mut rewriter);
    assert_eq!(eliminated, 0);
    assert!(!solution(&input, &mut rewriter));
    assert!(!solution(&result, &mut rewriter));
}

/// The parameter `d` only feeds itself.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_parameter_that_only_feeds_itself_is_removed() {
    let input =
        parse("pbes nu X0(b: Bool) = val(b) => X1(b, b); nu X1(c, d: Bool) = val(c) || X1(c, d); init X0(true);");
    let expected = parse("pbes nu X0(b: Bool) = val(b) => X1(b); nu X1(c: Bool) = val(c) || X1(c); init X0(true);");

    let mut system = IndexedPbes::new(input).expect("The PBES is well formed");
    let removed = remove_unused_parameters(&mut system);
    assert!(removed[0].is_empty());
    assert_eq!(removed[1], [variable(3)]);
    assert_eq!(system.into_pbes().equations, expected.equations);
}

/// The instantiation is guarded by `b`: if that is `false`, then it does not count, and both
/// parameters are constant.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_instantiation_under_a_false_guard_is_ignored() {
    let system = |initial: bool| {
        parse(&format!(
            "pbes nu X0(b, c: Bool) = val(c) && (val(b) && X0(b, !c)); init X0({initial}, true);"
        ))
    };

    let inner = bool_rewriter();
    let mut context = inner.create_context();
    let mut rewriter = BoundRewriter::new(&inner, &mut context);
    let (result, eliminated) = eliminate_constants(system(false), &mut rewriter);
    assert_eq!(eliminated, 2);
    assert_eq!(result.initial_state.to_string(), "X0");

    // With `b` true the instantiation counts, and `!true` differs from `true`.
    let (_, eliminated) = eliminate_constants(system(true), &mut rewriter);
    assert_eq!(eliminated, 1, "only b is constant");
}

/// Instantiating a global variable on which the solution does not depend keeps the solution,
/// whatever its value. `X0` gets an extra parameter that is never read and always instantiated
/// with the global variable `g`, so these PBESs satisfy the precondition.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_random_instantiated_global_variable_keeps_the_solution() {
    let inner = bool_rewriter();
    let mut context = inner.create_context();
    let mut rewriter = BoundRewriter::new(&inner, &mut context);
    let g = DataVariable::with_sort("g", SortExpression::bool().copy());
    random_test(100, |rng| {
        let original = random_pbes(rng, false);
        let expected = solution(&original, &mut rewriter);

        // Not one of [NAMES], so no quantifier binds it.
        let unread = DataVariable::with_sort("unread", SortExpression::bool().copy());
        let mut cache = HashMap::new();
        let equations = original
            .equations
            .iter()
            .enumerate()
            .map(|(index, original)| {
                let formula = fold_pbes_expr(&original.formula.copy(), &mut cache, |expr, node| match node {
                    PbesFold::Instantiation(value) if value.name().value() == "X0" => {
                        let mut arguments: Vec<DataExpression> = value.arguments().iter().collect();
                        arguments.push(g.clone().into());
                        instantiation("X0", &arguments)
                    }
                    PbesFold::Not(body) => PbesExpression::not(&body),
                    PbesFold::And(lhs, rhs) => PbesExpression::and(&lhs, &rhs),
                    PbesFold::Or(lhs, rhs) => PbesExpression::or(&lhs, &rhs),
                    PbesFold::Imp(lhs, rhs) => PbesExpression::imp(&lhs, &rhs),
                    PbesFold::Forall(variables, body) => {
                        PbesExpression::forall(&variables.iter().collect::<Vec<_>>(), &body)
                    }
                    PbesFold::Exists(variables, body) => {
                        PbesExpression::exists(&variables.iter().collect::<Vec<_>>(), &body)
                    }
                    PbesFold::True | PbesFold::False | PbesFold::Data(_) | PbesFold::Instantiation(_) => expr.protect(),
                });
                let mut parameters: Vec<DataVariable> = original.variable.parameters().iter().collect();
                if index == 0 {
                    parameters.push(unread.clone());
                }
                equation(original.symbol, original.variable.name().value(), &parameters, formula)
            })
            .collect();
        let mut initial: Vec<DataExpression> = original.initial_state.arguments().iter().collect();
        initial.push(g.clone().into());
        let mut input = pbes(equations, &initial);
        input.global_variables = vec![g.clone()];

        for value in [false, true] {
            let mut system = IndexedPbes::new(input.clone()).expect("The PBES is well formed");
            instantiate_global_variables(&mut system, |_| Some(DataExpression::bool_literal(value)))
                .expect("Bool has a value");
            assert!(system.global_variables().is_empty());

            let result = system.into_pbes();
            assert_eq!(
                solution(&result, &mut rewriter),
                expected,
                "g = {value} changes the solution of\n{input}"
            );
        }
    });
}

/// Only the global variable `c` is free: the parameter and the quantified variable shadow the other
/// two.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_parameter_shadows_global_variable() {
    let input = |argument: &str| {
        parse(&format!(
            "
            glob a, b, c: Bool;
            pbes nu X0(a: Bool) = val(a) && (exists b: Bool . X0(b)) && X0({argument});
            init X0(true);
            "
        ))
    };
    let mut system = IndexedPbes::new(input("c")).expect("The PBES is well formed");
    instantiate_global_variables(&mut system, |_| Some(DataExpression::bool_literal(true))).expect("Bool has a value");
    assert_eq!(system.into_pbes().equations, input("true").equations);
}

/// The closure sees every parameter once, in order, however often its equation is instantiated, and
/// the parameters that it rejects disappear from the declarations and from all instantiations.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_retain_parameters_presents_every_parameter_once() {
    let (b, c, d) = (variable(1), variable(2), variable(3));
    let input =
        parse("pbes nu X0(b, c: Bool) = X1(b) && (X1(c) && X0(c, b)); nu X1(d: Bool) = val(d); init X0(true, false);");

    let mut seen = Vec::new();
    let mut system = IndexedPbes::new(input).expect("The PBES is well formed");
    system.retain_parameters(|parameter, variable| {
        seen.push((parameter, variable.clone()));
        *variable != b
    });
    let index = |equation, position| ParameterIndex {
        equation: EquationIndex::new(equation),
        position,
    };
    assert_eq!(
        seen,
        [(index(0, 0), b.clone()), (index(0, 1), c.clone()), (index(1, 0), d)]
    );

    assert_eq!(system.parameters(EquationIndex::new(0)), std::slice::from_ref(&c));
    // Without its declaration `b` is free, which the syntax cannot express without a global variable.
    let expected = parse(
        "
        glob b: Bool;
        pbes nu X0(c: Bool) = X1(b) && (X1(c) && X0(b)); nu X1(d: Bool) = val(d);
        init X0(false);
        ",
    );
    let result = system.into_pbes();
    assert_eq!(result.equations, expected.equations);
    assert_eq!(result.initial_state, expected.initial_state);
}

/// The parameter `h` only occurs as the head of an application, which is an occurrence, so it is
/// used.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_applied_parameter_is_used() {
    let input = parse("map f: Bool -> Bool; pbes nu X0(h: Bool -> Bool) = val(h(true)); init X0(f);");
    let (_, removed) = remove_unused(input);
    assert_eq!(removed, 0);
}

/// The global variable `b` occurs nowhere and is removed, `a` occurs in the initial instantiation,
/// and instantiating it replaces it there.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_global_variables_are_removed_and_instantiated() {
    let input = parse("glob a, b: Bool; pbes nu X0(c: Bool) = val(c || true) && X0(c); init X0(a);");
    let mut system = IndexedPbes::new(input).expect("The PBES is well formed");

    assert_eq!(remove_unused_global_variables(&mut system), [variable(1)]);
    let assignments = instantiate_global_variables(&mut system, |_| Some(DataExpression::bool_literal(false)))
        .expect("Bool has a value");
    assert_eq!(assignments.variables(), [variable(0)]);
    assert_eq!(assignments.values(), [DataExpression::bool_literal(false)]);
    let result = system.into_pbes();
    assert!(result.global_variables.is_empty());
    assert_eq!(result.initial_state.to_string(), "X0(false)");
}

/// The two `val(b)` are one shared term: a result of `f` is reused only for the same bound
/// variables, so replacing the free `b` leaves the bound one.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_map_data_distinguishes_bound_variables_of_shared_subformulas() {
    let input = |free: &str| {
        parse(&format!(
            "pbes nu X0(b: Bool) = (forall b: Bool . val(b)) && val({free}); init X0(true);"
        ))
    };
    let b = variable(1);
    let mut system = IndexedPbes::new(input("b")).expect("The PBES is well formed");
    system.map_data(EquationIndex::new(0), &mut |bound, expression| {
        if *expression == DataExpression::from(b.clone()) && !bound.contains(&b) {
            DataExpression::bool_literal(false)
        } else {
            expression.clone()
        }
    });

    assert_eq!(system.into_pbes().equations, input("false").equations);
}

/// Undeclared variables, wrong numbers of arguments and duplicate equations are reported. The type
/// checker rejects them as well, so they are made from a PBES that is well formed.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_ill_formed_pbes_is_rejected() {
    let well_formed = parse("pbes nu X0(a: Bool) = X0(true); init X0(true);");
    let is_accepted = |change: &dyn Fn(&mut Pbes)| {
        let mut input = well_formed.clone();
        change(&mut input);
        IndexedPbes::new(input).is_ok()
    };
    let without_arguments = |name: &str| PropositionalVariableInstantiation::new(name, &[]);

    assert!(is_accepted(&|_| {}));
    assert!(!is_accepted(&|input| {
        input.equations[0].formula = without_arguments("Y").into();
    }));
    assert!(!is_accepted(&|input| {
        input.equations[0].formula = without_arguments("X0").into();
    }));
    assert!(!is_accepted(&|input| input.initial_state = without_arguments("X0")));
    assert!(!is_accepted(&|input| input.equations.push(input.equations[0].clone())));
}

/// A PBES with the equation `X = formula` and equations for the variables that the quantifier tests
/// instantiate. The first one has no parameters, and `b` is an unknown constant.
#[track_caller]
fn with_formula(formula: &str) -> Pbes {
    parse(&format!(
        "
        map b: Bool;
        pbes nu X = {formula};
             nu U = true;
             nu Y(n: Nat) = true;
             nu Z(n: Nat) = true;
             nu W(n, m: Nat) = true;
        init X;
        "
    ))
}

/// Operands that do not use the variables of a quantifier move out of it, and it is distributed over
/// the connective that its dual does not guard.
#[test_case("exists n: Nat . U && Y(n)", "U && exists n: Nat . Y(n)" ; "operand moves out of exists")]
#[test_case("forall n: Nat . U || Y(n)", "U || forall n: Nat . Y(n)" ; "operand moves out of forall")]
#[test_case("exists n, m: Nat . Y(n) || Z(m)", "(exists n: Nat . Y(n)) || (exists m: Nat . Z(m))" ; "exists distributes")]
#[test_case("forall n: Nat . Y(n) && Z(n)", "(forall n: Nat . Y(n)) && (forall n: Nat . Z(n))" ; "forall distributes")]
#[test_case("exists n: Nat . Y(n) && Z(n)", "exists n: Nat . Y(n) && Z(n)" ; "operands that share a variable stay together")]
#[test_case("exists n: Nat . exists m: Nat . Y(n) && W(n, m)", "exists n, m: Nat . Y(n) && W(n, m)" ; "nested quantifiers are merged")]
#[test_case("forall m: Nat . forall m, n: Nat . W(m, n)", "forall m, n: Nat . W(m, n)" ; "variable that is bound again is dropped")]
#[test_case("exists n: Nat . forall m: Nat . W(n, m)", "exists n: Nat . forall m: Nat . W(n, m)" ; "alternating quantifiers stay")]
#[test_case(
    "exists n: Nat . Y(n) && (exists m: Nat . Z(n) && Z(m))",
    "(exists m: Nat . Z(m)) && (exists n: Nat . Y(n) && Z(n))" ;
    "operand moves out of every quantifier"
)]
#[test_case(
    "exists n: Nat . forall m: Nat . Y(n) || Z(n)",
    "(exists n: Nat . Y(n)) || (exists n: Nat . Z(n))" ;
    "distributes after removing a quantifier"
)]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_quantifiers_inside(formula: &str, expected: &str) {
    assert_eq!(
        quantifiers_inside(&with_formula(formula)).equations,
        with_formula(expected).equations
    );
}

/// Variables that do not occur are removed from a quantifier, also when its body is not a constant.
#[test_case("exists n, m: Nat . Y(n)", "exists n: Nat . Y(n)" ; "one variable is unused")]
#[test_case("forall m: Nat . U", "U" ; "every variable is unused")]
#[test_case("exists n: Nat . val(b) && U", "val(b) && U" ; "body is closed")]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_simplify_removes_unused_variables(formula: &str, expected: &str) {
    assert_eq!(
        simplify_pbes(&with_formula(formula)).equations,
        with_formula(expected).equations
    );
}

/// The first formula is in SRF, and the second needs a new equation for the conjunction.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_is_srf() {
    for (formula, expected) in [("X(b) || X(!b)", true), ("X(b) || (X(true) && X(false))", false)] {
        let pbes = parse(&format!("pbes nu X(b: Bool) = {formula}; init X(true);"));
        assert_eq!(is_srf(&pbes).unwrap(), expected, "for {formula}");
    }
}

/// With merging, the other clauses only apply if the simple clauses do not decide the formula. A
/// quantifier without propositional variables is a simple clause as well, see
/// <https://github.com/mCRL2org/mCRL2/issues/1913>.
#[test_case(
    "(val(b) || X(b)) || (forall c: Bool . val(c))",
    "((val(b) && X_true0) || ((forall c: Bool . val(c)) && X_true0)) || (!(val(b) || (forall c: Bool . val(c))) && X(b))",
    "((val(b) && X_true0) || X(b)) || ((forall c: Bool . val(c)) && X_true0)" ;
    "disjunction"
)]
#[test_case(
    "(val(b) && X(b)) && (exists c: Bool . val(c))",
    "((val(b) || X_false0) && ((exists c: Bool . val(c)) || X_false0)) && ((!val(b) || !(exists c: Bool . val(c))) || X(b))",
    "((val(b) || X_false0) && X(b)) && ((exists c: Bool . val(c)) || X_false0)" ;
    "conjunction"
)]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_simple_clauses_strengthen_the_other_clauses(formula: &str, merged: &str, separate: &str) {
    let input = parse(&format!("pbes nu X(b: Bool) = {formula}; init X(true);"));
    for (merge, expected) in [(true, merged), (false, separate)] {
        let result = pbes_to_srf(&input, merge).unwrap().to_pbes();
        assert_eq!(result.equations[0].formula.to_string(), expected, "merging: {merge}");
        assert_eq!(
            result.equations.len(),
            3,
            "only the equations of true and false are added"
        );
    }
}

/// The first part of the example from A. Stramaglia, J.J.A. Keiren, M. Laveaux and
/// T.A.C. Willemse, "Efficient Evidence Generation for Modal mu-Calculus Model Checking",
/// TACAS 2025: in pre-SRF the counter-example variables stay in the conditions.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_pre_srf_of_the_example_of_stramaglia() {
    let input = parse(
        "
        pbes mu X(s: Nat) =
               (exists n: Nat . val(s == 1) && val(0 < n && n < 3)
                 && (X(s + n) || Zneg_0_(s, s + n)) && Zpos_0_(s, s + n))
               || Y(s);
             nu Y(s: Nat) = val(s == 3) && (Y(s) || Zneg_1_(s, s)) && Zpos_1_(s, s);
             nu Zpos_0_(s, s1: Nat) = true;
             nu Zpos_1_(s, s1: Nat) = true;
             mu Zneg_0_(s, s1: Nat) = false;
             mu Zneg_1_(s, s1: Nat) = false;
        init X(0);
        ",
    );
    let pre_srf = pbes_to_pre_srf(&input, true).unwrap();
    let x = pre_srf.equations().next().expect("X is the first equation");
    assert_eq!(x.variable().name().value(), "X");
    assert_eq!(x.summands().len(), 3);
}

/// Moving the guard `!val(b)` under the existential would capture it, so the PBES is rejected
/// instead.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_srf_rejects_a_quantifier_that_shadows_a_parameter() {
    let input = parse("pbes nu X(b: Bool) = val(b) || exists b: Bool . Y(b); nu Y(b: Bool) = val(b); init X(false);");
    for merge in [false, true] {
        let error = pbes_to_srf(&input, merge).err().expect("the shadowing is rejected");
        assert!(
            matches!(
                error.downcast_ref::<PbesShadowingError>(),
                Some(PbesShadowingError::Parameter { .. })
            ),
            "got {error:?}"
        );
    }
}

/// `true && Y` is disjunctive by its one-sided shape, and it needs no equation of its own, so the
/// conversion without merging terminates.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_srf_of_a_one_sided_formula_terminates() {
    let input = parse("pbes mu X = true && Y; mu Y = false; init X;");
    let result = pbes_to_srf(&input, false).unwrap().to_pbes();
    assert_eq!(result.equations.len(), 4, "X, Y, and the equations of true and false");
}

/// The file at `path`, relative to the repository root.
fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..").join(path)
}

/// Runs the toolset's `tool` with `arguments`, and fails the test when it fails.
fn run(mcrl2: &Path, tool: &str, arguments: &[&Path]) {
    let status = traced_command(Command::new(mcrl2.join(tool)).args(arguments))
        .unwrap_or_else(|error| panic!("Failed to execute {tool}: {error}"));
    assert!(status.success(), "{tool} failed with status: {status}");
}

/// The solution of the PBES at `path` by `pbessolve`.
fn solve(mcrl2: &Path, path: &Path) -> String {
    let output = Command::new(mcrl2.join("pbessolve"))
        .arg(path)
        .output()
        .expect("Failed to execute pbessolve");
    assert!(output.status.success(), "pbessolve failed on {}", path.display());
    String::from_utf8_lossy(&output.stdout).trim().to_string()
}

fn read(path: &Path) -> Pbes {
    read_pbes(File::open(path).unwrap_or_else(|_| panic!("{} exists", path.display())))
        .unwrap_or_else(|error| panic!("Failed to read {}: {error}", path.display()))
}

/// The number of parameters of every equation of `pbes`, by name.
fn parameters(pbes: &Pbes) -> Vec<(String, usize)> {
    let mut parameters: Vec<(String, usize)> = pbes
        .equations
        .iter()
        .map(|equation| {
            (
                equation.variable.name().value().to_string(),
                equation.variable.parameters().iter().count(),
            )
        })
        .collect();
    parameters.sort();
    parameters
}

/// Writes `result` to `work` and checks that its solution is the one of `input`.
fn assert_same_solution(mcrl2: &Path, input: &Path, result: &Pbes, work: &Path, what: &str) {
    let path = work.join(format!("{what}.pbes"));
    write_pbes(result, File::create(&path).expect("Failed to create the output")).expect("Failed to write the PBES");
    assert_eq!(
        solve(mcrl2, input),
        solve(mcrl2, &path),
        "{what} changes the solution of {}",
        input.display()
    );
}

/// The total number of parameters of `pbes`.
fn total(pbes: &Pbes) -> usize {
    parameters(pbes).iter().map(|(_, count)| count).sum()
}

/// Compares both transformations on the PBES at `input` with the toolset. With `constants`, the
/// PBES has parameters that `pbesconstelm` removes, which is checked, so that the comparison is
/// not vacuous.
fn compare(mcrl2: &Path, input: &Path, work: &Path, constants: bool) {
    // Parameter elimination: the same parameters as pbesparelm.
    let reference_path = work.join("pbesparelm.pbes");
    run(mcrl2, "pbesparelm", &[input, &reference_path]);
    let mut system = IndexedPbes::new(read(input)).expect("The PBES is well formed");
    remove_unused_parameters(&mut system);
    let result = system.into_pbes();
    assert_eq!(
        parameters(&result),
        parameters(&read(&reference_path)),
        "merc and pbesparelm keep different parameters of {}",
        input.display()
    );
    assert_same_solution(mcrl2, input, &result, work, "parameter elimination");

    // Constant elimination: at most the parameters of pbesconstelm, in every equation.
    let reference_path = work.join("pbesconstelm.pbes");
    run(mcrl2, "pbesconstelm", &[input, &reference_path]);
    let pbes = read(input);
    let rewriter = InnermostRewriter::new(&RewriteSpecification::from_data_specification(&pbes.data_specification));
    let mut system = IndexedPbes::new(pbes).expect("The PBES is well formed");
    eliminate_constant_parameters(
        &mut system,
        &mut BoundRewriter::new(&rewriter, &mut rewriter.create_context()),
    );
    let result = system.into_pbes();
    let reference = read(&reference_path);
    if constants {
        assert!(
            total(&reference) < total(&read(input)),
            "pbesconstelm removes no parameters of {}",
            input.display()
        );
    }
    for ((name, kept), (other, theirs)) in parameters(&result).iter().zip(&parameters(&reference)) {
        assert_eq!(name, other, "the equations differ");
        assert!(
            kept <= theirs,
            "merc keeps {kept} parameters of {name} in {}, pbesconstelm {theirs}",
            input.display()
        );
    }
    assert_same_solution(mcrl2, input, &result, work, "constant elimination");
}

/// The PBESs of `examples/pbes` that `pbessolve` solves quickly. `pbesparelm` removes parameters
/// of all but `c` (a: 4 to 1, alloc3: 16 to 8, b: 4 to 1, dining8: 2 to 1).
#[test_case("a" ; "a")]
#[test_case("alloc3" ; "alloc3")]
#[test_case("b" ; "b")]
#[test_case("c" ; "c")]
#[test_case("dining8" ; "dining8")]
#[cfg_attr(miri, ignore)] // Runs the toolset.
fn test_mcrl2_parameter_transformations_on_examples(name: &str) {
    let Ok(mcrl2) = std::env::var("MCRL2_PATH") else {
        println!("Skipping test: MCRL2_PATH not set");
        return;
    };
    let mcrl2 = PathBuf::from(mcrl2);
    let work = temp_dir("test_pbes_parameters").expect("Failed to create a temporary directory");
    let input = work.path().join("input.pbes");
    run(
        &mcrl2,
        "txt2pbes",
        &[&repository(&format!("examples/pbes/{name}.text.pbes")), &input],
    );
    compare(&mcrl2, &input, work.path(), false);
}

/// The PBESs of `abp` with some of its formulas. `pbesparelm` removes 3 of the 11 parameters of
/// `nodeadlock`, and none of the others, which check that nothing is removed that is used.
#[test_case("nodeadlock" ; "nodeadlock")]
#[test_case("infinitely_often_lost" ; "infinitely_often_lost")]
#[test_case("no_duplication_of_messages" ; "no_duplication_of_messages")]
#[test_case("read_then_eventually_send_if_fair" ; "read_then_eventually_send_if_fair")]
#[cfg_attr(miri, ignore)] // Runs the toolset.
fn test_mcrl2_parameter_transformations_on_abp(formula: &str) {
    let Ok(mcrl2) = std::env::var("MCRL2_PATH") else {
        println!("Skipping test: MCRL2_PATH not set");
        return;
    };
    let mcrl2 = PathBuf::from(mcrl2);
    let work = temp_dir("test_pbes_parameters_abp").expect("Failed to create a temporary directory");
    let lps = work.path().join("abp.lps");
    let input = work.path().join("input.pbes");
    run(
        &mcrl2,
        "mcrl22lps",
        &[&repository("examples/mCRL2/academic/abp/abp.mcrl2"), &lps],
    );
    let formula = repository(&format!("examples/mCRL2/academic/abp/{formula}.mcf"));
    let status = traced_command(
        Command::new(mcrl2.join("lps2pbes"))
            .arg("-f")
            .arg(&formula)
            .arg(&lps)
            .arg(&input),
    )
    .expect("Failed to execute lps2pbes");
    assert!(status.success(), "lps2pbes failed with status: {status}");
    compare(&mcrl2, &input, work.path(), false);
}

/// The absence of deadlock for examples whose LPS, linearised without constant elimination
/// (`mcrl22lps --no-constelm`), has constant parameters, which the PBES inherits.
#[test_case("allow/allow" ; "allow")]
#[test_case("block/block" ; "block")]
#[test_case("dining/dining3" ; "dining3")]
#[cfg_attr(miri, ignore)] // Runs the toolset.
fn test_mcrl2_constant_elimination_on_pbes_with_constants(example: &str) {
    let Ok(mcrl2) = std::env::var("MCRL2_PATH") else {
        println!("Skipping test: MCRL2_PATH not set");
        return;
    };
    let mcrl2 = PathBuf::from(mcrl2);
    let work = temp_dir("test_pbes_constants").expect("Failed to create a temporary directory");
    let lps = work.path().join("model.lps");
    let formula = work.path().join("nodeadlock.mcf");
    let input = work.path().join("input.pbes");
    std::fs::write(&formula, "[true*]<true>true").expect("Failed to write the formula");
    let spec = repository(&format!("examples/mCRL2/academic/{example}.mcrl2"));
    let status = traced_command(
        Command::new(mcrl2.join("mcrl22lps"))
            .arg("--no-constelm")
            .arg(&spec)
            .arg(&lps),
    )
    .expect("Failed to execute mcrl22lps");
    assert!(status.success(), "mcrl22lps failed with status: {status}");
    let status = traced_command(
        Command::new(mcrl2.join("lps2pbes"))
            .arg("-f")
            .arg(&formula)
            .arg(&lps)
            .arg(&input),
    )
    .expect("Failed to execute lps2pbes");
    assert!(status.success(), "lps2pbes failed with status: {status}");
    compare(&mcrl2, &input, work.path(), true);
}
