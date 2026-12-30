//! The transformations that keep the solution of a PBES: the parameter transformations of
//! `merc_equations`, and the conversion to standard recursive form.
//!
//! The random tests check that the transformations keep the solution, which a small solver
//! computes for PBESs over finite sorts and small numbers.
//!
//! The tests with `mcrl2` in their name compare with the toolset, and are skipped when
//! `MCRL2_PATH` is not set:
//!
//! - parameter elimination removes the parameters that `pbesparelm` removes;
//! - constant elimination removes at least the parameters that `pbesconstelm` removes without
//!   `--compute-conditions`, since it also ignores the instantiations whose guard is `false`;
//!
//! and both keep the solution by `pbessolve`.

use std::cell::Cell;
use std::collections::HashMap;
use std::collections::HashSet;
use std::convert::Infallible;
use std::fs::File;
use std::iter;
use std::ops::ControlFlow;
use std::path::Path;
use std::path::PathBuf;
use std::process::Command;

use itertools::Itertools;
use itertools::iproduct;
use merc_collections::IndexedSet;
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
use merc_io::mcrl2_path;
use merc_io::temp_dir;
use merc_io::traced_command;
use merc_pbes::EXPLICIT_PBES_PREPROCESSING;
use merc_pbes::FixpointSymbol;
use merc_pbes::IndexedPbes;
use merc_pbes::Pbes;
use merc_pbes::PbesExpression;
use merc_pbes::PbesExpressionRef;
use merc_pbes::PbesFold;
use merc_pbes::PbesKind;
use merc_pbes::PbesShadowingError;
use merc_pbes::PbesSpecification;
use merc_pbes::PbesTransformation;
use merc_pbes::PropositionalVariable;
use merc_pbes::PropositionalVariableInstantiation;
use merc_pbes::SYMBOLIC_PBES_PREPROCESSING;
use merc_pbes::SrfExplorer;
use merc_pbes::SrfPbes;
use merc_pbes::TransformedPbes;
use merc_pbes::explore_pbes;
use merc_pbes::explore_pbes_parallel;
use merc_pbes::explore_pbes_symbolic;
use merc_pbes::explore_pbes_symbolic_game;
use merc_pbes::fold_pbes_expr;
use merc_pbes::is_simple_expression;
use merc_pbes::is_srf;
use merc_pbes::normalise_pbes;
use merc_pbes::one_point_rule_rewrite;
use merc_pbes::pbes_to_pre_srf;
use merc_pbes::pbes_to_srf;
use merc_pbes::quantifiers_inside;
use merc_pbes::read_pbes;
use merc_pbes::rename_shadowing_variables;
use merc_pbes::simplify_pbes;
use merc_pbes::simplify_srf_pbes;
use merc_pbes::split_and;
use merc_pbes::split_or;
use merc_pbes::unify_parameters;
use merc_pbes::write_pbes;
use merc_rewriter::InnerDataRewriter;
use merc_rewriter::RewriterKind;
use merc_sabre::BoundRewriter;
use merc_sabre::InnerRewriter;
use merc_sabre::InnermostRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre::Rewriter;
use merc_sabre::utilities::VecSubstitution;
use merc_symbolic::LddBackend;
use merc_symbolic::ReachabilityOptions;
use merc_symbolic::SatCount;
use merc_symbolic::SummandGrouping;
use merc_symbolic::SymbolicLpsOptions;
use merc_symbolic::VariableOrder;
use merc_syntax::DataExpr;
use merc_syntax::FinitePbesConfig;
use merc_syntax::IdDecl;
use merc_syntax::PbesExprKind;
use merc_syntax::Sort;
use merc_syntax::SortExpressionKind;
use merc_syntax::Traverse;
use merc_syntax::UntypedDataSpecification;
use merc_syntax::UntypedPbes;
use merc_syntax::random_finite_data_specification;
use merc_syntax::random_finite_pbes;
use merc_utilities::Span;
use merc_utilities::TermTraverse;
use merc_utilities::Timing;
use merc_utilities::random_test;
use merc_vpg::ExtendedParityGame;
use merc_vpg::PG;
use merc_vpg::Player;
use merc_vpg::solve_symbolic_zielonka;
use merc_vpg::solve_zielonka;
use merc_vpg::verify_symbolic_strategy;
use rand::Rng;
use rand::RngExt;
use rand::rngs::StdRng;
use rand::seq::IndexedRandom;
use rand::seq::SliceRandom;
use test_case::test_case;

/// The names of the variables of the generated PBESs, which are both parameters and quantified
/// variables, so that a quantifier can shadow a parameter.
const NAMES: [&str; 4] = ["a", "b", "c", "d"];

/// The names of the equations of the generated PBESs. The last one is a counter-example variable,
/// which pre-SRF keeps in conditions.
const EQUATIONS: [&str; 3] = ["X0", "X1", "Zneg_2_"];

/// The `transformations` without [PbesTransformation::RemoveCounterExampleInformation]. It requires that
/// a counter-example variable has the solution of its kind, whereas the last one of [EQUATIONS] has a
/// random equation.
fn keep_counter_examples(transformations: &[PbesTransformation]) -> Vec<PbesTransformation> {
    let is_kept =
        |transformation: &PbesTransformation| *transformation != PbesTransformation::RemoveCounterExampleInformation;
    transformations.iter().copied().filter(is_kept).collect()
}

/// The variable `name: Bool`.
fn boolean(name: &str) -> DataVariable {
    DataVariable::with_sort(name, SortExpression::bool().copy())
}

/// The PBES that `text` describes.
#[track_caller]
fn parse(text: &str) -> Pbes {
    Pbes::from_text(text).unwrap_or_else(|error| panic!("{text}\nis a valid PBES: {error}"))
}

/// The lowering of a `pbes` that type checks.
fn lower(pbes: UntypedPbes) -> Pbes {
    let text = pbes.to_string();
    let spec = PbesSpecification::from_untyped(pbes).unwrap_or_else(|error| panic!("{text}\ntype checks: {error}"));
    Pbes::from_specification(&spec)
}

/// A data specification of which the solver can enumerate the sorts, that the PBESs of a test share.
/// Completing it and building a rewriter for it dominates the time of a test, so that is done once.
struct Setting {
    untyped: UntypedDataSpecification,
    /// The complete data specification for the expressions in the generated PBESs.
    data_specification: Mcrl2DataSpecification,
    rewriter: InnermostRewriter,
    /// The normal forms of all values of the finite sorts, and of the numbers up to three. That is
    /// enough for `Nat`, by the postcondition of [random_finite_pbes].
    values: HashMap<SortExpression, Vec<DataExpression>>,
}

impl Setting {
    fn new(untyped: UntypedDataSpecification) -> Self {
        // The equation `Vi` is instantiated with all values of a sort, so that these are lowered.
        let mut equations = String::new();
        for (index, sort) in ["Bool", "Nat"]
            .into_iter()
            .chain(untyped.sort_declarations.iter().map(|sort| sort.identifier.as_str()))
            .enumerate()
        {
            let instances: Vec<String> = values(&untyped, sort)
                .iter()
                .map(|value| format!("V{index}({value})"))
                .collect();
            equations.push_str(&format!("nu V{index}(v: {sort}) = {};\n", instances.join(" && ")));
        }
        // The numeric operations convert between these sorts.
        equations.push_str("nu W(p: Pos, i: Int) = val(p < i);\n");
        let pbes = parse(&format!("{untyped}\npbes {equations} init V0(true);"));

        let rewriter = InnermostRewriter::new(&RewriteSpecification::from_data_specification(&pbes.data_specification));
        let mut context = rewriter.create_context();
        let mut values = HashMap::new();
        for equation in &pbes.equations {
            let mut normal_forms = Vec::new();
            let _: Option<Infallible> = equation.formula.copy().visit(|_, kind| {
                if let PbesKind::Instantiation(instantiation) = kind {
                    normal_forms.extend(
                        instantiation
                            .arguments()
                            .iter()
                            .map(|value| rewriter.rewrite(&mut context, &value)),
                    );
                }
                ControlFlow::Continue(())
            });
            if let [parameter] = &equation.variable.parameters().iter().collect::<Vec<_>>()[..] {
                values.insert(parameter.sort().protect(), normal_forms);
            }
        }
        Setting {
            untyped,
            data_specification: pbes.data_specification,
            rewriter,
            values,
        }
    }

    /// A random PBES of [random_finite_pbes] with up to three equations, named by [EQUATIONS]. If
    /// `normalised`, the formulas have no `!` and `=>` outside of data expressions, and no quantifier
    /// that shadows a variable.
    fn random_untyped_pbes<R: Rng>(&self, rng: &mut R, normalised: bool) -> UntypedPbes {
        let config = FinitePbesConfig {
            variables: &NAMES,
            equations: &EQUATIONS,
            depth: 3,
            normalised,
        };
        random_finite_pbes(rng, &self.untyped, &config)
    }

    /// The lowering of [Self::random_untyped_pbes].
    fn random_pbes<R: Rng>(&self, rng: &mut R, normalised: bool) -> Pbes {
        lower(self.random_untyped_pbes(rng, normalised))
    }
}

/// The values of `sort`, and the numbers up to three for `Nat`.
fn values(data: &UntypedDataSpecification, sort: &str) -> Vec<String> {
    match sort {
        "Bool" => return vec!["true".to_string(), "false".to_string()],
        "Nat" => return (0..=3).map(|value| value.to_string()).collect(),
        _ => {}
    }
    let declaration = data
        .sort_declarations
        .iter()
        .find(|declaration| declaration.identifier == sort)
        .expect("the sort is declared");
    let Some(SortExpressionKind::Struct { inner }) = declaration.expr.as_ref().map(|definition| &definition.node)
    else {
        panic!("{sort} is a structured sort");
    };
    inner
        .iter()
        .flat_map(|constructor| {
            let fields = constructor.args.iter().map(|(_, sort)| values(data, &sort.to_string()));
            let arguments: Vec<String> = fields
                .multi_cartesian_product()
                .map(|values| values.join(", "))
                .collect();
            if constructor.args.is_empty() {
                vec![constructor.name.to_string()]
            } else {
                arguments
                    .iter()
                    .map(|arguments| format!("{}({arguments})", constructor.name))
                    .collect()
            }
        })
        .collect()
}

/// Runs `test` on `iterations` random inputs for each of `settings` random data specifications.
fn random_setting_test<F>(settings: usize, iterations: usize, test: F)
where
    F: Fn(&mut StdRng, &Setting, &mut BoundRewriter<'_, InnermostRewriter>),
{
    random_test(settings, |rng| {
        let setting = Setting::new(random_finite_data_specification(rng));
        let mut context = setting.rewriter.create_context();
        let mut rewriter = BoundRewriter::new(&setting.rewriter, &mut context);
        for _ in 0..iterations {
            test(rng, &setting, &mut rewriter);
        }
    });
}

/// A monotone Boolean formula over the instances of a [Solver], given by index.
enum Bes {
    Constant(bool),
    Variable(usize),
    /// The negation of a variable, which does not remain in the formula of a monotone PBES.
    Negated(usize),
    And(Vec<Bes>),
    Or(Vec<Bes>),
}

impl Bes {
    /// The value of the formula, whose depth is bounded by the generated formulas.
    fn evaluate(&self, values: &[bool]) -> bool {
        match self {
            Bes::Constant(value) => *value,
            Bes::Variable(index) => values[*index],
            Bes::Negated(_) => panic!("the PBES is monotone, but an instantiation is negated"),
            Bes::And(operands) => operands.iter().all(|operand| operand.evaluate(values)),
            Bes::Or(operands) => operands.iter().any(|operand| operand.evaluate(values)),
        }
    }

    /// The negation of the formula.
    fn negated(self) -> Bes {
        match self {
            Bes::Constant(value) => Bes::Constant(!value),
            Bes::Variable(index) => Bes::Negated(index),
            Bes::Negated(index) => Bes::Variable(index),
            Bes::And(operands) => Bes::Or(operands.into_iter().map(Bes::negated).collect()),
            Bes::Or(operands) => Bes::And(operands.into_iter().map(Bes::negated).collect()),
        }
    }

    /// The conjunction of `operands` if `conjunction`, and their disjunction otherwise. Only the
    /// operands up to the first one that decides it are evaluated, so that an instantiation below a
    /// false guard is not reached.
    fn combine<I: Iterator<Item = Bes>>(conjunction: bool, operands: I) -> Bes {
        let mut undecided = Vec::new();
        for operand in operands {
            match operand {
                Bes::Constant(value) if value != conjunction => return operand,
                Bes::Constant(_) => {}
                _ => undecided.push(operand),
            }
        }
        match (undecided.is_empty(), conjunction) {
            (true, _) => Bes::Constant(conjunction),
            (false, true) => Bes::And(undecided),
            (false, false) => Bes::Or(undecided),
        }
    }
}

/// The instances `X(v)` of the equations of a PBES that are reached from its initial instantiation.
struct Solver<'a, 'b> {
    pbes: &'a Pbes,
    setting: &'a Setting,
    rewriter: &'a mut BoundRewriter<'b, InnermostRewriter>,
    /// The equation, by position, and the arguments of every instance.
    instances: IndexedSet<(usize, Vec<DataExpression>)>,
}

impl Solver<'_, '_> {
    fn normal_form(&mut self, expression: &DataExpression, sigma: &VecSubstitution) -> DataExpression {
        self.rewriter.rewrite_with(expression, sigma)
    }

    /// The instance for `instantiation`.
    fn instance(&mut self, instantiation: &PropositionalVariableInstantiation, sigma: &VecSubstitution) -> usize {
        let equation = self
            .pbes
            .equations
            .iter()
            .position(|equation| equation.variable.name() == instantiation.name())
            .expect("the variable is declared");
        let arguments = instantiation
            .arguments()
            .iter()
            .map(|argument| self.normal_form(&argument, sigma))
            .collect();
        *self.instances.insert((equation, arguments)).0
    }

    /// The meaning of `formula`, whose depth is bounded by the generated formulas, under `sigma`.
    fn formula(&mut self, formula: &PbesExpressionRef<'_>, sigma: &VecSubstitution) -> Bes {
        match formula.kind() {
            PbesKind::True => Bes::Constant(true),
            PbesKind::False => Bes::Constant(false),
            PbesKind::Data(expression) => {
                let value = self.normal_form(&expression.protect(), sigma);
                assert!(
                    is_bool_literal(&value, true) || is_bool_literal(&value, false),
                    "{expression} rewrites to {value}"
                );
                Bes::Constant(is_bool_literal(&value, true))
            }
            PbesKind::Instantiation(instantiation) => Bes::Variable(self.instance(&instantiation.protect(), sigma)),
            PbesKind::Not(body) => self.formula(&body, sigma).negated(),
            PbesKind::Imp(lhs, rhs) => {
                let operands = [(lhs, true), (rhs, false)];
                Bes::combine(
                    false,
                    operands.iter().map(|(operand, is_negated)| {
                        let operand = self.formula(operand, sigma);
                        if *is_negated { operand.negated() } else { operand }
                    }),
                )
            }
            PbesKind::And(lhs, rhs) => {
                Bes::combine(true, [lhs, rhs].iter().map(|operand| self.formula(operand, sigma)))
            }
            PbesKind::Or(lhs, rhs) => {
                Bes::combine(false, [lhs, rhs].iter().map(|operand| self.formula(operand, sigma)))
            }
            PbesKind::Forall(variables, body) => {
                self.quantifier(true, &variables.iter().collect::<Vec<_>>(), &body, sigma)
            }
            PbesKind::Exists(variables, body) => {
                self.quantifier(false, &variables.iter().collect::<Vec<_>>(), &body, sigma)
            }
        }
    }

    /// Combines the body for all values of `variables`, with a conjunction if `universal`.
    fn quantifier(
        &mut self,
        universal: bool,
        variables: &[DataVariable],
        body: &PbesExpressionRef<'_>,
        sigma: &VecSubstitution,
    ) -> Bes {
        let Some((variable, variables)) = variables.split_first() else {
            return self.formula(body, sigma);
        };
        let setting = self.setting;
        let values = setting.values[&variable.sort().protect()].iter();
        Bes::combine(
            universal,
            values.map(|value| {
                let outer = sigma.variables().iter().cloned().zip(sigma.values().iter().cloned());
                let sigma = outer
                    .filter(|(outer, _)| outer != variable)
                    .chain([(variable.clone(), value.clone())])
                    .collect();
                self.quantifier(universal, variables, body, &sigma)
            }),
        )
    }
}

/// The solution of the initial instantiation of `pbes`, which [Setting::random_pbes] generates or a
/// transformation produces from one.
fn solution(pbes: &Pbes, setting: &Setting, rewriter: &mut BoundRewriter<'_, InnermostRewriter>) -> bool {
    let mut solver = Solver {
        pbes,
        setting,
        rewriter,
        instances: IndexedSet::new(),
    };
    let initial = solver.instance(&pbes.initial_state, &VecSubstitution::default());
    let mut formulas = Vec::new();
    while let Some((equation, arguments)) = solver.instances.get_by_index(formulas.len()) {
        let equation = &pbes.equations[*equation];
        let sigma = equation
            .variable
            .parameters()
            .iter()
            .zip(arguments.iter().cloned())
            .collect();
        formulas.push(solver.formula(&equation.formula.copy(), &sigma));
    }

    // The instances per block of consecutive equations with the same fixpoint symbol.
    let mut blocks: Vec<(FixpointSymbol, Vec<usize>)> = Vec::new();
    for (position, equation) in pbes.equations.iter().enumerate() {
        if blocks.last().is_none_or(|(symbol, _)| *symbol != equation.symbol) {
            blocks.push((equation.symbol, Vec::new()));
        }
        let instances = solver.instances.iter();
        let block = &mut blocks.last_mut().expect("a block was added").1;
        block.extend(
            instances
                .filter(|(_, (equation, _))| *equation == position)
                .map(|(index, _)| *index),
        );
    }
    let mut values = vec![false; formulas.len()];
    solve_blocks(&blocks, &formulas, &mut values);
    values[initial]
}

/// Computes the nested fixpoints of `blocks` by approximation, with the values of the earlier blocks
/// fixed.
fn solve_blocks(blocks: &[(FixpointSymbol, Vec<usize>)], formulas: &[Bes], values: &mut [bool]) {
    let Some(((symbol, block), rest)) = blocks.split_first() else {
        return;
    };
    for index in block {
        values[*index] = *symbol == FixpointSymbol::Nu;
    }
    loop {
        solve_blocks(rest, formulas, values);
        let next: Vec<bool> = block.iter().map(|index| formulas[*index].evaluate(values)).collect();
        if block.iter().zip(&next).all(|(index, value)| values[*index] == *value) {
            return;
        }
        for (index, value) in block.iter().zip(next) {
            values[*index] = value;
        }
    }
}

/// Applies constant elimination to `pbes`.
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
    random_setting_test(5, 10, |rng, setting, rewriter| {
        let input = setting.random_pbes(rng, false);
        let expected = solution(&input, setting, rewriter);

        let (constants, _) = eliminate_constants(input.clone(), rewriter);
        let (unused, _) = remove_unused(input.clone());
        let (constants_then_unused, _) = remove_unused(constants.clone());
        let (unused_then_constants, _) = eliminate_constants(unused.clone(), rewriter);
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
                solution(&result, setting, rewriter),
                expected,
                "{what} changes the solution of\n{input}\ninto\n{result}"
            );
        }
    });
}

/// Whether a quantifier in the formulas of `pbes` binds a variable with infinitely many values.
fn quantifies_over_numbers(pbes: &Pbes) -> bool {
    pbes.equations.iter().any(|equation| {
        equation.formula.copy().any(|node| match node.kind() {
            PbesKind::Forall(variables, _) | PbesKind::Exists(variables, _) => variables
                .iter()
                .any(|variable| variable.sort().protect() == SortExpression::nat()),
            _ => false,
        })
    })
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
    random_setting_test(5, 20, |rng, setting, rewriter| {
        let input = setting.random_pbes(rng, false);
        let result = one_point_rule_rewrite(&input, rewriter);
        assert!(
            IndexedPbes::new(result.clone()).is_ok(),
            "the one-point rule gives an ill formed PBES:\n{result}"
        );
        assert_eq!(
            solution(&result, setting, rewriter),
            solution(&input, setting, rewriter),
            "the one-point rule changes the solution of\n{input}\ninto\n{result}"
        );
    });
}

/// Simplifying and moving quantifiers inwards keep the solution of the initial instantiation.
/// Nothing is left to simplify or to move afterwards.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_random_quantifier_transformations_keep_the_solution() {
    random_setting_test(5, 20, |rng, setting, rewriter| {
        let input = setting.random_pbes(rng, false);
        let expected = solution(&input, setting, rewriter);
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
                solution(result, setting, rewriter),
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
/// applies and with several threads, also after transforming its quantifiers. Putting the constants of the prepared PBES back
/// gives a PBES with the same solution.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_random_exploration_agrees_with_the_solution() {
    let settings = if cfg!(debug_assertions) { 5 } else { 12 };
    random_test(settings, |rng| {
        let setting = &Setting::new(random_finite_data_specification(rng));
        let mut context = setting.rewriter.create_context();
        let rewriter = &mut BoundRewriter::new(&setting.rewriter, &mut context);
        let shared = InnerDataRewriter::new(RewriterKind::default(), &setting.data_specification).unwrap();
        for _ in 0..2 {
            let mut input = setting.random_pbes(rng, false);
            input.data_specification = setting.data_specification.clone();
            let expected = solution(&input, setting, rewriter);
            let (name, pbes) = match rng.random_range(0..4) {
                0 => ("nothing", input.clone()),
                1 => ("simplify", simplify_pbes(&input)),
                2 => ("quantifiers_inside", quantifiers_inside(&input)),
                _ => ("one_point_rule", one_point_rule_rewrite(&input, rewriter)),
            };
            let prepared = TransformedPbes::new(&pbes, &shared, &keep_counter_examples(EXPLICIT_PBES_PREPROCESSING))
                .expect("the PBES is well formed");
            assert_eq!(
                solution(&prepared.to_pbes(), setting, rewriter),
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

            for transformations in [&[][..], &keep_counter_examples(EXPLICIT_PBES_PREPROCESSING), &random] {
                let timing = Timing::new();
                let bfs = ExplorationStrategy::Bfs;
                for (threads, game) in [
                    (1, explore_pbes(&pbes, &shared, transformations, None, bfs, &timing)),
                    (
                        3,
                        explore_pbes_parallel(&pbes, &shared, transformations, None, 3, false, &timing),
                    ),
                ] {
                    let game = game.unwrap_or_else(|error| panic!("{error}, for\n{pbes}"));
                    let (winning, _) = solve_zielonka(&game, false);
                    assert_eq!(
                        winning[Player::Even.to_index()][*game.initial_vertex()],
                        expected,
                        "with {name}, {transformations:?} and {threads} threads, the game of\n{pbes}\nhas another solution than\n{input}"
                    );
                }
            }
        }
    });
}

/// Writes the connectives and quantifiers of `expr` with negations and implications, which keeps the
/// solution. Every instantiation still occurs under an even number of negations.
fn denormalise<R: Rng>(rng: &mut R, expr: &PbesExpression) -> PbesExpression {
    let not = |expr: PbesExpression| PbesExpression::not(&expr);
    fold_pbes_expr(&expr.copy(), &mut HashMap::new(), |expr, node| match node {
        PbesFold::And(lhs, rhs) => not(PbesExpression::imp(&lhs, &not(rhs))),
        PbesFold::Or(lhs, rhs) if rng.random() => PbesExpression::imp(&not(lhs), &rhs),
        PbesFold::Or(lhs, rhs) => not(PbesExpression::and(&not(lhs), &not(rhs))),
        PbesFold::Forall(variables, body) => not(PbesExpression::exists(&variables.to_vec(), &not(body))),
        PbesFold::Exists(variables, body) => not(PbesExpression::forall(&variables.to_vec(), &not(body))),
        PbesFold::Not(body) => not(body),
        PbesFold::Imp(lhs, rhs) => PbesExpression::imp(&lhs, &rhs),
        PbesFold::True | PbesFold::False | PbesFold::Data(_) | PbesFold::Instantiation(_) => expr.protect(),
    })
}

/// Normalising keeps the solution, and leaves negations of data expressions only.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_random_normalise_keeps_the_solution() {
    random_setting_test(5, 20, |rng, setting, rewriter| {
        let mut input = setting.random_pbes(rng, false);
        let expected = solution(&input, setting, rewriter);
        for equation in &mut input.equations {
            equation.formula = denormalise(rng, &equation.formula);
        }
        assert_eq!(
            solution(&input, setting, rewriter),
            expected,
            "denormalise is wrong for\n{input}"
        );

        let result = normalise_pbes(&input).expect("the PBES is monotone");
        assert_eq!(
            solution(&result, setting, rewriter),
            expected,
            "normalising\n{input}\ngives\n{result}"
        );
        for equation in &result.equations {
            let violated = equation.formula.copy().any(|node| match node.kind() {
                PbesKind::Not(body) => body.as_data().is_none(),
                PbesKind::Imp(..) => true,
                _ => false,
            });
            assert!(!violated, "normalising\n{input}\ngives\n{result}");
        }
    });
}

/// Renaming the variables that shadow another one keeps the solution, and leaves no shadowing.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_random_rename_shadowing_keeps_the_solution() {
    let renamed = Cell::new(0);
    random_setting_test(5, 20, |rng, setting, rewriter| {
        let input = setting.random_pbes(rng, false);
        renamed.set(renamed.get() + usize::from(input.check_no_shadowing().is_err()));

        let result = rename_shadowing_variables(&input);
        assert_eq!(result.check_well_typed(), Ok(()), "for\n{input}");
        assert_eq!(result.check_no_shadowing(), Ok(()), "for\n{input}");
        assert_eq!(
            solution(&result, setting, rewriter),
            solution(&input, setting, rewriter),
            "renaming\n{input}\ngives\n{result}"
        );
    });
    assert!(renamed.get() > 0, "no generated PBES has shadowing");
}

/// Two quantifiers over the same variables put a shared subformula in the same scope, so it is only visited
/// once. The formula is a tree with `2^50` leaves, which cannot be written as text.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_nested_quantifiers_are_visited_once_per_scope() {
    let nested = |name: fn(usize) -> String| {
        let mut pbes = parse("pbes nu X0 = X0; init X0;");
        for level in 0..50 {
            let variables = [DataVariable::with_sort(
                name(level).as_str(),
                SortExpression::bool().copy(),
            )];
            let formula = &pbes.equations[0].formula;
            pbes.equations[0].formula = PbesExpression::and(
                &PbesExpression::forall(&variables, formula),
                &PbesExpression::exists(&variables, formula),
            );
        }
        pbes
    };

    let distinct = nested(|level| format!("b{level}"));
    assert_eq!(distinct.check_well_typed(), Ok(()));
    assert_eq!(distinct.check_no_shadowing(), Ok(()));

    let shadowing = nested(|_| "b".to_string());
    assert!(shadowing.check_no_shadowing().is_err());
    let result = rename_shadowing_variables(&shadowing);
    assert_eq!(result.check_no_shadowing(), Ok(()));
}

/// `X0 = !X0` is not monotone, and `X0 = !X0 => X0` is.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_normalise_rejects_a_negated_instantiation() {
    let system = |formula: &str| parse(&format!("pbes nu X0 = {formula}; init X0;"));

    assert!(normalise_pbes(&system("!X0")).is_err());
    assert!(normalise_pbes(&system("X0 => X0")).is_err());
    let result = normalise_pbes(&system("!X0 => X0")).unwrap();
    assert_eq!(result.equations, system("X0").equations, "both operands are the same");
}

/// Symbolic exploration and solving gives the solution, for every encoding and strategy.
#[test]
#[cfg_attr(miri, ignore)] // oxidd does not work with miri.
fn test_random_symbolic_exploration_agrees_with_the_solution() {
    let settings = if cfg!(debug_assertions) { 5 } else { 12 };
    random_setting_test(settings, 4, |rng, setting, rewriter| {
        let shared = InnerDataRewriter::new(RewriterKind::default(), &setting.data_specification).unwrap();
        // The conversion to SRF can move the guard of a quantifier to another equation, and then the
        // variable is not bounded, which the explorer requires.
        let mut input = iter::repeat_with(|| setting.random_pbes(rng, false))
            .find(|pbes| !quantifies_over_numbers(pbes))
            .expect("the iterator is infinite");
        input.data_specification = setting.data_specification.clone();
        let expected = solution(&input, setting, rewriter);

        let transformed = TransformedPbes::new(&input, &shared, &keep_counter_examples(SYMBOLIC_PBES_PREPROCESSING))
            .expect("the PBES is well formed")
            .to_pbes();
        let srf = pbes_to_srf(&transformed, rng.random()).expect("the PBES is normalised");

        let mut sizes = Vec::new();
        for reset in [false, true] {
            let srf = unify_parameters(&srf, reset).expect("the sorts have values");
            let storage = oxidd::ldd::new_manager(1 << 16, 1 << 14, rng.random_range(1..=2));
            let encoding = SymbolicLpsOptions {
                grouping: [SummandGrouping::None, SummandGrouping::Used, SummandGrouping::Simple]
                    .choose(rng)
                    .expect("there are groupings")
                    .clone(),
                order: if rng.random() {
                    VariableOrder::WES
                } else {
                    VariableOrder::None
                },
            };
            let options = ReachabilityOptions {
                cached: rng.random(),
                strategy: *[
                    merc_symbolic::ExplorationStrategy::BreadthFirst,
                    merc_symbolic::ExplorationStrategy::Chaining,
                    merc_symbolic::ExplorationStrategy::Fixpoint,
                    merc_symbolic::ExplorationStrategy::FixpointChaining,
                    merc_symbolic::ExplorationStrategy::Saturation,
                ]
                .choose(rng)
                .expect("there are strategies"),
                ..Default::default()
            };
            let timing = Timing::new();

            let explorer = || SrfExplorer::new(&srf, &shared).expect("the SRF PBES is supported");
            let result = explore_pbes_symbolic_game(&storage, explorer(), &encoding, &options, true, &timing)
                .unwrap_or_else(|error| panic!("{error}, for\n{input}"));
            let states = explore_pbes_symbolic(&storage, explorer(), &encoding, &options, &timing).unwrap();
            let mut cache = Default::default();
            let size = storage.len_cached(&result.vertices, &mut cache);
            assert_eq!(size, storage.len_cached(&states, &mut cache));
            sizes.push(size);

            let game = ExtendedParityGame::new(result.game, result.initial_vertex, result.sinks);
            let (winner, strategy) = solve_symbolic_zielonka(&game, false).unwrap();
            verify_symbolic_strategy(&game.game, &game.initial_vertex, &strategy)
                .unwrap_or_else(|error| panic!("{error}, for\n{input}"));
            assert_eq!(
                winner == Player::Even,
                expected,
                "with reset = {reset}, {encoding:?} and {options:?}, the game of\n{input}\nhas another solution"
            );
        }
        let [SatCount::Exact(unchanged), SatCount::Exact(reset)] = sizes[..] else {
            panic!("the game is small, but has {sizes:?} vertices");
        };
        assert!(reset <= unchanged, "resetting gives {sizes:?} vertices for\n{input}");
    });
}

/// Both quantifiers become a quantifier over one variable, and with the conjunct or disjunct that
/// fixes `b` as well, none is left.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_one_point_rule_eliminates_variables() {
    let setting = Setting::new(UntypedDataSpecification::default());
    let mut context = setting.rewriter.create_context();
    let mut rewriter = BoundRewriter::new(&setting.rewriter, &mut context);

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
    let setting = Setting::new(UntypedDataSpecification::default());
    let mut context = setting.rewriter.create_context();
    let mut rewriter = BoundRewriter::new(&setting.rewriter, &mut context);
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
    random_setting_test(5, 10, |rng, setting, rewriter| {
        let input = setting.random_pbes(rng, true);
        let expected = solution(&input, setting, rewriter);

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
                assert_eq!(solution(&result, setting, rewriter), expected, "{context}");

                let mut total = srf;
                total.make_total();
                for equation in total.equations() {
                    let applicable = equation.summands().iter().any(|summand| {
                        summand.parameters().is_empty() && matches!(summand.condition().kind(), PbesKind::True)
                    });
                    assert!(applicable, "not total: {context}");
                }
                assert_eq!(
                    solution(&total.to_pbes(), setting, rewriter),
                    expected,
                    "total: {context}"
                );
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

    let setting = Setting::new(UntypedDataSpecification::default());
    let mut context = setting.rewriter.create_context();
    let mut rewriter = BoundRewriter::new(&setting.rewriter, &mut context);
    let (result, eliminated) = eliminate_constants(input.clone(), &mut rewriter);
    assert_eq!(eliminated, 0);
    assert!(!solution(&input, &setting, &mut rewriter));
    assert!(!solution(&result, &setting, &mut rewriter));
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
    assert_eq!(removed[1], [boolean("d")]);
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

    let setting = Setting::new(UntypedDataSpecification::default());
    let mut context = setting.rewriter.create_context();
    let mut rewriter = BoundRewriter::new(&setting.rewriter, &mut context);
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
    random_setting_test(5, 4, |rng, setting, rewriter| {
        let original = setting.random_untyped_pbes(rng, false);
        let mut input = original.clone();
        let bool = || SortExpressionKind::Simple(Sort::Bool).into();
        input.global_variables = vec![IdDecl::new("g".to_string(), bool(), Span::default())];
        // Not one of [NAMES], so no quantifier binds it.
        let unread = IdDecl::new("unread".to_string(), bool(), Span::default());
        input.equations[0].variable.parameters.push(unread);
        for equation in &mut input.equations {
            equation.formula.transform(|node| {
                if let PbesExprKind::PropVarInst(instantiation) = &mut node.node
                    && instantiation.identifier.node == "X0"
                {
                    instantiation.arguments.push(DataExpr::id("g"));
                }
            });
        }
        input.init.arguments.push(DataExpr::id("g"));

        let expected = solution(&lower(original), setting, rewriter);
        let input = lower(input);

        for value in [false, true] {
            let mut system = IndexedPbes::new(input.clone()).expect("The PBES is well formed");
            instantiate_global_variables(&mut system, |_| Some(DataExpression::bool_literal(value)))
                .expect("Bool has a value");
            assert!(system.global_variables().is_empty());

            let result = system.into_pbes();
            assert_eq!(
                solution(&result, setting, rewriter),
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
    let (b, c, d) = (boolean("b"), boolean("c"), boolean("d"));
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

    assert_eq!(remove_unused_global_variables(&mut system), [boolean("b")]);
    let assignments = instantiate_global_variables(&mut system, |_| Some(DataExpression::bool_literal(false)))
        .expect("Bool has a value");
    assert_eq!(assignments.variables(), [boolean("a")]);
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
    let b = boolean("b");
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
    let well_formed = parse("pbes nu X0(a: Bool) = X0(true); nu X1(a: Bool) = X1(true); nu X2 = X2; init X0(true);");
    type Change = fn(&mut Pbes);
    let error = |change: Change| {
        let mut input = well_formed.clone();
        change(&mut input);
        let error = IndexedPbes::new(input).err()?.to_string();
        // A backtrace can follow the message.
        error.lines().next().map(str::to_string)
    };

    let cases: [(Change, Option<&str>); 5] = [
        (|_| {}, None),
        (
            |input| {
                input.equations[0].formula = input.equations[1].formula.clone();
                input.equations.remove(1);
            },
            Some("The propositional variable X1 has no equation"),
        ),
        (
            |input| input.equations[2].variable = PropositionalVariable::new("X0", &[]),
            Some("The propositional variable X0 has two equations"),
        ),
        (
            |input| input.equations[1].variable = PropositionalVariable::new("X1", &[]),
            Some("The propositional variable X1 has 0 parameters, but is instantiated with 1 arguments"),
        ),
        (
            |input| input.initial_state = PropositionalVariableInstantiation::new("X0", &[]),
            Some("The propositional variable X0 has 1 parameters, but is instantiated with 0 arguments"),
        ),
    ];
    for (change, expected) in cases {
        assert_eq!(error(change).as_deref(), expected);
    }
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

/// The targets of the summands of `X` before and after simplification. A conjunct whose guard is true
/// and a disjunct whose guard is false are dropped. When none is left, or when a summand decides the
/// equation, the only summand goes to the equation of `true` or `false`.
#[test_case("(val(false) && Y) || (val(true) && Z)", &["Y", "Z"], &["Z"] ; "dead disjunct")]
#[test_case("(val(true) || Y) && (val(false) || Z)", &["Y", "Z"], &["Z"] ; "vacuous conjunct")]
#[test_case("(val(true) && Y) || ((val(b) && Z) || val(true))", &["Y", "Z", "X_true0"], &["X_true0"] ; "true disjunct")]
#[test_case("(val(false) || Y) && ((val(b) || Z) && val(false))", &["Y", "Z", "X_false0"], &["X_false0"] ; "false conjunct")]
#[test_case("(val(false) && Y) || (val(false) && Z)", &["Y", "Z"], &["X_false0"] ; "all disjuncts dead")]
#[test_case("(val(true) || Y) && (val(true) || Z)", &["Y", "Z"], &["X_true0"] ; "all conjuncts vacuous")]
#[test_case("(val(b) || Y) && (val(!b) || Z)", &["Y", "Z"], &["Y", "Z"] ; "undecided conjuncts")]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_simplify_srf_pbes(formula: &str, expected: &[&str], simplified: &[&str]) {
    let input = parse(&format!(
        "glob b: Bool; pbes nu X = {formula}; nu Y = Y; nu Z = Z; init X;"
    ));
    let targets = |srf: &SrfPbes| -> Vec<String> {
        let x = srf.equations().next().expect("X is the first equation");
        x.summands()
            .iter()
            .map(|summand| summand.variable().name().value().to_string())
            .collect()
    };
    let pre_srf = pbes_to_pre_srf(&input, false).unwrap();
    assert_eq!(targets(&pre_srf), expected);
    assert_eq!(targets(&simplify_srf_pbes(&pre_srf)), simplified);
}

/// `e(n+1) = e(n) && e(n)` is linear in size as a term graph, so splitting it must be too.
#[test]
fn test_split_shared_conjunction() {
    let x: PbesExpression = PropositionalVariableInstantiation::new("X", &[]).into();
    let mut expression = x.clone();
    for _ in 0..128 {
        expression = PbesExpression::and(&expression, &expression);
    }

    let operands: Vec<PbesExpression> = split_and(&expression.copy()).iter().map(|e| e.protect()).collect();
    assert_eq!(operands, [x]);
}

/// The operands are returned left to right, once each, and only the given connective is split.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_split_and_or() {
    for (formula, conjuncts, disjuncts) in [
        (
            "(X && (Y || Z)) && (X && Z)",
            vec!["X", "Y || Z", "Z"],
            vec!["(X && (Y || Z)) && (X && Z)"],
        ),
        ("Y || Z", vec!["Y || Z"], vec!["Y", "Z"]),
    ] {
        let input = parse(&format!("pbes nu X = {formula}; nu Y = Y; nu Z = Z; init X;"));
        let formula = input.equations[0].formula.copy();
        let text = |operands: Vec<PbesExpressionRef<'_>>| -> Vec<String> {
            operands.iter().map(|operand| operand.to_string()).collect()
        };
        assert_eq!(text(split_and(&formula)), conjuncts);
        assert_eq!(text(split_or(&formula)), disjuncts);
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

/// The parameters of all equations are the same, no variable has the name of one, and the solution of the
/// initial instantiation is unchanged. The generated equations share names of parameters, also with
/// different sorts, and their quantifiers bind names of parameters of other equations.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_random_unified_parameters_keep_the_solution() {
    random_setting_test(5, 10, |rng, setting, rewriter| {
        let input = setting.random_pbes(rng, true);
        let expected = solution(&input, setting, rewriter);

        for (merge, pre) in iproduct!([false, true], [false, true]) {
            let srf = if pre {
                pbes_to_pre_srf(&input, merge)
            } else {
                pbes_to_srf(&input, merge)
            }
            .expect("the PBES is normalised and well typed");

            for reset in [false, true] {
                let unified = unify_parameters(&srf, reset).expect("the sorts have values");
                let result = unified.to_pbes();
                let context = format!("pre-SRF = {pre}, merge = {merge}, reset = {reset}:\n{input}\ngives\n{result}");

                let parameters = unified.true_equation().variable().parameters().to_vec();
                for equation in unified.equations() {
                    assert_eq!(equation.variable().parameters().to_vec(), parameters, "{context}");
                }
                result
                    .check_well_typed()
                    .unwrap_or_else(|error| panic!("{error}: {context}"));
                result
                    .check_no_shadowing()
                    .unwrap_or_else(|error| panic!("{error}: {context}"));
                assert_eq!(solution(&result, setting, rewriter), expected, "{context}");
            }
        }
    });
}

/// The summand of `X` binds `m`, which is a parameter of `Y` only. The added argument of `Z` for `m` is
/// the parameter, not this variable. The `n` of `Z` has another sort than that of `X`, so it is another
/// parameter.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri.
fn test_unified_parameters_are_not_captured() {
    let input = parse(
        "
        pbes nu X(n: Nat) = exists m: Nat . val(m < n) && Z(m < 1);
             nu Y(m: Nat) = Y(m);
             nu Z(n: Bool) = Y(1);
        init X(2);
        ",
    );
    let srf = pbes_to_srf(&input, true).unwrap();
    let summands = |reset: bool| -> Vec<String> {
        let unified = unify_parameters(&srf, reset).unwrap();
        assert_eq!(unified.initial_state().to_string(), "X(2, 0, false)");
        let equations = unified.equations().take(3);
        let summands: Vec<_> = equations
            .map(|equation| {
                let summand = &equation.summands()[0];
                let names: Vec<_> = summand.parameters().iter().map(|variable| variable.name()).collect();
                format!("{names:?} {} {}", summand.condition(), summand.variable())
            })
            .collect();
        summands
    };
    assert_eq!(
        summands(false),
        [
            r#"["m_0"] val(m_0 < n) Z(n, m, m_0 < 1)"#,
            "[] true Y(n, m, n0)",
            "[] true Y(n, 1, n0)",
        ]
    );
    assert_eq!(
        summands(true),
        [
            r#"["m_0"] val(m_0 < n) Z(0, 0, m_0 < 1)"#,
            "[] true Y(0, m, false)",
            "[] true Y(0, 1, false)",
        ]
    );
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
    let Some(mcrl2) = mcrl2_path() else {
        return;
    };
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
    let Some(mcrl2) = mcrl2_path() else {
        return;
    };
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
    let Some(mcrl2) = mcrl2_path() else {
        return;
    };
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
