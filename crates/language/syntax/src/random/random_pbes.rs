use rand::Rng;
use rand::RngExt;
use rand::seq::IndexedRandom;

use super::random_data_expression::declare;
use super::random_scope::random_finite_sort;
use super::random_scope::random_global_variables;
use super::random_scope::random_parameters;
use super::random_scope::unused_name;
use crate::DataExpr;
use crate::DataExprBinaryOp;
use crate::FixedPointOperator;
use crate::IdDecl;
use crate::PbesEquation;
use crate::PbesExpr;
use crate::PbesExprBinaryOp;
use crate::PbesExprKind;
use crate::PropVarDecl;
use crate::PropVarInst;
use crate::Quantifier;
use crate::Sort;
use crate::SortExpressionKind;
use crate::UntypedDataSpecification;
use crate::UntypedPbes;
use crate::random_data_specification;
use crate::random_value_expression;

/// The names of the quantified variables, which are not names of parameters.
const QUANTIFIED_VARIABLES: &[&str] = &["t", "u", "v", "w"];

/// A random PBES over a [random_data_specification] with the given `sort_count` and `max_sort_depth`.
/// The predicate variables have Boolean parameters, natural numbers if `use_integers` is set, and a
/// parameter of a declared sort if there is one.
///
/// The sum of `atom_count` and `propvar_count` determines the size of the formulas, and their ratio
/// how often a leaf is a predicate variable rather than a `val(...)`. The formulas have quantifiers
/// if `use_quantifiers` is set, over finite sorts, or natural numbers with a bound of three.
///
/// # Postconditions
///
/// - It type checks, and is monotone: every predicate variable is below an even number of negations
///   and left-hand sides of implications.
/// - If `sort_count` is zero and `use_integers` is false, all parameters are Booleans and there are no
///   global variables.
///
/// # Panics
///
/// If `equation_count` is zero.
#[allow(clippy::too_many_arguments)] // each parameter tunes an independent generator knob
pub fn random_pbes<R: Rng>(
    rng: &mut R,
    sort_count: usize,
    max_sort_depth: usize,
    equation_count: usize,
    atom_count: usize,
    propvar_count: usize,
    use_quantifiers: bool,
    use_integers: bool,
) -> UntypedPbes {
    let data_specification = random_data_specification(rng, sort_count, max_sort_depth);
    let global_variables = random_global_variables(rng, &data_specification);
    let mut pool = vec![("b", Sort::Bool), ("c", Sort::Bool)];
    if use_integers {
        pool.extend([("m", Sort::Nat), ("n", Sort::Nat)]);
    }
    let variables: Vec<PropVarDecl> = (0..equation_count)
        .map(|index| {
            let parameters = random_parameters(rng, &data_specification, &pool, &format!("rich{index}"));
            PropVarDecl::new(format!("X{index}"), parameters)
        })
        .collect();

    let size = (atom_count + propvar_count).max(1);
    let generator = Generator {
        data: &data_specification,
        variables: &variables,
        use_quantifiers,
        use_integers,
        instantiation_probability: propvar_count as f64 / size as f64,
    };
    let equations = variables
        .iter()
        .map(|variable| {
            let scope = [global_variables.as_slice(), &variable.parameters].concat();
            let formula = generator.formula(rng, size.ilog2() as usize + 1, &scope, false);
            PbesEquation::new(random_fixed_point(rng), variable.clone(), formula)
        })
        .collect();
    let init = random_instantiation(rng, &data_specification, &variables[0], &global_variables);

    UntypedPbes {
        global_variables,
        equations,
        init,
        data_specification,
    }
}

pub(super) fn random_fixed_point<R: Rng>(rng: &mut R) -> FixedPointOperator {
    if rng.random_bool(0.5) {
        FixedPointOperator::Least
    } else {
        FixedPointOperator::Greatest
    }
}

/// An instantiation of `variable` with random arguments over the variables in `scope`.
pub(super) fn random_instantiation<R: Rng>(
    rng: &mut R,
    data: &UntypedDataSpecification,
    variable: &PropVarDecl,
    scope: &[IdDecl],
) -> PropVarInst {
    let arguments = variable
        .parameters
        .iter()
        .map(|parameter| random_value_expression(rng, data, &parameter.sort, scope, 2))
        .collect();
    PropVarInst::new(variable.identifier.to_string(), arguments)
}

fn binary(op: PbesExprBinaryOp, lhs: PbesExpr, rhs: PbesExpr) -> PbesExpr {
    PbesExprKind::Binary {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
    .into()
}

struct Generator<'a> {
    data: &'a UntypedDataSpecification,
    /// The predicate variables.
    variables: &'a [PropVarDecl],
    use_quantifiers: bool,
    use_integers: bool,
    /// The probability that a leaf is a predicate variable instantiation rather than a `val(...)`.
    instantiation_probability: f64,
}

impl Generator<'_> {
    fn leaf<R: Rng>(&self, rng: &mut R, scope: &[IdDecl], negated: bool) -> PbesExpr {
        if !rng.random_bool(self.instantiation_probability) {
            let sort = SortExpressionKind::Simple(Sort::Bool).into();
            return PbesExprKind::DataValExpr(random_value_expression(rng, self.data, &sort, scope, 2)).into();
        }
        let variable = self.variables.choose(rng).expect("this is a right-hand side");
        let instantiation = PbesExprKind::PropVarInst(random_instantiation(rng, self.data, variable, scope)).into();
        if negated {
            PbesExprKind::Negation(Box::new(instantiation)).into()
        } else {
            instantiation
        }
    }

    /// A random formula over the variables in `scope` that nests at most `depth` operators, not
    /// counting the negation of a leaf. It occurs below an odd number of negations if it is `negated`.
    fn formula<R: Rng>(&self, rng: &mut R, depth: usize, scope: &[IdDecl], negated: bool) -> PbesExpr {
        if depth == 0 {
            return self.leaf(rng, scope, negated);
        }
        // Without quantifiers, the last operator is not chosen.
        match rng.random_range(0..if self.use_quantifiers { 5 } else { 4 }) {
            0 => PbesExprKind::Negation(Box::new(self.formula(rng, depth - 1, scope, !negated))).into(),
            1 => binary(
                PbesExprBinaryOp::Conjunction,
                self.formula(rng, depth - 1, scope, negated),
                self.formula(rng, depth - 1, scope, negated),
            ),
            2 => binary(
                PbesExprBinaryOp::Disjunction,
                self.formula(rng, depth - 1, scope, negated),
                self.formula(rng, depth - 1, scope, negated),
            ),
            3 => binary(
                PbesExprBinaryOp::Implies,
                self.formula(rng, depth - 1, scope, !negated),
                self.formula(rng, depth - 1, scope, negated),
            ),
            _ => self.quantifier(rng, depth - 1, scope, negated),
        }
    }

    fn quantifier<R: Rng>(&self, rng: &mut R, depth: usize, scope: &[IdDecl], negated: bool) -> PbesExpr {
        let Some(name) = unused_name(QUANTIFIED_VARIABLES, scope) else {
            return self.leaf(rng, scope, negated);
        };
        let is_number = self.use_integers && rng.random_bool(0.5);
        let sort = if is_number {
            SortExpressionKind::Simple(Sort::Nat).into()
        } else {
            random_finite_sort(rng, self.data)
        };
        let variable = declare(name, sort);
        let scope = [scope, std::slice::from_ref(&variable)].concat();
        let mut body = self.formula(rng, depth, &scope, negated);

        let quantifier = *[Quantifier::Forall, Quantifier::Exists]
            .choose(rng)
            .expect("there are quantifiers");
        if is_number {
            // `forall n. n < 3 => body` or `exists n. n < 3 && body`.
            let bound = DataExpr::binary(DataExprBinaryOp::LessThan, DataExpr::id(name), DataExpr::number(3));
            let op = match quantifier {
                Quantifier::Forall => PbesExprBinaryOp::Implies,
                Quantifier::Exists => PbesExprBinaryOp::Conjunction,
            };
            body = binary(op, PbesExprKind::DataValExpr(bound).into(), body);
        }
        PbesExprKind::Quantifier {
            quantifier,
            variables: vec![variable],
            body: Box::new(body),
        }
        .into()
    }
}
