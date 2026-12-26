use rand::Rng;
use rand::RngExt;
use rand::seq::IndexedRandom;

use merc_utilities::Span;

use super::random_data_expression::declare;
use super::random_pbes::random_fixed_point;
use super::random_pbes::random_instantiation;
use super::random_scope::random_finite_sort;
use super::random_scope::random_global_variables;
use super::random_scope::random_parameters;
use super::random_scope::unused_name;
use crate::Bound;
use crate::Condition;
use crate::Eq;
use crate::IdDecl;
use crate::PresEquation;
use crate::PresExpr;
use crate::PresExprBinaryOp;
use crate::PresExprKind;
use crate::PropVarDecl;
use crate::Sort;
use crate::SortExpressionKind;
use crate::UntypedDataSpecification;
use crate::UntypedPres;
use crate::random_data_specification;
use crate::random_value_expression;

/// The names of the bound variables, which are not names of parameters.
const BOUND_VARIABLES: &[&str] = &["t", "u", "v", "w"];

/// A random PRES over a [random_data_specification] with the given `sort_count` and `max_sort_depth`.
/// The predicate variables have parameters of sort `Bool`, `Int` and `Real`, and a parameter of a
/// declared sort if there is one.
///
/// The sum of `atom_count` and `propvar_count` determines the size of the formulas, and their ratio
/// how often a leaf is a predicate variable rather than a `val(...)`. The formulas have the binders
/// `inf` and `sup` if `use_bounds` is set, over finite sorts or all integers.
///
/// # Postconditions
///
/// It type checks. It need not be monotone.
///
/// # Panics
///
/// If `equation_count` is zero.
pub fn random_pres<R: Rng>(
    rng: &mut R,
    sort_count: usize,
    max_sort_depth: usize,
    equation_count: usize,
    atom_count: usize,
    propvar_count: usize,
    use_bounds: bool,
) -> UntypedPres {
    let data_specification = random_data_specification(rng, sort_count, max_sort_depth);
    let global_variables = random_global_variables(rng, &data_specification);
    let pool = [("b", Sort::Bool), ("m", Sort::Int), ("n", Sort::Int), ("x", Sort::Real)];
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
        use_bounds,
        instantiation_probability: propvar_count as f64 / size as f64,
    };
    let equations = variables
        .iter()
        .map(|variable| {
            let scope = [global_variables.as_slice(), &variable.parameters].concat();
            PresEquation {
                operator: random_fixed_point(rng),
                variable: variable.clone(),
                formula: generator.formula(rng, size.ilog2() as usize + 1, &scope),
                span: Span::default(),
            }
        })
        .collect();
    let init = random_instantiation(rng, &data_specification, &variables[0], &global_variables);

    UntypedPres {
        global_variables,
        equations,
        init,
        data_specification,
    }
}

struct Generator<'a> {
    data: &'a UntypedDataSpecification,
    /// The predicate variables.
    variables: &'a [PropVarDecl],
    use_bounds: bool,
    /// The probability that a leaf is a predicate variable instantiation rather than a `val(...)`.
    instantiation_probability: f64,
}

impl Generator<'_> {
    fn leaf<R: Rng>(&self, rng: &mut R, scope: &[IdDecl]) -> PresExpr {
        if rng.random_bool(self.instantiation_probability) {
            let variable = self.variables.choose(rng).expect("this is a right-hand side");
            return PresExprKind::PropVarInst(random_instantiation(rng, self.data, variable, scope)).into();
        }
        let sort = *[Sort::Int, Sort::Real].choose(rng).expect("there are sorts");
        let value = random_value_expression(rng, self.data, &SortExpressionKind::Simple(sort).into(), scope, 2);
        PresExprKind::DataValExpr(value).into()
    }

    /// A random formula over the variables in `scope` that nests at most `depth` operators.
    fn formula<R: Rng>(&self, rng: &mut R, depth: usize, scope: &[IdDecl]) -> PresExpr {
        if depth == 0 {
            return self.leaf(rng, scope);
        }
        let operand = |rng: &mut R| Box::new(self.formula(rng, depth - 1, scope));
        // Without bounds, the last operator is not chosen.
        match rng.random_range(0..if self.use_bounds { 8 } else { 7 }) {
            0 => PresExprKind::Negation(operand(rng)),
            operator @ 1..=4 => PresExprKind::Binary {
                op: match operator {
                    1 => PresExprBinaryOp::Conjunction,
                    2 => PresExprBinaryOp::Disjunction,
                    3 => PresExprBinaryOp::Implies,
                    _ => PresExprBinaryOp::Add,
                },
                lhs: operand(rng),
                rhs: operand(rng),
            },
            5 => PresExprKind::Equal {
                eq: if rng.random_bool(0.5) { Eq::EqInf } else { Eq::EqnInf },
                body: operand(rng),
            },
            6 => PresExprKind::Condition {
                condition: if rng.random_bool(0.5) {
                    Condition::Condsm
                } else {
                    Condition::Condeq
                },
                lhs: operand(rng),
                then: operand(rng),
                else_: operand(rng),
            },
            _ => {
                let Some(name) = unused_name(BOUND_VARIABLES, scope) else {
                    return self.leaf(rng, scope);
                };
                let sort = if rng.random_bool(0.5) {
                    SortExpressionKind::Simple(Sort::Int).into()
                } else {
                    random_finite_sort(rng, self.data)
                };
                let variable = declare(name, sort);
                let scope = [scope, std::slice::from_ref(&variable)].concat();
                PresExprKind::Bound {
                    op: if rng.random_bool(0.5) { Bound::Inf } else { Bound::Sup },
                    variables: vec![variable],
                    expr: Box::new(self.formula(rng, depth - 1, &scope)),
                }
            }
        }
        .into()
    }
}
