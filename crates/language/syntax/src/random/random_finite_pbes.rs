use rand::Rng;
use rand::RngExt;
use rand::seq::IndexedRandom;
use rand::seq::SliceRandom;

use super::random_data_expression::declare;
use super::random_pbes::random_fixed_point;
use super::random_scope::BOUND;
use super::random_scope::random_bounded_sort;
use super::random_scope::random_bounded_value;
use crate::DataExpr;
use crate::DataExprBinaryOp;
use crate::DataExprUnaryOp;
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
use crate::random_value_expression;

/// The shape of the PBESs that [random_finite_pbes] generates.
#[derive(Clone, Copy, Debug)]
pub struct FinitePbesConfig<'a> {
    /// The names of the variables. They are both parameters and quantified variables, so
    /// that a quantifier can shadow a parameter.
    pub variables: &'a [&'a str],
    /// The names of the equations. A PBES has between one and `equations.len()` equations, named
    /// by a prefix of `equations`.
    pub equations: &'a [&'a str],
    /// The number of connectives and quantifiers that a formula nests at most.
    pub depth: usize,
    /// Whether the formulas have no `!` and `=>` outside of data expressions, and no quantifier
    /// that binds a variable that is already in scope.
    pub normalised: bool,
}

/// A random PBES over `data` with finitely many reachable instantiations and quantifiers over finitely
/// many values, so that a small solver can compute its solution.
///
/// # Preconditions
///
/// `data` is a specification of
/// [random_finite_data_specification](crate::random_finite_data_specification) or empty, and declares no
/// name of `config`.
///
/// # Postconditions
///
/// - It type checks, and has no global variables.
/// - Every equation has at most two parameters, which are distinct names of `config.variables`; many
///   equations have none. A parameter has sort `Bool`, `Nat`, or a structured sort of `data`, and a
///   parameter of sort `Nat` is less than three in every reachable instantiation.
/// - A quantified variable has one of these sorts too. The body of a quantifier over `Nat` has the same
///   value for every number from three on.
/// - No instantiation occurs under a `!` or on the left of a `=>`, so the PBES is monotone.
/// - The initial instantiation of the first equation has closed arguments.
/// - If `config.normalised`, the formulas are normalised as [FinitePbesConfig::normalised] describes.
///
/// # Panics
///
/// If `config.equations` is empty or `config.variables` has fewer than two names.
pub fn random_finite_pbes<R: Rng>(
    rng: &mut R,
    data: &UntypedDataSpecification,
    config: &FinitePbesConfig,
) -> UntypedPbes {
    assert!(!config.equations.is_empty(), "there is at least one equation name");
    assert!(config.variables.len() >= 2, "there are at least two variable names");

    let count = rng.random_range(1..=config.equations.len());
    // Equations without parameters are common, since constant elimination has to propagate
    // through them as well.
    let variables: Vec<PropVarDecl> = config.equations[..count]
        .iter()
        .map(|name| {
            let mut names = config.variables.to_vec();
            names.shuffle(rng);
            names.truncate(rng.random_range(0..=2));
            let parameters = names
                .into_iter()
                .map(|name| declare(name, random_bounded_sort(rng, data)))
                .collect();
            PropVarDecl::new(name.to_string(), parameters)
        })
        .collect();

    let generator = Generator {
        data,
        config,
        variables: &variables,
    };
    let equations = variables
        .iter()
        .map(|variable| {
            let formula = generator.formula(rng, &variable.parameters, config.depth);
            PbesEquation::new(random_fixed_point(rng), variable.clone(), formula)
        })
        .collect();

    let initial = variables[0]
        .parameters
        .iter()
        .map(|parameter| random_bounded_value(rng, data, &parameter.sort, &[], 0))
        .collect();
    UntypedPbes {
        data_specification: data.clone(),
        global_variables: Vec::new(),
        equations,
        init: PropVarInst::new(config.equations[0].to_string(), initial),
    }
}

/// The state of [random_finite_pbes] that is the same for every formula.
struct Generator<'a> {
    data: &'a UntypedDataSpecification,
    config: &'a FinitePbesConfig<'a>,
    /// The declarations of the equations.
    variables: &'a [PropVarDecl],
}

fn binary(op: PbesExprBinaryOp, lhs: PbesExpr, rhs: PbesExpr) -> PbesExpr {
    PbesExprKind::Binary {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
    .into()
}

impl Generator<'_> {
    /// `val(data)` for a random data expression over the variables in `scope`.
    fn value<R: Rng>(&self, rng: &mut R, scope: &[IdDecl]) -> PbesExpr {
        let sort = SortExpressionKind::Simple(Sort::Bool).into();
        PbesExprKind::DataValExpr(random_value_expression(rng, self.data, &sort, scope, 2)).into()
    }

    /// A random argument for `parameter`: often a constant, or the variable of the same name, so that
    /// parameters are constant or only feed themselves.
    fn argument<R: Rng>(&self, rng: &mut R, parameter: &IdDecl, scope: &[IdDecl]) -> DataExpr {
        match rng.random_range(0..5) {
            0 | 1 => random_bounded_value(rng, self.data, &parameter.sort, &[], 0),
            // Quantified variables of sort `Nat` are only used below a bound, so they are small as well.
            2 if scope.contains(parameter) => DataExpr::id(parameter.identifier.as_str()),
            _ => random_bounded_value(rng, self.data, &parameter.sort, scope, 2),
        }
    }

    /// A random formula over the variables in `scope`, whose instantiations do not occur under a
    /// negation.
    fn formula<R: Rng>(&self, rng: &mut R, scope: &[IdDecl], depth: usize) -> PbesExpr {
        let normalised = self.config.normalised;
        if depth == 0 || rng.random_bool(0.2) {
            return match rng.random_range(0..5) {
                0 => self.value(rng, scope),
                1 if !normalised => PbesExprKind::Negation(Box::new(self.value(rng, scope))).into(),
                1 => self.value(rng, scope),
                _ => {
                    let target = self.variables.choose(rng).expect("there is an equation");
                    let arguments = target
                        .parameters
                        .iter()
                        .map(|parameter| self.argument(rng, parameter, scope))
                        .collect();
                    PbesExprKind::PropVarInst(PropVarInst::new(target.identifier.to_string(), arguments)).into()
                }
            };
        }

        match rng.random_range(0..8) {
            0 => {
                let lhs = self.value(rng, scope);
                let rhs = self.formula(rng, scope, depth - 1);
                binary(PbesExprBinaryOp::Conjunction, lhs, rhs)
            }
            1 => {
                let lhs = self.formula(rng, scope, depth - 1);
                let rhs = self.value(rng, scope);
                binary(PbesExprBinaryOp::Disjunction, lhs, rhs)
            }
            2 if !normalised => {
                let lhs = self.value(rng, scope);
                let rhs = self.formula(rng, scope, depth - 1);
                binary(PbesExprBinaryOp::Implies, lhs, rhs)
            }
            2 | 3 => {
                let lhs = self.formula(rng, scope, depth - 1);
                let rhs = self.formula(rng, scope, depth - 1);
                binary(PbesExprBinaryOp::Conjunction, lhs, rhs)
            }
            4 => {
                let lhs = self.formula(rng, scope, depth - 1);
                let rhs = self.formula(rng, scope, depth - 1);
                binary(PbesExprBinaryOp::Disjunction, lhs, rhs)
            }
            5 => {
                // A shared subformula, under different guards. Lowering shares it again.
                let shared = self.formula(rng, scope, depth - 1);
                let guarded = binary(PbesExprBinaryOp::Conjunction, self.value(rng, scope), shared.clone());
                binary(PbesExprBinaryOp::Disjunction, guarded, shared)
            }
            _ => {
                let candidates: Vec<&str> = self
                    .config
                    .variables
                    .iter()
                    .copied()
                    .filter(|name| !normalised || !scope.iter().any(|variable| variable.identifier.node == **name))
                    .collect();
                let Some(&name) = candidates.choose(rng) else {
                    return self.value(rng, scope);
                };
                let variable = declare(name, random_bounded_sort(rng, self.data));
                // Only the innermost variable with this name is in scope.
                let mut inner = scope.to_vec();
                inner.retain(|outer| outer.identifier != variable.identifier);
                inner.push(variable.clone());
                let mut body = self.formula(rng, &inner, depth - 1);

                let quantifier = *[Quantifier::Forall, Quantifier::Exists]
                    .choose(rng)
                    .expect("there are quantifiers");
                if variable.sort.node == SortExpressionKind::Simple(Sort::Nat) {
                    body = self.bounded(quantifier, name, body);
                }
                PbesExprKind::Quantifier {
                    quantifier,
                    variables: vec![variable],
                    body: Box::new(body),
                }
                .into()
            }
        }
    }

    /// `n < 3 && body` for an existential quantifier over `n`, and `n < 3 => body` for a universal one.
    fn bounded(&self, quantifier: Quantifier, name: &str, body: PbesExpr) -> PbesExpr {
        let is_small = DataExpr::binary(DataExprBinaryOp::LessThan, DataExpr::id(name), DataExpr::number(BOUND));
        let value = |expression| PbesExprKind::DataValExpr(expression).into();
        match quantifier {
            Quantifier::Exists => binary(PbesExprBinaryOp::Conjunction, value(is_small), body),
            Quantifier::Forall if self.config.normalised => {
                let is_large = DataExpr::unary(DataExprUnaryOp::Negation, is_small);
                binary(PbesExprBinaryOp::Disjunction, value(is_large), body)
            }
            Quantifier::Forall => binary(PbesExprBinaryOp::Implies, value(is_small), body),
        }
    }
}
