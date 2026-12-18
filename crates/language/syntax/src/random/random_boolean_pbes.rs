use rand::Rng;
use rand::RngExt;
use rand::seq::IndexedRandom;
use rand::seq::SliceRandom;

use merc_utilities::Span;

use crate::DataExpr;
use crate::DataExprBinaryOp;
use crate::DataExprKind;
use crate::DataExprUnaryOp;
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
use crate::UntypedPbes;

/// The shape of the PBESs that [random_boolean_pbes] generates.
#[derive(Clone, Copy, Debug)]
pub struct BooleanPbesConfig<'a> {
    /// The names of the Boolean variables. They are both parameters and quantified variables, so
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

/// A random PBES without a data specification, whose parameters and quantified variables are
/// Booleans named by `config.variables`, so that a small solver can enumerate its valuations.
///
/// # Postconditions
///
/// - it type checks against the empty data specification;
/// - every equation has at most two parameters, which are distinct names of `config.variables`;
///   many equations have none;
/// - no instantiation occurs under a `!` or on the left of a `=>`, so the PBES is monotone;
/// - the initial instantiation of the first equation has the literals `true` and `false` as
///   arguments;
/// - if `config.normalised`, the formulas are normalised as [BooleanPbesConfig::normalised]
///   describes.
///
/// # Panics
///
/// If `config.equations` is empty or `config.variables` has fewer than two names.
pub fn random_boolean_pbes<R: Rng>(rng: &mut R, config: &BooleanPbesConfig) -> UntypedPbes {
    assert!(!config.equations.is_empty(), "there is at least one equation name");
    assert!(config.variables.len() >= 2, "there are at least two variable names");

    let count = rng.random_range(1..=config.equations.len());
    // Equations without parameters are common, since constant elimination has to propagate
    // through them as well.
    let parameters: Vec<Vec<usize>> = (0..count)
        .map(|_| {
            let mut names: Vec<usize> = (0..config.variables.len()).collect();
            names.shuffle(rng);
            names.truncate(rng.random_range(0..=2));
            names
        })
        .collect();

    let generator = Generator {
        config,
        parameters: &parameters,
    };
    let equations = (0..count)
        .map(|index| {
            let mut scope = parameters[index].clone();
            let formula = generator.formula(rng, &mut scope, config.depth);
            let operator = if rng.random_bool(0.5) {
                FixedPointOperator::Greatest
            } else {
                FixedPointOperator::Least
            };
            let declarations = parameters[index]
                .iter()
                .map(|variable| generator.declaration(*variable))
                .collect();
            PbesEquation::new(
                operator,
                PropVarDecl::new(config.equations[index].to_string(), declarations),
                formula,
            )
        })
        .collect();

    let initial = parameters[0]
        .iter()
        .map(|_| DataExprKind::Bool(rng.random_bool(0.5)).into())
        .collect();
    UntypedPbes {
        data_specification: Default::default(),
        global_variables: Vec::new(),
        equations,
        init: PropVarInst::new(config.equations[0].to_string(), initial),
    }
}

/// The state of [random_boolean_pbes] that is the same for every formula.
struct Generator<'a> {
    config: &'a BooleanPbesConfig<'a>,
    /// The parameters of every equation, as indices into `config.variables`.
    parameters: &'a [Vec<usize>],
}

impl Generator<'_> {
    /// The declaration `name: Bool` of the variable `config.variables[index]`.
    fn declaration(&self, index: usize) -> IdDecl {
        IdDecl::new(
            self.config.variables[index].to_string(),
            SortExpressionKind::Simple(Sort::Bool).into(),
            Span::default(),
        )
    }

    /// The variable `config.variables[index]`.
    fn variable(&self, index: usize) -> DataExpr {
        DataExprKind::Id(self.config.variables[index].to_string()).into()
    }

    /// A random Boolean data expression over the variables at the positions in `scope`.
    fn data<R: Rng>(&self, rng: &mut R, scope: &[usize]) -> DataExpr {
        let atom = |rng: &mut R| -> DataExpr {
            if scope.is_empty() || rng.random_bool(0.3) {
                DataExprKind::Bool(rng.random_bool(0.5)).into()
            } else {
                self.variable(scope[rng.random_range(0..scope.len())])
            }
        };
        let binary = |op, lhs, rhs| -> DataExpr {
            DataExprKind::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            }
            .into()
        };
        match rng.random_range(0..6) {
            0 => DataExprKind::Unary {
                op: DataExprUnaryOp::Negation,
                expr: Box::new(atom(rng)),
            }
            .into(),
            1 => binary(DataExprBinaryOp::Conj, atom(rng), atom(rng)),
            2 => binary(DataExprBinaryOp::Disj, atom(rng), atom(rng)),
            3 => binary(DataExprBinaryOp::Equal, atom(rng), atom(rng)),
            _ => atom(rng),
        }
    }

    /// `val(data)` for a random data expression over `scope`.
    fn value<R: Rng>(&self, rng: &mut R, scope: &[usize]) -> PbesExpr {
        PbesExprKind::DataValExpr(self.data(rng, scope)).into()
    }

    /// A random argument for the parameter `parameter`: often a constant, or the variable of the
    /// same name, so that parameters are constant or only feed themselves.
    fn argument<R: Rng>(&self, rng: &mut R, parameter: usize, scope: &[usize]) -> DataExpr {
        match rng.random_range(0..5) {
            0 | 1 => DataExprKind::Bool(rng.random_bool(0.5)).into(),
            2 if scope.contains(&parameter) => self.variable(parameter),
            _ => self.data(rng, scope),
        }
    }

    /// A random formula over the variables in `scope`, whose instantiations do not occur under a
    /// negation.
    fn formula<R: Rng>(&self, rng: &mut R, scope: &mut Vec<usize>, depth: usize) -> PbesExpr {
        let normalised = self.config.normalised;
        if depth == 0 || rng.random_bool(0.2) {
            return match rng.random_range(0..5) {
                0 => self.value(rng, scope),
                1 if !normalised => PbesExprKind::Negation(Box::new(self.value(rng, scope))).into(),
                1 => self.value(rng, scope),
                _ => {
                    let target = rng.random_range(0..self.parameters.len());
                    let arguments = self.parameters[target]
                        .iter()
                        .map(|parameter| self.argument(rng, *parameter, scope))
                        .collect();
                    PbesExprKind::PropVarInst(PropVarInst::new(self.config.equations[target].to_string(), arguments))
                        .into()
                }
            };
        }

        let binary = |op, lhs, rhs| -> PbesExpr {
            PbesExprKind::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            }
            .into()
        };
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
                let candidates: Vec<usize> = (0..self.config.variables.len())
                    .filter(|index| !normalised || !scope.contains(index))
                    .collect();
                let Some(&bound) = candidates.choose(rng) else {
                    return self.value(rng, scope);
                };
                scope.push(bound);
                let body = self.formula(rng, scope, depth - 1);
                scope.pop();
                let quantifier = if rng.random_bool(0.5) {
                    Quantifier::Forall
                } else {
                    Quantifier::Exists
                };
                PbesExprKind::Quantifier {
                    quantifier,
                    variables: vec![self.declaration(bound)],
                    body: Box::new(body),
                }
                .into()
            }
        }
    }
}
