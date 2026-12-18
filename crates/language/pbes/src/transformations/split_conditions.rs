use std::collections::HashSet;

use merc_aterm::ATermRef;
use merc_data::BoolKind;
use merc_utilities::FreshNameGenerator;
use merc_utilities::optimized_not;

use crate::PbesConnective;
use crate::PbesExpression;
use crate::PbesExpressionRef;
use crate::PbesKind;
use crate::PropositionalVariable;
use crate::PropositionalVariableInstantiation;
use crate::SrfEquation;
use crate::SrfPbes;
use crate::SrfSummand;

/// How [split_conditions] splits the conditions of summands.
///
/// The conjunctive variants take a guard `c₁ && … && cₙ` away from the target `T` of its summand,
/// so that more instances can become reachable, even infinitely many: the target in
/// `X(n) = n < 10 && b && X(n + 1)` is no longer guarded by `n < 10`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConditionSplitting {
    /// Splits a summand with condition `c₁ || … || cₙ` into a summand for every `cᵢ`.
    Disjunctive,

    /// As [Self::Disjunctive], and splits a summand without parameters and with condition
    /// `c₁ && … && cₙ` into the summands `Yᵢ`, where every `Yᵢ` is a new equation with the summand
    /// `cᵢ, T`: `c₁ && c₂ && T` becomes `(c₁ && T) && (c₂ && T)`, and `c₁ && c₂ => T` becomes
    /// `(c₁ => T) || (c₂ => T)`. If `T` is an escape equation, the summand is split as by
    /// [Self::ConjunctiveEscape].
    ConjunctiveEquations,

    /// As [Self::Disjunctive], and splits a summand without parameters and with condition
    /// `c₁ && … && cₙ` into a summand that goes to an escape equation for every `cᵢ`, and one for
    /// `T`: `c₁ && c₂ && T` becomes `(c₁ || X_false) && (c₂ || X_false) && T`, and `c₁ && c₂ => T`
    /// becomes `(!c₁ && X_true) || (!c₂ && X_true) || T`.
    ConjunctiveEscape,
}

/// Splits the conditions of the summands of `pbes`, so that every summand depends on fewer
/// parameters. Every condition is split once: the conjunctions in a disjunction are kept.
///
/// The operands of a condition are found through nested connectives of both PBES and data
/// expressions, and through negations: `!(a && b)` is the disjunction of `!a` and `!b`.
///
/// # Preconditions
///
/// - `pbes` is the result of [crate::pbes_to_srf] or [crate::pbes_to_pre_srf], and
///   [SrfPbes::make_total] is not applied to it. The conjunctive variants change the shape of
///   equations, and the summand that makes an equation total depends on its shape.
///
/// # Postconditions
///
/// - Every equation of `pbes` is in the result, in the same order and with the same fixpoint symbol
///   and parameters. The escape equations and the initial state are unchanged.
/// - New equations have fresh names, and directly follow the equation that they are split from,
///   with its fixpoint symbol and parameters.
/// - Every equation of `pbes` has the same solution in the result, and in the result of
///   [SrfPbes::to_pbes] no propositional variable occurs under a negation.
/// - No summand of an equation of `pbes` has a disjunction as condition. For
///   [ConditionSplitting::Disjunctive], the result has no new equations, and every equation has the
///   same shape and for every valuation of its parameters the same successors.
pub fn split_conditions(pbes: &SrfPbes, splitting: ConditionSplitting) -> SrfPbes {
    let mut splitter = ConditionSplitter {
        splitting,
        id_generator: FreshNameGenerator::new(
            pbes.equations()
                .map(|equation| equation.variable.name().value().to_string()),
        ),
        x_false: PropositionalVariableInstantiation::identity(&pbes.false_equation.variable),
        x_true: PropositionalVariableInstantiation::identity(&pbes.true_equation.variable),
        equations: Vec::with_capacity(pbes.equations.len()),
    };
    for equation in &pbes.equations {
        splitter.split_equation(equation);
    }

    SrfPbes::new(
        pbes.data_specification.clone(),
        pbes.global_variables.clone(),
        splitter.equations,
        pbes.false_equation.clone(),
        pbes.true_equation.clone(),
        pbes.initial_state.clone(),
    )
}

/// Builds the equations of the result of [split_conditions].
struct ConditionSplitter {
    splitting: ConditionSplitting,
    id_generator: FreshNameGenerator,
    x_false: PropositionalVariableInstantiation,
    x_true: PropositionalVariableInstantiation,
    equations: Vec<SrfEquation>,
}

impl ConditionSplitter {
    /// Adds the result of splitting `equation`, followed by the equations it is split into.
    fn split_equation(&mut self, equation: &SrfEquation) {
        let mut result = SrfEquation::new(
            equation.symbol,
            equation.variable.clone(),
            Vec::with_capacity(equation.summands.len()),
            equation.conjunctive,
        );
        let mut added = Vec::new();

        for summand in &equation.summands {
            let condition = summand.condition.copy();
            if let Some(clauses) = split_operands(&condition, PbesConnective::Or) {
                result.summands.extend(
                    clauses
                        .into_iter()
                        .map(|clause| SrfSummand::new(summand.parameters.clone(), clause, summand.variable.clone())),
                );
                continue;
            }

            // Below a quantifier the operands cannot be separated: `exists e . c₁ && c₂` is not
            // `(exists e . c₁) && (exists e . c₂)`.
            let clauses = if self.splitting != ConditionSplitting::Disjunctive && summand.parameters.is_empty() {
                split_operands(&condition, PbesConnective::And)
            } else {
                None
            };
            let Some(clauses) = clauses else {
                result.summands.push(summand.clone());
                continue;
            };

            let summands = self.split_conjunction(equation, clauses, &summand.variable, &mut added);
            if equation.summands.len() == 1 {
                result.summands = summands;
                result.conjunctive = !equation.conjunctive;
            } else {
                let opposite = self.fresh_equation(equation, summands, !equation.conjunctive);
                result.summands.push(always(&opposite.variable));
                added.push(opposite);
            }
        }

        self.equations.push(result);
        self.equations.append(&mut added);
    }

    /// The summands that, in an equation of the opposite shape of `equation`, replace its summand
    /// with the conjunction of `clauses` as condition and the given `target`. New equations that
    /// these summands refer to are pushed to `added`.
    fn split_conjunction(
        &mut self,
        equation: &SrfEquation,
        clauses: Vec<PbesExpression>,
        target: &PropositionalVariableInstantiation,
        added: &mut Vec<SrfEquation>,
    ) -> Vec<SrfSummand> {
        let is_escape = target.name() == self.x_false.name() || target.name() == self.x_true.name();
        if self.splitting == ConditionSplitting::ConjunctiveEquations && !is_escape {
            return clauses
                .into_iter()
                .map(|clause| {
                    let summand = SrfSummand::new(Vec::new(), clause, target.clone());
                    let split = self.fresh_equation(equation, vec![summand], equation.conjunctive);
                    let reference = always(&split.variable);
                    added.push(split);
                    reference
                })
                .collect();
        }

        // The value of the summand when a clause does not hold: a conjunctive equation then has
        // nothing to satisfy, and a disjunctive one no way to hold.
        let escape = if equation.conjunctive {
            &self.x_true
        } else {
            &self.x_false
        };
        clauses
            .into_iter()
            .map(|clause| SrfSummand::new(Vec::new(), optimized_not(clause), escape.clone()))
            .chain([SrfSummand::new(
                Vec::new(),
                PbesExpression::true_constant(),
                target.clone(),
            )])
            .collect()
    }

    /// A new equation with the given summands and shape, and the fixpoint symbol and parameters of
    /// `equation`.
    fn fresh_equation(&mut self, equation: &SrfEquation, summands: Vec<SrfSummand>, conjunctive: bool) -> SrfEquation {
        let name = self.id_generator.generate(equation.variable.name().value());
        let variable = PropositionalVariable::new(&name, &equation.variable.parameters().to_vec());
        SrfEquation::new(equation.symbol, variable, summands, conjunctive)
    }
}

/// The summand that always goes to `variable`, with the parameters of the equation it occurs in.
fn always(variable: &PropositionalVariable) -> SrfSummand {
    SrfSummand::new(
        Vec::new(),
        PbesExpression::true_constant(),
        PropositionalVariableInstantiation::identity(variable),
    )
}

/// The Boolean structure that PBES expressions and data expressions have in common.
enum Logical<'a> {
    Not(PbesExpressionRef<'a>),
    And(PbesExpressionRef<'a>, PbesExpressionRef<'a>),
    Or(PbesExpressionRef<'a>, PbesExpressionRef<'a>),
    Imp(PbesExpressionRef<'a>, PbesExpressionRef<'a>),
    Other,
}

impl<'a> Logical<'a> {
    fn new(expr: &PbesExpressionRef<'a>) -> Self {
        let data = |operand| PbesExpressionRef::from(ATermRef::from(operand));
        match expr.kind() {
            PbesKind::Not(operand) => Logical::Not(operand),
            PbesKind::And(lhs, rhs) => Logical::And(lhs, rhs),
            PbesKind::Or(lhs, rhs) => Logical::Or(lhs, rhs),
            PbesKind::Imp(lhs, rhs) => Logical::Imp(lhs, rhs),
            PbesKind::Data(expr) => match expr.bool_kind() {
                BoolKind::Not(operand) => Logical::Not(data(operand)),
                BoolKind::And(lhs, rhs) => Logical::And(data(lhs), data(rhs)),
                BoolKind::Or(lhs, rhs) => Logical::Or(data(lhs), data(rhs)),
                BoolKind::Implies(lhs, rhs) => Logical::Imp(data(lhs), data(rhs)),
                BoolKind::Equal(..) | BoolKind::NotEqual(..) | BoolKind::Other => Logical::Other,
            },
            PbesKind::True
            | PbesKind::False
            | PbesKind::Instantiation(_)
            | PbesKind::Forall(..)
            | PbesKind::Exists(..) => Logical::Other,
        }
    }
}

/// The operands of `expr` as a nested application of `connective`, in the order in which they occur
/// and without duplicates, or `None` if it is not equivalent to one by its negations.
fn split_operands(expr: &PbesExpressionRef<'_>, connective: PbesConnective) -> Option<Vec<PbesExpression>> {
    // Every expression is paired with whether it occurs negated. It is expanded once for each, as
    // shared subterms can occur exponentially often.
    let mut stack = vec![(expr.copy(), false)];
    let mut seen = HashSet::new();
    let mut operands = Vec::new();
    let mut is_application = false;
    while let Some((expr, negated)) = stack.pop() {
        if !seen.insert((expr.copy(), negated)) {
            continue;
        }

        let (found, lhs, rhs) = match Logical::new(&expr) {
            Logical::Not(operand) => {
                stack.push((operand, !negated));
                continue;
            }
            Logical::And(lhs, rhs) => (PbesConnective::And, (lhs, negated), (rhs, negated)),
            Logical::Or(lhs, rhs) => (PbesConnective::Or, (lhs, negated), (rhs, negated)),
            Logical::Imp(lhs, rhs) => (PbesConnective::Or, (lhs, !negated), (rhs, negated)),
            Logical::Other => {
                operands.push(polarised(&expr, negated));
                continue;
            }
        };

        // By De Morgan, a negated conjunction is a disjunction, and the other way around.
        if (found == connective) != negated {
            is_application = true;
            // The right operand first, so that the left one is popped first.
            stack.push(rhs);
            stack.push(lhs);
        } else {
            operands.push(polarised(&expr, negated));
        }
    }

    is_application.then_some(operands)
}

/// `expr`, or its negation.
fn polarised(expr: &PbesExpressionRef<'_>, negated: bool) -> PbesExpression {
    if negated {
        optimized_not(expr.protect())
    } else {
        expr.protect()
    }
}
