//! Lowering a type checked PBES to its term representation.

use std::convert::Infallible;
use std::ops::ControlFlow;

use merc_data::DataExpression;
use merc_data::DataVariable;
#[cfg(doc)]
use merc_data::Mcrl2DataSpecification;
use merc_lowering::lower_data_specification;
use merc_lowering::lower_expression;
use merc_lowering::lower_resolved_sort;
use merc_syntax::DataExpr;
use merc_syntax::IdDecl;
use merc_syntax::PbesExpr;
use merc_syntax::PbesExprBinaryOp;
use merc_syntax::PbesExprKind;
use merc_syntax::Quantifier;
use merc_syntax::Traverse;
use merc_syntax::UntypedPbes;
use merc_utilities::MercError;
use merc_utilities::Span;
use merc_utilities::Step;
use merc_utilities::Visit;

use crate::FixpointSymbol;
use crate::Pbes;
use crate::PbesEquation;
use crate::PbesExpression;
use crate::PbesSpecification;
use crate::PropositionalVariable;
use crate::PropositionalVariableInstantiation;

impl Pbes {
    /// Lowers the type checked PBES `spec` to terms.
    ///
    /// # Postconditions
    ///
    /// - The equations are those of `spec`, in the same order, with the same fixpoint symbols,
    ///   names and parameters; a variable has its name and its lowered sort. The global variables
    ///   and the initial instantiation likewise.
    /// - Every connective of a formula becomes the same connective, and `true`, `false` and
    ///   `val(e)` become the data expressions `true`, `false` and the lowered `e`: nothing is
    ///   simplified, so the formula is the image of the text. A data expression has the sort that
    ///   its position requires, `Bool` or the sort of the parameter it is an argument for, widened
    ///   as mCRL2 does (see [lower_expression]).
    /// - The [user defined part](Mcrl2DataSpecification::user_defined) of the data specification
    ///   holds the lowered sorts, aliases, constructors, mappings and equations of `spec`. A
    ///   structured sort is an alias, and its constructors, recognisers, projections and equations
    ///   are in the system defined part, so the data specification is complete.
    /// - The sorts are normalised, as for a PBES that is read, so the result satisfies the invariant
    ///   of [Pbes], and it is well typed (see [Pbes::check_well_typed]).
    ///
    /// # Panics
    ///
    /// When lowering does not support a construct that type checking accepted, which is a bug.
    pub fn from_specification(spec: &PbesSpecification) -> Pbes {
        let data = spec.data_specification();
        let mut expressions = spec.expressions().iter();
        let variable = |declaration: &IdDecl| {
            let id = declaration
                .var_id
                .expect("variable resolution assigned every declaration a VarId");
            DataVariable::with_sort(
                declaration.identifier.as_str(),
                lower_resolved_sort(data, spec.variable_sort(id)).copy(),
            )
        };
        // Takes the checked expression of `source`, the next data expression in the order of
        // [PbesSpecification::expressions]. Type checking keeps the span of the root, so in a
        // specification that was parsed the spans tell when the two walks disagree.
        let mut lower_next = |source: &DataExpr| -> DataExpression {
            let checked = expressions
                .next()
                .expect("type checking recorded every data expression of the specification");
            debug_assert!(
                source.span == Span::default() || checked.expression().span == source.span,
                "the expression checked at {:?} is lowered at {:?}",
                checked.expression().span,
                source.span
            );
            lower_expression(data, checked)
        };

        let global_variables = spec.global_variables().iter().map(variable).collect();
        let equations = spec
            .equations()
            .iter()
            .map(|equation| {
                let symbol = match equation.operator {
                    merc_syntax::FixedPointOperator::Least => FixpointSymbol::Mu,
                    merc_syntax::FixedPointOperator::Greatest => FixpointSymbol::Nu,
                };
                let parameters: Vec<DataVariable> = equation.variable.parameters.iter().map(variable).collect();
                PbesEquation::new(
                    symbol,
                    PropositionalVariable::new(equation.variable.identifier.as_str(), &parameters),
                    lower_formula(&equation.formula, &variable, &mut lower_next),
                )
            })
            .collect();
        let init = spec.init();
        let arguments: Vec<DataExpression> = init.arguments.iter().map(&mut lower_next).collect();
        let initial_state = PropositionalVariableInstantiation::new(init.identifier.as_str(), &arguments);
        assert!(
            expressions.next().is_none(),
            "lowering consumed every data expression that type checking recorded"
        );

        let pbes = Pbes::new(
            lower_data_specification(data),
            global_variables,
            equations,
            initial_state,
        )
        .normalise_sorts();
        debug_assert!(
            pbes.check_well_typed().is_ok(),
            "a lowered PBES is well typed: {:?}",
            pbes.check_well_typed()
        );
        pbes
    }

    /// Parses, type checks and lowers the PBES `text`, see [Pbes::from_specification].
    ///
    /// # Errors
    ///
    /// When `text` does not parse or does not type check.
    pub fn from_text(text: &str) -> Result<Pbes, MercError> {
        let untyped = UntypedPbes::parse(text)?;
        let spec = PbesSpecification::from_untyped(untyped)?;
        Ok(Pbes::from_specification(&spec))
    }
}

/// Lowers `formula`, taking the lowering of each of its data expressions from `lower_next` in the
/// order of [PbesSpecification]'s checking walk, and lowering a declared variable with `variable`.
fn lower_formula(
    formula: &PbesExpr,
    variable: &impl Fn(&IdDecl) -> DataVariable,
    lower_next: &mut impl FnMut(&DataExpr) -> DataExpression,
) -> PbesExpression {
    // The lowered subformulas whose parent is not done yet. A node is lowered once its subtree is
    // done, so its operands are on top, the rightmost last. The leaves are done left to right, as
    // in the pre-order in which type checking recorded their data expressions.
    let mut done: Vec<PbesExpression> = Vec::new();
    let _: Option<Infallible> = formula
        .visit_scoped(
            (),
            &mut done,
            |_, (), _| -> Visit<Infallible, (), Infallible, Infallible> { Ok(ControlFlow::Continue(Step::Into(()))) },
            |node, (), done| {
                let mut pop = || done.pop().expect("the operands of a node are lowered before it");
                let lowered = match &node.node {
                    PbesExprKind::DataValExpr(expr) => PbesExpression::from(lower_next(expr)),
                    PbesExprKind::PropVarInst(instantiation) => {
                        let arguments: Vec<DataExpression> =
                            instantiation.arguments.iter().map(&mut *lower_next).collect();
                        PropositionalVariableInstantiation::new(instantiation.identifier.as_str(), &arguments).into()
                    }
                    PbesExprKind::True => PbesExpression::true_constant(),
                    PbesExprKind::False => PbesExpression::false_constant(),
                    PbesExprKind::Negation(_) => PbesExpression::not(&pop()),
                    PbesExprKind::Binary { op, .. } => {
                        let rhs = pop();
                        let lhs = pop();
                        match op {
                            PbesExprBinaryOp::Conjunction => PbesExpression::and(&lhs, &rhs),
                            PbesExprBinaryOp::Disjunction => PbesExpression::or(&lhs, &rhs),
                            PbesExprBinaryOp::Implies => PbesExpression::imp(&lhs, &rhs),
                        }
                    }
                    PbesExprKind::Quantifier {
                        quantifier, variables, ..
                    } => {
                        let body = pop();
                        let variables: Vec<DataVariable> = variables.iter().map(variable).collect();
                        match quantifier {
                            Quantifier::Forall => PbesExpression::forall(&variables, &body),
                            Quantifier::Exists => PbesExpression::exists(&variables, &body),
                        }
                    }
                };
                done.push(lowered);
            },
        )
        .expect("the walk cannot fail");
    debug_assert_eq!(done.len(), 1, "the walk lowered exactly the formula");
    done.pop().expect("the formula is lowered")
}
