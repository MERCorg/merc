use rand::Rng;
use rand::RngExt;
use rand::prelude::IteratorRandom;
use rand::seq::IndexedRandom;

use merc_utilities::Span;

use crate::BagElement;
use crate::ComplexSort;
use crate::DataExpr;
use crate::DataExprBinaryOp;
use crate::DataExprKind;
use crate::IdDecl;
use crate::Sort;
use crate::SortDecl;
use crate::SortExpression;
use crate::SortExpressionKind;
use crate::function_names::INT_TO_NAT;
use crate::function_names::INT_TO_REAL;

/// Generates a random boolean data expression from the given variable list.
pub fn random_boolean_data_expression<R: Rng, Id>(rng: &mut R, variables: &[IdDecl<Id>]) -> DataExpr {
    let integers: Vec<&IdDecl<Id>> = variables
        .iter()
        .filter(
            |v| matches!(&v.sort.node, SortExpressionKind::Simple(s) if matches!(s, Sort::Int | Sort::Nat | Sort::Pos)),
        )
        .collect();
    let booleans: Vec<&IdDecl<Id>> = variables
        .iter()
        .filter(|v| matches!(&v.sort.node, SortExpressionKind::Simple(Sort::Bool)))
        .collect();

    let mut candidates: Vec<DataExpr> = booleans
        .iter()
        .map(|v| DataExpr::id(v.identifier.node.clone()))
        .collect();

    for m in &integers {
        let mv = DataExpr::id(m.identifier.node.clone());
        candidates.push(DataExpr::binary(
            DataExprBinaryOp::GreaterThan,
            mv.clone(),
            DataExpr::number(0),
        ));
        candidates.push(DataExpr::binary(
            DataExprBinaryOp::GreaterThan,
            mv.clone(),
            DataExpr::number(1),
        ));
        candidates.push(DataExpr::binary(
            DataExprBinaryOp::LessThan,
            mv.clone(),
            DataExpr::number(2),
        ));
        candidates.push(DataExpr::binary(
            DataExprBinaryOp::LessThan,
            mv.clone(),
            DataExpr::number(3),
        ));
        for n in &integers {
            candidates.push(DataExpr::binary(
                DataExprBinaryOp::Equal,
                mv.clone(),
                DataExpr::id(n.identifier.node.clone()),
            ));
        }
    }

    candidates.push(DataExprKind::Bool(true).into());
    candidates.push(DataExprKind::Bool(false).into());

    candidates
        .into_iter()
        .choose(rng)
        .expect("There is at least one candidate")
}

/// Generates a random integer data expression from the given variable list.
pub fn random_integer_data_expression<R: Rng, Id>(rng: &mut R, variables: &[IdDecl<Id>]) -> DataExpr {
    let integers: Vec<&IdDecl<Id>> = variables
        .iter()
        .filter(
            |v| matches!(&v.sort.node, SortExpressionKind::Simple(s) if matches!(s, Sort::Int | Sort::Nat | Sort::Pos)),
        )
        .collect();

    let extras = [DataExpr::number(1), DataExpr::number(2)];
    let rhs_operands: Vec<DataExpr> = integers
        .iter()
        .map(|v| DataExpr::id(v.identifier.node.clone()))
        .chain(extras)
        .collect();

    let mut candidates: Vec<DataExpr> = integers
        .iter()
        .map(|v| DataExpr::id(v.identifier.node.clone()))
        .collect();

    for m in &integers {
        let mv = DataExpr::id(m.identifier.node.clone());
        for n in &rhs_operands {
            candidates.push(DataExpr::binary(DataExprBinaryOp::Add, mv.clone(), n.clone()));
            candidates.push(DataExpr::binary(DataExprBinaryOp::Subtract, mv.clone(), n.clone()));
        }
    }

    candidates.push(DataExpr::number(0));
    candidates.push(DataExpr::number(1));

    candidates
        .into_iter()
        .choose(rng)
        .expect("There is at least one candidate")
}

/// Generates a random, well-typed value of the given sort, given the declared sorts a
/// [`crate::random_data_specification`] produced (so `Reference`/`Resolved` sort names can be
/// resolved) and the free variables in scope (reused directly when one has the exact same sort).
///
/// Every `SortExpressionKind` `random_data_specification` can produce is handled: basic sorts
/// fall back to [`random_boolean_data_expression`]/[`random_integer_data_expression`] (plus an
/// `Int2Real` conversion for `Real`), a `Struct` applies one of its constructors recursively, a
/// container `Complex` sort builds a small literal, and a `Function` sort builds a `lambda`
/// binding a fresh variable of the domain sort. Termination is guaranteed by
/// `random_data_specification`'s declared sorts being acyclic (a sort only ever references an
/// earlier one), not by `depth` -- `depth` only biases how eagerly an existing free variable of
/// the exact same sort is reused instead of building a fresh value.
pub fn random_value_expression<R: Rng>(
    rng: &mut R,
    sort_decls: &[SortDecl],
    sort: &SortExpression,
    freevars: &[IdDecl],
    depth: usize,
) -> DataExpr {
    if (depth == 0 || rng.random_bool(0.3))
        && let Some(v) = freevars.iter().find(|v| &v.sort == sort)
    {
        return DataExpr::id(v.identifier.node.clone());
    }

    match &sort.node {
        SortExpressionKind::Simple(Sort::Bool) => random_boolean_data_expression(rng, freevars),
        // `random_integer_data_expression` can produce `0` or a `Subtract`, neither of which is
        // a valid `Pos` value (unlike `Nat`/`Int`, `Pos` excludes zero and has no unary minus),
        // so `Pos` needs its own, narrower generator rather than reusing it directly.
        SortExpressionKind::Simple(Sort::Pos) => {
            let positives: Vec<&IdDecl> = freevars
                .iter()
                .filter(|v| matches!(&v.sort.node, SortExpressionKind::Simple(Sort::Pos)))
                .collect();
            if !positives.is_empty() && rng.random_bool(0.5) {
                DataExpr::id(
                    positives
                        .choose(rng)
                        .expect("positives is non-empty")
                        .identifier
                        .node
                        .clone(),
                )
            } else {
                DataExpr::number(["1", "2", "3"].choose(rng).expect("non-empty"))
            }
        }
        SortExpressionKind::Simple(Sort::Int) => random_integer_data_expression(rng, freevars),
        // `random_integer_data_expression`'s candidates include `Subtract`, which (like any
        // Int-producing operation) does not always stay within `Nat`/`Real`; wrap with the
        // matching conversion function rather than risk emitting e.g. `(m - n): Int` where a
        // `Nat`/`Real` value is required.
        SortExpressionKind::Simple(Sort::Nat) => {
            DataExpr::call(INT_TO_NAT, vec![random_integer_data_expression(rng, freevars)])
        }
        SortExpressionKind::Simple(Sort::Real) => {
            DataExpr::call(INT_TO_REAL, vec![random_integer_data_expression(rng, freevars)])
        }
        SortExpressionKind::Reference(name) | SortExpressionKind::Resolved(name, _) => {
            let declared = sort_decls
                .iter()
                .find(|d| d.identifier == *name)
                .and_then(|d| d.expr.as_ref());
            match declared {
                Some(inner) => random_value_expression(rng, sort_decls, inner, freevars, depth),
                None => freevars
                    .iter()
                    .find(|v| &v.sort == sort)
                    .map(|v| DataExpr::id(v.identifier.node.clone()))
                    .unwrap_or_else(|| panic!("no way to construct a value of uninterpreted sort {sort}")),
            }
        }
        SortExpressionKind::Struct { inner } => {
            let ctor = inner
                .choose(rng)
                .expect("a generated struct sort always has at least one constructor");
            let args: Vec<DataExpr> = ctor
                .args
                .iter()
                .map(|(_, field_sort)| {
                    random_value_expression(rng, sort_decls, field_sort, freevars, depth.saturating_sub(1))
                })
                .collect();
            if args.is_empty() {
                DataExpr::id(ctor.name.node.clone())
            } else {
                DataExpr::call(&ctor.name.node, args)
            }
        }
        SortExpressionKind::Complex(container, element) => {
            let count = rng.random_range(0..=2usize);
            let elements: Vec<DataExpr> = (0..count)
                .map(|_| random_value_expression(rng, sort_decls, element, freevars, depth.saturating_sub(1)))
                .collect();
            match container {
                ComplexSort::List => {
                    if elements.is_empty() {
                        DataExprKind::EmptyList.into()
                    } else {
                        DataExprKind::List(elements).into()
                    }
                }
                ComplexSort::Set | ComplexSort::FSet => {
                    if elements.is_empty() {
                        DataExprKind::EmptySet.into()
                    } else {
                        DataExprKind::Set(elements).into()
                    }
                }
                ComplexSort::Bag | ComplexSort::FBag => {
                    if elements.is_empty() {
                        DataExprKind::EmptyBag.into()
                    } else {
                        let bag_elements = elements
                            .into_iter()
                            .map(|expr| BagElement {
                                expr,
                                multiplicity: DataExpr::number(1),
                            })
                            .collect();
                        DataExprKind::Bag(bag_elements).into()
                    }
                }
            }
        }
        SortExpressionKind::Function { domain, range } => {
            let var_name = fresh_name(freevars, "lv");
            let var_decl = IdDecl::new(var_name, (**domain).clone(), Span::default());
            let mut inner_freevars = freevars.to_vec();
            inner_freevars.push(var_decl.clone());
            let body = random_value_expression(rng, sort_decls, range, &inner_freevars, depth.saturating_sub(1));
            DataExprKind::Lambda {
                variables: vec![var_decl],
                body: Box::new(body),
            }
            .into()
        }
        // random_data_specification never generates Product/TypeVar/ResolvedTypeVar/FlattenedFunction.
        other => unreachable!("unexpected sort shape from a generated data specification: {other:?}"),
    }
}

/// Finds a variable name starting with `prefix` that does not collide with `freevars`.
fn fresh_name(freevars: &[IdDecl], prefix: &str) -> String {
    (0..)
        .map(|i| format!("{prefix}{i}"))
        .find(|name| !freevars.iter().any(|v| v.identifier.node == *name))
        .expect("infinite iterator")
}
