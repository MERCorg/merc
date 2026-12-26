use rand::Rng;
use rand::RngExt;
use rand::seq::IndexedRandom;

use super::random_data_expression::declare;
use super::random_data_expression::is_finite;
use crate::DataExpr;
use crate::DataExprBinaryOp;
use crate::IdDecl;
use crate::Sort;
use crate::SortExpression;
use crate::SortExpressionKind;
use crate::UntypedDataSpecification;
use crate::random_value_expression;

/// At most two of the declarations in `pool`, and `rich` with a sort of `data` if it declares one.
pub(super) fn random_parameters<R: Rng>(
    rng: &mut R,
    data: &UntypedDataSpecification,
    pool: &[(&str, Sort)],
    rich: &str,
) -> Vec<IdDecl> {
    let size = rng.random_range(0..=2);
    let mut parameters: Vec<IdDecl> = pool
        .sample(rng, size)
        .map(|(name, sort)| declare(*name, SortExpressionKind::Simple(*sort).into()))
        .collect();
    parameters.extend(random_declared_sort(rng, data).map(|sort| declare(rich, sort)));
    parameters
}

/// At most one global variable, which has a sort that `data` declares.
pub(super) fn random_global_variables<R: Rng>(rng: &mut R, data: &UntypedDataSpecification) -> Vec<IdDecl> {
    random_declared_sort(rng, data)
        .filter(|_| rng.random_bool(0.3))
        .map(|sort| declare("g", sort))
        .into_iter()
        .collect()
}

/// One of the sorts that `data` declares, if any.
pub(super) fn random_declared_sort<R: Rng>(rng: &mut R, data: &UntypedDataSpecification) -> Option<SortExpression> {
    let declaration = data.sort_declarations.choose(rng)?;
    Some(SortExpressionKind::Reference(declaration.identifier.clone()).into())
}

/// `Bool`, or a sort declared in `data` with finitely many elements.
pub(super) fn random_finite_sort<R: Rng>(rng: &mut R, data: &UntypedDataSpecification) -> SortExpression {
    let mut sorts: Vec<SortExpression> = data
        .sort_declarations
        .iter()
        .map(|declaration| SortExpressionKind::Reference(declaration.identifier.clone()).into())
        .filter(|sort| is_finite(data, sort))
        .collect();
    sorts.push(SortExpressionKind::Simple(Sort::Bool).into());
    sorts.choose(rng).expect("Bool is finite").clone()
}

/// The first of `names` that is not in `scope`.
pub(super) fn unused_name<'a>(names: &[&'a str], scope: &[IdDecl]) -> Option<&'a str> {
    names
        .iter()
        .copied()
        .find(|name| !scope.iter().any(|variable| variable.identifier.node == *name))
}

/// The number of values of a variable of sort `Nat` in a finite specification.
pub(super) const BOUND: usize = 3;

/// `Nat`, or a [random_finite_sort].
pub(super) fn random_bounded_sort<R: Rng>(rng: &mut R, data: &UntypedDataSpecification) -> SortExpression {
    if rng.random_bool(0.3) {
        SortExpressionKind::Simple(Sort::Nat).into()
    } else {
        random_finite_sort(rng, data)
    }
}

/// A random expression of a [random_bounded_sort], which is less than [BOUND] if it is a number.
pub(super) fn random_bounded_value<R: Rng>(
    rng: &mut R,
    data: &UntypedDataSpecification,
    sort: &SortExpression,
    scope: &[IdDecl],
    depth: usize,
) -> DataExpr {
    if sort.node != SortExpressionKind::Simple(Sort::Nat) {
        return random_value_expression(rng, data, sort, scope, depth);
    }
    if depth == 0 || rng.random_bool(0.3) {
        return DataExpr::number(rng.random_range(0..BOUND));
    }
    let value = random_value_expression(rng, data, sort, scope, depth);
    DataExpr::binary(DataExprBinaryOp::Mod, value, DataExpr::number(BOUND))
}
