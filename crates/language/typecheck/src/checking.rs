use std::collections::HashMap;

use merc_syntax::ActDecl;
use merc_syntax::DataExpr;
use merc_syntax::IdDecl;
use merc_syntax::NodeId;
use merc_syntax::SortExpression;
use merc_syntax::Span;
use merc_syntax::VarId;

use crate::DataSpecification;
use crate::InferenceError;
use crate::ResolvedSortId;
use crate::Roots;
use crate::TypedExpression;
use crate::TypingInfo;
use crate::WellTypedError;
use crate::check_distinct_variables;
use crate::infer_expression_in_scope;
use crate::lower_data_expr;
use crate::typing_info;

/// Every declaration reachable from the expression being checked.
///
/// A flat list suffices rather than a stack of nested scopes: variable
/// resolution already tied every occurrence to its binder's unique [VarId], so
/// a binder can only ever be found by the occurrences it actually scopes over.
pub type Scope = [(VarId, ResolvedSortId)];

/// The checked data expressions of a specification, found by the [NodeId] of the expression in the
/// syntax tree that was checked, so they can be looked up in any order and more than once.
#[derive(Default)]
pub struct TypedExpressions {
    expressions: HashMap<NodeId, TypedExpression>,
}

impl TypedExpressions {
    /// Records that `source` was checked as `checked`.
    ///
    /// # Panics
    ///
    /// When variable resolution did not assign `source` a [NodeId].
    pub fn insert(&mut self, source: &DataExpr, checked: TypedExpression) {
        let id = source
            .node_id
            .expect("variable resolution assigned every embedded data expression a NodeId");
        let previous = self.expressions.insert(id, checked);
        debug_assert!(previous.is_none(), "every node is checked once");
    }

    /// The checked expression of `source`.
    ///
    /// # Preconditions
    ///
    /// `source` is a node of the checked specification or a clone of one: every specification numbers
    /// its nodes from the start, so a node of another one can have the same [NodeId].
    ///
    /// # Panics
    ///
    /// When `source` has no [NodeId], or one that was not checked.
    pub fn get(&self, source: &DataExpr) -> &TypedExpression {
        let checked = source
            .node_id
            .and_then(|id| self.expressions.get(&id))
            .expect("the expression belongs to the checked specification");
        debug_assert_eq!(
            checked.expr.span, source.span,
            "the expression was checked as part of this specification"
        );
        checked
    }

    /// Every checked expression, in no particular order.
    pub fn iter(&self) -> impl Iterator<Item = &TypedExpression> {
        self.expressions.values()
    }
}

/// Prepares a raw expression for inference.
pub(crate) fn prepare_expression<E>(data: &mut DataSpecification, expr: &DataExpr) -> Result<DataExpr, E>
where
    E: From<WellTypedError>,
{
    let mut expr = expr.clone();
    data.resolve_expression_binder_sorts(&mut expr)?;
    Ok(lower_data_expr(expr))
}

/// Checks `expr` (a `sum`/`dist` condition or time bound, an assignment-form instantiation
/// argument, a `PropVarInst` argument, …) against `expected`, merging its `TypingInfo` into
/// `typing` on success.
///
/// Generic over the caller's own error type `E` (`ProcessError`, `PbesError`, …), which must
/// convert from [`WellTypedError`] and [`InferenceError`].
pub fn check_expression_against<E>(
    data: &mut DataSpecification,
    scope: &Scope,
    expr: &DataExpr,
    expected: ResolvedSortId,
    typing: &mut TypingInfo,
) -> Result<(), E>
where
    E: From<WellTypedError> + From<InferenceError>,
{
    typecheck_expression_against::<E>(data, scope, expr, expected, typing).map(|_| ())
}

/// As [check_expression_against], and returns the checked expression, which
/// `merc_lowering::lower_expression` lowers to a term of sort `expected`. The variables of `scope`
/// that occur in it are lowered to free variables.
pub fn typecheck_expression_against<E>(
    data: &mut DataSpecification,
    scope: &Scope,
    expr: &DataExpr,
    expected: ResolvedSortId,
    typing: &mut TypingInfo,
) -> Result<TypedExpression, E>
where
    E: From<WellTypedError> + From<InferenceError>,
{
    let lowered = prepare_expression::<E>(data, expr)?;
    let (ctx, spec) = data.context_and_specs_mut();
    let equation_typing = infer_expression_in_scope(ctx, spec, &lowered, scope, Some(expected))?;
    let info = typing_info::build(
        data,
        Roots::ExpressionAgainst {
            expr: &lowered,
            expected,
        },
        &equation_typing,
    );
    typing.merge(info.clone());
    Ok(TypedExpression {
        expr: lowered,
        typing: equation_typing,
        info,
        expected: Some(expected),
    })
}

/// Brings `variables`, whose sorts are already resolved to `sorts`, into `scope`, and records each
/// variable's own declaration occurrence in `typing` so it can be hovered/go-to-definition'd the
/// same as a use of it.
pub fn declare_variables<'a, V, S>(
    data: &DataSpecification,
    scope: &mut Vec<(VarId, ResolvedSortId)>,
    typing: &mut TypingInfo,
    variables: V,
    sorts: S,
) where
    V: IntoIterator<Item = &'a IdDecl>,
    S: IntoIterator<Item = ResolvedSortId>,
{
    for (var, sort) in variables.into_iter().zip(sorts) {
        typing_info::push_binder_declaration(
            data,
            typing,
            var.identifier.span.clone(),
            var.identifier.node.clone(),
            sort,
        );
        let var_id = var.var_id.expect("variable resolution ran before checking");
        scope.push((var_id, sort));
    }
}

/// Resolves the sorts of the given binder variables with `resolve`, recording their sort
/// references, and declares them (see [`declare_variables`]). Fails when two have the same name.
pub fn collect_binder_sorts<E, F>(
    data: &mut DataSpecification,
    scope: &mut Vec<(VarId, ResolvedSortId)>,
    sort_references: &mut Vec<typing_info::SortReference>,
    typing: &mut TypingInfo,
    variables: &[IdDecl],
    mut resolve: F,
) -> Result<(), E>
where
    E: From<WellTypedError>,
    F: FnMut(&mut DataSpecification, &SortExpression) -> Result<ResolvedSortId, E>,
{
    check_distinct_variables(variables)?;
    let mut sorts = Vec::with_capacity(variables.len());
    for var in variables {
        typing_info::collect_sort_name_references(&var.sort, sort_references);
        sorts.push(resolve(data, &var.sort)?);
    }
    declare_variables(data, scope, typing, variables, sorts);
    Ok(())
}

/// Resolves a sort expression occurring in a declaration (an `act`/`proc`/`glob` parameter, a modal
/// fixpoint-variable parameter or binder, …): rejects an anonymous `struct` (never legal in a
/// declaration position), then resolves it as any other sort declared in the data specification.
/// `anonymous_struct` builds the caller's own error variant for that rejection.
pub fn resolve_declared_sort<E, F>(
    data: &mut DataSpecification,
    sort: &SortExpression,
    anonymous_struct: F,
) -> Result<ResolvedSortId, E>
where
    E: From<WellTypedError>,
    F: FnOnce(Span) -> E,
{
    if let Some(span) = crate::find_anonymous_struct(sort) {
        return Err(anonymous_struct(span));
    }
    Ok(data.resolve_declared_sort(sort)?)
}

/// The resolved `act` declaration table, shared by `merc_process`/`merc_formula`: each declaration's resolved
/// argument-sort domain and declaring span, plus a name -> declaring-indices map for overload
/// resolution.
pub struct ActionTable {
    /// Resolved argument-sort domain of each action declaration, parallel to the `declarations`
    /// slice [`Self::build`] was given.
    pub action_domains: Vec<Vec<ResolvedSortId>>,
    /// Each declaration's own identifier span, parallel to `action_domains`.
    pub action_decl_spans: Vec<Span>,
    /// name -> indices into `action_domains`/`action_decl_spans` declaring it.
    pub actions_by_name: HashMap<String, Vec<usize>>,
}

impl ActionTable {
    /// Builds the table from every `act` declaration in `declarations`, resolving each one's
    /// argument sorts via `resolve_declared_sort`.
    ///
    /// An action's identity is its `(name, domain)` pair — there's no codomain for a second
    /// declaration to conflict on, so a repeat with the exact same name and domain as an earlier
    /// one is a harmless restatement, collapsed into the earlier entry the same way
    /// `signature::push_overload` collapses a repeated `map`/`cons` declaration. A different
    /// domain under the same name is a legitimate overload, kept as its own entry as always.
    pub fn build<E, F>(
        data: &mut DataSpecification,
        declarations: &[ActDecl],
        mut resolve_declared_sort: F,
    ) -> Result<Self, E>
    where
        F: FnMut(&mut DataSpecification, &SortExpression) -> Result<ResolvedSortId, E>,
    {
        let mut action_domains = Vec::with_capacity(declarations.len());
        let mut action_decl_spans = Vec::with_capacity(declarations.len());
        let mut actions_by_name: HashMap<String, Vec<usize>> = HashMap::new();
        for decl in declarations {
            let domain = decl
                .args
                .iter()
                .map(|sort| resolve_declared_sort(data, sort))
                .collect::<Result<Vec<_>, _>>()?;

            let indices = actions_by_name.entry(decl.identifier.node.clone()).or_default();
            if indices.iter().any(|&i| action_domains[i] == domain) {
                continue;
            }

            indices.push(action_domains.len());

            action_domains.push(domain);
            action_decl_spans.push(decl.identifier.span.clone());
        }

        Ok(ActionTable {
            action_domains,
            action_decl_spans,
            actions_by_name,
        })
    }
}

/// Tries every candidate in `candidates`, each checked into its own scratch `TypingInfo` via
/// `check_candidate`, and requires exactly one to succeed — an mCRL2 overload set, the way
/// `merc_process`'s `check_action_or_process`/`check_instantiation` and `merc_formula`'s
/// `check_action` use this. A failed or ambiguous candidate's typing must never reach the caller's own
/// `TypingInfo`, so each candidate gets a fresh scratch one, returned to the caller only for the
/// single match.
///
/// `candidates` must be nonempty: the "no such name at all" case usually needs a different error
/// shape (e.g. every *other* declared name, as a suggestion), so callers check that separately.
pub fn resolve_single_candidate<C, E, F, G, H>(
    candidates: &[C],
    mut check_candidate: F,
    no_matching: G,
    ambiguous: H,
) -> Result<(&C, TypingInfo), E>
where
    F: FnMut(&C, &mut TypingInfo) -> Result<(), E>,
    G: FnOnce(E) -> E,
    H: FnOnce(usize) -> E,
{
    let mut successes = 0usize;
    let mut first_error = None;
    let mut matched: Option<(&C, TypingInfo)> = None;
    for candidate in candidates {
        let mut candidate_typing = TypingInfo::default();
        match check_candidate(candidate, &mut candidate_typing) {
            Ok(()) => {
                successes += 1;
                matched = Some((candidate, candidate_typing));
            }
            Err(error) => drop(first_error.get_or_insert(error)),
        }
    }

    match successes {
        0 => Err(no_matching(first_error.expect(
            "candidates is nonempty, so at least one recorded error when none succeed",
        ))),
        1 => Ok(matched.expect("successes == 1 implies a matched candidate")),
        count => Err(ambiguous(count)),
    }
}
