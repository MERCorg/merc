use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt;
use std::sync::Arc;

use log::debug;
use log::trace;

use merc_syntax::ComplexSort;
use merc_syntax::DataExpr;
use merc_syntax::DataExprKind;
use merc_syntax::EqnDecl;
use merc_syntax::EqnSpecId;
use merc_syntax::EquationId;
use merc_syntax::IdDecl;
use merc_syntax::Sort;
use merc_syntax::SortExpression;
use merc_syntax::SourceMap;
use merc_syntax::Span;
use merc_syntax::TypeVarId;
use merc_syntax::UntypedDataSpecification;
use merc_syntax::VarId;
use merc_utilities::TagIndex;

use crate::DisplaySortContext;
use crate::InferSort;
use crate::InferSortId;
use crate::ResolvedSort;
use crate::ResolvedSortId;
use crate::Signature;
use crate::SortInterner;
use crate::TemplateId;
use crate::TypeCheckContext;
use crate::TypedRoots;
use crate::Unifier;
use crate::is_lowered;
use crate::is_supported_binder_sort;
use crate::number_generality;
use crate::query_sort_of_equation_var;
use crate::resolve_sort;

/// A unique type for expression nodes within a single equation.
pub struct ExprTag;

/// Identifies an expression node of one equation.
pub type ExprId = TagIndex<usize, ExprTag>;

/// Calls `f` on every direct sub-expression of the lowered `expr` that gets an [ExprId] of its
/// own, in canonical order:
///
/// - an application's arguments, then its function;
/// - a set or bag literal's members in syntactic order, a bag member before its multiplicity;
/// - a comprehension's predicate, and a `lambda`/`forall`/`exists`'s body (bound variables
///   have no id, like an equation's `var`-block variables);
/// - a `whr`'s assignment right-hand sides in binding order, then its body.
///
/// [ExprId]s number the nodes of one inference run in pre-order, visiting children in this order.
/// Every walk over a typed expression uses this order, so an id is recomputed rather than stored.
/// The numbering depends only on the shape of the tree, so a template equation and a ground
/// instance of it number their nodes alike.
pub fn for_each_expr_child<'a, F: FnMut(&'a DataExpr)>(expr: &'a DataExpr, mut f: F) {
    match &expr.node {
        DataExprKind::Application { function, arguments } => {
            arguments.iter().for_each(&mut f);
            f(function);
        }
        DataExprKind::Set(members) => members.iter().for_each(f),
        DataExprKind::Bag(members) => {
            for member in members {
                f(&member.expr);
                f(&member.multiplicity);
            }
        }
        DataExprKind::SetBagComp { predicate, .. } => f(predicate),
        DataExprKind::Lambda { body, .. } | DataExprKind::Quantifier { body, .. } => f(body),
        DataExprKind::Whr { expr, assignments } => {
            for assignment in assignments {
                f(&assignment.expr);
            }
            f(expr);
        }
        DataExprKind::Id(_)
        | DataExprKind::Resolved(_, _)
        | DataExprKind::Number(_)
        | DataExprKind::Bool(_)
        | DataExprKind::EmptyList
        | DataExprKind::EmptySet
        | DataExprKind::EmptyBag => {}
        DataExprKind::List(_)
        | DataExprKind::Unary { .. }
        | DataExprKind::Binary { .. }
        | DataExprKind::FunctionUpdate { .. } => {
            unreachable!("lowering rewrote this expression form")
        }
    }
}

/// Calls `f` on every node reachable from `roots` together with its [ExprId], in [ExprId] order
/// (see [for_each_expr_child]).
pub(crate) fn for_each_expr_node<'a, I, F>(roots: I, mut f: F)
where
    I: IntoIterator<Item = &'a DataExpr>,
    F: FnMut(ExprId, &'a DataExpr),
{
    fn walk<'a, F: FnMut(ExprId, &'a DataExpr)>(expr: &'a DataExpr, next: &mut usize, f: &mut F) {
        f(ExprId::new(*next), expr);
        *next += 1;
        for_each_expr_child(expr, |child| walk(child, next, f));
    }

    let mut next = 0;
    for root in roots {
        walk(root, &mut next, &mut f);
    }
}

/// The number of nodes in the subtree rooted at every node reachable from `roots`, indexed by
/// [ExprId]. Lets a walk that does not visit the nodes in [ExprId] order (the typed display)
/// compute a child's id: the first child of node `id` is `id + 1`, and each next sibling follows
/// its predecessor's whole subtree.
pub(crate) fn subtree_sizes<'a, I: IntoIterator<Item = &'a DataExpr>>(roots: I) -> Vec<usize> {
    fn walk(expr: &DataExpr, sizes: &mut Vec<usize>) -> usize {
        let id = sizes.len();
        sizes.push(0);
        let mut size = 1;
        for_each_expr_child(expr, |child| size += walk(child, sizes));
        sizes[id] = size;
        size
    }

    let mut sizes = Vec::new();
    for root in roots {
        walk(root, &mut sizes);
    }
    sizes
}

/// What a name (`Id` node) in an equation resolved to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NameTarget {
    /// A variable in scope: an equation `var`-block variable, a
    /// process/PBES/PRES parameter or global, or a binder of the expression
    /// itself.
    Variable,
    /// A declared constructor or mapping (user or system-defined) with the
    /// given overload sort.
    Op { sort: ResolvedSortId },
    /// A polymorphic built-in whose concrete sort follows from the inferred
    /// argument sorts.
    Builtin,
}

/// The typing of one equation or one standalone expression. It assigns a sort to every node;
/// there is no partial typing.
#[derive(Debug)]
pub struct EquationTyping {
    /// The inferred sort of every expression node, indexed by [ExprId].
    pub sorts: Vec<ResolvedSortId>,
    /// The resolution of every name, keyed by the [ExprId] of its `Id` node.
    pub names: HashMap<ExprId, NameTarget>,
}

/// The errors of sort inference. `Clone` so a failure can be stored in
/// the query cache and reported again on later lookups.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum InferenceError {
    #[error("the name '{name}' is not declared")]
    UndeclaredName { name: String, span: Span },

    #[error("'{expr}' is applied to arguments, but cannot have a function sort")]
    NotAFunction { expr: String, span: Span },

    #[error("the condition '{condition}' cannot have sort Bool")]
    ConditionNotBool { condition: String, span: Span },

    #[error("the body '{body}' of a forall/exists must have sort Bool")]
    QuantifierNotBool { body: String, span: Span },

    #[error(
        "'{expression}' has no valid sort assignment{}",
        sort.as_deref().map_or(String::new(), |sort| format!(" matching sort '{sort}'"))
    )]
    NoTyping {
        expression: String,
        /// The sort the expression was checked against, when inference ran with an
        /// externally-supplied expected sort; `None` when checking a whole equation, where no
        /// single sort is being blamed.
        sort: Option<String>,
        span: Span,
    },

    #[error("the sorts in '{expression}' are ambiguous")]
    AmbiguousExpression { expression: String, span: Span },

    #[error("the sorts in '{expression}' are underdetermined")]
    UnderdeterminedSort { expression: String, span: Span },

    #[error("the binder sort '{sort}' in '{expression}' is not a valid variable sort")]
    InvalidBinderSort {
        sort: String,
        expression: String,
        span: Span,
    },
}

impl InferenceError {
    /// The span of the offending sub-expression.
    pub fn span(&self) -> &Span {
        match self {
            InferenceError::UndeclaredName { span, .. }
            | InferenceError::NotAFunction { span, .. }
            | InferenceError::ConditionNotBool { span, .. }
            | InferenceError::QuantifierNotBool { span, .. }
            | InferenceError::NoTyping { span, .. }
            | InferenceError::AmbiguousExpression { span, .. }
            | InferenceError::UnderdeterminedSort { span, .. }
            | InferenceError::InvalidBinderSort { span, .. } => span,
        }
    }

    /// The message, followed by the source snippet at [Self::span].
    pub fn render(&self, sources: &SourceMap) -> String {
        format!("{self}\n{}", self.span().render(sources))
    }
}

/// Which specification's equations are being checked. Every role resolves names against the
/// same signature, `ctx.signature`. The roles differ only in where equation-variable sorts are
/// resolved and which specification an [EqnSpecId] indexes.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum EquationRole {
    /// Checking the user specification's own equations, or a standalone expression against them.
    User,
    /// Checking a struct's own compiler-generated equations, or the plain basics equations.
    System,
    /// Checking the generic, uninstantiated equations of one Appendix-B container or
    /// function-update template.
    Template(TemplateId),
}

/// The sort that a sort variable still free after solving defaults to (see [Solver::extract]).
///
/// This is the type variable of a template with exactly one `type_var`, and `Bool` otherwise.
/// A free variable is never constrained by anything else in the equation (the element sort of
/// the `{}` in `#({}) = @c0`, say), so any sort is valid. In a template it must be the type
/// variable: [specialize_template_typing] substitutes only that variable, so a `Bool` default
/// would stay `Bool` in every instance. The function-update template has two type variables and
/// no such node, so it keeps the `Bool` default.
///
/// [specialize_template_typing]: crate::specialize_template_typing
fn underdetermined_default_sort(
    ctx: &mut TypeCheckContext,
    spec: &UntypedDataSpecification,
    role: EquationRole,
) -> ResolvedSortId {
    if let EquationRole::Template(_) = role
        && let [type_var_id] = *spec
            .type_var_declarations
            .iter()
            .filter_map(|decl| decl.id)
            .collect::<Vec<_>>()
    {
        return ctx.sorts.var(type_var_id);
    }

    ctx.sorts.bool_sort()
}

/// The typing of the user equation `key`: the id of its `eqn` block and its id within that block,
/// as assigned by [assign_declaration_ids](crate::assign_declaration_ids). Memoized in
/// [TypeCheckContext::equation_typing].
pub(crate) fn infer_equation_typing(
    ctx: &mut TypeCheckContext,
    spec: &UntypedDataSpecification,
    key: (EqnSpecId, EquationId),
) -> Result<Arc<EquationTyping>, InferenceError> {
    infer_equation_typing_cached(ctx, spec, EquationRole::User, spec, |ctx| &mut ctx.equation_typing, key)
}

/// Infers the typing of every user equation into [TypeCheckContext::equation_typing], from which
/// lowering reads it. Returns the error of the first equation that does not type check.
/// [typecheck_system_equations] does the same for the system equations.
pub(crate) fn typecheck_equations(
    ctx: &mut TypeCheckContext,
    spec: &UntypedDataSpecification,
) -> Result<(), InferenceError> {
    for eqn_spec in &spec.equation_declarations {
        let eqn_spec_id = eqn_spec
            .id
            .expect("assign_declaration_ids ran before typecheck_equations");
        for equation in &eqn_spec.equations {
            let equation_id = equation
                .id
                .expect("assign_declaration_ids ran before typecheck_equations");
            infer_equation_typing(ctx, spec, (eqn_spec_id, equation_id))?;
        }
    }
    Ok(())
}

/// The typing of the generic equations of one Appendix-B template, in which its type variables
/// are rigid.
#[derive(Clone)]
pub(crate) struct TemplateCheck {
    pub(crate) type_vars: Vec<TypeVarId>,
    /// Nested the same way as the template's own `equation_declarations`.
    pub(crate) typings: Vec<Vec<Arc<EquationTyping>>>,
}

/// Infers the typing of every equation of one Appendix-B container or function-update template.
/// The result is not memoized.
pub(crate) fn typecheck_template_equations(
    ctx: &mut TypeCheckContext,
    template_id: TemplateId,
    template: &UntypedDataSpecification,
) -> Result<TemplateCheck, InferenceError> {
    let type_vars = template
        .type_var_declarations
        .iter()
        .filter_map(|decl| decl.id)
        .collect();

    let mut typings = Vec::with_capacity(template.equation_declarations.len());
    for eqn_spec in &template.equation_declarations {
        let eqn_spec_id = eqn_spec
            .id
            .expect("assign_declaration_ids ran on the template before typecheck_template_equations");
        let mut block = Vec::with_capacity(eqn_spec.equations.len());

        for equation in &eqn_spec.equations {
            let equation_id = equation
                .id
                .expect("assign_declaration_ids ran on the template before typecheck_template_equations");
            block.push(Arc::new(infer_equation(
                ctx,
                template,
                template,
                EquationRole::Template(template_id),
                eqn_spec_id,
                equation_id,
            )?));
        }

        typings.push(block);
    }

    Ok(TemplateCheck { type_vars, typings })
}

/// The typing of the equation `key` of `system`, as [infer_equation_typing] does for user
/// equations. Memoized in [TypeCheckContext::system_equation_typing].
pub(crate) fn infer_system_equation_typing(
    ctx: &mut TypeCheckContext,
    spec: &UntypedDataSpecification,
    system: &UntypedDataSpecification,
    key: (EqnSpecId, EquationId),
) -> Result<Arc<EquationTyping>, InferenceError> {
    infer_equation_typing_cached(
        ctx,
        spec,
        EquationRole::System,
        system,
        |ctx| &mut ctx.system_equation_typing,
        key,
    )
}

/// Infers the typing of every equation of `system` (the basic equations and those generated for
/// structured sorts) into [TypeCheckContext::system_equation_typing], as [typecheck_equations]
/// does for user equations. Template instances are not inferred here:
/// [instantiate_system_equations](crate::instantiate_system_equations) specializes the
/// template's typing instead.
///
/// Requires [resolve_system_signature](crate::resolve_system_signature) to have run, so that
/// every variable sort resolves.
pub(crate) fn typecheck_system_equations(
    ctx: &mut TypeCheckContext,
    spec: &UntypedDataSpecification,
    system: &UntypedDataSpecification,
) -> Result<(), InferenceError> {
    for eqn_spec in &system.equation_declarations {
        let eqn_spec_id = eqn_spec
            .id
            .expect("assign_declaration_ids ran on system before typecheck_system_equations");
        for equation in &eqn_spec.equations {
            let equation_id = equation
                .id
                .expect("assign_declaration_ids ran on system before typecheck_system_equations");
            infer_system_equation_typing(ctx, spec, system, (eqn_spec_id, equation_id))?;
        }
    }
    Ok(())
}

/// Looks up `key` in the cache that `cache` selects, and on a miss infers the equation under
/// `role` and stores the result, an error included. `key` indexes the equations of `indexed`.
fn infer_equation_typing_cached<F>(
    ctx: &mut TypeCheckContext,
    spec: &UntypedDataSpecification,
    role: EquationRole,
    indexed: &UntypedDataSpecification,
    cache: F,
    key: (EqnSpecId, EquationId),
) -> Result<Arc<EquationTyping>, InferenceError>
where
    F: Fn(&mut TypeCheckContext) -> &mut HashMap<(EqnSpecId, EquationId), Result<Arc<EquationTyping>, InferenceError>>,
{
    let (eqn_spec_id, equation_id) = key;

    debug_assert!(
        indexed
            .equation_declarations
            .get(*eqn_spec_id)
            .is_some_and(|eqn_spec| *equation_id < eqn_spec.equations.len()),
        "equation typing key {key:?} must index an equation of the specification"
    );

    if let Some(value) = cache(ctx).get(&key) {
        return value.clone();
    }

    let value = infer_equation(ctx, spec, indexed, role, eqn_spec_id, equation_id).map(Arc::new);
    cache(ctx).insert(key, value.clone());
    value
}

/// Infers the typing of the equation `equation_id` of block `eqn_spec_id` of `indexed`. Sorts
/// are resolved against `spec`, which is `indexed` itself except under [EquationRole::System].
///
/// The two sides need not have the same sort, only a common supersort: in `eqn f = 1;` with
/// `f: Nat`, the right-hand side is a `Pos` that is upcast.
fn infer_equation(
    ctx: &mut TypeCheckContext,
    spec: &UntypedDataSpecification,
    indexed: &UntypedDataSpecification,
    role: EquationRole,
    eqn_spec_id: EqnSpecId,
    equation_id: EquationId,
) -> Result<EquationTyping, InferenceError> {
    let eqn_spec = &indexed.equation_declarations[eqn_spec_id];
    let equation = &eqn_spec.equations[equation_id];

    let declared_scope: Vec<(VarId, ResolvedSortId)> = eqn_spec
        .variables
        .iter()
        .map(|var| {
            let var_id = var
                .var_id
                .expect("resolve_data_specification_variables ran before inference");
            (var_id, query_sort_of_equation_var(ctx, spec, role, var_id, &var.sort))
        })
        .collect();

    infer(
        ctx,
        spec,
        role,
        &declared_scope,
        Roots::equation(equation),
        &equation.span,
    )
}

/// Infers the typing of the standalone expression `expr`, which may not contain free variables.
pub(crate) fn infer_expression(
    ctx: &mut TypeCheckContext,
    spec: &UntypedDataSpecification,
    expr: &DataExpr,
) -> Result<EquationTyping, InferenceError> {
    infer_expression_in_scope(ctx, spec, expr, &[], None)
}

/// Infers the typing of `expr` in which the variables of `declared_scope` have the given sorts.
/// When `expected` is given, the sort of `expr` must be a subsort of it.
pub(crate) fn infer_expression_in_scope(
    ctx: &mut TypeCheckContext,
    spec: &UntypedDataSpecification,
    expr: &DataExpr,
    declared_scope: &[(VarId, ResolvedSortId)],
    expected: Option<ResolvedSortId>,
) -> Result<EquationTyping, InferenceError> {
    let roots = match expected {
        Some(expected) => Roots::ExpressionAgainst { expr, expected },
        None => Roots::Expression(expr),
    };

    infer(ctx, spec, EquationRole::User, declared_scope, roots, &expr.span)
}

/// The expressions one inference run covers.
#[derive(Clone, Copy)]
pub(crate) enum Roots<'a> {
    /// The three sides of an equation, joined through a common supersort.
    Equation {
        condition: Option<&'a DataExpr>,
        lhs: &'a DataExpr,
        rhs: &'a DataExpr,
    },
    /// A single standalone expression, typed on its own.
    Expression(&'a DataExpr),
    /// A single expression whose sort must be a subsort of `expected`.
    ExpressionAgainst {
        expr: &'a DataExpr,
        expected: ResolvedSortId,
    },
}

impl<'a> Roots<'a> {
    /// The roots of `equation`.
    pub(crate) fn equation(equation: &'a EqnDecl) -> Self {
        Roots::Equation {
            condition: equation.condition.as_ref(),
            lhs: &equation.lhs,
            rhs: &equation.rhs,
        }
    }

    /// The root expressions, in [ExprId] order: an equation's condition (if any), then its
    /// left-hand side, then its right-hand side.
    pub(crate) fn exprs(self) -> impl Iterator<Item = &'a DataExpr> {
        let (condition, first, second) = match self {
            Roots::Equation { condition, lhs, rhs } => (condition, lhs, Some(rhs)),
            Roots::Expression(expr) | Roots::ExpressionAgainst { expr, .. } => (None, expr, None),
        };
        condition.into_iter().chain(std::iter::once(first)).chain(second)
    }
}

/// The plain text of the roots in messages: `lhs = rhs` for an equation (its condition is left
/// out), or the expression itself.
impl fmt::Display for Roots<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Roots::Equation { lhs, rhs, .. } => write!(f, "{lhs} = {rhs}"),
            Roots::Expression(expr) | Roots::ExpressionAgainst { expr, .. } => write!(f, "{expr}"),
        }
    }
}

/// Generates the constraints of `roots`, solves them by ranked backtracking and returns the
/// typing of the least solution. The variables of `declared_scope` have the given sorts.
/// `equation_span` is reported when no unique least solution exists.
fn infer<'a>(
    ctx: &mut TypeCheckContext,
    spec: &'a UntypedDataSpecification,
    role: EquationRole,
    declared_scope: &[(VarId, ResolvedSortId)],
    roots: Roots<'a>,
    equation_span: &Span,
) -> Result<EquationTyping, InferenceError> {
    debug!("typing '{roots}'");

    let mut unifier = Unifier::new();

    // A `Resolved` node's own declaration `VarId` looks itself up here directly.
    let mut declared_sorts = HashMap::new();
    for &(declaration, sort) in declared_scope {
        let node = unifier.resolved_node(sort);
        declared_sorts.insert(declaration, node);
    }

    // Cloned out of the context because the generator needs the context
    // mutably.
    let signature = Arc::clone(ctx.signature.as_ref().expect("build_signature ran before inference"));

    let mut generator = ConstraintGenerator {
        ctx: &mut *ctx,
        spec,
        signature,
        declared_sorts,
        unifier: &mut unifier,
        expr_sorts: Vec::new(),
        names: HashMap::new(),
        constraints: Vec::new(),
    };

    // So a `NoTyping` failure can blame the sort inference was actually asked to match, when one
    // was given.
    let expected_sort = match &roots {
        Roots::ExpressionAgainst { expected, .. } => Some(*expected),
        Roots::Equation { .. } | Roots::Expression(_) => None,
    };

    let generated = match roots {
        Roots::Equation { condition, lhs, rhs } => generator.generate(condition, lhs, rhs),
        Roots::Expression(expr) => generator.generate_expression(expr),
        Roots::ExpressionAgainst { expr, expected } => generator.generate_against(expr, expected),
    };

    match generated {
        Ok(()) => {}
        Err(GenFailure::InvalidBinderSort(sort, span)) => {
            debug!(
                "rejected '{}', its binder sort '{sort}' is not a valid variable sort",
                roots
            );
            return Err(InferenceError::InvalidBinderSort {
                sort,
                expression: roots.to_string(),
                span,
            });
        }
        Err(GenFailure::Error(error)) => {
            debug!("constraint generation failed for '{}': {error}", roots);
            return Err(error);
        }
    }

    // Drop the generator's borrow of the context; the solver needs the
    // interner mutably to intern widened and extracted sorts.
    let ConstraintGenerator {
        expr_sorts,
        names,
        constraints,
        ..
    } = generator;

    // Merge the `Sub`s that widen into a shared free variable into one `Join`,
    // so their common supersort is computed in one step instead of order-
    // sensitively.
    let constraints = merge_shared_subs(constraints, &mut unifier);
    trace!(
        "generated {} constraint(s) over {} expression node(s)",
        constraints.len(),
        expr_sorts.len()
    );

    let default_sort = underdetermined_default_sort(ctx, spec, role);

    let mut solver = Solver {
        sorts: &mut ctx.sorts,
        unifier: &mut unifier,
        constraints: &constraints,
        expr_sorts: &expr_sorts,
        base_names: &names,
        choices: Vec::new(),
        measure: Vec::new(),
        best: None,
        default_sort,
    };
    solver.solve(0);

    // A push/pop mismatch on a dead-end branch never reaches `leaf()`'s
    // balance check, yet would corrupt the measure prefix of every later
    // branch — a silently wrong "best" typing rather than a crash.
    debug_assert!(
        solver.measure.is_empty() && solver.choices.is_empty(),
        "the solver unwinds its measure and choice stacks"
    );

    match solver.best {
        None => {
            debug!("no valid sort assignment for '{}'", roots);
            Err(InferenceError::NoTyping {
                expression: roots.to_string(),
                sort: expected_sort.map(|sort| DisplaySortContext::new(ctx, spec, sort).to_string()),
                span: equation_span.clone(),
            })
        }
        Some(best) if best.duplicate => {
            debug!("two solutions tie at measure {:?} for '{}'", best.measure, roots);
            Err(InferenceError::AmbiguousExpression {
                expression: roots.to_string(),
                span: equation_span.clone(),
            })
        }
        Some(best) => match best.typing {
            None => {
                debug!("the best solution leaves a sort free in '{}'", roots);
                Err(InferenceError::UnderdeterminedSort {
                    expression: roots.to_string(),
                    span: equation_span.clone(),
                })
            }
            Some((sorts, names)) => {
                // The contract of the typing: one sort per
                // expression node, and name targets only for existing nodes.
                debug_assert_eq!(sorts.len(), expr_sorts.len(), "one inferred sort per expression node");
                debug_assert!(
                    names.keys().all(|id| **id < sorts.len()),
                    "every name target keys an expression node"
                );

                let typing = EquationTyping { sorts, names };
                debug!(
                    "solved '{}' at measure {:?}",
                    TypedRoots::new(roots, ctx, spec, &typing),
                    best.measure
                );
                if log::log_enabled!(log::Level::Trace) {
                    for &(declaration, sort) in declared_scope {
                        trace!(
                            "   variable {declaration:?}: {}",
                            DisplaySortContext::new(ctx, spec, sort)
                        );
                    }
                    for_each_expr_node(roots.exprs(), |id, expr| {
                        trace!("   '{expr}': {}", DisplaySortContext::new(ctx, spec, typing.sorts[*id]));
                    });
                }
                Ok(typing)
            }
        },
    }
}

/// Replaces every group of two or more `Sub` constraints that widen into the same free variable
/// by one [Join], at the position of the group's last member.
///
/// Such a variable is a shared parameter: an operand of a polymorphic built-in (`==`, `<`, `if`,
/// ...), the element of a set or bag literal, or the common sort of an equation's two sides.
/// Solved one at a time, the first `Sub` binds the variable to its own source, which a later
/// source may not fit into, and the search backtracks. A join computes the least common
/// supersort in one step. The parameters of an overloaded name are distinct fresh variables, so
/// they are never grouped.
fn merge_shared_subs(constraints: Vec<Constraint>, unifier: &mut Unifier) -> Vec<Constraint> {
    // Group the `Sub` indices by the union-find root of their free-variable
    // target. A bound (concrete) target has no root and is never grouped.
    let mut groups: HashMap<u32, Vec<usize>> = HashMap::new();
    for (index, constraint) in constraints.iter().enumerate() {
        if let Constraint::Sub(sub) = constraint
            && let Some(root) = unifier.free_root(sub.rhs)
        {
            groups.entry(root).or_default().push(index);
        }
    }

    // Build one `Join` per group of two or more, placed at the last member's
    // position (by then every source's own sort is determined); the earlier
    // members are dropped.
    let mut joins: HashMap<usize, Join> = HashMap::new();
    let mut dropped = vec![false; constraints.len()];
    for indices in groups.into_values() {
        if indices.len() < 2 {
            continue;
        }
        let sources = indices
            .iter()
            .map(|&index| match &constraints[index] {
                Constraint::Sub(sub) => sub.lhs,
                _ => unreachable!("only Sub indices are grouped"),
            })
            .collect();
        let last = *indices.last().expect("a merged group has at least two members");
        // Every member's target denotes the same shared class; take one.
        let target = match &constraints[last] {
            Constraint::Sub(sub) => sub.rhs,
            _ => unreachable!("only Sub indices are grouped"),
        };
        for &index in &indices {
            dropped[index] = true;
        }
        joins.insert(last, Join { sources, target });
    }

    if joins.is_empty() {
        return constraints;
    }

    // Rebuild in the original order: a grouped `Sub` becomes its group's `Join`
    // at the last member and vanishes at the earlier members; everything else
    // is untouched.
    let mut result = Vec::with_capacity(constraints.len());
    for (index, constraint) in constraints.into_iter().enumerate() {
        if let Some(join) = joins.remove(&index) {
            result.push(Constraint::Join(join));
        } else if !dropped[index] {
            result.push(constraint);
        }
    }
    result
}

/// The kind of a number literal: `0` is natural, every other literal positive.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum LitKind {
    Positive,
    Natural,
}

/// Requires the sort of `lhs` to be a subsort of `rhs`, modelling the implicit
/// upcasts that mCRL2 inserts (a `Nat` argument may be passed where `Int` is
/// expected).
struct SubConstraint {
    lhs: InferSortId,
    rhs: InferSortId,
}

/// Requires `sort` to be a number sort admitting the literal kind.
struct LitConstraint {
    sort: InferSortId,
    kind: LitKind,
}

/// The overload set of a name with several candidates; the solver commits to
/// exactly one disjunct per solution.
struct Disjunction {
    /// The `Id` node whose chosen [NameTarget] is recorded per solution.
    expr: ExprId,
    /// The sort node of that `Id` node.
    sort: InferSortId,
    disjuncts: Vec<(NameTarget, InferSortId)>,
}

/// The two readings of a set/bag comprehension `{ x: S | e }`: a `Bool` body
/// denotes a `Set(S)`, a `Nat` or `Pos` body the multiplicities of a `Bag(S)`.
/// Which reading applies follows from the solved body sort; lowering
/// derives the binder kind from the node's sort and inserts the `Pos` → `Nat`
/// coercion on a positive body.
struct Comprehension {
    /// The sort node of the predicate (or count) body.
    body: InferSortId,
    /// The sort node of the comprehension expression itself.
    node: InferSortId,
    /// The resolved sort of the bound variable.
    element: ResolvedSortId,
}

/// Requires `target` to be a common supersort of the `sources`, preferring their least common
/// supersort. Replaces the `Sub` constraints of [merge_shared_subs]. Contributes one measure
/// component per source, the widening distance of that source into `target`, all at the
/// position of the join.
struct Join {
    /// The branch sort nodes joined into `target`, in generation order.
    sources: Vec<InferSortId>,
    /// The shared variable the sources widen into (e.g. an `if`'s result).
    target: InferSortId,
}

/// One constraint of an equation. Constraints are solved in generation order, which keeps the
/// search small: the arguments of an application are generated before its function, so most
/// overloads of the function fail to unify against the already bound argument sorts at once.
enum Constraint {
    Sub(SubConstraint),
    Lit(LitConstraint),
    Disjunction(Disjunction),
    Comprehension(Comprehension),
    Join(Join),
}

/// Why constraint generation stopped early.
enum GenFailure {
    /// A binder declares a sort that is not a valid variable sort (see
    /// [is_supported_binder_sort]): the text of that sort and the span of the binder.
    InvalidBinderSort(String, Span),
    Error(InferenceError),
}

/// Walks the lowered expressions of one inference run and emits their constraints. A fact that
/// holds in every solution (an applied expression has a function sort, a condition is `Bool`) is
/// unified at once, so its failure is reported as a specific error.
struct ConstraintGenerator<'a> {
    /// Mutable because binder sorts are resolved, and hence interned, during the walk.
    ctx: &'a mut TypeCheckContext,
    /// The specification sorts are resolved against.
    spec: &'a UntypedDataSpecification,
    /// The signature of `ctx`, cloned out so that `ctx` can be borrowed mutably.
    signature: Arc<Signature>,
    /// The sort node of every variable in scope, keyed by its declaration [VarId].
    declared_sorts: HashMap<VarId, InferSortId>,
    unifier: &'a mut Unifier,
    /// The sort node of every expression visited so far, indexed by [ExprId]. [Self::visit]
    /// visits the children in [for_each_expr_child]'s order, so the ids agree with
    /// [for_each_expr_node].
    expr_sorts: Vec<InferSortId>,
    /// The targets of the names with a single candidate; the solver adds the choices of the
    /// disjunctions.
    names: HashMap<ExprId, NameTarget>,
    constraints: Vec<Constraint>,
}

impl<'a> ConstraintGenerator<'a> {
    /// Emits the constraints of an equation: the condition must be `Bool`, and both sides must
    /// widen into a shared fresh variable.
    fn generate(
        &mut self,
        condition: Option<&'a DataExpr>,
        lhs: &'a DataExpr,
        rhs: &'a DataExpr,
    ) -> Result<(), GenFailure> {
        // Checked once at the roots: the property is subtree-closed, and
        // re-checking per node in `visit` would be quadratic on the deep
        // expressions where solving is already expensive.
        debug_assert!(
            condition.is_none_or(is_lowered) && is_lowered(lhs) && is_lowered(rhs),
            "inference requires lowered expressions"
        );

        if let Some(condition) = condition {
            let sort = self.visit(condition)?;
            let bool_node = self.unifier.resolved_node(self.ctx.sorts.bool_sort());
            if !self.unifier.unify(&self.ctx.sorts, sort, bool_node) {
                return Err(GenFailure::Error(InferenceError::ConditionNotBool {
                    condition: condition.to_string(),
                    span: condition.span.clone(),
                }));
            }
        }

        let lhs_sort = self.visit(lhs)?;
        let rhs_sort = self.visit(rhs)?;
        let joined = self.unifier.fresh_var();
        self.constraints.push(Constraint::Sub(SubConstraint {
            lhs: lhs_sort,
            rhs: joined,
        }));
        self.constraints.push(Constraint::Sub(SubConstraint {
            lhs: rhs_sort,
            rhs: joined,
        }));
        Ok(())
    }

    /// Emits the constraints of a standalone expression, without any constraint on its own sort.
    fn generate_expression(&mut self, expr: &'a DataExpr) -> Result<(), GenFailure> {
        debug_assert!(is_lowered(expr), "inference requires lowered expressions");

        self.visit(expr)?;
        Ok(())
    }

    /// Emits the constraints of a standalone expression whose sort must be a subsort of
    /// `expected`.
    fn generate_against(&mut self, expr: &'a DataExpr, expected: ResolvedSortId) -> Result<(), GenFailure> {
        debug_assert!(is_lowered(expr), "inference requires lowered expressions");

        let sort = self.visit(expr)?;
        let target = self.unifier.resolved_node(expected);
        self.constraints
            .push(Constraint::Sub(SubConstraint { lhs: sort, rhs: target }));
        Ok(())
    }

    /// Assigns `expr` the next [ExprId], emits the constraints of its subtree and returns its
    /// sort node.
    fn visit(&mut self, expr: &'a DataExpr) -> Result<InferSortId, GenFailure> {
        let id = ExprId::new(self.expr_sorts.len());
        let node = self.unifier.fresh_var();
        self.expr_sorts.push(node);

        match &expr.node {
            DataExprKind::Id(name) => self.gen_name(id, node, name, None, &expr.span)?,
            DataExprKind::Resolved(name, declaration) => {
                self.gen_name(id, node, name, Some(declaration.node), &expr.span)?
            }
            DataExprKind::Number(value) => {
                // The grammar allows leading zeros, so `00` is zero as well.
                let kind = if value.bytes().all(|digit| digit == b'0') {
                    LitKind::Natural
                } else {
                    LitKind::Positive
                };
                self.constraints
                    .push(Constraint::Lit(LitConstraint { sort: node, kind }));
            }
            DataExprKind::Bool(_) => {
                let bool_node = self.unifier.resolved_node(self.ctx.sorts.bool_sort());
                self.bind_fresh(node, bool_node);
            }
            DataExprKind::EmptyList => {
                let element = self.unifier.fresh_var();
                let list = self.unifier.generic(ComplexSort::List, element);
                self.bind_fresh(node, list);
            }
            // The enumerated and empty set/bag literals take the *finite*
            // container sort; where a `Set`/`Bag` is expected, the sub-sort
            // constraints widen `FSet(S) <= Set(S)` (`FBag(S) <= Bag(S)`) at
            // the point of use, matching mCRL2's upcast of an enumeration.
            DataExprKind::EmptySet => {
                let element = self.unifier.fresh_var();
                let set = self.unifier.generic(ComplexSort::FSet, element);
                self.bind_fresh(node, set);
            }
            DataExprKind::EmptyBag => {
                let element = self.unifier.fresh_var();
                let bag = self.unifier.generic(ComplexSort::FBag, element);
                self.bind_fresh(node, bag);
            }
            DataExprKind::Set(members) => {
                // The members share one element node into which each may be
                // upcast, so the solved element sort is the least common
                // supersort of the member sorts.
                let element = self.unifier.fresh_var();
                for member in members {
                    let member_sort = self.visit(member)?;
                    self.constraints.push(Constraint::Sub(SubConstraint {
                        lhs: member_sort,
                        rhs: element,
                    }));
                }
                let set = self.unifier.generic(ComplexSort::FSet, element);
                self.bind_fresh(node, set);
            }
            DataExprKind::Bag(members) => {
                let element = self.unifier.fresh_var();
                let nat = self.unifier.resolved_node(self.ctx.sorts.nat_sort());
                for member in members {
                    let member_sort = self.visit(&member.expr)?;
                    self.constraints.push(Constraint::Sub(SubConstraint {
                        lhs: member_sort,
                        rhs: element,
                    }));
                    // A multiplicity is a natural number; a `Pos` count is
                    // upcast, anything else is an error.
                    let count_sort = self.visit(&member.multiplicity)?;
                    self.constraints.push(Constraint::Sub(SubConstraint {
                        lhs: count_sort,
                        rhs: nat,
                    }));
                }
                let bag = self.unifier.generic(ComplexSort::FBag, element);
                self.bind_fresh(node, bag);
            }
            DataExprKind::SetBagComp { variable, predicate } => {
                // The bound variable is in scope for the predicate only; it has no [ExprId] of
                // its own, like every other binder here.
                let comprehension = self.with_binder_scope(std::slice::from_ref(variable), |this, sorts| {
                    let body = this.visit(predicate)?;
                    Ok(Comprehension {
                        body,
                        node,
                        element: sorts[0],
                    })
                })?;
                self.constraints.push(Constraint::Comprehension(comprehension));
            }
            DataExprKind::Application { function, arguments } => {
                // The arguments are visited (and hence constrained) before the
                // applied function, so the function's overload disjunction is
                // solved against already-bound argument sorts.
                let mut parameters = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    let argument_sort = self.visit(argument)?;
                    // The parameter is a fresh variable rather than the
                    // argument sort itself, so the argument may be upcast into
                    // the parameter the overload expects.
                    let parameter = self.unifier.fresh_var();
                    self.constraints.push(Constraint::Sub(SubConstraint {
                        lhs: argument_sort,
                        rhs: parameter,
                    }));
                    parameters.push(parameter);
                }
                let function_sort = self.visit(function)?;
                let expected = self.unifier.function(parameters, node);
                if !self.unifier.unify(&self.ctx.sorts, function_sort, expected) {
                    return Err(GenFailure::Error(InferenceError::NotAFunction {
                        expr: function.to_string(),
                        span: function.span.clone(),
                    }));
                }
            }
            DataExprKind::Lambda { variables, body } => {
                // The result is a function from the bound variables' declared
                // sorts to the body's sort.
                let function_sort = self.with_binder_scope(variables, |this, sorts| {
                    let body_sort = this.visit(body)?;
                    let parameters = sorts.iter().map(|&sort| this.unifier.resolved_node(sort)).collect();
                    Ok(this.unifier.function(parameters, body_sort))
                })?;
                self.bind_fresh(node, function_sort);
            }
            DataExprKind::Quantifier { op: _, variables, body } => {
                // A `forall`/`exists` is `Bool`, and requires its body to be
                // `Bool` too (mCRL2 checks both with `TypeMatchA(Bool, ..)`).
                let bool_node = self.unifier.resolved_node(self.ctx.sorts.bool_sort());
                self.with_binder_scope(variables, |this, _sorts| {
                    let body_sort = this.visit(body)?;
                    if !this.unifier.unify(&this.ctx.sorts, body_sort, bool_node) {
                        return Err(GenFailure::Error(InferenceError::QuantifierNotBool {
                            body: body.to_string(),
                            span: body.span.clone(),
                        }));
                    }
                    Ok(())
                })?;
                self.bind_fresh(node, bool_node);
            }
            DataExprKind::Whr { expr, assignments } => {
                // Only the body sees the bindings, so every right-hand side is visited in the
                // outer scope first. A `whr` variable declares no sort: it takes the sort node of
                // its right-hand side.
                let mut bindings = Vec::with_capacity(assignments.len());
                for assignment in assignments {
                    let value_node = self.visit(&assignment.expr)?;
                    let var_id = assignment.id.expect(
                        "resolve_data_specification_variables/resolve_process_variables/... ran before inference",
                    );
                    bindings.push((var_id, value_node));
                }
                for &(var_id, value_node) in &bindings {
                    self.declared_sorts.insert(var_id, value_node);
                }
                let body_sort = self.visit(expr)?;
                for &(var_id, _) in &bindings {
                    self.declared_sorts.remove(&var_id);
                }
                self.bind_fresh(node, body_sort);
            }
            DataExprKind::List(_)
            | DataExprKind::Unary { .. }
            | DataExprKind::Binary { .. }
            | DataExprKind::FunctionUpdate { .. } => {
                unreachable!("lowering rewrote this expression form")
            }
        }

        Ok(node)
    }

    /// Binds the fresh sort node of the current expression to `sort`;
    /// infallible because a fresh variable unifies with any sort.
    fn bind_fresh(&mut self, node: InferSortId, sort: InferSortId) {
        let unified = self.unifier.unify(&self.ctx.sorts, node, sort);
        debug_assert!(unified, "a fresh variable unifies with any sort");
    }

    /// Calls `f` with the declared sorts of `variables` in scope, and passes it those sorts.
    /// Fails when a sort is not a valid variable sort (see [Self::binder_sort]). Every binder has
    /// its own [VarId], so a nested binder with the same name does not overwrite an outer one.
    fn with_binder_scope<T, F>(&mut self, variables: &'a [IdDecl], f: F) -> Result<T, GenFailure>
    where
        F: FnOnce(&mut Self, &[ResolvedSortId]) -> Result<T, GenFailure>,
    {
        let mut sorts = Vec::with_capacity(variables.len());
        let mut var_ids = Vec::with_capacity(variables.len());
        for variable in variables {
            let sort = self.binder_sort(&variable.sort, &variable.identifier.span)?;
            let node = self.unifier.resolved_node(sort);
            let var_id = variable
                .var_id
                .expect("resolve_data_specification_variables/resolve_process_variables/... ran before inference");
            self.declared_sorts.insert(var_id, node);
            var_ids.push(var_id);
            sorts.push(sort);
        }

        let result = f(self, &sorts);

        for var_id in var_ids {
            self.declared_sorts.remove(&var_id);
        }

        result
    }

    /// Resolves the declared `sort` of a binder, or fails with `span` when it is not a valid
    /// variable sort (see [is_supported_binder_sort]).
    fn binder_sort(&mut self, sort: &SortExpression, span: &Span) -> Result<ResolvedSortId, GenFailure> {
        if !is_supported_binder_sort(sort) {
            return Err(GenFailure::InvalidBinderSort(sort.to_string(), span.clone()));
        }
        Ok(resolve_sort(self.ctx, self.spec, sort))
    }

    /// Binds the sort node `node` of the name `name` with id `id`, or emits a [Disjunction].
    ///
    /// A variable (`declaration` is its binder's [VarId]) has the sort in `self.declared_sorts`.
    /// Any other name has the overloads that [Self::push_signature_disjuncts] finds: none is an
    /// error, one is bound at once, and several become a disjunction for the solver.
    fn gen_name(
        &mut self,
        id: ExprId,
        node: InferSortId,
        name: &'a str,
        declaration: Option<VarId>,
        span: &Span,
    ) -> Result<(), GenFailure> {
        if let Some(declaration) = declaration {
            debug_assert!(
                self.declared_sorts.contains_key(&declaration),
                "variable resolution bound {name:?} to {declaration:?}, which is not in scope"
            );
        }

        if let Some(sort) = declaration.and_then(|declaration| self.declared_sorts.get(&declaration)) {
            self.names.insert(id, NameTarget::Variable);
            self.bind_fresh(node, *sort);
            return Ok(());
        }

        let mut disjuncts: Vec<(NameTarget, InferSortId)> = Vec::new();
        let signature = Arc::clone(&self.signature);
        self.push_signature_disjuncts(&signature, name, &mut disjuncts);

        match disjuncts.as_slice() {
            [] => Err(GenFailure::Error(InferenceError::UndeclaredName {
                name: name.to_string(),
                span: span.clone(),
            })),
            [(target, sort)] => {
                self.names.insert(id, *target);
                self.bind_fresh(node, *sort);
                Ok(())
            }
            _ => {
                trace!("name '{name}' has {} candidate(s)", disjuncts.len());
                self.constraints.push(Constraint::Disjunction(Disjunction {
                    expr: id,
                    sort: node,
                    disjuncts,
                }));
                Ok(())
            }
        }
    }

    /// Pushes every overload of `name` in `signature` onto `disjuncts`: the constructors and
    /// mappings once each, and a fresh instance of every polymorphic scheme.
    fn push_signature_disjuncts(
        &mut self,
        signature: &Arc<Signature>,
        name: &str,
        disjuncts: &mut Vec<(NameTarget, InferSortId)>,
    ) {
        for overloads in [signature.constructors.get(name), signature.mappings.get(name)]
            .into_iter()
            .flatten()
        {
            for &overload in overloads {
                let target = NameTarget::Op { sort: overload };

                // The user and system specifications may declare the same
                // symbol; a duplicate disjunct would misreport ambiguity.
                if !disjuncts.iter().any(|(existing, _)| *existing == target) {
                    disjuncts.push((target, self.unifier.resolved_node(overload)));
                }
            }
        }

        for scheme in signature.schemes.get(name).into_iter().flatten() {
            let instance = self.instantiate_scheme(scheme.sort, &mut HashMap::new());
            disjuncts.push((NameTarget::Builtin, instance));
        }
    }

    /// A fresh instance of the scheme sort `sort`: every [ResolvedSort::TypeVar] in it becomes a
    /// fresh unification variable, recorded in `type_vars` so that all its occurrences share it.
    /// In `in: S # List(S) -> Bool`, both occurrences of `S` become the same variable.
    fn instantiate_scheme(
        &mut self,
        sort: ResolvedSortId,
        type_vars: &mut HashMap<TypeVarId, InferSortId>,
    ) -> InferSortId {
        match self.ctx.sorts.get(sort).clone() {
            ResolvedSort::TypeVar(id) => *type_vars.entry(id).or_insert_with(|| self.unifier.fresh_var()),
            ResolvedSort::Container { op, subsort } => {
                let subsort = self.instantiate_scheme(subsort, type_vars);
                self.unifier.generic(op, subsort)
            }
            ResolvedSort::Function { domain, range } => {
                let domain = domain
                    .iter()
                    .map(|&sort| self.instantiate_scheme(sort, type_vars))
                    .collect();
                let range = self.instantiate_scheme(range, type_vars);
                self.unifier.function(domain, range)
            }
            // Already ground — no variable can occur any deeper.
            ResolvedSort::Unit | ResolvedSort::Primitive(_) | ResolvedSort::Def(_) => self.unifier.resolved_node(sort),
        }
    }
}

/// The best solution found so far. Its typing is extracted at once, because backtracking undoes
/// the bindings it is read from.
struct Candidate {
    measure: Vec<u8>,
    /// Whether another leaf reached the same measure; an unbeaten duplicate
    /// means the equation is ambiguous.
    duplicate: bool,
    /// Always `Some`: [Solver::extract] gives every free variable [Solver::default_sort].
    typing: Option<(Vec<ResolvedSortId>, HashMap<ExprId, NameTarget>)>,
}

/// Solves the constraints by ranked backtracking, in order. A disjunction or comprehension tries
/// every alternative; a sub, literal or join constraint tries its resolutions cheapest first and
/// stops at the first that reaches a leaf.
///
/// Every sub and literal constraint contributes one component to the measure of a solution, and
/// a join one per source, with `0` best. Solutions compare lexicographically, earlier
/// constraints first, and the least one is the most specific typing. Disjunctions and
/// comprehensions contribute no component, so two leaves through different overloads can tie:
/// a tie for the least measure is an ambiguity.
struct Solver<'a> {
    sorts: &'a mut SortInterner,
    unifier: &'a mut Unifier,
    constraints: &'a [Constraint],
    expr_sorts: &'a [InferSortId],
    base_names: &'a HashMap<ExprId, NameTarget>,
    /// The disjunct chosen per disjunction on the current branch.
    choices: Vec<(ExprId, NameTarget)>,
    /// The measure components pushed on the current branch.
    measure: Vec<u8>,
    best: Option<Candidate>,
    /// What [Solver::extract] substitutes for a sort variable still free at a
    /// leaf; see [underdetermined_default_sort].
    default_sort: ResolvedSortId,
}

impl Solver<'_> {
    /// Solves the constraints from `index` onward; returns whether any leaf
    /// was reached below this point.
    fn solve(&mut self, index: usize) -> bool {
        if self.dominated() {
            return false;
        }
        let Some(constraint) = self.constraints.get(index) else {
            self.leaf();
            return true;
        };
        match constraint {
            Constraint::Disjunction(disjunction) => self.solve_disjunction(disjunction, index),
            Constraint::Sub(sub) => self.solve_sub(sub, index),
            Constraint::Lit(lit) => self.solve_lit(lit, index),
            Constraint::Comprehension(comprehension) => self.solve_comprehension(comprehension, index),
            Constraint::Join(join) => self.solve_join(join, index),
        }
    }

    /// Binds `target` to the least common supersort of the `sources` and solves the rest. When a
    /// source is not ground, the sources have no least common supersort that lowering can
    /// materialize, or the rest has no solution under it, [Self::solve_join_seq] decides instead.
    fn solve_join(&mut self, join: &Join, index: usize) -> bool {
        let resolved: Option<Vec<ResolvedSortId>> = join
            .sources
            .iter()
            .map(|&source| self.unifier.resolve(self.sorts, source))
            .collect();
        let Some(resolved) = resolved else {
            return self.solve_join_seq(&join.sources, join.target, 0, index);
        };

        let mut lub = resolved[0];
        for &next in &resolved[1..] {
            match self.sorts.join(lub, next) {
                Some(joined) => lub = joined,
                // Not joinable by the simple lattice (e.g. unequal element
                // sorts): the per-source widening decides the case.
                None => return self.solve_join_seq(&join.sources, join.target, 0, index),
            }
        }

        // `join` also relates sorts (container-element covariance, function
        // contravariance) that lowering cannot materialize; a `lub` reachable
        // only through one of those falls back to the per-source widening,
        // whose enumeration only ever offers materializable candidates.
        if !resolved.iter().all(|&source| self.sorts.is_materializable(source, lub)) {
            return self.solve_join_seq(&join.sources, join.target, 0, index);
        }

        // A later constraint on `target`, such as an enclosing set or bag literal, may need a
        // strict supersort of `lub`; the per-source widening below can find one.
        let snapshot = self.unifier.snapshot();
        let lub_node = self.unifier.resolved_node(lub);
        if self.unifier.unify(self.sorts, join.target, lub_node) {
            // The component of each source is its distance to `lub`, as in `solve_widening`.
            // Every source is materializable into `lub`, so its interior distance is 0.
            for &source in &resolved {
                let (head, _interior) = self
                    .sorts
                    .widening_distance(source, lub)
                    .expect("materializable into lub, hence comparable");
                self.measure.push(head);
            }

            let found = self.solve(index + 1);
            for _ in &resolved {
                self.measure.pop();
            }

            if found {
                return true;
            }
        }
        self.unifier.rollback_to(snapshot);

        self.solve_join_seq(&join.sources, join.target, 0, index)
    }

    /// Widens the sources from index `i` onward into `target` one at a time with
    /// [Self::solve_widening], then solves the constraints after `index`.
    fn solve_join_seq(&mut self, sources: &[InferSortId], target: InferSortId, i: usize, index: usize) -> bool {
        let Some(&source) = sources.get(i) else {
            return self.solve(index + 1);
        };
        self.solve_widening(source, target, |this| {
            this.solve_join_seq(sources, target, i + 1, index)
        })
    }

    /// Whether the measure so far is strictly greater than the same-length prefix of the best
    /// solution's measure. Every leaf below then has a greater measure too, so pruning it changes
    /// neither the best solution nor whether it is ambiguous. Without this, every disjunct is
    /// explored to its leaves, which is exponential in the number of overloaded names.
    fn dominated(&self) -> bool {
        match &self.best {
            Some(best) => self.measure.as_slice() > &best.measure[..self.measure.len()],
            None => false,
        }
    }

    /// Commits to one disjunct and solves the remaining constraints; all
    /// disjuncts are explored so equal-measure leaves surface as ambiguity.
    fn solve_disjunction(&mut self, disjunction: &Disjunction, index: usize) -> bool {
        let mut found = false;
        for (target, sort) in &disjunction.disjuncts {
            let snapshot = self.unifier.snapshot();
            if self.unifier.unify(self.sorts, disjunction.sort, *sort) {
                trace!(
                    "solver: committing expression {:?} to disjunct {target:?}",
                    disjunction.expr
                );
                self.choices.push((disjunction.expr, *target));
                found |= self.solve(index + 1);
                self.choices.pop();
            }
            self.unifier.rollback_to(snapshot);
        }
        found
    }

    /// Tries every reading of a comprehension: a `Bool` body makes a `Set`, a `Nat` or `Pos` body
    /// a `Bag`. Like a disjunction it contributes no measure component, so two readings that both
    /// type are an ambiguity.
    fn solve_comprehension(&mut self, comprehension: &Comprehension, index: usize) -> bool {
        let readings = [
            (self.sorts.bool_sort(), ComplexSort::Set),
            (self.sorts.nat_sort(), ComplexSort::Bag),
            (self.sorts.pos_sort(), ComplexSort::Bag),
        ];

        let mut found = false;
        for (body, op) in readings {
            let container = self.sorts.generic(op, comprehension.element);
            let snapshot = self.unifier.snapshot();
            let body_node = self.unifier.resolved_node(body);
            let container_node = self.unifier.resolved_node(container);
            if self.unifier.unify(self.sorts, comprehension.body, body_node)
                && self.unifier.unify(self.sorts, comprehension.node, container_node)
            {
                found |= self.solve(index + 1);
            }
            self.unifier.rollback_to(snapshot);
        }
        found
    }

    fn solve_sub(&mut self, sub: &SubConstraint, index: usize) -> bool {
        self.solve_widening(sub.lhs, sub.rhs, |this| this.solve(index + 1))
    }

    /// Makes `lhs` a subsort of `rhs` and calls `continue_with`. Tries equality first (component
    /// `0`), then the strict supersorts of a bound `lhs`, or else the strict subsorts of a bound
    /// `rhs`, nearest first (component `1 + distance`). Stops at the first attempt for which
    /// `continue_with` reaches a leaf, since every later attempt has a greater component. Fails
    /// when both are unbound variables.
    ///
    /// Ranking by distance matters: a `Pos` argument of `mod` would otherwise be ambiguous
    /// between its `Nat` and `Int` overloads.
    fn solve_widening<F>(&mut self, lhs: InferSortId, rhs: InferSortId, mut continue_with: F) -> bool
    where
        F: FnMut(&mut Self) -> bool,
    {
        let snapshot = self.unifier.snapshot();
        let mut found = false;
        if self.unifier.unify(self.sorts, lhs, rhs) {
            self.measure.push(0);
            found = continue_with(self);
            self.measure.pop();
        }
        self.unifier.rollback_to(snapshot);
        if found {
            return true;
        }

        let pairs: Vec<(InferSortId, InferSortId)> =
            if let Some(supers) = self.unifier.strict_super_sorts(self.sorts, lhs) {
                supers.into_iter().map(|wider| (wider, rhs)).collect()
            } else if let Some(subsorts) = self.unifier.strict_sub_sorts(self.sorts, rhs) {
                subsorts.into_iter().map(|narrower| (lhs, narrower)).collect()
            } else {
                return false;
            };

        for (distance, (lhs, rhs)) in pairs.into_iter().enumerate() {
            let snapshot = self.unifier.snapshot();
            let mut found = false;
            if self.unifier.unify(self.sorts, lhs, rhs) {
                self.measure.push(1 + distance as u8);
                found = continue_with(self);
                self.measure.pop();
            }
            self.unifier.rollback_to(snapshot);
            if found {
                return true;
            }
        }
        false
    }

    fn solve_lit(&mut self, lit: &LitConstraint, index: usize) -> bool {
        match self.unifier.head(lit.sort) {
            InferSort::Resolved(resolved) => {
                let ResolvedSort::Primitive(sort) = *self.sorts.get(resolved) else {
                    return false;
                };
                let Some(generality) = number_generality(sort) else {
                    return false;
                };
                // `0` is not positive, so a natural literal cannot be `Pos`.
                if lit.kind == LitKind::Natural && sort == Sort::Pos {
                    return false;
                }
                self.measure.push(generality as u8);
                let found = self.solve(index + 1);
                self.measure.pop();
                found
            }
            InferSort::Var(_) => {
                let candidates: &[Sort] = match lit.kind {
                    LitKind::Positive => &[Sort::Pos, Sort::Nat, Sort::Int, Sort::Real],
                    LitKind::Natural => &[Sort::Nat, Sort::Int, Sort::Real],
                };
                // Most specific first, so the first success is the best. The component is the
                // generality of the sort, as in the bound case above.
                for &sort in candidates {
                    let snapshot = self.unifier.snapshot();
                    let resolved = self.sorts.primitive(sort);
                    let node = self.unifier.resolved_node(resolved);
                    let unified = self.unifier.unify(self.sorts, lit.sort, node);
                    debug_assert!(unified, "an unbound variable unifies with any sort");
                    let generality = number_generality(sort).expect("the candidates are number sorts");
                    self.measure.push(generality as u8);
                    let found = self.solve(index + 1);
                    self.measure.pop();
                    self.unifier.rollback_to(snapshot);
                    if found {
                        return true;
                    }
                }
                false
            }
            InferSort::Generic { .. } | InferSort::Function { .. } => false,
        }
    }

    /// Records a complete solution: it becomes the best when its measure is less, and marks the
    /// best as a duplicate when it is equal.
    fn leaf(&mut self) {
        debug_assert_eq!(
            self.measure.len(),
            self.constraints
                .iter()
                .map(|constraint| match constraint {
                    Constraint::Sub(_) | Constraint::Lit(_) => 1,
                    // A join contributes one widening component per branch.
                    Constraint::Join(join) => join.sources.len(),
                    Constraint::Disjunction(_) | Constraint::Comprehension(_) => 0,
                })
                .sum::<usize>(),
            "every sub, literal and join-branch contributes exactly one measure component"
        );

        let ordering = match &self.best {
            None => Ordering::Less,
            Some(best) => self.measure.cmp(&best.measure),
        };
        match ordering {
            Ordering::Less => {
                trace!("solver: new best solution at measure {:?}", self.measure);
                let candidate = self.extract();
                self.best = Some(candidate);
            }
            Ordering::Equal => {
                trace!("solver: tie at measure {:?}, ambiguous unless beaten", self.measure);
                self.best.as_mut().expect("a tie requires an incumbent").duplicate = true;
            }
            Ordering::Greater => {}
        }
    }

    /// Reads the solution out of the current bindings. A sort variable that is still free, such
    /// as the element sort of `[]` in `#[]`, becomes [Solver::default_sort].
    fn extract(&mut self) -> Candidate {
        let sorts: Vec<ResolvedSortId> = self
            .expr_sorts
            .iter()
            .map(|&node| self.unifier.resolve_or_default(self.sorts, node, self.default_sort))
            .collect();

        let mut names = self.base_names.clone();
        for &(expr, target) in &self.choices {
            names.insert(expr, target);
        }
        Candidate {
            measure: self.measure.clone(),
            duplicate: false,
            typing: Some((sorts, names)),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use merc_syntax::ComplexSort;
    use merc_syntax::EqnSpecId;
    use merc_syntax::EquationId;
    use merc_syntax::UntypedDataSpecification;

    use crate::DataSpecification;
    use crate::EquationTyping;
    use crate::ExprId;
    use crate::InferenceError;
    use crate::NameTarget;
    use crate::ResolvedSort;
    use crate::ResolvedSortId;
    use crate::Roots;
    use crate::WellTypedError;
    use crate::for_each_expr_node;
    use crate::subtree_sizes;

    fn typed(text: &str) -> DataSpecification {
        DataSpecification::from_untyped(UntypedDataSpecification::parse(text).unwrap())
            .unwrap_or_else(|err| panic!("expected {text} to typecheck, got {err}"))
    }

    fn inference_error(text: &str) -> InferenceError {
        match DataSpecification::from_untyped(UntypedDataSpecification::parse(text).unwrap()) {
            Err(WellTypedError::Inference(error)) => error,
            Err(other) => panic!("expected an inference error for {text}, got {other}"),
            Ok(_) => panic!("expected {text} to be rejected"),
        }
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_infers_basic_equation() {
        let spec = typed("map f: Nat -> Bool; var n: Nat; eqn f(n) = true;");

        // Ids: 0 = `f(n)`, 1 = `n` (arguments before the function), 2 = `f`,
        // 3 = `true`.
        let EquationTyping { sorts, names, .. } = spec.equation_typing((EqnSpecId::new(0), EquationId::new(0)));
        let interner = &spec.context().sorts;
        assert_eq!(sorts[0], interner.bool_sort());
        assert_eq!(sorts[1], interner.nat_sort());
        assert_eq!(sorts[3], interner.bool_sort());
        assert_eq!(names[&ExprId::new(1)], NameTarget::Variable);
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_expr_ids_follow_the_canonical_walk() {
        let text = "map f: Nat -> Bool; var n: Nat; eqn f(n) = true;";
        let spec = typed(text);
        let key = (EqnSpecId::new(0), EquationId::new(0));
        let EquationTyping { sorts, .. } = spec.equation_typing(key);
        let equation = &spec.data_specification().equation_declarations[0].equations[0];

        // Same node numbering as `test_infers_basic_equation`: 0 = `f(n)`, 1 = `n`, 2 = `f`,
        // 3 = `true`, so the walk and the typing agree on every node.
        let mut texts = Vec::new();
        for_each_expr_node(Roots::equation(equation).exprs(), |id, expr| {
            texts.push((id, text[expr.span.start..expr.span.end].to_string()));
        });
        assert_eq!(
            texts,
            vec![
                (ExprId::new(0), "f(n)".to_string()),
                (ExprId::new(1), "n".to_string()),
                (ExprId::new(2), "f".to_string()),
                (ExprId::new(3), "true".to_string()),
            ]
        );
        assert_eq!(texts.len(), sorts.len());
        assert_eq!(subtree_sizes(Roots::equation(equation).exprs()), vec![3, 1, 1, 1]);
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_lambda_over_anonymous_struct_is_inferred() {
        // An anonymous binder struct is hoisted, so a construct binding one is
        // typed like any other equation.
        let spec = typed("map f: (struct t) -> Bool; g: (struct t) -> Bool; eqn g = lambda x: struct t. f(x);");
        let EquationTyping { .. } = spec.equation_typing((EqnSpecId::new(0), EquationId::new(0)));
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_numeric_literals_stay_positive() {
        let spec = typed("map p: Pos; eqn p = 1 + 2;");

        // Ids: 0 = `p`, 1 = `+(1, 2)`, 2 = `1`, 3 = `2`, 4 = `+`.
        let EquationTyping { sorts, .. } = spec.equation_typing((EqnSpecId::new(0), EquationId::new(0)));
        let interner = &spec.context().sorts;
        assert_eq!(sorts[1], interner.pos_sort());
        assert_eq!(sorts[2], interner.pos_sort());
        assert_eq!(sorts[3], interner.pos_sort());
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_literal_argument_keeps_minimal_sort_under_upcast() {
        let spec = typed("map f: Int -> Bool; b: Bool; eqn b = f(1);");

        // Ids: 0 = `b`, 1 = `f(1)`, 2 = `1`, 3 = `f`. The literal keeps its
        // minimal sort; lowering inserts the upcast to `Int`.
        let EquationTyping { sorts, .. } = spec.equation_typing((EqnSpecId::new(0), EquationId::new(0)));
        let interner = &spec.context().sorts;
        assert_eq!(sorts[1], interner.bool_sort());
        assert_eq!(sorts[2], interner.pos_sort());
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_equality_scheme_on_user_sort() {
        let spec = typed("sort D; cons d: D; map b: Bool; eqn b = d == d;");

        // Ids: 0 = `b`, 1 = `==(d, d)`, 2/3 = `d`, 4 = `==`.
        let EquationTyping { sorts, names, .. } = spec.equation_typing((EqnSpecId::new(0), EquationId::new(0)));
        assert_eq!(names[&ExprId::new(4)], NameTarget::Builtin);
        assert_eq!(sorts[1], spec.context().sorts.bool_sort());
        assert_eq!(sorts[2], spec.sort_of_constructor(merc_syntax::ConstructorId::new(0)));
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_if_scheme_infers_element_sort() {
        let spec = typed("map n: Nat; eqn n = if(true, 1, 2);");

        // Ids: 0 = `n`, 1 = the application, 2 = `true`, 3 = `1`, 4 = `2`,
        // 5 = `if`. The branches stay `Pos`; the join upcasts to `Nat`.
        let EquationTyping { sorts, names, .. } = spec.equation_typing((EqnSpecId::new(0), EquationId::new(0)));
        assert_eq!(names[&ExprId::new(5)], NameTarget::Builtin);
        assert_eq!(sorts[1], spec.context().sorts.pos_sort());
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_free_element_sort_defaults_to_bool() {
        // A free element sort (the element of an empty list whose sort is
        // never constrained by context) defaults to Bool rather than causing
        // UnderdeterminedSort.
        let spec = typed("map b: Bool; eqn b = [] == [];");
        // Ids: 0 = `b`, 1 = `==([], [])`, 2 = first `[]`, 3 = second
        // `[]`, 4 = `==`. Both empty lists take List(Bool).
        let (sorts, _) = typing(&spec);
        let interner = &spec.context().sorts;
        for &list_sort in &sorts[2..=3] {
            let ResolvedSort::Container { op, subsort } = interner.get(list_sort) else {
                panic!("expected a container sort");
            };
            assert_eq!(*op, ComplexSort::List);
            assert_eq!(*subsort, interner.bool_sort());
        }
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_undeclared_name() {
        let text = "map b: Bool; eqn b = undeclared;";
        let error = inference_error(text);
        match &error {
            InferenceError::UndeclaredName { name, span } => {
                assert_eq!(name, "undeclared");
                assert_eq!(&text[span.start..span.end], "undeclared");
            }
            other => panic!("expected UndeclaredName, got {other}"),
        }
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_incompatible_sides_have_no_typing() {
        let text = "map f: Bool; eqn f = 1;";
        let error = inference_error(text);
        match &error {
            InferenceError::NoTyping { expression, sort, span } => {
                // The whole equation (including its trailing `;`) is the
                // offending unit; nothing narrower pins down a sort to blame.
                assert_eq!(&text[span.start..span.end], "f = 1;");
                assert_eq!(expression, "f = 1");
                // An equation is not checked against an expected sort.
                assert_eq!(sort, &None);
            }
            other => panic!("expected NoTyping, got {other}"),
        }
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_non_boolean_condition() {
        let text = "map f: Nat -> Bool; var n: Nat; eqn n -> f(n) = true;";
        let error = inference_error(text);
        match &error {
            InferenceError::ConditionNotBool { condition, span } => {
                assert_eq!(condition, "n");
                // The span points at the condition `n`, not the variable
                // declaration earlier in the text.
                assert_eq!(&text[span.start..span.end], "n");
                assert_eq!(span.start, text.rfind("n ->").expect("condition is present"));
            }
            other => panic!("expected ConditionNotBool, got {other}"),
        }
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_sides_join_through_upcast() {
        let spec = typed("map f: Nat; eqn f = 1;");

        // Ids: 0 = `f`, 1 = `1`. The literal stays `Pos` and is upcast into
        // the join with the `Nat` left-hand side.
        let EquationTyping { sorts, .. } = spec.equation_typing((EqnSpecId::new(0), EquationId::new(0)));
        let interner = &spec.context().sorts;
        assert_eq!(sorts[0], interner.nat_sort());
        assert_eq!(sorts[1], interner.pos_sort());
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_lambda_infers_function_sort() {
        let spec = typed("map f: Nat -> Bool; eqn f = lambda n: Nat. true;");

        // Ids: 0 = `f`, 1 = `lambda n: Nat. true`, 2 = `true`. The lambda's
        // own sort is the function from its bound variable's declared sort to
        // its body's sort; the bound variable `n` has no id of its own.
        let (sorts, _) = typing(&spec);
        let interner = &spec.context().sorts;
        assert_eq!(sorts[0], spec.sort_of_map(merc_syntax::MapId::new(0)));
        match interner.get(sorts[1]) {
            ResolvedSort::Function { domain, range } => {
                assert_eq!(domain.as_slice(), [interner.nat_sort()]);
                assert_eq!(*range, interner.bool_sort());
            }
            other => panic!("expected a function sort, got {other:?}"),
        }
        assert_eq!(sorts[2], interner.bool_sort());
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_quantifier_infers_bool_sort() {
        let spec = typed("map b: Bool; eqn b = forall n: Nat. n >= 0;");

        // A `forall`/`exists` is always `Bool`, regardless of the body.
        let (sorts, _) = typing(&spec);
        let interner = &spec.context().sorts;
        assert_eq!(sorts[0], interner.bool_sort());
        assert_eq!(sorts[1], interner.bool_sort());
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_quantifier_requires_boolean_body() {
        let text = "map b: Bool; eqn b = forall n: Nat. n;";
        let error = inference_error(text);
        match &error {
            InferenceError::QuantifierNotBool { body, span } => {
                assert_eq!(body, "n");
                // The span points at the body `n`, not the bound variable
                // declaration `n: Nat` just before it.
                assert_eq!(&text[span.start..span.end], "n");
                assert_eq!(span.start, text.len() - 2, "the body is the last token before ';'");
            }
            other => panic!("expected QuantifierNotBool, got {other}"),
        }
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_where_binds_variable_to_assignment_sort() {
        // `x` inside the body takes the sort inferred for its assignment `2`
        // (here upcast to `Nat`, matching `g`'s declared sort), rather than a
        // declared binder sort.
        let spec = typed("map g: Nat; eqn g = (x + 1) whr x = 2 end;");
        let EquationTyping { .. } = spec.equation_typing((EqnSpecId::new(0), EquationId::new(0)));
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_where_assignments_do_not_see_each_other() {
        // Every assignment's right-hand side is typed against the outer
        // scope, not against sibling bindings, so `y`'s `x` resolves to the
        // declared `Nat` variable even though this `whr` also rebinds `x` to
        // a `Bool` (every assignment is typed against the original declared
        // variables, the context being extended once, for the body).
        let spec = typed("map f: Nat -> Bool; var x: Nat; eqn f(x) = true whr x = false, y = x end;");

        // Ids: 0 = `f(x)`, 1 = `x`, 2 = `f`, 3 = the `whr` expression,
        // 4 = `false` (the `x` assignment), 5 = `x` (the `y` assignment,
        // resolved before either name is shadowed), 6 = `true` (the body).
        let (sorts, _) = typing(&spec);
        let interner = &spec.context().sorts;
        assert_eq!(sorts[5], interner.nat_sort());
    }

    /// Extracts the inferred sorts and name targets of the first equation.
    fn typing(spec: &DataSpecification) -> (&[ResolvedSortId], &HashMap<ExprId, NameTarget>) {
        let EquationTyping { sorts, names, .. } = spec.equation_typing((EqnSpecId::new(0), EquationId::new(0)));
        (sorts, names)
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_set_literal_takes_finite_set_sort() {
        let spec = typed("map s: FSet(Pos); eqn s = {1, 2};");

        // Ids: 0 = `s`, 1 = `{1, 2}`, 2 = `1`, 3 = `2`. The literal's sort is
        // the declared `FSet(Pos)`.
        let (sorts, _) = typing(&spec);
        assert_eq!(sorts[1], spec.sort_of_map(merc_syntax::MapId::new(0)));
        assert_eq!(sorts[2], spec.context().sorts.pos_sort());
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_set_literal_widens_to_set_at_use() {
        let spec = typed("map s: Set(Nat); eqn s = {1, 2};");

        // Ids: 0 = `s`, 1 = `{1, 2}`, 2/3 = the literals. The enumeration
        // stays `FSet(Nat)` — lowering materializes the widening to
        // the `Set(Nat)` join — and the literals keep their minimal `Pos`.
        let (sorts, _) = typing(&spec);
        let interner = &spec.context().sorts;
        let ResolvedSort::Container { op, subsort } = interner.get(sorts[1]) else {
            panic!("expected a container sort");
        };
        assert_eq!(*op, ComplexSort::FSet);
        assert_eq!(*subsort, interner.nat_sort());
        assert_eq!(sorts[2], interner.pos_sort());
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_set_elements_join_to_common_supersort() {
        let spec = typed("map s: Int -> FSet(Int); var n: Int; eqn s(n) = {1, n};");

        // Ids: 0 = `s(n)`, 1 = `n`, 2 = `s`, 3 = `{1, n}`, 4 = `1`, 5 = `n`. The element sort is
        // the join `Int`; the literal itself stays `Pos`.
        let (sorts, _) = typing(&spec);
        assert_eq!(sorts[2], spec.sort_of_map(merc_syntax::MapId::new(0)));
        assert_eq!(sorts[4], spec.context().sorts.pos_sort());
        assert_eq!(sorts[5], spec.context().sorts.int_sort());
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_incompatible_set_elements_have_no_typing() {
        let error = inference_error("map s: FSet(Nat); eqn s = {1, true};");
        assert!(matches!(error, InferenceError::NoTyping { .. }), "{error}");
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_empty_set_takes_element_sort_from_context() {
        let spec = typed("map s: Set(Nat); eqn s = {};");

        // Ids: 0 = `s`, 1 = `{}`, typed `FSet(Nat)` under the `Set(Nat)` join.
        let (sorts, _) = typing(&spec);
        let interner = &spec.context().sorts;
        let ResolvedSort::Container { op, subsort } = interner.get(sorts[1]) else {
            panic!("expected a container sort");
        };
        assert_eq!(*op, ComplexSort::FSet);
        assert_eq!(*subsort, interner.nat_sort());
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_free_empty_set_defaults_to_bool() {
        // Same as test_free_element_sort_defaults_to_bool: a free element sort
        // of an empty finite set defaults to Bool.
        let spec = typed("map b: Bool; eqn b = {} == {};");
        // Ids: 0 = `b`, 1 = `==({}, {})`, 2 = first `{}`, 3 = second
        // `{}`, 4 = `==`. Both empty sets take FSet(Bool).
        let (sorts, _) = typing(&spec);
        let interner = &spec.context().sorts;
        for &set_sort in &sorts[2..=3] {
            let ResolvedSort::Container { op, subsort } = interner.get(set_sort) else {
                panic!("expected a container sort");
            };
            assert_eq!(*op, ComplexSort::FSet);
            assert_eq!(*subsort, interner.bool_sort());
        }
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_bag_literal_counts_are_natural() {
        let spec = typed("map b: FBag(Nat); eqn b = {0: 2};");

        // Ids: 0 = `b`, 1 = the bag, 2 = `0`, 3 = the count `2`. The count
        // keeps its minimal `Pos` and is upcast into the `Nat` it must have.
        let (sorts, _) = typing(&spec);
        assert_eq!(sorts[1], spec.sort_of_map(merc_syntax::MapId::new(0)));
        assert_eq!(sorts[2], spec.context().sorts.nat_sort());
        assert_eq!(sorts[3], spec.context().sorts.pos_sort());
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_bag_count_must_be_a_natural_number() {
        let error = inference_error("map b: FBag(Nat); r: Real; eqn b = {0: r};");
        assert!(matches!(error, InferenceError::NoTyping { .. }), "{error}");
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_empty_bag_takes_element_sort_from_context() {
        let spec = typed("map b: Bag(Pos); eqn b = {:};");

        let (sorts, _) = typing(&spec);
        let interner = &spec.context().sorts;
        let ResolvedSort::Container { op, subsort } = interner.get(sorts[1]) else {
            panic!("expected a container sort");
        };
        assert_eq!(*op, ComplexSort::FBag);
        assert_eq!(*subsort, interner.pos_sort());
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_set_comprehension_from_boolean_body() {
        let spec = typed("map s: Set(Nat); eqn s = { n: Nat | n < 3 };");

        // Ids: 0 = `s`, 1 = the comprehension, 2 = `<(n, 3)`, 3 = `n`,
        // 4 = `3`, 5 = `<`. The boolean body makes a `Set(Nat)`; the bound
        // variable resolves like an equation variable.
        let (sorts, names) = typing(&spec);
        assert_eq!(sorts[1], spec.sort_of_map(merc_syntax::MapId::new(0)));
        assert_eq!(sorts[2], spec.context().sorts.bool_sort());
        assert_eq!(sorts[3], spec.context().sorts.nat_sort());
        assert_eq!(names[&ExprId::new(3)], NameTarget::Variable);
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_bag_comprehension_from_numeric_body() {
        let spec = typed("map b: Pos -> Bag(Nat); var m: Pos; eqn b(m) = { n: Nat | m };");

        // Ids: 0 = `b(m)`, 1 = `m`, 2 = `b`, 3 = the comprehension, 4 = `m` (its body). The
        // body keeps its sort `Pos` and is read as the multiplicity of a `Bag(Nat)`.
        let (sorts, _) = typing(&spec);
        assert_eq!(sorts[2], spec.sort_of_map(merc_syntax::MapId::new(0)));
        assert_eq!(sorts[1], spec.context().sorts.pos_sort());
        assert_eq!(sorts[4], spec.context().sorts.pos_sort());
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_bag_comprehension_from_positive_body() {
        let spec = typed("map b: Bag(Pos); eqn b = { p: Pos | 2 };");

        // The `Pos` body also reads as a bag; the body keeps its minimal sort
        // and lowering inserts the `Pos` → `Nat` coercion, as mCRL2
        // does.
        let (sorts, _) = typing(&spec);
        assert_eq!(sorts[1], spec.sort_of_map(merc_syntax::MapId::new(0)));
        assert_eq!(sorts[2], spec.context().sorts.pos_sort());
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_comprehension_body_must_be_bool_or_number() {
        let error = inference_error("map r: Real; s: Set(Nat); eqn s = { n: Nat | r };");
        assert!(matches!(error, InferenceError::NoTyping { .. }), "{error}");
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_comprehension_readings_can_be_ambiguous() {
        // `f(n)` types as both `Bool` (a set) and `Nat` (a bag), and `==`
        // accepts either pair, so the equation is genuinely ambiguous.
        let error = inference_error(
            "map f: Nat -> Bool; f: Nat -> Nat; b: Bool; eqn b = { n: Nat | f(n) } == { n: Nat | f(n) };",
        );
        assert!(matches!(error, InferenceError::AmbiguousExpression { .. }), "{error}");
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_comprehension_variable_shadows_declarations() {
        // The bound `n: Nat` shadows the boolean map `n` inside the predicate
        // and stops shadowing it after the comprehension.
        let spec = typed("map n: Bool; s: Set(Nat); b: Bool; eqn b = ({ n: Nat | n < 3 } == s) && n;");

        let EquationTyping { .. } = spec.equation_typing((EqnSpecId::new(0), EquationId::new(0)));
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_comprehension_over_alias_and_user_sort() {
        let spec = typed("sort A = Nat; map s: Set(A); eqn s = { a: A | a < 3 };");
        let (sorts, _) = typing(&spec);
        assert_eq!(sorts[1], spec.sort_of_map(merc_syntax::MapId::new(0)));

        typed("sort D = struct d1 | d2; map s: Set(D); eqn s = { x: D | x == d1 };");
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_product_binder_sort_is_rejected() {
        // A bare product is not a valid variable sort, so a binder over one is rejected.
        let text = "map s: Set(Nat); eqn s = { x: Nat # Nat | true };";
        let err = inference_error(text);
        match &err {
            InferenceError::InvalidBinderSort { sort, span, .. } => {
                // `Display` parenthesizes the product sort; the span still
                // points at the unparenthesized source text.
                assert_eq!(sort, "(Nat # Nat)");
                // The span is precisely the binder's own identifier.
                assert_eq!(&text[span.start..span.end], "x");
            }
            other => panic!("expected InvalidBinderSort, got {other}"),
        }
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_polymorphic_membership_over_undeclared_container_sort() {
        // No container sort occurs in any declaration, so `in` exists only
        // through the polymorphic template signature (the mCRL2 corpus uses
        // this pattern heavily: `x in { a, b }` over an enumerated sort).
        let spec = typed("sort D = struct a | b | c; map f: D -> Bool; var x: D; eqn f(x) = x in { a, b };");

        // Ids: 0 = `f(x)`, 1 = `x`, 2 = `f`, 3 = `in(x, {a, b})`, 4 = `x`,
        // 5 = `{a, b}`, 6 = `a`, 7 = `b`, 8 = `in`.
        let (sorts, names) = typing(&spec);
        let interner = &spec.context().sorts;
        let ResolvedSort::Container { op, subsort } = interner.get(sorts[5]) else {
            panic!("expected a container sort");
        };
        assert_eq!(*op, ComplexSort::FSet);
        assert_eq!(*subsort, spec.sort_of_constructor(merc_syntax::ConstructorId::new(0)));
        assert_eq!(names[&ExprId::new(8)], NameTarget::Builtin);
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_polymorphic_list_operations() {
        // `head` and `|>` come from the list template; no `List` sort is
        // declared anywhere.
        let spec = typed("map n: Nat; eqn n = head([1, 2]);");
        let (sorts, _) = typing(&spec);
        // Ids: 0 = `n`, 1 = `head([1, 2])`. The list elements stay `Pos` and
        // the result is upcast into the `Nat` join.
        assert_eq!(sorts[1], spec.context().sorts.pos_sort());
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_function_update_is_polymorphic() {
        let spec = typed("map f: Nat -> Bool; g: Nat -> Bool; eqn g = f[1 -> true];");

        // Ids: 0 = `g`, 1 = the update, 2 = `f`, 3 = `1`, 4 = `true`,
        // 5 = `@func_update`.
        let (sorts, names) = typing(&spec);
        assert_eq!(sorts[1], spec.sort_of_map(merc_syntax::MapId::new(0)));
        assert_eq!(names[&ExprId::new(5)], NameTarget::Builtin);
    }
}
