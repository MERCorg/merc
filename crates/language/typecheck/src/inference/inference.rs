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

/// The sort that a sort variable still free after solving defaults to (see [Solver::extract]),
/// if any.
///
/// This is the type variable of a template with exactly one `type_var`, and `None` otherwise.
/// In a template a free variable (the element sort of the `{}` in `#({}) = @c0`, say) must stay
/// generic: [specialize_template_typing] substitutes only that variable, so it becomes the
/// element sort of every instance. Anywhere else a free sort means that the expression has
/// several incomparable typings, which Groote & Mousavi, Exercise 15.1.19.3 (with its answer),
/// rejects: the result is [InferenceError::UnderdeterminedSort].
///
/// [specialize_template_typing]: crate::specialize_template_typing
fn underdetermined_default_sort(
    ctx: &mut TypeCheckContext,
    spec: &UntypedDataSpecification,
    role: EquationRole,
) -> Option<ResolvedSortId> {
    if let EquationRole::Template(_) = role
        && let [type_var_id] = *spec
            .type_var_declarations
            .iter()
            .filter_map(|decl| decl.id)
            .collect::<Vec<_>>()
    {
        return Some(ctx.sorts.var(type_var_id));
    }

    None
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

/// Generates the constraints of `roots`, solves them by backtracking and returns the least
/// typing. The variables of `declared_scope` have the given sorts.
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
        applied: HashMap::new(),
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
    let shape = TypingShape::new(roots);

    let mut solver = Solver {
        sorts: &mut ctx.sorts,
        unifier: &mut unifier,
        constraints: &constraints,
        expr_sorts: &expr_sorts,
        base_names: &names,
        shape: &shape,
        choices: Vec::new(),
        minimal: Vec::new(),
        default_sort,
    };
    solver.solve(0);
    debug_assert!(solver.choices.is_empty(), "the solver unwinds its choice stack");

    let mut minimal = solver.minimal;
    let best = match minimal.len() {
        0 => None,
        1 => minimal.pop(),
        count => {
            debug!("{count} incomparable minimal typings for '{}'", roots);
            return Err(
                if minimal.iter().any(|typing| typing.sorts.iter().any(Option::is_none)) {
                    InferenceError::UnderdeterminedSort {
                        expression: roots.to_string(),
                        span: equation_span.clone(),
                    }
                } else {
                    InferenceError::AmbiguousExpression {
                        expression: roots.to_string(),
                        span: equation_span.clone(),
                    }
                },
            );
        }
    };

    match best {
        None => {
            debug!("no valid sort assignment for '{}'", roots);
            Err(InferenceError::NoTyping {
                expression: roots.to_string(),
                sort: expected_sort.map(|sort| DisplaySortContext::new(ctx, spec, sort).to_string()),
                span: equation_span.clone(),
            })
        }
        Some(best) => match best
            .sorts
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .map(|sorts| (sorts, best.names))
        {
            None => {
                debug!("the least typing leaves a sort free in '{}'", roots);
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
                debug!("solved '{}'", TypedRoots::new(roots, ctx, spec, &typing));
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
    /// The sort nodes of the arguments when the name is applied, and empty otherwise.
    arguments: Vec<InferSortId>,
    /// Whether the application of the name is itself an argument, so that its result sort is
    /// used only as the source of a coercion into a parameter.
    coerced: bool,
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
/// supersort. Replaces the `Sub` constraints of [merge_shared_subs].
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
    /// The index in `constraints` of the [Disjunction] of the overloaded name applied at an
    /// application, keyed by the sort node of that application.
    applied: HashMap<InferSortId, usize>,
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
                // solved against already-bound argument sorts. The constraints
                // that relate an argument to its parameter come after the
                // function's, so that an overload has bound the parameter by then
                // and the constraint only checks the coercion; before it, every
                // supersort of the argument would have to be tried.
                let mut subs = Vec::with_capacity(arguments.len());
                let mut parameters = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    let argument_sort = self.visit(argument)?;
                    // The parameter is a fresh variable rather than the
                    // argument sort itself, so the argument may be upcast into
                    // the parameter the overload expects.
                    let parameter = self.unifier.fresh_var();
                    subs.push(SubConstraint {
                        lhs: argument_sort,
                        rhs: parameter,
                    });
                    parameters.push(parameter);
                }
                // An applied overloaded name knows its arguments, and whether its application is
                // coerced, for pruning in [Solver::solve_disjunction].
                for sub in &subs {
                    if let Some(&index) = self.applied.get(&sub.lhs)
                        && let Some(Constraint::Disjunction(disjunction)) = self.constraints.get_mut(index)
                    {
                        disjunction.coerced = true;
                    }
                }
                let function_sort = self.visit(function)?;
                if let Some(Constraint::Disjunction(disjunction)) = self.constraints.last_mut()
                    && disjunction.sort == function_sort
                {
                    disjunction.arguments = subs.iter().map(|sub| sub.lhs).collect();
                    self.applied.insert(node, self.constraints.len() - 1);
                }
                let expected = self.unifier.function(parameters, node);
                if !self.unifier.unify(&self.ctx.sorts, function_sort, expected) {
                    return Err(GenFailure::Error(InferenceError::NotAFunction {
                        expr: function.to_string(),
                        span: function.span.clone(),
                    }));
                }
                self.constraints.extend(subs.into_iter().map(Constraint::Sub));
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
                    arguments: Vec::new(),
                    coerced: false,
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
            ResolvedSort::Primitive(_) | ResolvedSort::Def(_) => self.unifier.resolved_node(sort),
        }
    }
}

/// A complete typing found by the search. It is extracted at once, because backtracking undoes
/// the bindings it is read from.
#[derive(PartialEq)]
struct Typing {
    /// The sort of every expression node, or `None` when it still contains a free sort variable.
    sorts: Vec<Option<ResolvedSortId>>,
    names: HashMap<ExprId, NameTarget>,
}

/// The structure of the expression nodes of the roots, which the order on typings follows.
enum NodeShape {
    /// A variable, constant, literal or empty container: its typing is its sort and its name.
    Leaf,
    /// `head(args)`.
    Application { head: ExprId, args: Vec<ExprId> },
    /// `body whr x_1 = bindings_1, ...`.
    Whr { body: ExprId, bindings: Vec<ExprId> },
    /// An enumeration (its elements, and the counts of a bag) or a binder (its body).
    Children(Vec<ExprId>),
}

/// The shapes of all nodes of the roots, indexed by [ExprId], and the root nodes.
struct TypingShape {
    nodes: Vec<NodeShape>,
    /// The condition (if any), left-hand side and right-hand side of an equation.
    equation: Option<(Option<ExprId>, ExprId, ExprId)>,
    /// The single root of an expression.
    expression: Option<ExprId>,
}

impl TypingShape {
    fn new(roots: Roots<'_>) -> Self {
        let sizes = subtree_sizes(roots.exprs());
        let mut nodes = Vec::with_capacity(sizes.len());
        for_each_expr_node(roots.exprs(), |id, expr| {
            let mut children = Vec::new();
            let mut next = *id + 1;
            for_each_expr_child(expr, |_| {
                children.push(ExprId::new(next));
                next += sizes[next];
            });
            nodes.push(match &expr.node {
                DataExprKind::Application { .. } => {
                    let head = children.pop().expect("the function is the last child");
                    NodeShape::Application { head, args: children }
                }
                DataExprKind::Whr { .. } => {
                    let body = children.pop().expect("the body is the last child");
                    NodeShape::Whr {
                        body,
                        bindings: children,
                    }
                }
                _ if children.is_empty() => NodeShape::Leaf,
                _ => NodeShape::Children(children),
            });
        });

        let root_ids: Vec<ExprId> = {
            let mut ids = Vec::new();
            let mut next = 0;
            while next < sizes.len() {
                ids.push(ExprId::new(next));
                next += sizes[next];
            }
            ids
        };
        let (equation, expression) = match roots {
            Roots::Equation { condition: Some(_), .. } => (Some((Some(root_ids[0]), root_ids[1], root_ids[2])), None),
            Roots::Equation { condition: None, .. } => (Some((None, root_ids[0], root_ids[1])), None),
            Roots::Expression(_) | Roots::ExpressionAgainst { .. } => (None, Some(root_ids[0])),
        };
        TypingShape {
            nodes,
            equation,
            expression,
        }
    }
}

/// Solves the constraints by backtracking, in order, and keeps the typings that are minimal in
/// the order of Groote & Mousavi, Definitions 15.1.11 and 15.1.26 (see [le]). Disjunctions,
/// comprehensions and subs try every alternative, except dominated disjuncts (see
/// [Solver::solve_disjunction]). A literal takes its least sort that reaches a leaf: in the book
/// a literal has one sort, `Pos` or `Nat`, and is widened only where it is used, which the sub
/// constraint of that use does. A join first tries the least common supersort of its sources,
/// and a wider target only if that reaches no leaf.
///
/// The expression is well-typed iff exactly one minimal typing remains (Definition 15.1.12).
struct Solver<'a> {
    sorts: &'a mut SortInterner,
    unifier: &'a mut Unifier,
    constraints: &'a [Constraint],
    expr_sorts: &'a [InferSortId],
    base_names: &'a HashMap<ExprId, NameTarget>,
    shape: &'a TypingShape,
    /// The disjunct chosen per disjunction on the current branch.
    choices: Vec<(ExprId, NameTarget)>,
    /// The typings found so far that no other found typing is smaller than or equal to: an
    /// antichain of the order.
    minimal: Vec<Typing>,
    /// What [Solver::extract] substitutes for a sort variable still free at a
    /// leaf; see [underdetermined_default_sort].
    default_sort: Option<ResolvedSortId>,
}

impl Solver<'_> {
    /// Solves the constraints from `index` onward; returns whether any leaf
    /// was reached below this point.
    fn solve(&mut self, index: usize) -> bool {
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
        // strict supersort of `lub`, which only the per-source widening below finds. It is tried
        // only when `lub` reaches no leaf: a wider target gives the joined node a larger sort.
        let snapshot = self.unifier.snapshot();
        let lub_node = self.unifier.resolved_node(lub);
        let found = self.unifier.unify(self.sorts, join.target, lub_node) && self.solve(index + 1);
        self.unifier.rollback_to(snapshot);
        if found {
            return true;
        }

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

    /// Commits to one disjunct and solves the remaining constraints; all disjuncts are explored,
    /// so that incomparable typings surface as an ambiguity.
    ///
    /// Except a dominated disjunct `D_1 # ... # D_n -> D`, when the applied name has at least one
    /// argument and all arguments have ground sorts `A_i`. It is dominated by another disjunct
    /// `D'_1 # ... # D'_n -> D'` with `A_i` coercible to `D'_i`, `D'_i ⊆ D_i`, and `D' = D`, or `D'`
    /// coercible to `D` when the application is coerced. A leaf below the dominated disjunct then
    /// has a twin below the other one, the same but for this name and its result sort, which is
    /// smaller than or equal to it in the order of Definition 15.1.11: the arguments are already
    /// typed and coerce to the smaller parameters, and the constraints after this one see the
    /// result sort only through the coercion of a coerced application, which accepts the smaller
    /// result sort whenever it accepts the larger one. So the dominated disjunct contributes no
    /// minimal typing, provided that the constraints after this one are exhaustive. A first-success
    /// [Join] or literal after it may take another resolution in the twin's branch, so there the
    /// skip is an approximation.
    fn solve_disjunction(&mut self, disjunction: &Disjunction, index: usize) -> bool {
        let dominated = self.dominated_disjuncts(disjunction);

        let mut found = false;
        for ((target, sort), dominated) in disjunction.disjuncts.iter().zip(dominated) {
            if dominated {
                trace!("solver: disjunct {target:?} is dominated");
                continue;
            }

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

    /// Which disjuncts of an applied name are dominated, as described at
    /// [Self::solve_disjunction]; none when an argument sort is not ground yet.
    fn dominated_disjuncts(&mut self, disjunction: &Disjunction) -> Vec<bool> {
        let mut dominated = vec![false; disjunction.disjuncts.len()];
        let Some(arguments) = disjunction
            .arguments
            .iter()
            .map(|&argument| self.unifier.resolve(self.sorts, argument))
            .collect::<Option<Vec<_>>>()
        else {
            return dominated;
        };
        if arguments.is_empty() {
            return dominated;
        }

        // The ground signatures of the disjuncts, and whether the arguments fit their parameters.
        let signatures: Vec<Option<(Vec<ResolvedSortId>, ResolvedSortId, bool)>> = disjunction
            .disjuncts
            .iter()
            .map(|&(_, sort)| {
                let sort = self.unifier.resolve(self.sorts, sort)?;
                let ResolvedSort::Function { domain, range } = self.sorts.get(sort) else {
                    return None;
                };
                let (domain, range) = (domain.clone(), *range);
                if domain.len() != arguments.len() {
                    return None;
                }
                let fits = arguments
                    .iter()
                    .zip(&domain)
                    .all(|(&argument, &parameter)| self.sorts.is_materializable(argument, parameter));
                Some((domain, range, fits))
            })
            .collect();

        for (candidate, smaller) in signatures.iter().enumerate() {
            let Some((smaller_domain, smaller_range, true)) = smaller else {
                continue;
            };
            for (other, larger) in signatures.iter().enumerate() {
                let Some((larger_domain, larger_range, _)) = larger else {
                    continue;
                };
                if other == candidate
                    || dominated[other]
                    || (smaller_domain == larger_domain && smaller_range == larger_range)
                {
                    continue;
                }
                let range_ok = smaller_range == larger_range
                    || (disjunction.coerced && self.sorts.is_materializable(*smaller_range, *larger_range));
                if range_ok
                    && smaller_domain
                        .iter()
                        .zip(larger_domain)
                        .all(|(&smaller, &larger)| self.is_subsort(smaller, larger))
                {
                    dominated[other] = true;
                }
            }
        }
        dominated
    }

    /// Whether `lhs ⊆ rhs` (Definition 15.1.8).
    fn is_subsort(&mut self, lhs: ResolvedSortId, rhs: ResolvedSortId) -> bool {
        matches!(self.sorts.partial_cmp(lhs, rhs), Some(Ordering::Less | Ordering::Equal))
    }

    /// Tries every reading of a comprehension: a `Bool` body makes a `Set`, a `Nat` or `Pos` body
    /// a `Bag`. The readings have incomparable sorts, so two readings that both type are an
    /// ambiguity.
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

    /// Makes `lhs` a subsort of `rhs` and calls `continue_with` for every way to do so: equality,
    /// then every strict supersort of a bound `lhs`, or else every strict subsort of a bound
    /// `rhs`. Returns whether any of them reaches a leaf; fails when both are unbound variables.
    ///
    /// Every attempt is explored, not only the first that reaches a leaf: a later constraint (an
    /// overload of the applied function, say) can make a wider attempt the only one that types,
    /// or give it a typing that is incomparable to the first one (Definition 15.1.11).
    ///
    /// Except when `rhs` is an unbound variable, such as the element sort of `{a}`: then the
    /// attempts are tried nearest first and the first that reaches a leaf is taken, which gives
    /// the target its least sort. This is an approximation of the book's order, needed because
    /// independent literals would otherwise multiply the leaves.
    fn solve_widening<F>(&mut self, lhs: InferSortId, rhs: InferSortId, mut continue_with: F) -> bool
    where
        F: FnMut(&mut Self) -> bool,
    {
        let first_success = matches!(self.unifier.head(rhs), InferSort::Var(_));

        let snapshot = self.unifier.snapshot();
        let mut found = false;
        if self.unifier.unify(self.sorts, lhs, rhs) {
            found = continue_with(self);
        }
        self.unifier.rollback_to(snapshot);
        if found && first_success {
            return true;
        }

        let pairs: Vec<(InferSortId, InferSortId)> =
            if let Some(supers) = self.unifier.strict_super_sorts(self.sorts, lhs) {
                supers.into_iter().map(|wider| (wider, rhs)).collect()
            } else if let Some(subsorts) = self.unifier.strict_sub_sorts(self.sorts, rhs) {
                subsorts.into_iter().map(|narrower| (lhs, narrower)).collect()
            } else {
                return found;
            };

        for (lhs, rhs) in pairs {
            let snapshot = self.unifier.snapshot();
            if self.unifier.unify(self.sorts, lhs, rhs) {
                found |= continue_with(self);
            }
            self.unifier.rollback_to(snapshot);
            if found && first_success {
                return true;
            }
        }
        found
    }

    fn solve_lit(&mut self, lit: &LitConstraint, index: usize) -> bool {
        match self.unifier.head(lit.sort) {
            InferSort::Resolved(resolved) => {
                let ResolvedSort::Primitive(sort) = *self.sorts.get(resolved) else {
                    return false;
                };
                if number_generality(sort).is_none() {
                    return false;
                }
                // `0` is not positive, so a natural literal cannot be `Pos`.
                if lit.kind == LitKind::Natural && sort == Sort::Pos {
                    return false;
                }
                self.solve(index + 1)
            }
            InferSort::Var(_) => {
                let candidates: &[Sort] = match lit.kind {
                    LitKind::Positive => &[Sort::Pos, Sort::Nat, Sort::Int, Sort::Real],
                    LitKind::Natural => &[Sort::Nat, Sort::Int, Sort::Real],
                };
                // Most specific first, so the first success gives the literal its least sort.
                for &sort in candidates {
                    let snapshot = self.unifier.snapshot();
                    let resolved = self.sorts.primitive(sort);
                    let node = self.unifier.resolved_node(resolved);
                    let unified = self.unifier.unify(self.sorts, lit.sort, node);
                    debug_assert!(unified, "an unbound variable unifies with any sort");
                    let found = self.solve(index + 1);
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

    /// Records a complete typing, unless a typing found before is smaller than or equal to it,
    /// and drops the typings found before that it is smaller than or equal to.
    fn leaf(&mut self) {
        let typing = self.extract();
        let mut minimal = std::mem::take(&mut self.minimal);
        // A typing equal to a kept one is not kept twice. Should two distinct typings be below
        // each other, both are smallest proofs, and both are kept, as an ambiguity.
        let below: Vec<bool> = minimal
            .iter()
            .map(|other| le(self.sorts, self.shape, &typing, other))
            .collect();
        let dominated = minimal
            .iter()
            .zip(&below)
            .any(|(other, &below)| *other == typing || (!below && le(self.sorts, self.shape, other, &typing)));
        if dominated {
            trace!("solver: typing is not minimal");
        } else {
            let mut below = below.into_iter();
            minimal.retain(|other| !(below.next().unwrap_or(false) && !le(self.sorts, self.shape, other, &typing)));
            minimal.push(typing);
            trace!("solver: {} minimal typing(s)", minimal.len());
        }
        self.minimal = minimal;
    }

    /// Reads the typing out of the current bindings. A sort variable that is still free, such
    /// as the element sort of `[]` in `#[]`, becomes [Solver::default_sort], or else leaves the
    /// sort of its node `None`.
    fn extract(&mut self) -> Typing {
        let sorts = self
            .expr_sorts
            .iter()
            .map(|&node| match self.default_sort {
                Some(default) => Some(self.unifier.resolve_or_default(self.sorts, node, default)),
                None => self.unifier.resolve(self.sorts, node),
            })
            .collect();

        let mut names = self.base_names.clone();
        for &(expr, target) in &self.choices {
            names.insert(expr, target);
        }
        Typing { sorts, names }
    }
}

/// Whether `lhs` is smaller than or equal to `rhs` in the order of Groote & Mousavi,
/// Definition 15.1.26 (an equation: its sort, then its condition and both sides) and
/// Definition 15.1.11 (an expression). At a node, `lhs` is smaller if its sort is a strict
/// subsort (Definition 15.1.8); if the sorts are equal, a leaf needs the same name, an
/// application needs every argument smaller or equal and every parameter sort `D_i ⊆ D̂_i`,
/// and if all parameter sorts are equal also the function smaller or equal, a `whr` needs the
/// body and every binding of equal sort smaller or equal, and other nodes every child.
///
/// A node whose sort is not determined is incomparable to everything: it stands for
/// typings with every possible sort there.
fn le(sorts: &mut SortInterner, shape: &TypingShape, lhs: &Typing, rhs: &Typing) -> bool {
    let mut stack: Vec<ExprId> = Vec::new();
    if let Some((condition, left, right)) = shape.equation {
        let equation_sort = |sorts: &mut SortInterner, typing: &Typing| -> Option<ResolvedSortId> {
            sorts.join(typing.sorts[*left]?, typing.sorts[*right]?)
        };
        let (Some(lhs_sort), Some(rhs_sort)) = (equation_sort(sorts, lhs), equation_sort(sorts, rhs)) else {
            return false;
        };
        match sorts.partial_cmp(lhs_sort, rhs_sort) {
            Some(Ordering::Less) => return true,
            Some(Ordering::Equal) => stack.extend(condition.into_iter().chain([left, right])),
            Some(Ordering::Greater) | None => return false,
        }
    }
    stack.extend(shape.expression);

    while let Some(node) = stack.pop() {
        let (Some(lhs_sort), Some(rhs_sort)) = (lhs.sorts[*node], rhs.sorts[*node]) else {
            return false;
        };
        match sorts.partial_cmp(lhs_sort, rhs_sort) {
            Some(Ordering::Less) => continue,
            Some(Ordering::Equal) => {}
            Some(Ordering::Greater) | None => return false,
        }
        match &shape.nodes[*node] {
            NodeShape::Leaf => {
                if lhs.names.get(&node) != rhs.names.get(&node) {
                    return false;
                }
            }
            NodeShape::Children(children) => stack.extend(children.iter().copied()),
            NodeShape::Whr { body, bindings } => {
                // The book compares the bodies under contexts `X ⊆ X̂`, so every bound variable
                // has a smaller or equal sort; a binding is compared only where it is equal.
                stack.push(*body);
                for &binding in bindings {
                    let (Some(lhs_binding), Some(rhs_binding)) = (lhs.sorts[*binding], rhs.sorts[*binding]) else {
                        return false;
                    };
                    match sorts.partial_cmp(lhs_binding, rhs_binding) {
                        Some(Ordering::Less) => {}
                        Some(Ordering::Equal) => stack.push(binding),
                        Some(Ordering::Greater) | None => return false,
                    }
                }
            }
            NodeShape::Application { head, args } => {
                stack.extend(args.iter().copied());
                let (Some(lhs_head), Some(rhs_head)) = (lhs.sorts[**head], rhs.sorts[**head]) else {
                    return false;
                };
                let (
                    ResolvedSort::Function { domain: lhs_domain, .. },
                    ResolvedSort::Function { domain: rhs_domain, .. },
                ) = (sorts.get(lhs_head), sorts.get(rhs_head))
                else {
                    return false;
                };
                if lhs_domain.len() != rhs_domain.len() {
                    return false;
                }
                if lhs_domain == rhs_domain {
                    stack.push(*head);
                } else {
                    let pairs: Vec<_> = lhs_domain.iter().copied().zip(rhs_domain.iter().copied()).collect();
                    let smaller = pairs.into_iter().all(|(lhs_parameter, rhs_parameter)| {
                        matches!(
                            sorts.partial_cmp(lhs_parameter, rhs_parameter),
                            Some(Ordering::Less | Ordering::Equal)
                        )
                    });
                    if !smaller {
                        return false;
                    }
                }
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use merc_syntax::EqnSpecId;
    use merc_syntax::EquationId;
    use merc_syntax::UntypedDataSpecification;

    use crate::DataSpecification;
    use crate::EquationTyping;
    use crate::ExprId;
    use crate::InferenceError;
    use crate::NameTarget;
    use crate::ResolvedSortId;
    use crate::Roots;
    use crate::WellTypedError;
    use crate::for_each_expr_node;
    use crate::subtree_sizes;

    fn typed(text: &str) -> DataSpecification {
        DataSpecification::from_untyped(UntypedDataSpecification::parse(text).unwrap()).unwrap()
    }

    #[track_caller]
    fn inference_error(text: &str) -> InferenceError {
        match DataSpecification::from_untyped(UntypedDataSpecification::parse(text).unwrap()) {
            Err(WellTypedError::Inference(error)) => error,
            Err(other) => panic!("expected an inference error for {text}, got {other}"),
            Ok(_) => panic!("expected {text} to be rejected"),
        }
    }

    /// The variable keeps its declared sort and the function its declared signature.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_infers_basic_equation() {
        assert_eq!(
            typed_equation("map f: Nat -> Bool; var n: Nat; eqn f(n) = true;"),
            "f(n: Nat): (Nat -> Bool) = true: Bool;"
        );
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

    /// Literals keep their minimal sort `Pos`, and `+` resolves to its `Pos` overload.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_numeric_literals_stay_positive() {
        assert_eq!(
            typed_equation("map p: Pos; eqn p = 1 + 2;"),
            "p: Pos = +(1: Pos, 2: Pos): (Pos # Pos -> Pos);"
        );
    }

    /// The literal argument keeps its minimal sort; lowering inserts the upcast to `Int`.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_literal_argument_keeps_minimal_sort_under_upcast() {
        assert_eq!(
            typed_equation("map f: Int -> Bool; b: Bool; eqn b = f(1);"),
            "b: Bool = f(1: Pos): (Int -> Bool);"
        );
    }

    /// The polymorphic `==` is instantiated at the user sort.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_equality_scheme_on_user_sort() {
        assert_eq!(
            typed_equation("sort D; cons d: D; map b: Bool; eqn b = d == d;"),
            "b: Bool = ==(d: D, d: D): (D # D -> Bool);"
        );
    }

    /// The branches of `if` stay `Pos`; the equation joins them to `Nat`.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_if_scheme_infers_element_sort() {
        assert_eq!(
            typed_equation("map n: Nat; eqn n = if(true, 1, 2);"),
            "n: Nat = if(true: Bool, 1: Pos, 2: Pos): (Bool # Pos # Pos -> Pos);"
        );
    }

    /// The element sort of an empty list that nothing constrains defaults to `Bool`.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    /// Groote & Mousavi, Exercise 15.1.19.3: the element sort of `[]` is not determined, and no
    /// sort is chosen for it.
    fn test_free_element_sort_is_underdetermined() {
        assert!(matches!(
            inference_error("map b: Bool; eqn b = [] == [];"),
            InferenceError::UnderdeterminedSort { .. }
        ));
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_undeclared_name() {
        let text = "map b: Bool; eqn b = undeclared;";
        match inference_error(text) {
            InferenceError::UndeclaredName { name, span } => {
                assert_eq!(name, "undeclared");
                assert_eq!(&text[span.start..span.end], "undeclared");
            }
            other => panic!("expected UndeclaredName, got {other}"),
        }
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_non_boolean_condition() {
        let text = "map f: Nat -> Bool; var n: Nat; eqn n -> f(n) = true;";
        match inference_error(text) {
            InferenceError::ConditionNotBool { condition, span } => {
                assert_eq!(condition, "n");
                // The span points at the condition, not at the variable declaration.
                assert_eq!(span.start, text.rfind("n ->").unwrap());
                assert_eq!(span.end, span.start + 1);
            }
            other => panic!("expected ConditionNotBool, got {other}"),
        }
    }

    /// The literal stays `Pos` and is upcast into the join with the `Nat` left-hand side.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_sides_join_through_upcast() {
        assert_eq!(typed_equation("map f: Nat; eqn f = 1;"), "f: Nat = 1: Pos;");
    }

    /// A lambda has the function sort from its bound variable's sort to its body's sort.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_lambda_infers_function_sort() {
        assert_eq!(
            typed_equation("map f: Nat -> Bool; eqn f = lambda n: Nat. true;"),
            "f: (Nat -> Bool) = (lambda n: Nat . true: Bool): (Nat -> Bool);"
        );
    }

    /// A quantifier is `Bool`, and its variable has the declared sort.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_quantifier_infers_bool_sort() {
        assert_eq!(
            typed_equation("map b: Bool; eqn b = forall n: Nat. n >= 0;"),
            "b: Bool = (forall n: Nat . >=(n: Nat, 0: Nat): (Nat # Nat -> Bool)): Bool;"
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_quantifier_requires_boolean_body() {
        let text = "map b: Bool; eqn b = forall n: Nat. n;";
        match inference_error(text) {
            InferenceError::QuantifierNotBool { body, span } => {
                assert_eq!(body, "n");
                // The span points at the body, not at the bound variable just before it.
                assert_eq!(span.start, text.len() - 2);
                assert_eq!(span.end, text.len() - 1);
            }
            other => panic!("expected QuantifierNotBool, got {other}"),
        }
    }

    /// A `whr` variable takes the sort of its assignment, not a declared sort.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_where_binds_variable_to_assignment_sort() {
        assert_eq!(
            typed_equation("map g: Nat; eqn g = (x + 1) whr x = 2 end;"),
            "g: Nat = +(x: Pos, 1: Pos): (Pos # Pos -> Pos) whr x = 2: Pos end: Pos;"
        );
    }

    /// Every assignment is typed in the outer scope, so `y`'s `x` is the declared `Nat` variable even
    /// though the same `whr` rebinds `x` to a `Bool`.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_where_assignments_do_not_see_each_other() {
        assert_eq!(
            typed_equation("map f: Nat -> Bool; var x: Nat; eqn f(x) = true whr x = false, y = x end;"),
            "f(x: Nat): (Nat -> Bool) = true: Bool whr x = false: Bool, y = x: Nat end: Bool;"
        );
    }

    /// Extracts the inferred sorts and name targets of the first equation.
    fn typing(spec: &DataSpecification) -> (&[ResolvedSortId], &HashMap<ExprId, NameTarget>) {
        let EquationTyping { sorts, names, .. } = spec.equation_typing((EqnSpecId::new(0), EquationId::new(0)));
        (sorts, names)
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_set_literal_takes_finite_set_sort() {
        assert_eq!(
            typed_equation("map s: FSet(Pos); eqn s = {1, 2};"),
            "s: FSet(Pos) = { 1: Pos, 2: Pos }: FSet(Pos);"
        );
    }

    /// The enumeration stays `FSet(Nat)` under the `Set(Nat)` join and the literals keep `Pos`.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_set_literal_widens_to_set_at_use() {
        assert_eq!(
            typed_equation("map s: Set(Nat); eqn s = {1, 2};"),
            "s: Set(Nat) = { 1: Pos, 2: Pos }: FSet(Nat);"
        );
    }

    /// The element sort is the join `Int`; the literal itself stays `Pos`.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_set_elements_join_to_common_supersort() {
        assert_eq!(
            typed_equation("map s: Int -> FSet(Int); var n: Int; eqn s(n) = {1, n};"),
            "s(n: Int): (Int -> FSet(Int)) = { 1: Pos, n: Int }: FSet(Int);"
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_empty_set_takes_element_sort_from_context() {
        assert_eq!(
            typed_equation("map s: Set(Nat); eqn s = {};"),
            "s: Set(Nat) = {}: FSet(Nat);"
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_free_empty_set_is_underdetermined() {
        assert!(matches!(
            inference_error("map b: Bool; eqn b = {} == {};"),
            InferenceError::UnderdeterminedSort { .. }
        ));
    }

    /// Both sides join at `Nat` for `+: Nat # Pos -> Pos` and `+: Nat # Nat -> Nat`; the first
    /// types the right-hand side at `Pos`, below `Nat`, so it is the least typing.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_addition_takes_the_least_result_sort() {
        assert_eq!(
            typed_equation("map f: Nat -> Nat; var x: Nat; eqn f(x) = x + 1;"),
            "f(x: Nat): (Nat -> Nat) = +(x: Nat, 1: Pos): (Nat # Pos -> Pos);"
        );
    }

    /// The element is `Nat`, the count keeps its minimal sort `Pos`.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_bag_literal_counts_are_natural() {
        assert_eq!(
            typed_equation("map b: FBag(Nat); eqn b = {0: 2};"),
            "b: FBag(Nat) = { 0: Nat: 2: Pos }: FBag(Nat);"
        );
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
        assert_eq!(
            typed_equation("map b: Bag(Pos); eqn b = {:};"),
            "b: Bag(Pos) = {:}: FBag(Pos);"
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_set_comprehension_from_boolean_body() {
        assert_eq!(
            typed_equation("map s: Set(Nat); eqn s = { n: Nat | n < 3 };"),
            "s: Set(Nat) = { n: Nat | <(n: Nat, 3: Pos): (Nat # Nat -> Bool) }: Set(Nat);"
        );
    }

    /// A numeric body makes a bag; the body itself keeps its sort `Pos`.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_bag_comprehension_from_numeric_body() {
        assert_eq!(
            typed_equation("map b: Pos -> Bag(Nat); var m: Pos; eqn b(m) = { n: Nat | m };"),
            "b(m: Pos): (Pos -> Bag(Nat)) = { n: Nat | m: Pos }: Bag(Nat);"
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_bag_comprehension_from_positive_body() {
        assert_eq!(
            typed_equation("map b: Bag(Pos); eqn b = { p: Pos | 2 };"),
            "b: Bag(Pos) = { p: Pos | 2: Pos }: Bag(Pos);"
        );
    }

    /// `f(n)` types as both `Bool` (a set) and `Nat` (a bag), and `==` accepts either pair.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_comprehension_readings_can_be_ambiguous() {
        let text = "map f: Nat -> Bool; f: Nat -> Nat; b: Bool; eqn b = { n: Nat | f(n) } == { n: Nat | f(n) };";
        match inference_error(text) {
            InferenceError::AmbiguousExpression { expression, span } => {
                assert_eq!(expression, "b = ==({ n: Nat | f(n) }, { n: Nat | f(n) })");
                assert_eq!(&text[span.start..span.end], &text[text.find("b = {").unwrap()..]);
            }
            other => panic!("expected AmbiguousExpression, got {other}"),
        }
    }

    /// A comprehension variable may not have the name of a mapping (Groote & Mousavi, Table 15.1).
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_comprehension_variable_named_as_mapping_is_rejected() {
        let text = "map n: Bool; s: Set(Nat); b: Bool; eqn b = ({ n: Nat | n < 3 } == s) && n;";
        let result = DataSpecification::from_untyped(UntypedDataSpecification::parse(text).unwrap());
        assert!(
            matches!(result, Err(WellTypedError::VariableNamedAsFunction { ref name, .. }) if name == "n"),
            "got {:?}",
            result.err()
        );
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
        let text = "map s: Set(Nat); eqn s = { x: Nat # Nat | true };";
        match inference_error(text) {
            InferenceError::InvalidBinderSort { sort, span, .. } => {
                // `Display` parenthesizes the product; the span is the binder's own identifier.
                assert_eq!(sort, "(Nat # Nat)");
                assert_eq!(span.start, text.find("x:").unwrap());
                assert_eq!(span.end, span.start + 1);
            }
            other => panic!("expected InvalidBinderSort, got {other}"),
        }
    }

    /// No container sort is declared, so `in` exists only through the polymorphic template.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_polymorphic_membership_over_undeclared_container_sort() {
        assert_eq!(
            typed_equation("sort D = struct a | b | c; map f: D -> Bool; var x: D; eqn f(x) = x in { a, b };"),
            "f(x: D): (D -> Bool) = in(x: D, { a: D, b: D }: FSet(D)): (D # FSet(D) -> Bool);"
        );
    }

    /// `head` and `|>` come from the list template; the elements stay `Pos`.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_polymorphic_list_operations() {
        assert_eq!(
            typed_equation("map n: Nat; eqn n = head([1, 2]);"),
            "n: Nat = head(|>(1: Pos, |>(2: Pos, []: List(Pos)): (Pos # List(Pos) -> List(Pos))): (Pos # List(Pos) -> List(Pos))): (List(Pos) -> Pos);"
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_function_update_is_polymorphic() {
        assert_eq!(
            typed_equation("map f: Nat -> Bool; g: Nat -> Bool; eqn g = f[1 -> true];"),
            "g: (Nat -> Bool) = @func_update(f: (Nat -> Bool), 1: Pos, true: Bool): (Nat -> Bool # Nat # Bool -> Nat -> Bool);"
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_comprehension_over_alias() {
        assert_eq!(
            typed_equation("sort A = Nat; map s: Set(A); eqn s = { a: A | a < 3 };"),
            "s: Set(Nat) = { a: Nat | <(a: Nat, 3: Pos): (Nat # Nat -> Bool) }: Set(Nat);"
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_comprehension_over_user_sort() {
        assert_eq!(
            typed_equation("sort D = struct d1 | d2; map s: Set(D); eqn s = { x: D | x == d1 };"),
            "s: Set(D) = { x: D | ==(x: D, d1: D): (D # D -> Bool) }: Set(D);"
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_equations_without_typing() {
        assert_no_typing("map f: Bool; eqn f = 1;", "f = 1");
        assert_no_typing("map s: FSet(Nat); eqn s = {1, true};", "s = { 1, true }");
        // A bag count must be a natural number.
        assert_no_typing("map b: FBag(Nat); r: Real; eqn b = {0: r};", "b = { 0: r }");
        // A comprehension body must be `Bool` or a number.
        assert_no_typing(
            "map r: Real; s: Set(Nat); eqn s = { n: Nat | r };",
            "s = { n: Nat | r }",
        );
    }

    /// Declared sorts resolve through aliases to their normal form; a struct is its own nominal sort,
    /// also behind an alias chain; function sorts keep their (flattened) domain.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_declared_sorts_are_resolved() {
        assert_eq!(mapping_sorts("map f: Nat;"), ["f: Nat"]);
        assert_eq!(mapping_sorts("sort D = Nat; map f: List(D);"), ["f: List(Nat)"]);
        assert_eq!(mapping_sorts("map f: Nat # Bool -> Real;"), ["f: (Nat # Bool -> Real)"]);
        assert_eq!(
            mapping_sorts("map f: (Nat -> Bool) -> Bool; g: Nat -> Bool;"),
            ["f: ((Nat -> Bool) -> Bool)", "g: (Nat -> Bool)"]
        );
        assert_eq!(mapping_sorts("sort D = struct a | b; map f: D;"), ["f: D"]);
        assert_eq!(
            mapping_sorts("sort A = B; B = struct c; map f: A; g: B;"),
            ["f: B", "g: B"]
        );
    }

    /// An equation variable has its declared sort, also through an alias onto a struct.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_equation_variable_has_its_declared_sort() {
        assert_eq!(
            typed_equation("sort D; A = B; B = struct s | c; map g: A -> Bool; var x: A; eqn g(x) = x == c;"),
            "g(x: B): (B -> Bool) = ==(x: B, c: B): (B # B -> Bool);"
        );
    }

    /// The operators of the basic sorts come from their system-defined signatures, overloads
    /// included.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_basic_sort_operators_are_resolved() {
        assert_eq!(
            typed_equation("map b: Bool; eqn b = true && false;"),
            "b: Bool = &&(true: Bool, false: Bool): (Bool # Bool -> Bool);"
        );
        assert_eq!(
            typed_equation("map n: Nat; eqn n = max(1, 0);"),
            "n: Nat = max(1: Pos, 0: Nat): (Pos # Nat -> Pos);"
        );
        assert_eq!(
            typed_equation("map n: Nat; eqn n = max(0, 0);"),
            "n: Nat = max(0: Nat, 0: Nat): (Nat # Nat -> Nat);"
        );
    }

    /// The single equation of `text`, with every subexpression annotated with its inferred sort.
    #[track_caller]
    fn typed_equation(text: &str) -> String {
        let spec = DataSpecification::from_untyped(UntypedDataSpecification::parse(text).unwrap())
            .unwrap_or_else(|err| panic!("expected {text} to typecheck, got {err}"));
        let typed = spec.to_typed_string().to_string();
        let (_, equations) = typed.split_once("eqn\n").expect("the specification has an eqn section");
        let lines: Vec<_> = equations.lines().collect();
        assert_eq!(lines.len(), 1, "expected a single equation in {typed}");
        lines[0].trim().to_string()
    }

    /// Asserts that `text` is rejected because its equation, which prints as `expression`, has no
    /// typing; the whole equation including its `;`, which ends `text`, is blamed.
    #[track_caller]
    fn assert_no_typing(text: &str, expression: &str) {
        match inference_error(text) {
            InferenceError::NoTyping {
                expression: actual,
                sort,
                span,
            } => {
                assert_eq!(actual, expression);
                assert_eq!(span.start, text.find("eqn ").unwrap() + "eqn ".len());
                assert_eq!(span.end, text.len());
                // A whole-equation check has no externally supplied expected sort.
                assert_eq!(sort, None);
            }
            other => panic!("expected NoTyping, got {other}"),
        }
    }

    /// The resolved sorts of the mappings of `text`, as `name: sort`.
    fn mapping_sorts(text: &str) -> Vec<String> {
        let spec = DataSpecification::from_untyped(UntypedDataSpecification::parse(text).unwrap()).unwrap();
        let typed = spec.to_typed_string().to_string();
        let (_, mappings) = typed.split_once("map\n").expect("the specification has a map section");
        mappings
            .lines()
            .take_while(|line| !line.trim().is_empty())
            .map(|line| line.trim().trim_end_matches(';').to_string())
            .collect()
    }
}
