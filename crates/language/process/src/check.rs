use std::collections::HashMap;
use std::convert::Infallible;
use std::ops::ControlFlow;

use merc_syntax::ActionName;
use merc_syntax::Assignment;
use merc_syntax::CommExpr;
use merc_syntax::DataExpr;
use merc_syntax::ProcessExpr;
use merc_syntax::ProcessExprKind;
use merc_syntax::Rename;
use merc_syntax::Span;
use merc_syntax::Traverse;
use merc_syntax::UntypedProcessSpecification;
use merc_syntax::VarId;

use merc_typecheck::DataSpecification;
use merc_typecheck::ResolvedName;
use merc_typecheck::TypingInfo;
use merc_typecheck::internal::ResolvedSortId;
use merc_typecheck::internal::SortReference;
use merc_typecheck::internal::bool_sort;
use merc_typecheck::internal::checking::Scope;
use merc_typecheck::internal::checking::check_expression_against_typed;
use merc_typecheck::internal::checking::collect_binder_sorts;
use merc_typecheck::internal::checking::declare_variables;
use merc_typecheck::internal::checking::resolve_single_candidate;
use merc_typecheck::internal::collect_sort_name_references;
use merc_typecheck::internal::declared_span;
use merc_typecheck::internal::display_sort;
use merc_typecheck::internal::is_materializable;
use merc_typecheck::internal::join_sorts;
use merc_typecheck::internal::push_resolved_name;
use merc_typecheck::internal::push_sort_references;
use merc_typecheck::internal::real_sort;

use crate::ActionTyping;
use crate::BodyTyping;
use crate::CheckedExpression;
use crate::NodeTyping;
use crate::ProcessError;
use crate::ProcessTyping;
use crate::SortMismatch;
use crate::process_specification::DeclarationTables;
use crate::process_specification::ProcessDeclaration;
use crate::process_specification::resolve_declared_sort;

/// Checks a process specification against the declared sorts, returning the
/// merged typing information and what the check resolved.
pub(super) fn check_process_specification(
    data: &mut DataSpecification,
    tables: &DeclarationTables,
    spec: &UntypedProcessSpecification,
) -> Result<(TypingInfo, ProcessTyping), ProcessError> {
    let mut typing = TypingInfo::default();
    let mut sort_references = Vec::new();

    for decl in &spec.action_declarations {
        for sort in &decl.args {
            collect_sort_name_references(sort, &mut sort_references);
        }
    }

    for decl in &spec.process_declarations {
        for param in &decl.params {
            collect_sort_name_references(&param.sort, &mut sort_references);
        }
    }

    for decl in &spec.global_variables {
        collect_sort_name_references(&decl.sort, &mut sort_references);
    }

    let mut globals = Vec::new();
    declare_variables(
        data,
        &mut globals,
        &mut typing,
        &spec.global_variables,
        tables.global_sorts.iter().copied(),
    );

    let mut bodies = Vec::with_capacity(tables.processes.len());
    for process in &tables.processes {
        let declaration = process.declaration;

        // A process's own parameters are in scope throughout its body.
        let mut scope = globals.clone();
        let sorts = process.parameter_sorts.iter().copied();
        declare_variables(data, &mut scope, &mut typing, &declaration.params, sorts);

        collect_scope(data, &declaration.body, &mut scope, &mut sort_references, &mut typing)?;
        let nodes = check_process_expr(data, tables, Some(process), &scope, &declaration.body, &mut typing)?;
        bodies.push(BodyTyping {
            variable_sorts: scope.into_iter().collect(),
            nodes,
        });
    }

    let mut init_typing = None;
    if let Some(init) = &spec.init {
        let mut scope = globals.clone();
        collect_scope(data, init, &mut scope, &mut sort_references, &mut typing)?;

        let nodes = check_process_expr(data, tables, None, &scope, init, &mut typing)?;
        init_typing = Some(BodyTyping {
            variable_sorts: scope.into_iter().collect(),
            nodes,
        });
    }

    push_sort_references(data, &sort_references, &mut typing);

    let process_typing = ProcessTyping {
        global_sorts: tables.global_sorts.clone(),
        actions: action_typings(tables),
        parameter_sorts: tables
            .processes
            .iter()
            .map(|process| process.parameter_sorts.clone())
            .collect(),
        bodies,
        init: init_typing,
    };
    Ok((typing, process_typing))
}

/// The action labels of `tables`, indexed as the `action_domains` of its action table.
fn action_typings(tables: &DeclarationTables) -> Vec<ActionTyping> {
    let mut names = vec![None; tables.actions.action_domains.len()];
    for (name, indices) in &tables.actions.actions_by_name {
        for &index in indices {
            names[index] = Some(name.clone());
        }
    }

    names
        .into_iter()
        .zip(&tables.actions.action_domains)
        .map(|(name, domain)| ActionTyping {
            name: name.expect("every action label is reachable by its name"),
            domain: domain.clone(),
        })
        .collect()
}

/// Collects the scope for a process expression, resolving the declared sorts of
/// all `sum`/`dist` binders.
fn collect_scope(
    data: &mut DataSpecification,
    expr: &ProcessExpr,
    scope: &mut Vec<(VarId, ResolvedSortId)>,
    sort_references: &mut Vec<SortReference>,
    typing: &mut TypingInfo,
) -> Result<(), ProcessError> {
    expr.try_visit(|expr| {
        if let ProcessExprKind::Sum { variables, .. } | ProcessExprKind::Dist { variables, .. } = &expr.node {
            collect_binder_sorts(data, scope, sort_references, typing, variables, resolve_declared_sort)?;
        }
        Ok(ControlFlow::Continue(()))
    })
    .map(|_: Option<Infallible>| ())
}

/// Type-checks a process expression: every action instance/instantiation, `dist`'s weight,
/// `cond -> ...`'s condition, an `@`-time, and the `hide`/`block`/`allow`/`comm`/`rename` action
/// names and their sort compatibility.
///
/// `caller` is the process whose body `expr` is, or `None` for `init`.
///
/// Returns what was resolved for every node, in the order of [BodyTyping]'s `nodes`.
fn check_process_expr(
    data: &mut DataSpecification,
    tables: &DeclarationTables,
    caller: Option<&ProcessDeclaration>,
    scope: &Scope,
    expr: &ProcessExpr,
    typing: &mut TypingInfo,
) -> Result<Vec<NodeTyping>, ProcessError> {
    let mut nodes = Vec::new();
    expr.try_visit(|expr| {
        let node = match &expr.node {
            ProcessExprKind::Delta
            | ProcessExprKind::Tau
            | ProcessExprKind::Sum { .. }
            | ProcessExprKind::Binary { .. } => NodeTyping::Structural,

            ProcessExprKind::Action(name, args) => {
                check_action_or_process(data, tables, scope, name, args, &expr.span, typing)?
            }
            ProcessExprKind::Id(name, assignments) => {
                check_instantiation(data, tables, caller, scope, name, assignments, &expr.span, typing)?
            }

            // Checked against `Real`: `dist`'s weight is the distribution's density over its own
            // bound variables, already part of `scope` (collected up front by `collect_scope`).
            ProcessExprKind::Dist { expr: weight, .. } => {
                let real_sort = real_sort(data);
                NodeTyping::Expression(Box::new(check_against(data, scope, weight, real_sort, typing)?))
            }

            ProcessExprKind::Condition { condition, .. } => {
                let bool_sort = bool_sort(data);
                NodeTyping::Expression(Box::new(check_against(data, scope, condition, bool_sort, typing)?))
            }

            ProcessExprKind::At { operand: time, .. } => {
                let real_sort = real_sort(data);
                NodeTyping::Expression(Box::new(check_against(data, scope, time, real_sort, typing)?))
            }

            ProcessExprKind::Hide { actions, .. } | ProcessExprKind::Block { actions, .. } => {
                check_action_names(tables, actions, typing)?;
                NodeTyping::Structural
            }
            ProcessExprKind::Allow { actions, .. } => {
                for label in actions {
                    check_action_names(tables, &label.actions, typing)?;
                }
                NodeTyping::Structural
            }
            ProcessExprKind::Comm { comm, .. } => {
                for c in comm {
                    check_action_names(tables, &c.from.actions, typing)?;
                    check_action_names(tables, std::slice::from_ref(&c.to), typing)?;
                    check_comm_sorts(data, tables, c)?;
                }
                check_comm_set(comm)?;
                NodeTyping::Structural
            }
            ProcessExprKind::Rename { renames, .. } => {
                for r in renames {
                    check_action_names(tables, std::slice::from_ref(&r.from), typing)?;
                    check_action_names(tables, std::slice::from_ref(&r.to), typing)?;
                    check_rename_sorts(data, tables, r)?;
                }
                NodeTyping::Structural
            }
        };
        nodes.push(node);
        Ok(ControlFlow::Continue(()))
    })
    .map(|_: Option<Infallible>| nodes)
}

/// Checks `expr` against `expected`, keeping the checked expression.
fn check_against(
    data: &mut DataSpecification,
    scope: &Scope,
    expr: &DataExpr,
    expected: ResolvedSortId,
    typing: &mut TypingInfo,
) -> Result<CheckedExpression, ProcessError> {
    let expression = check_expression_against_typed::<ProcessError>(data, scope, expr, expected, typing)?;
    Ok(CheckedExpression { expression, expected })
}

/// Checks the arguments of the overload that [check_action_or_process] or [check_instantiation]
/// resolved once more, now keeping the checked expressions. The overload resolution checks every
/// candidate into a scratch typing, which is dropped for the candidates that fail.
fn check_resolved_arguments<'e, I>(
    data: &mut DataSpecification,
    scope: &Scope,
    arguments: I,
) -> Result<Vec<CheckedExpression>, ProcessError>
where
    I: IntoIterator<Item = (&'e DataExpr, ResolvedSortId)>,
{
    arguments
        .into_iter()
        .map(|(expr, expected)| check_against(data, scope, expr, expected, &mut TypingInfo::default()))
        .collect()
}

/// Which declaration table an [`check_action_or_process`] candidate came from, kept alongside its
/// resolved argument domain so the winning candidate's own declaration span can be recovered once
/// exactly one succeeds.
enum Candidate {
    Action(usize),
    Process(usize),
}

/// Resolves `name(args)` (an action instance or a positional process instantiation against both declaration tables, trying every
/// candidate of the right arity and requiring exactly one to succeed.
///
/// Each candidate is checked against its own scratch `TypingInfo`, merged into `typing` only once
/// the single successful candidate is known — a failed or ultimately-ambiguous candidate's typing
/// must never reach `typing`, since it would otherwise misreport a sort for the wrong overload at
/// the same span. On success, also pushes a [`ResolvedName::Action`]/[`ResolvedName::Process`] at
/// `name`'s own span.
fn check_action_or_process(
    data: &mut DataSpecification,
    tables: &DeclarationTables,
    scope: &Scope,
    name: &ActionName,
    args: &[DataExpr],
    span: &Span,
    typing: &mut TypingInfo,
) -> Result<NodeTyping, ProcessError> {
    let candidates: Vec<(Candidate, Vec<ResolvedSortId>)> = tables
        .actions
        .actions_by_name
        .get(name.as_str())
        .into_iter()
        .flatten()
        .map(|&index| (Candidate::Action(index), tables.actions.action_domains[index].clone()))
        .chain(
            tables
                .processes_by_name
                .get(name.as_str())
                .into_iter()
                .flatten()
                .map(|&index| {
                    (
                        Candidate::Process(index),
                        tables.processes[index].parameter_sorts.clone(),
                    )
                }),
        )
        .filter(|(_, domain)| domain.len() == args.len())
        .collect();

    if candidates.is_empty() {
        return Err(ProcessError::UndeclaredActionOrProcess {
            name: name.node.clone(),
            arity: args.len(),
            span: span.clone(),
            candidates: tables
                .actions
                .actions_by_name
                .keys()
                .chain(tables.processes_by_name.keys())
                .cloned()
                .collect(),
        });
    }

    let ((candidate, domain), mut matched_typing) = resolve_single_candidate(
        &candidates,
        |(_, expected), candidate_typing| check_arguments(data, scope, args, expected, candidate_typing),
        |cause| ProcessError::NoMatchingOverload {
            name: name.node.clone(),
            span: span.clone(),
            cause: Box::new(cause),
        },
        |count| ProcessError::AmbiguousActionOrProcess {
            name: name.node.clone(),
            count,
            span: span.clone(),
        },
    )?;

    let resolved = match candidate {
        Candidate::Action(index) => ResolvedName::Action {
            name: name.node.clone(),
            declaration: declared_span(&tables.actions.action_decl_spans[*index]),
        },
        Candidate::Process(index) => ResolvedName::Process {
            name: name.node.clone(),
            declaration: declared_span(&tables.processes[*index].declaration.identifier.span),
        },
    };
    push_resolved_name(&mut matched_typing, name.span.clone(), resolved);
    typing.merge(matched_typing);

    let arguments = check_resolved_arguments(data, scope, args.iter().zip(domain.iter().copied()))?;
    Ok(match candidate {
        Candidate::Action(action) => NodeTyping::Action {
            action: *action,
            arguments,
        },
        Candidate::Process(process) => NodeTyping::Instance {
            process: *process,
            arguments,
        },
    })
}

fn check_arguments(
    data: &mut DataSpecification,
    scope: &Scope,
    args: &[DataExpr],
    expected: &[ResolvedSortId],
    typing: &mut TypingInfo,
) -> Result<(), ProcessError> {
    for (arg, &sort) in args.iter().zip(expected) {
        check_against(data, scope, arg, sort, typing)?;
    }
    Ok(())
}

/// Resolves `P(x = e, ...)` (the assignment form of process instantiation) against every
/// same-named process declaration whose parameters cover every assigned identifier, requiring
/// exactly one to succeed. Unlike [`check_action_or_process`], this is not arity-filtered: an
/// assignment list may legally leave some parameters unassigned.
///
/// Merges only the single successful candidate's `TypingInfo` into `typing`, plus a
/// [`ResolvedName::Process`] at `name`'s own span.
///
/// A parameter that `assignments` leaves out keeps the value of the parameter of `caller` with
/// the same name, so `caller` must have a parameter with that name and sort, as in mCRL2; `init`
/// (a `caller` of `None`) must assign every parameter.
#[expect(
    clippy::too_many_arguments,
    reason = "the checks share the declaration tables and typing"
)]
fn check_instantiation(
    data: &mut DataSpecification,
    tables: &DeclarationTables,
    caller: Option<&ProcessDeclaration>,
    scope: &Scope,
    name: &ActionName,
    assignments: &[Assignment],
    span: &Span,
    typing: &mut TypingInfo,
) -> Result<NodeTyping, ProcessError> {
    let indices: &[usize] = tables.processes_by_name.get(name.as_str()).map_or(&[], Vec::as_slice);
    if indices.is_empty() {
        return Err(ProcessError::UndeclaredActionOrProcess {
            name: name.node.clone(),
            arity: assignments.len(),
            span: span.clone(),
            candidates: tables
                .actions
                .actions_by_name
                .keys()
                .chain(tables.processes_by_name.keys())
                .cloned()
                .collect(),
        });
    }

    let (&index, mut matched_typing) = resolve_single_candidate(
        indices,
        |&index, candidate_typing| {
            check_one_instantiation(
                data,
                scope,
                &tables.processes[index],
                assignments,
                &name.node,
                candidate_typing,
            )
        },
        |cause| ProcessError::NoMatchingOverload {
            name: name.node.clone(),
            span: span.clone(),
            cause: Box::new(cause),
        },
        |count| ProcessError::AmbiguousActionOrProcess {
            name: name.node.clone(),
            count,
            span: span.clone(),
        },
    )?;

    push_resolved_name(
        &mut matched_typing,
        name.span.clone(),
        ResolvedName::Process {
            name: name.node.clone(),
            declaration: declared_span(&tables.processes[index].declaration.identifier.span),
        },
    );
    typing.merge(matched_typing);

    let process = &tables.processes[index];
    for (parameter, &sort) in process.declaration.params.iter().zip(&process.parameter_sorts) {
        let name = &parameter.identifier.node;
        let assigned = assignments.iter().any(|assignment| assignment.identifier == *name);
        let inherited = caller.and_then(|caller| caller.parameter_sort(name)) == Some(sort);
        if !assigned && !inherited {
            return Err(ProcessError::UnassignedProcessParameter {
                process: process.declaration.identifier.node.clone(),
                name: name.clone(),
                span: span.clone(),
            });
        }
    }

    let values = check_resolved_arguments(
        data,
        scope,
        assignments.iter().map(|assignment| {
            let sort = process
                .parameter_sort(&assignment.identifier)
                .expect("the resolved overload declares every assigned parameter");
            (&assignment.expr, sort)
        }),
    )?;
    Ok(NodeTyping::Assignments { process: index, values })
}

fn check_one_instantiation(
    data: &mut DataSpecification,
    scope: &Scope,
    process_declaration: &ProcessDeclaration<'_>,
    assignments: &[Assignment],
    process: &str,
    typing: &mut TypingInfo,
) -> Result<(), ProcessError> {
    let mut assigned: Vec<&str> = Vec::with_capacity(assignments.len());
    for assignment in assignments {
        let Some(sort) = process_declaration.parameter_sort(&assignment.identifier) else {
            return Err(ProcessError::UnknownProcessParameter {
                process: process.to_string(),
                name: assignment.identifier.clone(),
                span: assignment.span.clone(),
            });
        };
        if assigned.contains(&assignment.identifier.as_str()) {
            return Err(ProcessError::DuplicateAssignment {
                process: process.to_string(),
                name: assignment.identifier.clone(),
                span: assignment.span.clone(),
            });
        }
        assigned.push(&assignment.identifier);
        check_against(data, scope, &assignment.expr, sort, typing)?;
    }
    Ok(())
}

/// Checks that every `names` entry is a declared action, reporting the offending name's own
/// [Span] (rather than the enclosing expression's), since each [ActionName] carries one. On
/// success, also pushes a [`ResolvedName::ActionSet`] at each name's own span: unlike
/// [`check_action_or_process`], there is no argument list here to narrow an overloaded name down
/// to one declaration, so every declaration sharing the name is offered.
fn check_action_names(
    tables: &DeclarationTables,
    names: &[ActionName],
    typing: &mut TypingInfo,
) -> Result<(), ProcessError> {
    for name in names {
        let Some(indices) = tables.actions.actions_by_name.get(name.as_str()) else {
            return Err(ProcessError::UndeclaredAction {
                name: name.node.clone(),
                span: name.span.clone(),
                candidates: tables.actions.actions_by_name.keys().cloned().collect(),
            });
        };

        let declarations = indices
            .iter()
            .filter_map(|&index| declared_span(&tables.actions.action_decl_spans[index]))
            .collect();
        push_resolved_name(
            typing,
            name.span.clone(),
            ResolvedName::ActionSet {
                name: name.node.clone(),
                declarations,
            },
        );
    }
    Ok(())
}

/// Checks that `comm`'s combined actions have a jointly compatible sort.
///
/// Called after [`check_action_names`] has already confirmed every name `comm` mentions is
/// declared, so every name here has at least one candidate overload.
fn check_comm_sorts(
    data: &mut DataSpecification,
    tables: &DeclarationTables,
    comm: &CommExpr,
) -> Result<(), ProcessError> {
    let from_options: Vec<&[usize]> = comm
        .from
        .actions
        .iter()
        .map(|name| {
            tables
                .actions
                .actions_by_name
                .get(name.as_str())
                .map(Vec::as_slice)
                .unwrap_or(&[])
        })
        .collect();
    let to_options: &[usize] = tables
        .actions
        .actions_by_name
        .get(comm.to.as_str())
        .map(Vec::as_slice)
        .unwrap_or(&[]);

    let mut chosen = Vec::with_capacity(from_options.len());
    let mut reason = None;
    if try_from_overloads(data, tables, &from_options, &mut chosen, to_options, &mut reason) {
        return Ok(());
    }

    Err(ProcessError::IncompatibleCommunication {
        lhs: comm
            .from
            .actions
            .iter()
            .map(|name| name.as_str())
            .collect::<Vec<_>>()
            .join("|"),
        result: comm.to.node.clone(),
        reason: reason.unwrap_or(SortMismatch::NoOverloads),
        span: comm.to.span.clone(),
    })
}

/// Checks conditions on the communications of one `comm`: an action name occurs
/// in the left-hand side of at most one communication, and the result of a
/// communication occurs in no other left-hand side. So `{a|a -> a}` is allowed,
/// and `{a|b -> c, a|d -> e}` and `{a|b -> c, c|d -> e}` are not: their result
/// would depend on the order in which the communications are applied.
fn check_comm_set(comm: &[CommExpr]) -> Result<(), ProcessError> {
    let mut owner: HashMap<&str, usize> = HashMap::new();
    for (index, c) in comm.iter().enumerate() {
        for name in &c.from.actions {
            if *owner.entry(name.as_str()).or_insert(index) != index {
                return Err(ProcessError::AmbiguousCommunication {
                    name: name.node.clone(),
                    span: name.span.clone(),
                });
            }
        }
    }

    for (index, c) in comm.iter().enumerate() {
        if owner.get(c.to.as_str()).is_some_and(|owner| *owner != index) {
            return Err(ProcessError::CommunicationResultCommunicates {
                name: c.to.node.clone(),
                span: c.to.span.clone(),
            });
        }
    }
    Ok(())
}

/// Backtracks over every combination of one overload per left-hand action name.
fn try_from_overloads(
    data: &mut DataSpecification,
    tables: &DeclarationTables,
    remaining: &[&[usize]],
    chosen: &mut Vec<usize>,
    to_options: &[usize],
    reason: &mut Option<SortMismatch>,
) -> bool {
    let Some((options, rest)) = remaining.split_first() else {
        for &to_index in to_options {
            match combined_sort_matches(data, tables, chosen, to_index) {
                Ok(()) => return true,
                Err(message) => {
                    reason.get_or_insert(message);
                }
            }
        }
        return false;
    };

    for &index in *options {
        chosen.push(index);
        let matched = try_from_overloads(data, tables, rest, chosen, to_options, reason);
        chosen.pop();
        if matched {
            return true;
        }
    }
    false
}

/// The `rename` counterpart of [`check_comm_sorts`].
fn check_rename_sorts(
    data: &mut DataSpecification,
    tables: &DeclarationTables,
    rename: &Rename,
) -> Result<(), ProcessError> {
    let from_options: &[usize] = tables
        .actions
        .actions_by_name
        .get(rename.from.as_str())
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let to_options: &[usize] = tables
        .actions
        .actions_by_name
        .get(rename.to.as_str())
        .map(Vec::as_slice)
        .unwrap_or(&[]);

    let mut reason = None;
    for &from_index in from_options {
        for &to_index in to_options {
            match combined_sort_matches(data, tables, std::slice::from_ref(&from_index), to_index) {
                Ok(()) => return Ok(()),
                Err(message) => {
                    reason.get_or_insert(message);
                }
            }
        }
    }

    Err(ProcessError::IncompatibleRename {
        from: rename.from.node.clone(),
        to: rename.to.node.clone(),
        reason: reason.unwrap_or(SortMismatch::NoOverloads),
        span: rename.to.span.clone(),
    })
}

/// Checks one concrete choice of overloads.
fn combined_sort_matches(
    data: &mut DataSpecification,
    tables: &DeclarationTables,
    from_indices: &[usize],
    to_index: usize,
) -> Result<(), SortMismatch> {
    let to_domain = &tables.actions.action_domains[to_index];
    let arity = to_domain.len();
    if let Some(&mismatched) = from_indices
        .iter()
        .find(|&&index| tables.actions.action_domains[index].len() != arity)
    {
        return Err(SortMismatch::Arity {
            found: tables.actions.action_domains[mismatched].len(),
            expected: arity,
        });
    }

    let mut failure: Option<(usize, ResolvedSortId, ResolvedSortId)> = None;
    'positions: for (position, &expected) in to_domain.iter().enumerate() {
        let mut joined = tables.actions.action_domains[from_indices[0]][position];
        for &index in &from_indices[1..] {
            let candidate = tables.actions.action_domains[index][position];
            let next = join_sorts(data, joined, candidate)
                .filter(|&sort| is_materializable(data, joined, sort) && is_materializable(data, candidate, sort));
            joined = match next {
                Some(sort) => sort,
                None => {
                    failure = Some((position, joined, candidate));
                    break 'positions;
                }
            };
        }
        if !is_materializable(data, joined, expected) {
            failure = Some((position, joined, expected));
            break;
        }
    }

    match failure {
        None => Ok(()),
        Some((position, lhs, rhs)) => Err(SortMismatch::Parameter {
            position: position + 1,
            lhs: display_sort(data, lhs),
            rhs: display_sort(data, rhs),
        }),
    }
}
