//! Variable resolution for process specifications: ties every free variable occurrence in a
//! `proc` body or `init` to the declaration (a global, a process parameter, or a `sum`/`dist`
//! binder) it refers to.

use merc_syntax::NodeIdAllocator;
use merc_syntax::ProcessExpr;
use merc_syntax::ProcessExprKind;
use merc_syntax::UntypedProcessSpecification;
use merc_syntax::VarIdAllocator;
use merc_typecheck::internal::VariableScope as Scope;
use merc_typecheck::internal::resolve_in_embedded_expr;

/// Resolves every free variable reference in `spec`'s `proc` bodies and `init`, and assigns every
/// action or process instance and every data expression in these a [NodeId](merc_syntax::NodeId).
pub(crate) fn resolve_process_variables(spec: &mut UntypedProcessSpecification) {
    let mut ids = VarIdAllocator::default();
    let mut nodes = NodeIdAllocator::default();
    let globals = Scope::from_declarations(&mut spec.global_variables, &mut ids);

    for proc_decl in &mut spec.process_declarations {
        // A process's own parameters shadow a global variable of the same name.
        let mut scope = globals.clone();
        scope.push_declarations(&mut proc_decl.params, &mut ids);
        resolve_in_process_expr(&mut proc_decl.body, &mut scope, &mut ids, &mut nodes);
    }

    if let Some(init) = &mut spec.init {
        // `init` sits outside every process's own parameter scope — only globals apply.
        let mut scope = globals.clone();
        resolve_in_process_expr(init, &mut scope, &mut ids, &mut nodes);
    }
}

/// Resolves the variables in `expr`. A choice between many summands is a deep syntax tree, so this keeps
/// its own stack instead of recursing.
fn resolve_in_process_expr(
    expr: &mut ProcessExpr,
    scope: &mut Scope,
    ids: &mut VarIdAllocator,
    nodes: &mut NodeIdAllocator,
) {
    enum Step<'a> {
        Resolve(&'a mut ProcessExpr),
        /// Leaves a binder that declares this number of variables.
        Leave(usize),
    }

    let mut pending = vec![Step::Resolve(expr)];
    while let Some(step) = pending.pop() {
        let expr = match step {
            Step::Resolve(expr) => expr,
            Step::Leave(declared) => {
                scope.pop(declared);
                continue;
            }
        };

        if let ProcessExprKind::Action(..) | ProcessExprKind::Id(..) = &expr.node {
            expr.node_id = Some(nodes.alloc());
        }

        match &mut expr.node {
            ProcessExprKind::Delta | ProcessExprKind::Tau => {}
            ProcessExprKind::Action(_, args) => {
                for arg in args {
                    resolve_in_embedded_expr(arg, scope, ids, nodes);
                }
            }
            ProcessExprKind::Id(_, assignments) => {
                // Only the assignment's *value* is a free variable read.
                for assignment in assignments {
                    resolve_in_embedded_expr(&mut assignment.expr, scope, ids, nodes);
                }
            }
            ProcessExprKind::Sum { variables, operand } => {
                pending.push(Step::Leave(scope.push_declarations(variables, ids)));
                pending.push(Step::Resolve(operand));
            }
            ProcessExprKind::Dist {
                variables,
                expr: weight,
                operand,
            } => {
                pending.push(Step::Leave(scope.push_declarations(variables, ids)));
                // `dist`'s weight is resolved with its own bound variables already in scope.
                resolve_in_embedded_expr(weight, scope, ids, nodes);
                pending.push(Step::Resolve(operand));
            }
            ProcessExprKind::Binary { lhs, rhs, .. } => {
                pending.extend([Step::Resolve(rhs), Step::Resolve(lhs)]);
            }
            ProcessExprKind::Hide { operand, .. }
            | ProcessExprKind::Rename { operand, .. }
            | ProcessExprKind::Allow { operand, .. }
            | ProcessExprKind::Block { operand, .. }
            | ProcessExprKind::Comm { operand, .. } => pending.push(Step::Resolve(operand)),
            ProcessExprKind::Condition { condition, then, else_ } => {
                resolve_in_embedded_expr(condition, scope, ids, nodes);
                pending.extend(else_.iter_mut().map(|else_| Step::Resolve(else_)));
                pending.push(Step::Resolve(then));
            }
            ProcessExprKind::At { expr, operand } => {
                resolve_in_embedded_expr(operand, scope, ids, nodes);
                pending.push(Step::Resolve(expr));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use merc_syntax::DataExprKind;
    use merc_syntax::ProcessExprKind;
    use merc_syntax::UntypedProcessSpecification;

    use super::resolve_process_variables;
    use crate::ProcessSpecification;

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_action_argument_resolves_to_process_parameter() {
        let text = "act a: Nat; proc P(n: Nat) = a(n); init P(1);";
        let spec = check(text);

        let declared = spec.process_declarations()[0].params[0]
            .var_id
            .expect("the parameter was assigned a VarId");
        let ProcessExprKind::Action(_, args) = &spec.process_declarations()[0].body.node else {
            panic!("expected an Action body");
        };
        assert!(matches!(
            &args[0].node,
            DataExprKind::Resolved(name, var_id) if name == "n" && **var_id == declared
        ));
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_sum_bound_variable_resolves_to_its_own_binder() {
        let text = "act a: Nat; proc P = sum x: Nat . a(x); init P;";
        let spec = check(text);

        let ProcessExprKind::Sum { variables, operand } = &spec.process_declarations()[0].body.node else {
            panic!("expected a Sum body");
        };
        let declared = variables[0].var_id.expect("the binder was assigned a VarId");
        let ProcessExprKind::Action(_, args) = &operand.node else {
            panic!("expected an Action operand");
        };
        assert!(matches!(
            &args[0].node,
            DataExprKind::Resolved(name, var_id) if name == "x" && **var_id == declared
        ));
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_dist_weight_sees_its_own_bound_variable() {
        let text = "act a; proc P = dist x: Pos[1/x] . a; init P;";
        let spec = check(text);

        let ProcessExprKind::Dist {
            variables,
            expr: weight,
            ..
        } = &spec.process_declarations()[0].body.node
        else {
            panic!("expected a Dist body");
        };
        let declared = variables[0].var_id.expect("the binder was assigned a VarId");
        let DataExprKind::Binary { rhs, .. } = &weight.node else {
            panic!("expected a Binary (division) weight, got {:?}", weight.node);
        };
        assert!(matches!(
            &rhs.node,
            DataExprKind::Resolved(name, var_id) if name == "x" && **var_id == declared
        ));
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_assignment_value_resolves_but_key_does_not() {
        let text = "proc P(n: Nat) = P(n = n); init P(0);";
        let spec = check(text);

        let declared = spec.process_declarations()[0].params[0]
            .var_id
            .expect("the parameter was assigned a VarId");
        let ProcessExprKind::Id(_, assignments) = &spec.process_declarations()[0].body.node else {
            panic!("expected an Id (instantiation) body");
        };
        // The key `n` is a plain `String` field (`AssignmentData::identifier`), never touched by
        // this pass; only the value `n` (the expression) is a `DataExpr` and gets resolved.
        assert_eq!(assignments[0].identifier, "n");
        assert!(matches!(
            &assignments[0].expr.node,
            DataExprKind::Resolved(name, var_id) if name == "n" && **var_id == declared
        ));
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_nested_data_binder_inside_process_action_argument_resolves() {
        let text = "act a: Bool; proc P(n: Nat) = a(exists x: Nat . x == n); init P(0);";
        let spec = check(text);

        let n_declared = spec.process_declarations()[0].params[0]
            .var_id
            .expect("the parameter was assigned a VarId");
        let ProcessExprKind::Action(_, args) = &spec.process_declarations()[0].body.node else {
            panic!("expected an Action body");
        };
        let DataExprKind::Quantifier { variables, body, .. } = &args[0].node else {
            panic!("expected a Quantifier argument");
        };
        let x_declared = variables[0].var_id.expect("the binder was assigned a VarId");
        let DataExprKind::Binary { lhs, rhs, .. } = &body.node else {
            panic!("expected a Binary (==) body");
        };
        assert!(matches!(
            &lhs.node,
            DataExprKind::Resolved(name, var_id) if name == "x" && **var_id == x_declared
        ));
        assert!(matches!(
            &rhs.node,
            DataExprKind::Resolved(name, var_id) if name == "n" && **var_id == n_declared
        ));
        // The process parameter and the nested quantifier binder are distinct binders and must
        // never share an id, even though each is the "first" binder of its own construct.
        assert_ne!(n_declared, x_declared);
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_undeclared_name_is_left_unresolved() {
        let text = "act a: Nat; proc P = a(m); init P;";
        let mut spec = UntypedProcessSpecification::parse(text).unwrap();
        resolve_process_variables(&mut spec);

        let ProcessExprKind::Action(_, args) = &spec.process_declarations[0].body.node else {
            panic!("expected an Action body");
        };
        // `m` isn't declared anywhere; this pass leaves it as a plain `Id` for the existing
        // `UndeclaredName` inference error to reject later.
        assert!(matches!(&args[0].node, DataExprKind::Id(name) if name == "m"));
    }

    /// A bound variable is only in scope in the body of its binder.
    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_variables_are_not_in_scope_after_their_binder() {
        for body in [
            "init (sum x: Nat . a(x)) . a(x);",
            "init (dist x: Nat[1/2] . a(x)) . a(x);",
            "proc P(x: Nat) = a(x); Q = a(x); init Q;",
            "proc P(x: Nat) = a(x); init a(x);",
        ] {
            let text = format!("act a: Nat; {body}");
            let spec = UntypedProcessSpecification::parse(&text).expect("the specification should parse");
            let Err(error) = ProcessSpecification::from_untyped(spec) else {
                panic!("{text} uses a variable outside its binder");
            };
            assert!(
                error.to_string().contains("the name 'x' is not declared"),
                "{text}: {error}"
            );
        }
    }

    /// Variables resolve in every position of a process that holds a data expression; an unresolved
    /// variable is a type error.
    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_variables_resolve_in_every_position() {
        check(
            "act a: Nat; proc P(b: Bool, n: Nat, t: Real) = b -> a(n) <> a(n + 1) @ t; init sum m: Nat . P(true, m, 1);",
        );
    }

    /// Type checks `text`, which resolves its variables.
    fn check(text: &str) -> ProcessSpecification {
        let spec = UntypedProcessSpecification::parse(text).expect("the specification should parse");
        ProcessSpecification::from_untyped(spec).expect("the specification should type check")
    }
}
