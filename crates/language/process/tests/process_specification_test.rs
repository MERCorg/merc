//! Whole-process-specification type-checking tests: actions, process bodies, and `init`, on top
//! of the data-specification checking `data_specification_test.rs` already covers.

use merc_process::ProcessError;
use merc_process::ProcessSpecification;
use merc_process::SortMismatch;
use merc_syntax::UntypedProcessSpecification;
use test_case::test_case;

/// Type checks `text`, asserting it is accepted.
#[track_caller]
fn check_ok(text: &str) {
    let spec = UntypedProcessSpecification::parse(text).expect("the specification should parse");
    if let Err(error) = ProcessSpecification::from_untyped(spec) {
        panic!("expected the specification to type check:\n{text}\nerror: {error}");
    }
}

/// Type checks `text`, returning the error for the caller to match on the specific variant.
#[track_caller]
fn check_err(text: &str) -> ProcessError {
    let spec = UntypedProcessSpecification::parse(text).expect("the specification should parse");
    match ProcessSpecification::from_untyped(spec) {
        Err(error) => error,
        Ok(_) => panic!("expected the specification to be rejected:\n{text}"),
    }
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_action_with_matching_argument_sort_is_accepted() {
    // `0: Nat` directly, unlike `1`, which is `Pos` and only reaches `Nat` via upcast.
    check_ok("act a: Nat; init a(0);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_action_argument_upcasts_like_any_other_expression() {
    // `1: Pos` upcasts to `Nat`, same as anywhere else a `Pos` is used where a `Nat` is expected.
    check_ok("act a: Nat; init a(1);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_process_instantiation_is_accepted() {
    check_ok("proc P = delta; init P;");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_specification_with_no_init_is_accepted() {
    // A library-only specification is legitimate; absent `init` is not itself an error.
    check_ok("act a; proc P = a . delta;");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_undeclared_action_is_rejected() {
    let error = check_err("init a;");
    assert!(
        matches!(error, ProcessError::UndeclaredActionOrProcess { .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_action_with_wrong_argument_arity_is_rejected() {
    let error = check_err("act a: Nat; init a(1, 2);");
    assert!(
        matches!(error, ProcessError::UndeclaredActionOrProcess { .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_undeclared_action_or_process_lists_declared_names_as_candidates() {
    let error = check_err("act a; proc P = delta; init a(1);");
    let ProcessError::UndeclaredActionOrProcess { candidates, .. } = &error else {
        panic!("expected ProcessError::UndeclaredActionOrProcess, got {error:?}");
    };
    let mut candidates = candidates.clone();
    candidates.sort();
    assert_eq!(candidates, vec!["P".to_string(), "a".to_string()]);
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_action_with_mismatched_argument_sort_is_rejected() {
    let error = check_err("act a: Nat; init a(true);");
    assert!(
        matches!(error, ProcessError::NoMatchingOverload { .. }),
        "got {error:?}"
    );
    assert_eq!(
        error.to_string(),
        "no overload of 'a' accepts these arguments (first overload: 'true' has no valid sort assignment matching sort 'Nat')"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_undeclared_process_instantiation_is_rejected() {
    let error = check_err("init P;");
    assert!(
        matches!(error, ProcessError::UndeclaredActionOrProcess { .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_action_overloaded_by_argument_sort_resolves_per_use() {
    // Mirrors abp.mcrl2's `s3,r3,c3: D # Bool; s3,r3,c3: Error;` shape.
    check_ok(
        "sort D = Bool; sort Error = struct e;\
         act c: D # Bool; act c: Error;\
         init c(true, false) . c(e);",
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_process_overloaded_by_parameter_arity_resolves_per_use() {
    // Mirrors abp_bw.mcrl2's `S`, `S(b:Bit)`, `S(d:D,b:Bit)` shape.
    check_ok(
        "sort D = Bool; sort Bit = struct b0 | b1;\
         proc S = delta;\
         proc S(b: Bit) = delta;\
         proc S(d: D, b: Bit) = delta;\
         init S . S(b0) . S(true, b0);",
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_ambiguous_action_use_is_rejected() {
    // Two overloads of `c` both accept a `Nat` argument (`Nat <= Int` widens either way), so a
    // plain `Nat`-sorted argument doesn't disambiguate between them.
    let error = check_err("act c: Nat; act c: Int; init c(1);");
    assert!(
        matches!(error, ProcessError::AmbiguousActionOrProcess { .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_sum_bound_variable_is_in_scope_for_the_action_argument() {
    check_ok("act a: Nat; init sum n: Nat . a(n);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_sum_bound_variable_is_out_of_scope_outside_the_sum() {
    let error = check_err("act a: Nat; init (sum n: Nat . a(n)) . a(n);");
    // `a` has a single overload, but even a single candidate's failure is still reported through
    // `NoMatchingOverload` (consistent with the multi-candidate case) rather than surfaced as a
    // bare `Inference` error.
    let ProcessError::NoMatchingOverload { cause, .. } = error else {
        panic!("expected a NoMatchingOverload, got {error:?}");
    };
    assert!(
        matches!(
            *cause,
            ProcessError::Inference(merc_typecheck::InferenceError::UndeclaredName { .. })
        ),
        "got {cause:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_process_parameter_is_in_scope_for_its_own_body() {
    check_ok("act a: Nat; proc P(n: Nat) = a(n); init P(1);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_global_variable_is_in_scope_in_a_process_body_and_init() {
    check_ok("glob n: Nat; act a: Nat; proc P = a(n); init P . a(n);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_process_parameter_shadows_a_global_of_the_same_name() {
    // `P`'s own `n: Bool` parameter shadows the global `n: Nat`; `a`'s declared `Bool` argument
    // sort only accepts the shadowed (parameter) binding.
    check_ok("glob n: Nat; act a: Bool; proc P(n: Bool) = a(n); init P(true);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_non_boolean_condition_is_rejected() {
    let error = check_err("act a; init 1 -> a <> delta;");
    assert!(matches!(error, ProcessError::Inference(_)), "got {error:?}");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_non_real_time_bound_is_rejected() {
    let error = check_err("act a; init a @ true;");
    assert!(matches!(error, ProcessError::Inference(_)), "got {error:?}");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_dist_weight_is_checked_against_real() {
    check_ok("act a: Nat; init dist n: Nat[1/2] . a(n);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_assignment_form_instantiation_is_accepted() {
    check_ok("proc P(n: Nat) = tau . P(n = 1); init P(0);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_assignment_form_instantiation_inherits_omitted_parameters() {
    check_ok("proc P(n: Nat, b: Bool) = P(n = n + 1); init P(1, true);");
}

/// Groote & Mousavi, Definitions 15.2.9.13 and 15.2.9.14: `P(d = t)` and `P()` only occur in the
/// body of the equation of `P`.
#[test_case("proc P(n: Nat, b: Bool) = delta; init P(n = 1, b = true);" ; "in init, all assigned")]
#[test_case("proc P(n: Nat, b: Bool) = delta; init P(n = 1);" ; "in init")]
#[test_case("proc P(n: Nat) = delta; init P();" ; "empty in init")]
#[test_case("proc P(n: Nat, b: Bool) = delta; Q(n: Nat, b: Bool) = P(n = n); init Q(1, true);" ; "in another process with the same parameters")]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_assignment_form_instantiation_outside_own_body_is_rejected(text: &str) {
    let error = check_err(text);
    assert!(
        matches!(error, ProcessError::AssignmentOutsideOwnBody { ref process, .. } if process == "P"),
        "got {error:?}"
    );
}

/// Groote & Mousavi, Definitions 15.2.9.13 and 15.2.9.14: the assignment form needs a single
/// equation for `P`.
#[test_case("proc P(n: Nat) = tau . P(n = 1); P(b: Bool) = tau; init P(1);" ; "assignment")]
#[test_case("proc P(n: Nat) = tau . P(); P(b: Bool) = tau; init P(1);" ; "empty")]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_assignment_form_instantiation_of_overloaded_process_is_rejected(text: &str) {
    let error = check_err(text);
    assert!(
        matches!(error, ProcessError::AssignmentToOverloadedProcess { count: 2, .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_assignment_to_an_unknown_parameter_is_rejected() {
    let error = check_err("proc P(n: Nat) = tau . P(m = 1); init P(0);");
    // Even a single candidate's failure is reported through `NoMatchingOverload` (consistent with
    // `check_action_or_process`), not surfaced as a bare `UnknownProcessParameter`.
    let ProcessError::NoMatchingOverload { cause, .. } = error else {
        panic!("expected a NoMatchingOverload, got {error:?}");
    };
    assert!(
        matches!(*cause, ProcessError::UnknownProcessParameter { .. }),
        "got {cause:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_duplicate_assignment_target_in_instantiation_is_rejected() {
    // `v` is assigned twice in the same instantiation; unlike
    // leaving a parameter unassigned, assigning the same one twice never makes sense.
    let error = check_err("proc X(v: Bool) = tau . X(v = true, v = false); init X(true);");
    let ProcessError::NoMatchingOverload { cause, .. } = error else {
        panic!("expected a NoMatchingOverload, got {error:?}");
    };
    assert!(
        matches!(*cause, ProcessError::DuplicateAssignment { .. }),
        "got {cause:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_anonymous_struct_in_action_declaration_is_rejected() {
    let error = check_err("act a: struct x | y; init a(x);");
    assert!(
        matches!(error, ProcessError::AnonymousStructInDeclaration { .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_action_and_process_sharing_a_name_is_rejected() {
    let error = check_err("act P: Nat; proc P = delta; init delta;");
    assert!(
        matches!(error, ProcessError::ActionAndProcessConflict { .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_duplicate_process_parameter_is_rejected() {
    let error = check_err("proc P(n: Nat, n: Bool) = delta; init P(1, true);");
    assert!(
        matches!(error, ProcessError::DuplicateProcessParameter { .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_duplicate_global_variable_is_rejected() {
    let error = check_err("glob n: Nat, n: Bool; init delta;");
    assert!(
        matches!(error, ProcessError::DuplicateGlobalVariable { .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_hiding_an_undeclared_action_is_rejected() {
    let error = check_err("act a; init hide({b}, a);");
    assert!(matches!(error, ProcessError::UndeclaredAction { .. }), "got {error:?}");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_hiding_an_undeclared_action_lists_declared_actions_as_candidates() {
    let error = check_err("act a; init hide({b}, a);");
    let ProcessError::UndeclaredAction { candidates, .. } = &error else {
        panic!("expected ProcessError::UndeclaredAction, got {error:?}");
    };
    assert_eq!(candidates, &["a".to_string()]);
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_blocking_a_declared_action_is_accepted() {
    check_ok("act a; init block({a}, a);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_allowing_an_undeclared_multi_action_is_rejected() {
    let error = check_err("act a; init allow({b}, a);");
    assert!(matches!(error, ProcessError::UndeclaredAction { .. }), "got {error:?}");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_comm_with_identical_action_sorts_is_accepted() {
    check_ok("act a, b, c: Nat; init comm({a|b -> c}, delta);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_comm_with_no_argument_actions_is_accepted() {
    check_ok("act a, b, c; init comm({a|b -> c}, delta);");
}

/// Groote & Mousavi, Definition 15.2.9.7: all actions of a communication and its result have the
/// same declared sorts; a subsort is not enough.
#[test_case("act a: Pos; act b: Nat; act c: Nat; init comm({a|b -> c}, delta);" ; "left-hand sides differ")]
#[test_case("act a, b: Pos; act c: Nat; init comm({a|b -> c}, delta);" ; "result is a supersort")]
#[test_case("act a, b: Nat; act c: Pos; init comm({a|b -> c}, delta);" ; "result is a subsort")]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_comm_with_subsorted_actions_is_rejected(text: &str) {
    let error = check_err(text);
    assert!(
        matches!(error, ProcessError::IncompatibleCommunication { .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_comm_picks_the_compatible_overload_among_several() {
    // `a: Bool` cannot combine with `b: Nat`, but `a`'s other overload (`Nat`) can.
    check_ok("act a: Bool; act a: Nat; act b, c: Nat; init comm({a|b -> c}, delta);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_comm_with_incompatible_action_sorts_is_rejected() {
    let error = check_err("act a: Bool; act b: Nat; act c: Nat; init comm({a|b -> c}, delta);");
    let ProcessError::IncompatibleCommunication { reason, .. } = error else {
        panic!("got {error:?}");
    };
    assert_eq!(
        reason,
        SortMismatch::Parameter {
            position: 1,
            lhs: "Bool".to_string(),
            rhs: "Nat".to_string()
        }
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_comm_with_mismatched_arity_is_rejected() {
    let error = check_err("act a: Nat; act b: Nat # Nat; act c: Nat; init comm({a|b -> c}, delta);");
    let ProcessError::IncompatibleCommunication { reason, .. } = error else {
        panic!("got {error:?}");
    };
    assert_eq!(reason, SortMismatch::Arity { found: 2, expected: 1 });
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_comm_result_sort_too_narrow_is_rejected() {
    // `a`/`b: Nat` join to `Nat`, which does not downcast into `c: Pos`.
    let error = check_err("act a, b: Nat; act c: Pos; init comm({a|b -> c}, delta);");
    let ProcessError::IncompatibleCommunication { reason, .. } = error else {
        panic!("got {error:?}");
    };
    assert_eq!(
        reason,
        SortMismatch::Parameter {
            position: 1,
            lhs: "Nat".to_string(),
            rhs: "Pos".to_string()
        }
    );
}

#[test_case("act a, b, c, d, e; init comm({a|b -> c, a|d -> e}, delta);" ; "action_in_two_left_hand_sides")]
#[test_case("act a, b, c, d, e; init comm({a|b -> c, c|d -> e}, delta);" ; "result_in_another_left_hand_side")]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_comm_whose_result_depends_on_the_order_is_rejected(text: &str) {
    let error = check_err(text);
    assert!(
        matches!(
            error,
            ProcessError::AmbiguousCommunication { .. } | ProcessError::CommunicationResultCommunicates { .. }
        ),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_comm_whose_result_is_in_its_own_left_hand_side_is_accepted() {
    check_ok("act a; init comm({a|a -> a}, delta);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_rename_with_identical_action_sorts_is_accepted() {
    check_ok("act a, b: Nat; init rename({a -> b}, delta);");
}

/// Groote & Mousavi, Definition 15.2.9.10: both actions of a renaming have the same declared
/// sorts; a subsort is not enough.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_rename_to_a_supersort_is_rejected() {
    let error = check_err("act a: Pos; act b: Nat; init rename({a -> b}, delta);");
    assert!(
        matches!(error, ProcessError::IncompatibleRename { .. }),
        "got {error:?}"
    );
}

/// Groote & Mousavi, Definition 15.2.9.10: an action label is renamed at most once.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_renaming_a_label_twice_is_rejected() {
    let error = check_err("act a, b, c: Nat; init rename({a -> b, a -> c}, a(1));");
    assert!(
        matches!(error, ProcessError::DuplicateRename { ref name, .. } if name == "a"),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_rename_with_incompatible_action_sorts_is_rejected() {
    let error = check_err("act a: Bool; act b: Nat; init rename({a -> b}, delta);");
    let ProcessError::IncompatibleRename { reason, .. } = error else {
        panic!("got {error:?}");
    };
    assert_eq!(
        reason,
        SortMismatch::Parameter {
            position: 1,
            lhs: "Bool".to_string(),
            rhs: "Nat".to_string()
        }
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_rename_with_mismatched_arity_is_rejected() {
    let error = check_err("act a: Nat; act b: Nat # Nat; init rename({a -> b}, delta);");
    let ProcessError::IncompatibleRename { reason, .. } = error else {
        panic!("got {error:?}");
    };
    assert_eq!(reason, SortMismatch::Arity { found: 1, expected: 2 });
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_self_reference_may_omit_unchanged_process_parameters() {
    // `P`'s own body refers to itself both bare (`P()`, keeping `b`'s current value) and via a
    // partial assignment (`P(b = false)`).
    check_ok("proc P(b: Bool) = tau . P() + tau . P(b = false); init P(true);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_unapplied_function_used_as_a_condition_is_rejected() {
    // `b` names a declared *mapping* `Nat -> Nat`, not a `Bool`-sorted
    // expression, so using it bare as a condition is rejected — distinct from
    // test_non_boolean_condition_is_rejected, which uses a non-Bool literal
    // rather than an unapplied function symbol.
    let error = check_err("map b: Nat -> Nat; init b -> tau <> delta;");
    assert!(matches!(error, ProcessError::Inference(_)), "got {error:?}");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_container_sort_used_only_in_action_parameter_is_accepted() {
    // `List(Nat)` appears nowhere in the data specification itself — only as an `act` parameter
    // sort. `DataSpecification::from_untyped_with` computes the data signature before `act`/`proc`
    // declarations are even available to it, so a container-scheme filter keyed on what the data
    // specification alone mentions must not exclude `List` here.
    check_ok("act a: List(Nat); init a([1, 2, 3]);");
}

/// The examples and definitions of Groote & Mousavi, Chapter 15.2, with the book's verdict:
/// accepted iff well-typed. The book allows an action and a process with the same name, which merc
/// rejects on purpose; that case is not listed.
#[test_case("act a: Real # Nat; a: Nat # Real; init a(0,0);", false ; "ex_15_2_3_ambiguous")]
#[test_case("act a: Real # Nat; a: Nat # Real; init a(0, 1/2);", true ; "ex_15_2_3_unique")]
#[test_case("act read, max: Nat; proc Max = sum x: Nat. read(x) . sum y: Nat. read(y) . max(max(x,y)) . Max; Max(x: Nat) = sum y: Nat. read(y) . Max(max(x,y)); init Max(1) + Max;", true ; "ex_15_2_11")]
#[test_case("proc P(r: Real, n: Nat) = tau; P(n: Nat, r: Real) = tau; init P(0,0);", false ; "def_15_2_6_ambiguous_process")]
#[test_case("map d: Nat; proc P(d: Nat) = tau; init P(1);", false ; "def_15_2_10_3_parameter_named_as_mapping")]
#[test_case("proc P(d: Nat, d: Nat) = tau; init P(1, 1);", false ; "def_15_2_10_3_duplicate_parameter")]
#[test_case("map d: Nat; glob d: Nat; act a: Nat; init a(d);", false ; "def_15_2_10_6_global_named_as_mapping")]
#[test_case("act a: Nat; b: Bool; c: Nat; init comm({a|b -> c}, a(1) || b(true));", false ; "def_15_2_9_7_comm_argument_sorts")]
#[test_case("act a, b: Nat; c: Bool; init comm({a|b -> c}, a(1) || b(1));", false ; "def_15_2_9_7_comm_result_sort")]
#[test_case("act a: Nat; b: Int; c: Int; init comm({a|b -> c}, delta);", false ; "def_15_2_9_7_comm_subsort")]
#[test_case("act a, b, c, d: Nat; init comm({a|b -> c, a|d -> c}, delta);", false ; "def_15_2_9_7_comm_shared_label")]
#[test_case("act a, b, c, d: Nat; init comm({a|b -> c, c|d -> a}, delta);", false ; "def_15_2_9_7_comm_result_is_left_side")]
#[test_case("act a, b; init comm({a|a -> b}, a || a);", true ; "def_15_2_9_7_comm_with_itself")]
#[test_case("act a; init allow({b}, a);", false ; "def_15_2_9_8_allow_undeclared")]
#[test_case("act a; init allow({tau}, a);", false ; "def_15_2_9_8_allow_tau")]
#[test_case("act a; init block({b}, a);", false ; "def_15_2_9_9_block_undeclared")]
#[test_case("act a; init hide({b}, a);", false ; "def_15_2_9_9_hide_undeclared")]
#[test_case("act a: Nat; b: Bool; init rename({a -> b}, a(1));", false ; "def_15_2_9_10_rename_sorts")]
#[test_case("act a: Nat; b: Int; init rename({a -> b}, a(1));", false ; "def_15_2_9_10_rename_subsort")]
#[test_case("act a, b, c; init rename({a -> b, a -> c}, a);", false ; "def_15_2_9_10_rename_twice")]
#[test_case("proc P(n: Nat) = tau; init P();", false ; "def_15_2_9_13_outside_body")]
#[test_case("proc P(n: Nat) = tau . P(); init P(1);", true ; "def_15_2_9_13_inside_body")]
#[test_case("proc P(n: Nat) = tau . P(n = n + 1); Q = P(n = 1); init P(0);", false ; "def_15_2_9_14_outside_body")]
#[test_case("proc P(n: Nat, m: Nat) = tau; init P(n = 1);", false ; "def_15_2_9_14_in_init")]
#[test_case("proc P(n: Nat, m: Nat) = tau . P(n = 1); init P(0, 0);", true ; "def_15_2_9_14_inside_body")]
#[test_case("proc P(n: Nat) = tau . P(n = 1, n = 2); init P(0);", false ; "def_15_2_9_14_duplicate")]
#[test_case("proc P(n: Nat) = tau . P(n = 1); P(b: Bool) = tau; init P(1);", false ; "def_15_2_9_14_overloaded")]
#[test_case("proc P(n: Nat) = tau . P(n = true); init P(0);", false ; "def_15_2_9_14_sort")]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_book_chapter_15_2(text: &str, well_typed: bool) {
    if well_typed {
        check_ok(text);
    } else {
        check_err(text);
    }
}
