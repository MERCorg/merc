use merc_data::BasicSort;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_data::SortAlias;
use merc_data::SortExpression;
use merc_lowering::lower_data_specification;
use merc_lps::LinearProcessSpecification;
use merc_lps::NotLinearError;
use merc_lps::read_lps;
use merc_lps::write_lps;
use merc_process::ProcessSpecification;
use merc_syntax::UntypedDataSpecification;
use merc_syntax::UntypedProcessSpecification;
use merc_syntax::random_boolean_lps;
use merc_typecheck::DataSpecification;
use merc_utilities::random_test;

fn example() -> LinearProcessSpecification {
    LinearProcessSpecification::from_text(
        "act a: Bool;
         proc P(b, c: Bool) = sum d: Bool . b -> a(d) . P(b = d) + c -> delta;
         init P(true, false);",
    )
    .unwrap()
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_lps_round_trip() {
    let lps = example();
    let mut bytes = Vec::new();
    write_lps(&lps, &mut bytes).unwrap();
    let reread = read_lps(&bytes[..]).unwrap();

    assert_eq!(lps.action_labels, reread.action_labels);
    assert_eq!(lps.global_variables, reread.global_variables);
    assert_eq!(lps.process_parameters, reread.process_parameters);
    assert_eq!(lps.action_summands, reread.action_summands);
    // The file stores the absent time as `@undefined_real`, which is read back as `None`.
    assert_eq!(lps.deadlock_summands, reread.deadlock_summands);
    assert_eq!(lps.initial_state, reread.initial_state);
}

/// With `sort E = Bool`, every `E` in [example] is read back as `Bool`.
#[test]
#[cfg_attr(miri, ignore)]
fn test_lps_is_read_with_normalised_sorts() {
    let expected = example();
    let mut lps = example();
    let alias: SortExpression = BasicSort::new("E").into();
    lps.data_specification = Mcrl2DataSpecification::new(
        Vec::new(),
        vec![SortAlias::new(BasicSort::new("E"), SortExpression::bool())],
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let b = DataVariable::with_sort("b", alias.copy());
    lps.process_parameters[0] = b.clone();
    lps.action_summands[0].condition = b.into();

    let mut bytes = Vec::new();
    write_lps(&lps, &mut bytes).unwrap();
    let read = read_lps(&bytes[..]).unwrap();

    assert_eq!(read.process_parameters, expected.process_parameters);
    assert_eq!(read.action_summands, expected.action_summands);
    read.check_well_typed().unwrap();
}

/// Reading completes the data specification, and neither writing nor printing shows the system defined
/// part, also not after reading it again.
#[test]
#[cfg_attr(miri, ignore)]
fn test_lps_is_read_with_complete_data_specification() {
    let lps = LinearProcessSpecification::from_text(
        "map f: Nat -> Nat;
         var x: Nat;
         eqn f(x) = x;
         proc P(b: Bool) = b -> delta;
         init P(true);",
    )
    .unwrap();
    let written = lps.data_specification.user_defined();
    assert_eq!((written.mappings().len(), written.equations().len()), (1, 1));

    let mut read = lps.clone();
    for _ in 0..2 {
        let mut bytes = Vec::new();
        write_lps(&read, &mut bytes).unwrap();
        read = read_lps(&bytes[..]).unwrap();

        let data = &read.data_specification;
        assert_eq!(data.user_defined().constructors(), []);
        assert_eq!(data.user_defined().mappings(), written.mappings());
        assert_eq!(data.user_defined().equations(), written.equations());
        for constant in ["true", "false", "@c0"] {
            let declared = data
                .constructors()
                .iter()
                .filter(|symbol| symbol.name().value() == constant);
            assert_eq!(declared.count(), 1, "{constant} is declared once");
        }
        assert_eq!(read.to_string(), lps.to_string());
    }
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_lps_garbage_is_rejected() {
    assert!(read_lps(&b"not an lps"[..]).is_err());
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_lps_display() {
    assert_eq!(
        example().to_string(),
        "act a: Bool;\nproc P(b: Bool, c: Bool) =\n    sum d: Bool. b -> a(d) . P(b = d)\n  + c -> delta;\ninit P(true, false);\n"
    );
}

/// Lowering an LPS that uses every part of the linear form keeps its parts in written order, with
/// the action summands before the deadlock summands. A `tau` in a multi-action is left out, and the
/// assignments of the initial process are ordered as the parameters.
#[test]
#[cfg_attr(miri, ignore)] // The parser does not run under miri.
fn test_lowered_lps_is_the_image_of_the_text() {
    let lps = LinearProcessSpecification::from_text(
        "sort D = struct d1 | d2;
         act a: Nat; b: D # Bool; c;
         glob g: D;
         proc P(n: Nat, d: D) =
             sum e: D, m: Nat . (m < 2) -> a(1) | tau | b(e, true) @ 3 . P(n + m, e)
           + delta
           + tau . P(d = d1)
           + sum n: Nat . (n == 0) -> delta @ n
           + c . P();
         init P(d = g, n = 0);",
    )
    .unwrap();

    assert_eq!(
        lps.to_string(),
        "sort
    D = struct d1 | d2;

act a: Nat; b: D # Bool; c;
glob g: D;
proc P(n: Nat, d: D) =
    sum e: D, m: Nat. (m < 2) -> a(1) | b(e, true) @ 3 . P(n = n + m, d = e)
  + tau . P(d = d1)
  + c . P()
  + delta
  + sum n: Nat. (n == 0) -> delta @ n;
init P(0, g);
"
    );
    lps.check_well_typed().unwrap();
}

/// Printing leaves out the sorts of the data expressions: a number is widened to the sort that its
/// position requires, and an overloaded action is the one for the sorts of its arguments.
#[test]
#[cfg_attr(miri, ignore)] // The parser does not run under miri.
fn test_lowered_action_has_the_sorts_of_its_declaration() {
    let lps = LinearProcessSpecification::from_text(
        "act a: Nat; a: Bool;
         proc P = a(1) @ 3 . P + a(true) . P;
         init P;",
    )
    .unwrap();

    let [number, boolean] = lps.action_summands.as_slice() else {
        panic!("there are two action summands in\n{lps}");
    };
    let time = number.action.time.as_ref().expect("the action has a time");
    assert_eq!(time.try_data_sort(), Some(SortExpression::real()));
    for (summand, sort) in [(number, SortExpression::nat()), (boolean, SortExpression::bool())] {
        let [action] = summand.action.actions.as_slice() else {
            panic!("the multi-action of a summand has one action in\n{lps}");
        };
        assert_eq!(action.arguments[0].try_data_sort().as_ref(), Some(&sort));
        assert_eq!(action.label.sorts, [sort]);
    }
}

/// A parameter that the process instance does not assign is distinguished from one that is assigned
/// its own value.
#[test]
#[cfg_attr(miri, ignore)] // The parser does not run under miri.
fn test_unassigned_parameter_has_no_next_state() {
    let lps = LinearProcessSpecification::from_text(
        "act a;
         proc P(b, c: Bool) = a . P(b = b) + a . P();
         init P(true, false);",
    )
    .unwrap();

    let next_states: Vec<_> = lps.action_summands.iter().map(|summand| &summand.next_state).collect();
    let b = DataExpression::from(lps.process_parameters[0].clone());
    assert_eq!(next_states, [&vec![Some(b), None], &vec![None, None]]);
}

/// Every specification that is not in linear form is rejected, at the first part that is not linear.
#[test]
#[cfg_attr(miri, ignore)] // The parser does not run under miri.
fn test_specification_that_is_not_linear_is_rejected() {
    let error = |processes: &str| {
        let untyped = UntypedProcessSpecification::parse(&format!("act a, b;\n{processes}")).unwrap();
        let spec = ProcessSpecification::from_untyped(untyped).unwrap();
        LinearProcessSpecification::from_specification(&spec)
            .map(|_| ())
            .expect_err(processes)
    };

    assert_eq!(
        error("proc P = a . P; Q = b . Q; init P;"),
        NotLinearError::NumberOfProcesses { count: 2 }
    );
    assert_eq!(error("init a;"), NotLinearError::NumberOfProcesses { count: 0 });
    assert_eq!(error("proc P = a . P;"), NotLinearError::MissingInit);
    for init in ["a . P", "delta", "a"] {
        assert!(
            matches!(
                error(&format!("proc P = a . P; init {init};")),
                NotLinearError::Instance { .. }
            ),
            "{init}"
        );
    }
    for (body, expected) in [
        ("a", "Summand"),
        ("P", "Summand"),
        ("true -> (a . P + b . P)", "Summand"),
        ("true -> a . P <> b . P", "Summand"),
        ("true -> sum c: Bool . a . P", "Summand"),
        ("sum c: Bool . sum d: Bool . a . P", "Summand"),
        ("(a . P) || (b . P)", "Summand"),
        ("hide({a}, a . P)", "Summand"),
        ("delta . P", "MultiAction"),
        ("P . P", "MultiAction"),
        ("a | P . P", "MultiAction"),
        ("(a + b) . P", "MultiAction"),
        ("a . b . P", "Instance"),
        ("a . delta", "Instance"),
    ] {
        let error = error(&format!("proc P = b . P + {body}; init P;"));
        let actual = match error {
            NotLinearError::Summand { .. } => "Summand",
            NotLinearError::MultiAction { .. } => "MultiAction",
            NotLinearError::Instance { .. } => "Instance",
            _ => "another error",
        };
        assert_eq!(actual, expected, "{body}: {error}");
    }
}

/// Lowering a random LPS keeps what it says: printing the result and lowering that text gives the same
/// LPS, and so does the text of the original.
#[test]
#[cfg_attr(miri, ignore)] // The parser does not run under miri.
fn test_random_lps_is_lowered_to_the_lps_that_it_prints() {
    // Every lowering builds the system defined data specification, which is slow in a debug build.
    let iterations = if cfg!(debug_assertions) { 20 } else { 200 };
    random_test(iterations, |rng| {
        let spec = random_boolean_lps(rng, &["p", "q", "r"], 5);
        let untyped = spec.clone();
        let lps = LinearProcessSpecification::from_specification(&ProcessSpecification::from_untyped(untyped).unwrap())
            .unwrap_or_else(|error| panic!("{error}:\n{spec}"));
        lps.check_well_typed().unwrap();

        // The text of the syntax tree and the text of the lowered LPS both denote that LPS.
        for text in [spec.to_string(), lps.to_string()] {
            let reread =
                LinearProcessSpecification::from_text(&text).unwrap_or_else(|error| panic!("{error}:\n{text}"));
            assert_eq!(reread.action_labels, lps.action_labels, "{text}");
            assert_eq!(reread.process_parameters, lps.process_parameters, "{text}");
            assert_eq!(reread.action_summands, lps.action_summands, "{text}");
            assert_eq!(reread.deadlock_summands, lps.deadlock_summands, "{text}");
            assert_eq!(reread.initial_state, lps.initial_state, "{text}");
        }
    });
}

/// Property: for every generated untyped LPS AST, the printed form parses,
/// and printing the reparsed AST yields exactly the same string (a fixpoint).
///
/// This catches Display/grammar mismatches without depending on `PartialEq`
/// surviving parenthesization. Uses `random_test` to generate 100 random LPS
/// specs automatically with a reproducible seed (set via MERC_SEED env var).
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn random_lps_print_parse_fixpoint() {
    random_test(100, |rng| {
        let spec = merc_syntax::random_lps(rng, 4, 3, 0.6);
        let printed = format!("{spec}");
        let reparsed = UntypedProcessSpecification::parse(&printed)
            .unwrap_or_else(|e| panic!("failed to reparse generated LPS:\n{printed}\nerror: {e}"));
        assert_eq!(printed, format!("{reparsed}"), "LPS print/parse not a fixpoint");
    });
}

/// The number of summands is not limited by the size of the stack.
#[test]
#[cfg_attr(miri, ignore)] // The parser does not run under miri.
fn test_lps_with_many_summands_is_lowered() {
    let count = 20_000;
    let summands = vec!["a . P()"; count].join(" + ");
    let lps = LinearProcessSpecification::from_text(&format!("act a; proc P = {summands}; init P();")).unwrap();
    assert_eq!(lps.action_summands.len(), count);
}

/// A lowered specification that is written and read again has every constructor once, also when only
/// a separately declared constructor makes a structured sort non-empty.
#[test]
#[cfg_attr(miri, ignore)]
fn test_structured_sort_round_trip() {
    for (text, expected) in [
        ("sort D = struct c(D) | d; cons e: D;", vec!["c", "d", "e"]),
        ("sort D = struct c(p: D)?is_c | d; cons e: D;", vec!["c", "d", "e"]),
        ("sort D = struct c(D); cons e: D;", vec!["c", "e"]),
    ] {
        let typed = DataSpecification::from_untyped(UntypedDataSpecification::parse(text).unwrap()).unwrap();
        let mut lps = example();
        lps.data_specification = lower_data_specification(&typed);

        let mut bytes = Vec::new();
        write_lps(&lps, &mut bytes).unwrap();
        let read = read_lps(&bytes[..]).unwrap();

        let data = &read.data_specification;
        let mut constructors: Vec<String> = data
            .constructors()
            .iter()
            .filter(|symbol| ["c", "d", "e"].contains(&symbol.name().value()))
            .map(|symbol| symbol.name().value().to_string())
            .collect();
        constructors.sort();
        assert_eq!(constructors, expected, "{text}");
        assert_eq!(data.user_defined().constructors().len(), 1, "only e is stored: {text}");
        assert_eq!(data.aliases(), lps.data_specification.aliases());
    }
}
