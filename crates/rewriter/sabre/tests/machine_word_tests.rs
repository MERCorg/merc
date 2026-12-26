//! End-to-end tests that the [InnermostRewriter] natively evaluates the
//! machine-word (`@word`) operations, which carry no rewrite rules and must be
//! computed directly from their concrete arguments.
//!
//! Operations are applied through their real, declared function symbol
//! (obtained from [`RewriteSpecification::native_symbols`], which is sourced
//! from a type-checked data specification) rather than a hand-built symbol of
//! unknown sort: the dispatch table is keyed by the symbol's hash-consed
//! identity, which depends on its sort, so a mismatched sort would silently
//! miss the table.

use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::MachineNumber;
use merc_data::MachineWordOp;
use merc_data::NativeOperation;
use merc_lowering::lower_data_specification;
use merc_sabre::InnerRewriter;
use merc_sabre::InnermostRewriter;
use merc_sabre::RewriteSpecification;
use merc_syntax::SourceMap;
use merc_syntax::UntypedDataSpecification;
use merc_typecheck::DataSpecification;
use merc_typecheck::NumberEncoding;

use std::collections::BTreeSet;

/// The rewrite specification for the `MachineWord`-encoded system spec, with
/// no user-declared equations. It still carries every native `@word`
/// operation with its real, declared sort, via
/// [`RewriteSpecification::native_symbols`].
fn rules() -> RewriteSpecification {
    let untyped = UntypedDataSpecification::parse("map q: Nat;").expect("the specification should parse");
    let data_spec = DataSpecification::from_untyped_with(untyped, NumberEncoding::MachineWord, &mut SourceMap::new())
        .expect("the MachineWord encoding should type check");
    RewriteSpecification::from_data_specification(&lower_data_specification(&data_spec))
}

/// `op` applied to `args`, through its real, correctly-sorted function symbol.
fn apply(rules: &RewriteSpecification, op: MachineWordOp, args: &[DataExpression]) -> DataExpression {
    let (symbol, _) = rules
        .native_symbols()
        .iter()
        .find(|(_, candidate)| *candidate == NativeOperation::MachineWord(op))
        .unwrap_or_else(|| panic!("{} should be a native machine-word operation", op.name()));
    DataApplication::with_args(symbol, args).into()
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_word_valued_operations() {
    let rules = rules();
    let rewriter = InnermostRewriter::new(&rules);
    let mut context = rewriter.create_context();

    assert_eq!(
        rewriter.rewrite(
            &mut context,
            &apply(
                &rules,
                MachineWordOp::AddWord,
                &[
                    DataExpression::from(MachineNumber::new(3)),
                    DataExpression::from(MachineNumber::new(5))
                ]
            )
        ),
        DataExpression::from(MachineNumber::new(8))
    );
    assert_eq!(
        rewriter.rewrite(
            &mut context,
            &apply(
                &rules,
                MachineWordOp::SuccWord,
                &[DataExpression::from(MachineNumber::new(41))]
            )
        ),
        DataExpression::from(MachineNumber::new(42))
    );
    assert_eq!(
        rewriter.rewrite(
            &mut context,
            &apply(
                &rules,
                MachineWordOp::DivWord,
                &[
                    DataExpression::from(MachineNumber::new(17)),
                    DataExpression::from(MachineNumber::new(5))
                ]
            )
        ),
        DataExpression::from(MachineNumber::new(3))
    );
    // Wrapping semantics.
    assert_eq!(
        rewriter.rewrite(
            &mut context,
            &apply(
                &rules,
                MachineWordOp::AddWord,
                &[
                    DataExpression::from(MachineNumber::new(u64::MAX)),
                    DataExpression::from(MachineNumber::new(1))
                ]
            )
        ),
        DataExpression::from(MachineNumber::new(0))
    );
    // (2^64 * 1 + 0) div 2 == 2^63.
    assert_eq!(
        rewriter.rewrite(
            &mut context,
            &apply(
                &rules,
                MachineWordOp::DivDoubleword,
                &[
                    DataExpression::from(MachineNumber::new(1)),
                    DataExpression::from(MachineNumber::new(0)),
                    DataExpression::from(MachineNumber::new(2))
                ]
            )
        ),
        DataExpression::from(MachineNumber::new(1u64 << 63))
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Miri is too slow to run this test.
fn test_nested_operations_reduce_innermost_first() {
    let rules = rules();
    let rewriter = InnermostRewriter::new(&rules);
    let mut context = rewriter.create_context();

    // (1 + 2) + (17 mod 5) == 3 + 2 == 5. Exercises the machine-number sub-term
    // short-circuit in the innermost rewriter as well as the native dispatch.
    let nested = apply(
        &rules,
        MachineWordOp::AddWord,
        &[
            apply(
                &rules,
                MachineWordOp::AddWord,
                &[
                    DataExpression::from(MachineNumber::new(1)),
                    DataExpression::from(MachineNumber::new(2)),
                ],
            ),
            apply(
                &rules,
                MachineWordOp::ModWord,
                &[
                    DataExpression::from(MachineNumber::new(17)),
                    DataExpression::from(MachineNumber::new(5)),
                ],
            ),
        ],
    );
    assert_eq!(
        rewriter.rewrite(&mut context, &nested),
        DataExpression::from(MachineNumber::new(5))
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_shift_right_with_bool_argument() {
    let rules = rules();
    let rewriter = InnermostRewriter::new(&rules);
    let mut context = rewriter.create_context();

    // @shift_right(false, 0b100) == 0b10.
    assert_eq!(
        rewriter.rewrite(
            &mut context,
            &apply(
                &rules,
                MachineWordOp::ShiftRight,
                &[
                    DataExpression::bool_literal(false),
                    DataExpression::from(MachineNumber::new(0b100))
                ]
            )
        ),
        DataExpression::from(MachineNumber::new(0b10))
    );
    // @shift_right(true, 0) inserts a new most-significant bit.
    assert_eq!(
        rewriter.rewrite(
            &mut context,
            &apply(
                &rules,
                MachineWordOp::ShiftRight,
                &[
                    DataExpression::bool_literal(true),
                    DataExpression::from(MachineNumber::new(0))
                ]
            )
        ),
        DataExpression::from(MachineNumber::new(1u64 << 63))
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Miri is too slow to run this test.
fn test_bool_valued_operations() {
    let rules = rules();
    let rewriter = InnermostRewriter::new(&rules);
    let mut context = rewriter.create_context();

    assert_eq!(
        rewriter.rewrite(
            &mut context,
            &apply(
                &rules,
                MachineWordOp::Less,
                &[
                    DataExpression::from(MachineNumber::new(2)),
                    DataExpression::from(MachineNumber::new(5))
                ]
            )
        ),
        DataExpression::bool_literal(true)
    );
    assert_eq!(
        rewriter.rewrite(
            &mut context,
            &apply(
                &rules,
                MachineWordOp::Less,
                &[
                    DataExpression::from(MachineNumber::new(5)),
                    DataExpression::from(MachineNumber::new(2))
                ]
            )
        ),
        DataExpression::bool_literal(false)
    );
    assert_eq!(
        rewriter.rewrite(
            &mut context,
            &apply(
                &rules,
                MachineWordOp::Equal,
                &[
                    DataExpression::from(MachineNumber::new(7)),
                    DataExpression::from(MachineNumber::new(7))
                ]
            )
        ),
        DataExpression::bool_literal(true)
    );
    assert_eq!(
        rewriter.rewrite(
            &mut context,
            &apply(
                &rules,
                MachineWordOp::EqualsZeroWord,
                &[DataExpression::from(MachineNumber::new(0))]
            )
        ),
        DataExpression::bool_literal(true)
    );
}

/// A lone machine number is already in normal form and rewrites to itself.
#[test]
#[cfg_attr(miri, ignore)] // Miri is too slow to run this test.
fn test_machine_number_is_normal_form() {
    let rules = rules();
    let rewriter = InnermostRewriter::new(&rules);
    let mut context = rewriter.create_context();
    assert_eq!(
        rewriter.rewrite(&mut context, &DataExpression::from(MachineNumber::new(42))),
        DataExpression::from(MachineNumber::new(42))
    );
}

/// Each operation on bijective digits, in which the word `w` stands for the digit `w + 1`, is
/// declared in the specification and evaluated natively by the rewriter.
#[test]
#[cfg_attr(miri, ignore)] // Miri is too slow to run this test.
fn test_bijective_digit_operations() {
    let rules = rules();
    let rewriter = InnermostRewriter::new(&rules);
    let mut context = rewriter.create_context();
    let word = |value: u64| DataExpression::from(MachineNumber::new(value));

    let cases: [(MachineWordOp, &[u64], u64); 10] = [
        // max((w + 1) * v + c - 1, 0) = 2^65 + 4 for (w, v, c) = (max, 2, 5).
        (MachineWordOp::TimesBijWord, &[u64::MAX, 2, 5], 4),
        (MachineWordOp::TimesBijOverflowWord, &[u64::MAX, 2, 5], 2),
        // 17 mod 5 and 17 div 5.
        (MachineWordOp::ModPosWord, &[17, 4], 2),
        (MachineWordOp::DivPosWord, &[17, 4], 3),
        // 18 * 2^64 - 1.
        (MachineWordOp::TimesDigitsWord, &[17, u64::MAX], u64::MAX),
        (MachineWordOp::TimesDigitsOverflowWord, &[17, u64::MAX], 17),
        // (2 * 2^64 + 3) mod 3 and div 3.
        (MachineWordOp::ModPosDoubleword, &[1, 3, 2], 2),
        (MachineWordOp::DivPosDoubleword, &[1, 3, 2], 12_297_829_382_473_034_411),
        // (2^64 + 1) div 6 - 1 for (v, w, d) = (max, 2, 5).
        (
            MachineWordOp::DivPosDoublewordOverflow,
            &[u64::MAX, 2, 5],
            3_074_457_345_618_258_601,
        ),
        // sqrt(4 * 2^64) = 2^33.
        (MachineWordOp::SqrtPosDoubleword, &[3, 0], 1u64 << 33),
    ];

    for (op, args, expected) in cases {
        let args: Vec<DataExpression> = args.iter().map(|value| word(*value)).collect();
        assert_eq!(
            rewriter.rewrite(&mut context, &apply(&rules, op, &args)),
            word(expected),
            "{}",
            op.name()
        );
    }
}

/// Every constructor and mapping declared in `machine_word.mcrl2` is an operation that the rewriter evaluates
/// natively: mCRL2 defines all of them by code. A new declaration without a [MachineWordOp] fails
/// here.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_every_declared_word_operation_is_evaluated_natively() {
    let spec = UntypedDataSpecification::parse(merc_syntax::spec::MACHINE_WORD)
        .expect("the bundled machine_word.mcrl2 should parse");
    let declared: BTreeSet<&str> = spec
        .constructor_declarations
        .iter()
        .map(|decl| decl.identifier.as_str())
        .chain(spec.map_declarations.iter().map(|decl| decl.identifier.as_str()))
        .collect();

    for name in &declared {
        let op = MachineWordOp::from_name(name).unwrap_or_else(|| panic!("{name} is not a MachineWordOp"));
        assert_eq!(op.name(), *name);
    }

    let rules = rules();
    let native: BTreeSet<&str> = rules
        .native_symbols()
        .iter()
        .filter(|(_, operation)| matches!(operation, NativeOperation::MachineWord(_)))
        .map(|(_, operation)| operation.name())
        .collect();
    assert_eq!(
        native, declared,
        "the rewriter evaluates exactly the declared operations"
    );
}
