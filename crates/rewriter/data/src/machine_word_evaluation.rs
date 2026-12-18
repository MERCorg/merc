use merc_number::machine_word as mw;

use crate::DataExpression;
use crate::DataExpressionKind;
use crate::DataExpressionRef;
use crate::MachineNumber;

/// A machine-word operation, resolved from the name of a `@`-prefixed function
/// symbol. Every such operation is `defined_by_code`: it has no rewrite rules
/// and is instead evaluated natively by [`MachineWordOp::evaluate`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MachineWordOp {
    ZeroWord,
    OneWord,
    TwoWord,
    ThreeWord,
    FourWord,
    MaxWord,
    SuccWord,
    PredWord,
    SqrtWord,
    EqualsZeroWord,
    NotEqualsZeroWord,
    EqualsOneWord,
    EqualsMaxWord,
    RightmostBit,
    AddWord,
    AddWithCarryWord,
    TimesWord,
    TimesOverflowWord,
    MinusWord,
    MonusWord,
    DivWord,
    ModWord,
    AddOverflowWord,
    AddWithCarryOverflowWord,
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    TimesWithCarryWord,
    TimesWithCarryOverflowWord,
    DivDoubleword,
    ModDoubleword,
    SqrtDoubleword,
    SqrtTripleword,
    SqrtTriplewordOverflow,
    DivDoubleDoubleword,
    SqrtQuadrupleword,
    SqrtQuadruplewordOverflow,
    DivTripleDoubleword,
    ShiftRight,
    TimesBijWord,
    TimesBijOverflowWord,
    ModPosWord,
    DivPosWord,
    TimesDigitsWord,
    TimesDigitsOverflowWord,
    ModPosDoubleword,
    DivPosDoubleword,
    DivPosDoublewordOverflow,
    SqrtPosDoubleword,
}

impl MachineWordOp {
    /// Resolves a function symbol name to the machine-word operation it
    /// denotes. Called once per distinct symbol, at rewriter-construction
    /// time — never in the per-term hot path.
    ///
    /// Returns `None` for ordinary, rule-governed symbols, including other
    /// `@`-prefixed ones such as `@cNat`/`@cDub`.
    pub fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "@zero_word" => Self::ZeroWord,
            "@one_word" => Self::OneWord,
            "@two_word" => Self::TwoWord,
            "@three_word" => Self::ThreeWord,
            "@four_word" => Self::FourWord,
            "@max_word" => Self::MaxWord,
            "@succ_word" => Self::SuccWord,
            "@pred_word" => Self::PredWord,
            "@sqrt_word" => Self::SqrtWord,
            "@equals_zero_word" => Self::EqualsZeroWord,
            "@not_equals_zero_word" => Self::NotEqualsZeroWord,
            "@equals_one_word" => Self::EqualsOneWord,
            "@equals_max_word" => Self::EqualsMaxWord,
            "@rightmost_bit" => Self::RightmostBit,
            "@add_word" => Self::AddWord,
            "@add_with_carry_word" => Self::AddWithCarryWord,
            "@times_word" => Self::TimesWord,
            "@times_overflow_word" => Self::TimesOverflowWord,
            "@minus_word" => Self::MinusWord,
            "@monus_word" => Self::MonusWord,
            "@div_word" => Self::DivWord,
            "@mod_word" => Self::ModWord,
            "@add_overflow_word" => Self::AddOverflowWord,
            "@add_with_carry_overflow_word" => Self::AddWithCarryOverflowWord,
            "@equal" => Self::Equal,
            "@not_equal" => Self::NotEqual,
            "@less" => Self::Less,
            "@less_equal" => Self::LessEqual,
            "@greater" => Self::Greater,
            "@greater_equal" => Self::GreaterEqual,
            "@times_with_carry_word" => Self::TimesWithCarryWord,
            "@times_with_carry_overflow_word" => Self::TimesWithCarryOverflowWord,
            "@div_doubleword" => Self::DivDoubleword,
            "@mod_doubleword" => Self::ModDoubleword,
            "@sqrt_doubleword" => Self::SqrtDoubleword,
            "@sqrt_tripleword" => Self::SqrtTripleword,
            "@sqrt_tripleword_overflow" => Self::SqrtTriplewordOverflow,
            "@div_double_doubleword" => Self::DivDoubleDoubleword,
            "@sqrt_quadrupleword" => Self::SqrtQuadrupleword,
            "@sqrt_quadrupleword_overflow" => Self::SqrtQuadruplewordOverflow,
            "@div_triple_doubleword" => Self::DivTripleDoubleword,
            "@shift_right" => Self::ShiftRight,
            "@times_bij_word" => Self::TimesBijWord,
            "@times_bij_overflow_word" => Self::TimesBijOverflowWord,
            "@mod_pos_word" => Self::ModPosWord,
            "@div_pos_word" => Self::DivPosWord,
            "@times_digits_word" => Self::TimesDigitsWord,
            "@times_digits_overflow_word" => Self::TimesDigitsOverflowWord,
            "@mod_pos_doubleword" => Self::ModPosDoubleword,
            "@div_pos_doubleword" => Self::DivPosDoubleword,
            "@div_pos_doubleword_overflow" => Self::DivPosDoublewordOverflow,
            "@sqrt_pos_doubleword" => Self::SqrtPosDoubleword,
            _ => return None,
        })
    }

    /// Returns the declared name of this operation, the inverse of
    /// [`MachineWordOp::from_name`].
    pub fn name(self) -> &'static str {
        match self {
            Self::ZeroWord => "@zero_word",
            Self::OneWord => "@one_word",
            Self::TwoWord => "@two_word",
            Self::ThreeWord => "@three_word",
            Self::FourWord => "@four_word",
            Self::MaxWord => "@max_word",
            Self::SuccWord => "@succ_word",
            Self::PredWord => "@pred_word",
            Self::SqrtWord => "@sqrt_word",
            Self::EqualsZeroWord => "@equals_zero_word",
            Self::NotEqualsZeroWord => "@not_equals_zero_word",
            Self::EqualsOneWord => "@equals_one_word",
            Self::EqualsMaxWord => "@equals_max_word",
            Self::RightmostBit => "@rightmost_bit",
            Self::AddWord => "@add_word",
            Self::AddWithCarryWord => "@add_with_carry_word",
            Self::TimesWord => "@times_word",
            Self::TimesOverflowWord => "@times_overflow_word",
            Self::MinusWord => "@minus_word",
            Self::MonusWord => "@monus_word",
            Self::DivWord => "@div_word",
            Self::ModWord => "@mod_word",
            Self::AddOverflowWord => "@add_overflow_word",
            Self::AddWithCarryOverflowWord => "@add_with_carry_overflow_word",
            Self::Equal => "@equal",
            Self::NotEqual => "@not_equal",
            Self::Less => "@less",
            Self::LessEqual => "@less_equal",
            Self::Greater => "@greater",
            Self::GreaterEqual => "@greater_equal",
            Self::TimesWithCarryWord => "@times_with_carry_word",
            Self::TimesWithCarryOverflowWord => "@times_with_carry_overflow_word",
            Self::DivDoubleword => "@div_doubleword",
            Self::ModDoubleword => "@mod_doubleword",
            Self::SqrtDoubleword => "@sqrt_doubleword",
            Self::SqrtTripleword => "@sqrt_tripleword",
            Self::SqrtTriplewordOverflow => "@sqrt_tripleword_overflow",
            Self::DivDoubleDoubleword => "@div_double_doubleword",
            Self::SqrtQuadrupleword => "@sqrt_quadrupleword",
            Self::SqrtQuadruplewordOverflow => "@sqrt_quadrupleword_overflow",
            Self::DivTripleDoubleword => "@div_triple_doubleword",
            Self::ShiftRight => "@shift_right",
            Self::TimesBijWord => "@times_bij_word",
            Self::TimesBijOverflowWord => "@times_bij_overflow_word",
            Self::ModPosWord => "@mod_pos_word",
            Self::DivPosWord => "@div_pos_word",
            Self::TimesDigitsWord => "@times_digits_word",
            Self::TimesDigitsOverflowWord => "@times_digits_overflow_word",
            Self::ModPosDoubleword => "@mod_pos_doubleword",
            Self::DivPosDoubleword => "@div_pos_doubleword",
            Self::DivPosDoublewordOverflow => "@div_pos_doubleword_overflow",
            Self::SqrtPosDoubleword => "@sqrt_pos_doubleword",
        }
    }

    /// Returns the arity (number of arguments) of this operation.
    pub fn arity(self) -> usize {
        match self {
            Self::ZeroWord | Self::OneWord | Self::TwoWord | Self::ThreeWord | Self::FourWord | Self::MaxWord => 0,
            Self::SuccWord
            | Self::PredWord
            | Self::SqrtWord
            | Self::EqualsZeroWord
            | Self::NotEqualsZeroWord
            | Self::EqualsOneWord
            | Self::EqualsMaxWord
            | Self::RightmostBit => 1,
            Self::AddWord
            | Self::AddWithCarryWord
            | Self::TimesWord
            | Self::TimesOverflowWord
            | Self::MinusWord
            | Self::MonusWord
            | Self::DivWord
            | Self::ModWord
            | Self::AddOverflowWord
            | Self::AddWithCarryOverflowWord
            | Self::Equal
            | Self::NotEqual
            | Self::Less
            | Self::LessEqual
            | Self::Greater
            | Self::GreaterEqual
            | Self::ShiftRight
            | Self::SqrtDoubleword
            | Self::ModPosWord
            | Self::DivPosWord
            | Self::TimesDigitsWord
            | Self::TimesDigitsOverflowWord
            | Self::SqrtPosDoubleword => 2,
            Self::TimesWithCarryWord
            | Self::TimesWithCarryOverflowWord
            | Self::DivDoubleword
            | Self::ModDoubleword
            | Self::SqrtTripleword
            | Self::SqrtTriplewordOverflow
            | Self::TimesBijWord
            | Self::TimesBijOverflowWord
            | Self::ModPosDoubleword
            | Self::DivPosDoubleword
            | Self::DivPosDoublewordOverflow => 3,
            Self::DivDoubleDoubleword | Self::SqrtQuadrupleword | Self::SqrtQuadruplewordOverflow => 4,
            Self::DivTripleDoubleword => 5,
        }
    }

    /// Evaluates this operation given its arguments, in declaration order.
    ///
    /// Returns `None` when an argument is not (yet) a concrete value the
    /// operation needs (a `MachineNumber`, or for `@shift_right` a `true`/
    /// `false` literal for its first, `Bool`, argument). Under an engine that
    /// only reaches a native op once its arguments are in normal form, this
    /// means a genuine word operation always evaluates; under one that
    /// doesn't guarantee that (e.g. an outermost strategy), a `None` here
    /// simply leaves the application unevaluated, matching mCRL2's own
    /// behaviour of requiring concrete word arguments.
    pub fn evaluate<'a, I>(self, mut args: I) -> Option<DataExpression>
    where
        I: Iterator<Item = DataExpressionRef<'a>>,
    {
        // `@shift_right` is the only operation whose first argument is a `Bool`
        // rather than a `@word`, so it cannot go through the uniform word-argument
        // path below.
        if self == Self::ShiftRight {
            let bit = as_bool(&args.next()?)?;
            let n = as_word(&args.next()?)?;
            if args.next().is_some() {
                return None;
            }
            return Some(machine_number(mw::shift_right(bit, n)));
        }

        // Collect the arguments as machine words; bail out as soon as one is not a
        // concrete word.
        let mut words = [0u64; 5];
        let mut len = 0;
        for arg in args {
            // No operation takes more arguments than the buffer holds.
            *words.get_mut(len)? = as_word(&arg)?;
            len += 1;
        }

        match (self, &words[..len]) {
            // Constants.
            (Self::ZeroWord, []) => Some(machine_number(mw::zero_word())),
            (Self::OneWord, []) => Some(machine_number(mw::one_word())),
            (Self::TwoWord, []) => Some(machine_number(mw::two_word())),
            (Self::ThreeWord, []) => Some(machine_number(mw::three_word())),
            (Self::FourWord, []) => Some(machine_number(mw::four_word())),
            (Self::MaxWord, []) => Some(machine_number(mw::max_word())),

            // Unary word -> word.
            (Self::SuccWord, [n]) => Some(machine_number(mw::succ_word(*n))),
            (Self::PredWord, [n]) => Some(machine_number(mw::pred_word(*n))),
            (Self::SqrtWord, [n]) => Some(machine_number(mw::sqrt_word(*n))),

            // Unary word -> Bool.
            (Self::EqualsZeroWord, [n]) => Some(DataExpression::bool_literal(mw::equals_zero_word(*n))),
            (Self::NotEqualsZeroWord, [n]) => Some(DataExpression::bool_literal(mw::not_equals_zero_word(*n))),
            (Self::EqualsOneWord, [n]) => Some(DataExpression::bool_literal(mw::equals_one_word(*n))),
            (Self::EqualsMaxWord, [n]) => Some(DataExpression::bool_literal(mw::equals_max_word(*n))),
            (Self::RightmostBit, [n]) => Some(DataExpression::bool_literal(mw::rightmost_bit(*n))),

            // Binary word # word -> word.
            (Self::AddWord, [a, b]) => Some(machine_number(mw::add_word(*a, *b))),
            (Self::AddWithCarryWord, [a, b]) => Some(machine_number(mw::add_with_carry_word(*a, *b))),
            (Self::TimesWord, [a, b]) => Some(machine_number(mw::times_word(*a, *b))),
            (Self::TimesOverflowWord, [a, b]) => Some(machine_number(mw::times_overflow_word(*a, *b))),
            (Self::MinusWord, [a, b]) => Some(machine_number(mw::minus_word(*a, *b))),
            (Self::MonusWord, [a, b]) => Some(machine_number(mw::monus_word(*a, *b))),
            (Self::DivWord, [a, b]) => Some(machine_number(mw::div_word(*a, *b))),
            (Self::ModWord, [a, b]) => Some(machine_number(mw::mod_word(*a, *b))),
            (Self::ModPosWord, [a, b]) => Some(machine_number(mw::mod_pos_word(*a, *b))),
            (Self::DivPosWord, [a, b]) => Some(machine_number(mw::div_pos_word(*a, *b))),
            (Self::TimesDigitsWord, [a, b]) => Some(machine_number(mw::times_digits_word(*a, *b))),
            (Self::TimesDigitsOverflowWord, [a, b]) => Some(machine_number(mw::times_digits_overflow_word(*a, *b))),
            (Self::SqrtPosDoubleword, [a, b]) => Some(machine_number(mw::sqrt_pos_doubleword(*a, *b))),

            // Binary word # word -> Bool.
            (Self::AddOverflowWord, [a, b]) => Some(DataExpression::bool_literal(mw::add_overflow_word(*a, *b))),
            (Self::AddWithCarryOverflowWord, [a, b]) => {
                Some(DataExpression::bool_literal(mw::add_with_carry_overflow_word(*a, *b)))
            }
            (Self::Equal, [a, b]) => Some(DataExpression::bool_literal(mw::equal_word(*a, *b))),
            (Self::NotEqual, [a, b]) => Some(DataExpression::bool_literal(mw::not_equal_word(*a, *b))),
            (Self::Less, [a, b]) => Some(DataExpression::bool_literal(mw::less_word(*a, *b))),
            (Self::LessEqual, [a, b]) => Some(DataExpression::bool_literal(mw::less_equal_word(*a, *b))),
            (Self::Greater, [a, b]) => Some(DataExpression::bool_literal(mw::greater_word(*a, *b))),
            (Self::GreaterEqual, [a, b]) => Some(DataExpression::bool_literal(mw::greater_equal_word(*a, *b))),

            // Ternary word # word # word -> word.
            (Self::TimesWithCarryWord, [a, b, c]) => Some(machine_number(mw::times_with_carry_word(*a, *b, *c))),
            (Self::TimesWithCarryOverflowWord, [a, b, c]) => {
                Some(machine_number(mw::times_with_carry_overflow_word(*a, *b, *c)))
            }
            (Self::DivDoubleword, [a, b, c]) => Some(machine_number(mw::div_doubleword(*a, *b, *c))),
            (Self::ModDoubleword, [a, b, c]) => Some(machine_number(mw::mod_doubleword(*a, *b, *c))),
            (Self::SqrtDoubleword, [a, b]) => Some(machine_number(mw::sqrt_doubleword(*a, *b))),
            (Self::SqrtTripleword, [a, b, c]) => Some(machine_number(mw::sqrt_tripleword(*a, *b, *c))),
            (Self::SqrtTriplewordOverflow, [a, b, c]) => Some(machine_number(mw::sqrt_tripleword_overflow(*a, *b, *c))),
            (Self::TimesBijWord, [a, b, c]) => Some(machine_number(mw::times_bij_word(*a, *b, *c))),
            (Self::TimesBijOverflowWord, [a, b, c]) => Some(machine_number(mw::times_bij_overflow_word(*a, *b, *c))),
            (Self::ModPosDoubleword, [a, b, c]) => Some(machine_number(mw::mod_pos_doubleword(*a, *b, *c))),
            (Self::DivPosDoubleword, [a, b, c]) => Some(machine_number(mw::div_pos_doubleword(*a, *b, *c))),
            (Self::DivPosDoublewordOverflow, [a, b, c]) => {
                Some(machine_number(mw::div_pos_doubleword_overflow(*a, *b, *c)))
            }

            // Quaternary word # word # word # word -> word.
            (Self::DivDoubleDoubleword, [a, b, c, d]) => {
                Some(machine_number(mw::div_double_doubleword(*a, *b, *c, *d)))
            }
            (Self::SqrtQuadrupleword, [a, b, c, d]) => Some(machine_number(mw::sqrt_quadrupleword(*a, *b, *c, *d))),
            (Self::SqrtQuadruplewordOverflow, [a, b, c, d]) => {
                Some(machine_number(mw::sqrt_quadrupleword_overflow(*a, *b, *c, *d)))
            }

            // Quinary word # word # word # word # word -> word.
            (Self::DivTripleDoubleword, [a, b, c, d, e]) => {
                Some(machine_number(mw::div_triple_doubleword(*a, *b, *c, *d, *e)))
            }

            _ => None,
        }
    }
}

/// Attempts to evaluate `expr` as a machine-word operation applied to concrete
/// arguments, returning the resulting `MachineNumber` or `Bool` literal.
///
/// Returns `None` when `expr` is not a `@word` operation, or when one of its
/// arguments is not yet a concrete value. This is a convenience wrapper around
/// [`MachineWordOp::from_name`] and [`MachineWordOp::evaluate`] for callers
/// that don't already have the operation resolved; a rewrite engine's hot path
/// should resolve it once (e.g. via the `SetAutomaton`) rather than calling
/// this on every constructed term.
pub fn try_evaluate_machine_word(expr: &DataExpression) -> Option<DataExpression> {
    if !matches!(
        expr.kind(),
        DataExpressionKind::FunctionSymbol(_) | DataExpressionKind::Application(_)
    ) {
        return None;
    }

    let symbol = expr.data_function_symbol();
    let op = MachineWordOp::from_name(symbol.name().value())?;
    op.evaluate(expr.data_arguments())
}

/// Builds a `MachineNumber` data expression wrapping `value`.
fn machine_number(value: u64) -> DataExpression {
    MachineNumber::new(value).into()
}

/// Reads a machine number argument as its `u64` value, or `None` when the
/// argument is not (yet) a concrete machine number.
fn as_word(arg: &DataExpressionRef<'_>) -> Option<u64> {
    match arg.kind() {
        DataExpressionKind::MachineNumber(number) => Some(number.value()),
        _ => None,
    }
}

/// Reads a `Bool` literal argument, or `None` when the argument is not (yet) a
/// concrete `true`/`false` literal.
fn as_bool(arg: &DataExpressionRef<'_>) -> Option<bool> {
    match arg.kind() {
        DataExpressionKind::FunctionSymbol(symbol) => match symbol.name().value() {
            "true" => Some(true),
            "false" => Some(false),
            _ => None,
        },
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::DataExpression;
    use super::MachineWordOp;
    use super::try_evaluate_machine_word;
    use crate::DataApplication;
    use crate::DataFunctionSymbol;
    use crate::MachineNumber;

    /// A nullary function symbol, e.g. a `Bool` literal or an unevaluated operand.
    fn symbol(name: &str) -> DataExpression {
        DataFunctionSymbol::new(name).into()
    }

    /// `op` applied to `args`; a nullary operation is the bare function symbol.
    fn apply(op: MachineWordOp, args: &[DataExpression]) -> DataExpression {
        if args.is_empty() {
            symbol(op.name())
        } else {
            DataApplication::with_args(&DataFunctionSymbol::new(op.name()), args).into()
        }
    }

    fn word(value: u64) -> DataExpression {
        MachineNumber::new(value).into()
    }

    #[test]
    fn test_constants() {
        assert_eq!(evaluate(MachineWordOp::ZeroWord, &[]), Some(word(0)));
        assert_eq!(evaluate(MachineWordOp::OneWord, &[]), Some(word(1)));
        assert_eq!(evaluate(MachineWordOp::TwoWord, &[]), Some(word(2)));
        assert_eq!(evaluate(MachineWordOp::ThreeWord, &[]), Some(word(3)));
        assert_eq!(evaluate(MachineWordOp::FourWord, &[]), Some(word(4)));
        assert_eq!(evaluate(MachineWordOp::MaxWord, &[]), Some(word(u64::MAX)));
    }

    /// Asserts that every operation has the given result for every tuple of arguments. The results of two operations
    /// must differ for some tuple, so that an operation that is dispatched to another one is detected.
    fn assert_results<const N: usize>(arguments: [&[u64]; N], results: &[(MachineWordOp, [DataExpression; N])]) {
        for (index, (op, expected)) in results.iter().enumerate() {
            for (args, expected) in arguments.iter().zip(expected) {
                let words: Vec<DataExpression> = args.iter().map(|value| word(*value)).collect();
                assert_eq!(evaluate(*op, &words).as_ref(), Some(expected), "{}{args:?}", op.name());
            }
            for (other, other_results) in &results[..index] {
                assert_ne!(expected, other_results, "{} and {} agree", op.name(), other.name());
            }
        }
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_word_valued_operations() {
        const HALF: u64 = 1 << 63;

        assert_results(
            [&[50], &[u64::MAX], &[0]],
            &[
                (MachineWordOp::SuccWord, [51, 0, 1].map(word)),
                (MachineWordOp::PredWord, [49, u64::MAX - 1, u64::MAX].map(word)),
                (MachineWordOp::SqrtWord, [7, u32::MAX.into(), 0].map(word)),
            ],
        );
        assert_results(
            [&[17, 5], &[5, 17], &[HALF, 10]],
            &[
                (MachineWordOp::AddWord, [22, 22, HALF + 10].map(word)),
                (MachineWordOp::AddWithCarryWord, [23, 23, HALF + 11].map(word)),
                (MachineWordOp::TimesWord, [85, 85, 0].map(word)),
                (MachineWordOp::TimesOverflowWord, [0, 0, 5].map(word)),
                (MachineWordOp::MinusWord, [12, u64::MAX - 11, HALF - 10].map(word)),
                (MachineWordOp::MonusWord, [12, 0, HALF - 10].map(word)),
                (MachineWordOp::DivWord, [3, 0, 922_337_203_685_477_580].map(word)),
                (MachineWordOp::ModWord, [2, 5, 8].map(word)),
                (
                    MachineWordOp::SqrtDoubleword,
                    [17_708_603_819, 9_603_838_834, 13_043_817_825_332_782_212].map(word),
                ),
            ],
        );
        assert_results(
            [&[1, 7, 3], &[HALF, 6, HALF + 5]],
            &[
                (MachineWordOp::TimesWithCarryWord, [10, HALF + 5].map(word)),
                (MachineWordOp::TimesWithCarryOverflowWord, [0, 3].map(word)),
                (
                    MachineWordOp::DivDoubleword,
                    [6_148_914_691_236_517_207, u64::MAX - 9].map(word),
                ),
                (MachineWordOp::ModDoubleword, [2, 56].map(word)),
                (MachineWordOp::SqrtTripleword, [3, 18_004_938_879_873_681_843].map(word)),
                (MachineWordOp::SqrtTriplewordOverflow, [1, 3_037_000_499].map(word)),
            ],
        );
        assert_results(
            [&[1, 0, 0, 2], &[5, 6, 7, 8]],
            &[
                (MachineWordOp::DivDoubleDoubleword, [HALF, 0].map(word)),
                (
                    MachineWordOp::SqrtQuadrupleword,
                    [0, 18_344_560_055_395_763_717].map(word),
                ),
                (
                    MachineWordOp::SqrtQuadruplewordOverflow,
                    [1 << 32, 9_603_838_834].map(word),
                ),
            ],
        );
        // Operations on bijective digits, where the word w stands for the digit w + 1.
        assert_results(
            [&[17, 4], &[17, u64::MAX], &[u64::MAX, u64::MAX]],
            &[
                (MachineWordOp::ModPosWord, [2, 17, u64::MAX].map(word)),
                (MachineWordOp::DivPosWord, [3, 0, 0].map(word)),
                // (18 * 5) - 1 = 89; 18 * 2^64 - 1 has low word max; (2^64)^2 - 1 has low word max.
                (MachineWordOp::TimesDigitsWord, [89, u64::MAX, u64::MAX].map(word)),
                (MachineWordOp::TimesDigitsOverflowWord, [0, 17, u64::MAX].map(word)),
                // For v = max the root is 2^64, of which the low word 0 is returned.
                (
                    MachineWordOp::SqrtPosDoubleword,
                    [18_222_002_999, 18_721_328_409, 0].map(word),
                ),
            ],
        );
        assert_results(
            [&[1, 3, 2], &[u64::MAX, 2, 5], &[0, 5, 1]],
            &[
                // 2 * 3 + 2 - 1 = 7; 2^64 * 2 + 5 - 1 = 2^65 + 4; 1 * 5 + 1 - 1 = 5.
                (MachineWordOp::TimesBijWord, [7, 4, 5].map(word)),
                (MachineWordOp::TimesBijOverflowWord, [0, 2, 0].map(word)),
                // ((v + 1) * 2^64 + w) mod (d + 1) and div (d + 1).
                (MachineWordOp::ModPosDoubleword, [2, 0, 1].map(word)),
                (
                    MachineWordOp::DivPosDoubleword,
                    [
                        12_297_829_382_473_034_411,
                        12_297_829_382_473_034_411,
                        9_223_372_036_854_775_810,
                    ]
                    .map(word),
                ),
                // (v + 1) div (d + 1) - 1, which is max when v < d.
                (
                    MachineWordOp::DivPosDoublewordOverflow,
                    [u64::MAX, 3_074_457_345_618_258_601, u64::MAX].map(word),
                ),
            ],
        );
        assert_results(
            [&[0, 1, 0, 0, 2]],
            &[(MachineWordOp::DivTripleDoubleword, [HALF].map(word))],
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_bool_valued_operations() {
        const F: bool = false;
        const T: bool = true;

        assert_results(
            [&[0], &[1], &[2], &[u64::MAX]],
            &[
                (
                    MachineWordOp::EqualsZeroWord,
                    [T, F, F, F].map(DataExpression::bool_literal),
                ),
                (
                    MachineWordOp::NotEqualsZeroWord,
                    [F, T, T, T].map(DataExpression::bool_literal),
                ),
                (
                    MachineWordOp::EqualsOneWord,
                    [F, T, F, F].map(DataExpression::bool_literal),
                ),
                (
                    MachineWordOp::EqualsMaxWord,
                    [F, F, F, T].map(DataExpression::bool_literal),
                ),
                (
                    MachineWordOp::RightmostBit,
                    [F, T, F, T].map(DataExpression::bool_literal),
                ),
            ],
        );
        assert_results(
            [&[1, 2], &[2, 2], &[2, 1], &[u64::MAX, 0], &[u64::MAX, 1]],
            &[
                (MachineWordOp::Equal, [F, T, F, F, F].map(DataExpression::bool_literal)),
                (
                    MachineWordOp::NotEqual,
                    [T, F, T, T, T].map(DataExpression::bool_literal),
                ),
                (MachineWordOp::Less, [T, F, F, F, F].map(DataExpression::bool_literal)),
                (
                    MachineWordOp::LessEqual,
                    [T, T, F, F, F].map(DataExpression::bool_literal),
                ),
                (
                    MachineWordOp::Greater,
                    [F, F, T, T, T].map(DataExpression::bool_literal),
                ),
                (
                    MachineWordOp::GreaterEqual,
                    [F, T, T, T, T].map(DataExpression::bool_literal),
                ),
                (
                    MachineWordOp::AddOverflowWord,
                    [F, F, F, F, T].map(DataExpression::bool_literal),
                ),
                (
                    MachineWordOp::AddWithCarryOverflowWord,
                    [F, F, F, T, T].map(DataExpression::bool_literal),
                ),
            ],
        );
    }

    #[test]
    fn test_shift_right_takes_a_bool_argument() {
        // @shift_right(false, 0b101) == 0b10.
        assert_eq!(
            evaluate(
                MachineWordOp::ShiftRight,
                &[DataExpression::bool_literal(false), word(0b101)]
            ),
            Some(word(0b10))
        );
        // @shift_right(true, 0) inserts the new most-significant bit.
        assert_eq!(
            evaluate(
                MachineWordOp::ShiftRight,
                &[DataExpression::bool_literal(true), word(0)]
            ),
            Some(word(1u64 << 63))
        );
        // The literal is recognised by name, whatever its sort.
        assert_eq!(
            evaluate(MachineWordOp::ShiftRight, &[symbol("true"), word(0b100)]),
            Some(word((1u64 << 63) | 0b10))
        );
    }

    #[test]
    fn test_non_word_operations_are_ignored() {
        // Not a @word operation.
        assert_eq!(
            try_evaluate_machine_word(
                &DataApplication::with_args(&DataFunctionSymbol::new("f"), &[word(1), word(2)]).into()
            ),
            None
        );
        // @-prefixed, but not a machine-word operation.
        assert_eq!(
            try_evaluate_machine_word(
                &DataApplication::with_args(&DataFunctionSymbol::new("@cNat"), &[word(1)]).into()
            ),
            None
        );
        // A machine number is a value, not an operation to evaluate.
        assert_eq!(try_evaluate_machine_word(&word(5)), None);
    }

    #[test]
    fn test_non_concrete_arguments_are_ignored() {
        // The second argument is not a machine number, so no native reduction happens.
        assert_eq!(evaluate(MachineWordOp::AddWord, &[word(3), symbol("x")]), None);
        // @shift_right with a non-Bool first argument, or a non-word second argument.
        assert_eq!(evaluate(MachineWordOp::ShiftRight, &[word(1), word(4)]), None);
        assert_eq!(
            evaluate(
                MachineWordOp::ShiftRight,
                &[DataExpression::bool_literal(true), symbol("x")]
            ),
            None
        );
    }

    #[test]
    fn test_name_arity_and_from_name_agree_for_every_operation() {
        for (op, name, arity) in OPERATIONS {
            assert_eq!(op.name(), name);
            assert_eq!(op.arity(), arity, "{name}");
            assert_eq!(MachineWordOp::from_name(name), Some(op));
        }

        // `@`-prefixed symbols that are governed by rewrite rules are not operations.
        assert_eq!(MachineWordOp::from_name("@cNat"), None);
        assert_eq!(MachineWordOp::from_name("@cDub"), None);
        assert_eq!(MachineWordOp::from_name("f"), None);
        assert_eq!(MachineWordOp::from_name(""), None);
    }

    /// Every operation evaluates exactly when it gets `arity` concrete arguments.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_every_operation_evaluates_only_at_its_arity() {
        for (op, name, arity) in OPERATIONS {
            assert!(
                evaluate(op, &arguments(op, arity, 1)).is_some(),
                "{name} with {arity} arguments"
            );
            assert_eq!(
                op.evaluate(arguments(op, arity, 1).iter().map(|arg| arg.copy())),
                evaluate(op, &arguments(op, arity, 1))
            );

            if arity > 0 {
                assert_eq!(
                    evaluate(op, &arguments(op, arity - 1, 1)),
                    None,
                    "{name} with {} arguments",
                    arity - 1
                );
            }
            assert_eq!(
                evaluate(op, &arguments(op, arity + 1, 1)),
                None,
                "{name} with {} arguments",
                arity + 1
            );
        }
    }

    /// Every operation with its declared name and arity.
    const OPERATIONS: [(MachineWordOp, &str, usize); 52] = [
        (MachineWordOp::ZeroWord, "@zero_word", 0),
        (MachineWordOp::OneWord, "@one_word", 0),
        (MachineWordOp::TwoWord, "@two_word", 0),
        (MachineWordOp::ThreeWord, "@three_word", 0),
        (MachineWordOp::FourWord, "@four_word", 0),
        (MachineWordOp::MaxWord, "@max_word", 0),
        (MachineWordOp::SuccWord, "@succ_word", 1),
        (MachineWordOp::PredWord, "@pred_word", 1),
        (MachineWordOp::SqrtWord, "@sqrt_word", 1),
        (MachineWordOp::EqualsZeroWord, "@equals_zero_word", 1),
        (MachineWordOp::NotEqualsZeroWord, "@not_equals_zero_word", 1),
        (MachineWordOp::EqualsOneWord, "@equals_one_word", 1),
        (MachineWordOp::EqualsMaxWord, "@equals_max_word", 1),
        (MachineWordOp::RightmostBit, "@rightmost_bit", 1),
        (MachineWordOp::AddWord, "@add_word", 2),
        (MachineWordOp::AddWithCarryWord, "@add_with_carry_word", 2),
        (MachineWordOp::TimesWord, "@times_word", 2),
        (MachineWordOp::TimesOverflowWord, "@times_overflow_word", 2),
        (MachineWordOp::MinusWord, "@minus_word", 2),
        (MachineWordOp::MonusWord, "@monus_word", 2),
        (MachineWordOp::DivWord, "@div_word", 2),
        (MachineWordOp::ModWord, "@mod_word", 2),
        (MachineWordOp::AddOverflowWord, "@add_overflow_word", 2),
        (
            MachineWordOp::AddWithCarryOverflowWord,
            "@add_with_carry_overflow_word",
            2,
        ),
        (MachineWordOp::Equal, "@equal", 2),
        (MachineWordOp::NotEqual, "@not_equal", 2),
        (MachineWordOp::Less, "@less", 2),
        (MachineWordOp::LessEqual, "@less_equal", 2),
        (MachineWordOp::Greater, "@greater", 2),
        (MachineWordOp::GreaterEqual, "@greater_equal", 2),
        (MachineWordOp::ShiftRight, "@shift_right", 2),
        (MachineWordOp::SqrtDoubleword, "@sqrt_doubleword", 2),
        (MachineWordOp::TimesWithCarryWord, "@times_with_carry_word", 3),
        (
            MachineWordOp::TimesWithCarryOverflowWord,
            "@times_with_carry_overflow_word",
            3,
        ),
        (MachineWordOp::DivDoubleword, "@div_doubleword", 3),
        (MachineWordOp::ModDoubleword, "@mod_doubleword", 3),
        (MachineWordOp::SqrtTripleword, "@sqrt_tripleword", 3),
        (MachineWordOp::SqrtTriplewordOverflow, "@sqrt_tripleword_overflow", 3),
        (MachineWordOp::DivDoubleDoubleword, "@div_double_doubleword", 4),
        (MachineWordOp::SqrtQuadrupleword, "@sqrt_quadrupleword", 4),
        (
            MachineWordOp::SqrtQuadruplewordOverflow,
            "@sqrt_quadrupleword_overflow",
            4,
        ),
        (MachineWordOp::DivTripleDoubleword, "@div_triple_doubleword", 5),
        (MachineWordOp::ModPosWord, "@mod_pos_word", 2),
        (MachineWordOp::DivPosWord, "@div_pos_word", 2),
        (MachineWordOp::TimesDigitsWord, "@times_digits_word", 2),
        (MachineWordOp::TimesDigitsOverflowWord, "@times_digits_overflow_word", 2),
        (MachineWordOp::SqrtPosDoubleword, "@sqrt_pos_doubleword", 2),
        (MachineWordOp::TimesBijWord, "@times_bij_word", 3),
        (MachineWordOp::TimesBijOverflowWord, "@times_bij_overflow_word", 3),
        (MachineWordOp::ModPosDoubleword, "@mod_pos_doubleword", 3),
        (MachineWordOp::DivPosDoubleword, "@div_pos_doubleword", 3),
        (
            MachineWordOp::DivPosDoublewordOverflow,
            "@div_pos_doubleword_overflow",
            3,
        ),
    ];

    fn evaluate(op: MachineWordOp, args: &[DataExpression]) -> Option<DataExpression> {
        try_evaluate_machine_word(&apply(op, args))
    }

    /// Arguments of the right sort for `op`, with every word equal to `value`.
    fn arguments(op: MachineWordOp, arity: usize, value: u64) -> Vec<DataExpression> {
        (0..arity)
            .map(|index| {
                if op == MachineWordOp::ShiftRight && index == 0 {
                    DataExpression::bool_literal(false)
                } else {
                    word(value)
                }
            })
            .collect()
    }
}
