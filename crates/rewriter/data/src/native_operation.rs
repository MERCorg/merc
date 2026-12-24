use crate::DataExpression;
use crate::DataExpressionKind;
use crate::DataExpressionRef;
use crate::MachineWordOp;
use crate::free_variables;
use crate::is_closed;

/// An operation without rewrite rules, which mCRL2 calls `defined_by_code`. It is resolved from the
/// name of its function symbol, and evaluated on arguments in normal form.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NativeOperation {
    /// An operation on machine words.
    MachineWord(MachineWordOp),
    /// `@is_not_an_update(f)`, the condition under which the equations of the function update
    /// `f[x -> v]` start a new sequence of updates.
    IsNotAnUpdate,
    /// `@if_always_else(b, f, g)`, which is `f` if `b` is `true` and `g` otherwise, also when `b` is
    /// not a literal.
    IfAlwaysElse,
}

impl NativeOperation {
    /// Resolves the name of a function symbol to the operation that it denotes, or `None` for a
    /// symbol that has rewrite rules.
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "@is_not_an_update" => Some(Self::IsNotAnUpdate),
            "@if_always_else" => Some(Self::IfAlwaysElse),
            _ => MachineWordOp::from_name(name).map(Self::MachineWord),
        }
    }

    /// Returns the name of the function symbol of this operation.
    pub fn name(self) -> &'static str {
        match self {
            Self::MachineWord(operation) => operation.name(),
            Self::IsNotAnUpdate => "@is_not_an_update",
            Self::IfAlwaysElse => "@if_always_else",
        }
    }

    /// Returns the number of arguments of this operation.
    pub fn arity(self) -> usize {
        match self {
            Self::MachineWord(operation) => operation.arity(),
            Self::IsNotAnUpdate => 1,
            Self::IfAlwaysElse => 3,
        }
    }

    /// Evaluates this operation for its arguments, or returns `None` if the application is a normal
    /// form.
    ///
    /// # Preconditions
    ///
    /// The arguments are normal forms.
    ///
    /// # Postconditions
    ///
    /// - The result is a normal form.
    /// - `@is_not_an_update(f)` is `true` iff `f` is not a function update itself and has no free
    ///   variables. An open `f` can become an update when its variables get a value, so its updates
    ///   are not put in order yet.
    pub fn evaluate<'a, I>(self, mut arguments: I) -> Option<DataExpression>
    where
        I: Iterator<Item = DataExpressionRef<'a>>,
    {
        match self {
            Self::MachineWord(operation) => operation.evaluate(arguments),
            Self::IsNotAnUpdate => {
                let function = arguments.next()?;
                let closed = is_closed(&function) || free_variables(&function).is_empty();
                Some(DataExpression::bool_literal(closed && !is_function_update(&function)))
            }
            Self::IfAlwaysElse => {
                let condition = arguments.next()?;
                let (then, otherwise) = (arguments.next()?, arguments.next()?);
                let holds = condition == DataExpression::bool_literal(true).copy();
                Some(if holds { then } else { otherwise }.protect())
            }
        }
    }
}

/// Returns true iff `term` is an application `f[x -> v]`, in either of its two forms.
fn is_function_update(term: &DataExpressionRef<'_>) -> bool {
    matches!(term.kind(), DataExpressionKind::Application(_))
        && term
            .try_data_function_symbol()
            .is_some_and(|symbol| matches!(symbol.name().value(), "@func_update" | "@func_update_stable"))
}
