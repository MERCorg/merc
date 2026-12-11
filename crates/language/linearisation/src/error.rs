use std::fmt;

use thiserror::Error;

/// The reasons why a process specification cannot be linearised.
#[derive(Clone, Debug, Error, PartialEq, Eq)]
pub enum LinearisationError {
    /// The specification declares an action with the name that the linearisation reserves for
    /// successful termination. `mcrl22lps` silently confuses the two.
    #[error("the action name {name} is reserved for successful termination")]
    ReservedActionName { name: String },

    /// The process `process`, reachable from `init`, uses an operator that is not supported yet.
    #[error("the operator {operator} in process {process} is not supported")]
    UnsupportedConstruct { operator: ProcessOperator, process: String },

    /// The process `process` uses a parallel operator, or an instance of a process that does, under
    /// a sequential operator, as in `a . hide({b}, P)`. A linear process cannot express this.
    #[error("process {process} uses a parallel operator in a sequential context")]
    ParallelInSequentialContext { process: String },

    /// The processes in `cycle` can call each other without performing an action first, as in
    /// `X = Y; Y = X`.
    #[error("the processes {} are not guarded", .cycle.join(", "))]
    Unguarded { cycle: Vec<String> },

    /// The process `process` gives rise to more than `bound` distinct sequences of process
    /// instances, as in `X = a . X . b`, which a linear process without a stack cannot represent.
    #[error("process {process} is not regular: it needs more than {bound} sequences of process instances")]
    NotRegular { process: String, bound: usize },
}

/// The process operators that the linearisation may not support.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ProcessOperator {
    /// `p | q`, of processes that are not multi-actions.
    Sync,
    /// `p ||_ q`.
    LeftMerge,
    /// `p @ t`.
    At,
    /// `p << q`.
    Until,
    /// `dist`.
    Stochastic,
}

impl fmt::Display for ProcessOperator {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let operator = match self {
            ProcessOperator::Sync => "|",
            ProcessOperator::LeftMerge => "||_",
            ProcessOperator::At => "@",
            ProcessOperator::Until => "<<",
            ProcessOperator::Stochastic => "dist",
        };
        write!(f, "{operator}")
    }
}
