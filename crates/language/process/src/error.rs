use merc_syntax::SourceMap;
use merc_syntax::Span;

use merc_typecheck::InferenceError;
use merc_typecheck::WellTypedError;

/// An error type checking a whole [`crate::ProcessSpecification`]: an action, process, or `init`
/// declaration that doesn't type check, on top of everything [`WellTypedError`]/[`InferenceError`]
/// already cover for the data-specification subtree.
///
/// `#[non_exhaustive]`: more variants may be added, so a caller matching on this needs a catch-all
/// arm.
#[non_exhaustive]
#[derive(Debug, thiserror::Error)]
pub enum ProcessError {
    /// An error resolving or checking the data specification itself, or an `act`/`proc`/`glob`
    /// sort against it.
    #[error(transparent)]
    WellTyped(#[from] WellTypedError),
    /// A sort-inference error checking an action argument, a process-instantiation argument,
    /// or a `sum`/`dist` condition or time bound.
    #[error(transparent)]
    Inference(#[from] InferenceError),

    #[error("an anonymous structured sort is not allowed in an action, process, or global variable declaration")]
    AnonymousStructInDeclaration { span: Span },

    #[error("'{name}' is declared as both an action and a process")]
    ActionAndProcessConflict { name: String, span: Span },
    #[error("the parameter '{name}' of process '{process}' is declared more than once")]
    DuplicateProcessParameter { process: String, name: String, span: Span },
    #[error("the parameter '{name}' of process '{process}' is assigned more than once")]
    DuplicateAssignment { process: String, name: String, span: Span },
    #[error("the global variable '{name}' is declared more than once")]
    DuplicateGlobalVariable { name: String, span: Span },

    #[error("no action or process named '{name}' takes {arity} argument(s)")]
    UndeclaredActionOrProcess {
        name: String,
        arity: usize,
        span: Span,
        /// Every declared action and process name, regardless of arity.
        candidates: Vec<String>,
    },
    #[error("no overload of '{name}' accepts these arguments (first overload: {cause})")]
    NoMatchingOverload {
        name: String,
        span: Span,
        /// Why the first overload that was tried does not accept the arguments.
        #[source]
        cause: Box<ProcessError>,
    },
    #[error("the use of '{name}' is ambiguous between {count} declarations")]
    AmbiguousActionOrProcess { name: String, count: usize, span: Span },

    #[error("'{name}' is not a parameter of process '{process}'")]
    UnknownProcessParameter { process: String, name: String, span: Span },
    /// `P(d = t)` or `P()` occurs outside the body of `P`.
    #[error("the assignment form '{process}(...)' may only be used in the body of '{process}'")]
    AssignmentOutsideOwnBody { process: String, span: Span },
    /// `P(d = t)` or `P()` refers to a process with more than one declaration.
    #[error("the assignment form '{process}(...)' requires a single declaration of '{process}', but there are {count}")]
    AssignmentToOverloadedProcess { process: String, count: usize, span: Span },

    #[error("the action '{name}' is not declared")]
    UndeclaredAction {
        name: String,
        span: Span,
        /// Every declared action name, the same "did you mean" candidate list
        /// [`ProcessError::UndeclaredActionOrProcess`] carries.
        candidates: Vec<String>,
    },

    /// No choice of one declared overload per action in a `comm` rule's left-hand side and one
    /// for its right-hand side gives all of them the same sort list.
    #[error("the communication '{lhs} -> {result}' cannot be type checked: {reason}")]
    IncompatibleCommunication {
        /// The left-hand actions, already joined with `|` (e.g. `"a|b"`).
        lhs: String,
        result: String,
        reason: SortMismatch,
        span: Span,
    },
    /// The action `name` occurs in the left-hand sides of two communications of one `comm`.
    #[error("the action '{name}' synchronises in different ways")]
    AmbiguousCommunication { name: String, span: Span },
    /// The result `name` of a communication occurs in the left-hand side of another
    /// communication of the same `comm`.
    #[error("the action '{name}' occurs at the left and the right of a communication")]
    CommunicationResultCommunicates { name: String, span: Span },
    /// The `rename` counterpart: no declared overload of `from` has the sort of a declared
    /// overload of `to`.
    #[error("the rename '{from} -> {to}' cannot be type checked: {reason}")]
    IncompatibleRename {
        from: String,
        to: String,
        reason: SortMismatch,
        span: Span,
    },
    /// An action label is renamed more than once in one `rename`.
    #[error("the action '{name}' is renamed more than once")]
    DuplicateRename { name: String, span: Span },
}

/// Why the action sorts of a `comm` or `rename` rule do not fit together, reported for the first
/// overload combination that was tried.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum SortMismatch {
    /// The actions involved have no declared overloads to combine.
    #[error("no declared overload combination matches")]
    NoOverloads,
    /// Two of the actions take a different number of parameters.
    #[error("one action takes {found} parameter(s), another takes {expected}")]
    Arity { found: usize, expected: usize },
    /// The sort at the 1-based parameter `position` of one action differs from the result
    /// action's sort there.
    #[error("parameter {position} has sort '{lhs}', which differs from '{rhs}'")]
    Parameter { position: usize, lhs: String, rhs: String },
}

impl ProcessError {
    /// The span of the offending construct.
    pub fn span(&self) -> Option<&Span> {
        match self {
            ProcessError::WellTyped(error) => error.span(),
            ProcessError::Inference(error) => Some(error.span()),
            ProcessError::AnonymousStructInDeclaration { span }
            | ProcessError::ActionAndProcessConflict { span, .. }
            | ProcessError::DuplicateProcessParameter { span, .. }
            | ProcessError::DuplicateAssignment { span, .. }
            | ProcessError::DuplicateGlobalVariable { span, .. }
            | ProcessError::UndeclaredActionOrProcess { span, .. }
            | ProcessError::NoMatchingOverload { span, .. }
            | ProcessError::AmbiguousActionOrProcess { span, .. }
            | ProcessError::UnknownProcessParameter { span, .. }
            | ProcessError::AssignmentOutsideOwnBody { span, .. }
            | ProcessError::AssignmentToOverloadedProcess { span, .. }
            | ProcessError::UndeclaredAction { span, .. }
            | ProcessError::IncompatibleCommunication { span, .. }
            | ProcessError::AmbiguousCommunication { span, .. }
            | ProcessError::CommunicationResultCommunicates { span, .. }
            | ProcessError::IncompatibleRename { span, .. }
            | ProcessError::DuplicateRename { span, .. } => Some(span),
        }
    }

    /// Renders this error's message, followed by a caret-annotated source snippet, the same way
    /// [`WellTypedError::render`]/[`InferenceError::render`] do. `sources` must contain the
    /// original specification text this error was raised against.
    pub fn render(&self, sources: &SourceMap) -> String {
        match self.span() {
            Some(span) => format!("{self}\n{}", span.render(sources)),
            None => self.to_string(),
        }
    }
}
