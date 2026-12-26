use std::collections::HashMap;

use merc_syntax::DataExpr;
use merc_syntax::IdDecl;
use merc_syntax::NodeId;
use merc_syntax::ProcessExpr;
use merc_syntax::VarId;
use merc_typecheck::TypedExpression;
use merc_typecheck::internal::ResolvedSortId;
use merc_typecheck::internal::checking::TypedExpressions;
use merc_utilities::TagIndex;

/// What the type checker resolved in a process specification, which a lowering to terms needs:
/// the sort of every declared variable, the declaration that every action and process instance
/// resolved to, and the typing of every embedded data expression.
///
/// Everything is looked up by the node of the syntax tree that it belongs to, in any order. The
/// nodes are those of the [ProcessSpecification](crate::ProcessSpecification) that this typing was
/// obtained from, or clones of them, which is a precondition of every lookup: a node of another
/// specification can have the same id. The [ResolvedSortId]s and [TypedExpression]s belong to its
/// [data specification](crate::ProcessSpecification::data_specification).
pub struct ProcessTyping {
    /// Indexed by [Declaration::Action].
    pub(crate) actions: Vec<ActionTyping>,
    pub(crate) variable_sorts: HashMap<VarId, ResolvedSortId>,
    pub(crate) declarations: HashMap<NodeId, Declaration>,
    pub(crate) expressions: TypedExpressions,
}

impl ProcessTyping {
    /// Every distinct action label: a repeated `act` declaration with the same name and domain is
    /// a single label.
    pub fn actions(&self) -> &[ActionTyping] {
        &self.actions
    }

    /// The sort of a declared variable: a global variable, a process parameter, or a variable of a
    /// `sum` or `dist`.
    ///
    /// # Panics
    ///
    /// When `declaration` was not checked.
    pub fn variable_sort(&self, declaration: &IdDecl) -> ResolvedSortId {
        declaration
            .var_id
            .and_then(|id| self.variable_sorts.get(&id).copied())
            .expect("the declaration belongs to the checked specification")
    }

    /// The declaration that `instance` resolved to, which is an instance `a(e₁, …, eₙ)` of an
    /// action or process, or `P(x₁ = e₁, …, xₙ = eₙ)`. It is `None` for any other process
    /// expression.
    pub fn declaration(&self, instance: &ProcessExpr) -> Option<Declaration> {
        instance.node_id.and_then(|id| self.declarations.get(&id).copied())
    }

    /// The typing of a data expression in a process, checked against the sort that its position
    /// requires: an argument, an assigned value, a condition, the weight of a `dist` or a time.
    ///
    /// # Panics
    ///
    /// When `source` is not such an expression.
    pub fn expression(&self, source: &DataExpr) -> &TypedExpression {
        self.expressions.get(source)
    }

    /// The sort of every declared variable and of every argument of an action label.
    pub(crate) fn sorts(&self) -> impl Iterator<Item = ResolvedSortId> {
        self.actions
            .iter()
            .flat_map(|action| &action.domain)
            .chain(self.variable_sorts.values())
            .copied()
    }
}

/// An action label `name: D₁ # … # Dₙ`.
pub struct ActionTyping {
    pub name: String,
    pub domain: Vec<ResolvedSortId>,
}

/// A unique type for the action labels of a [ProcessTyping].
pub struct ActionTag;

/// The index type of an action label in [ProcessTyping::actions].
pub type ActionId = TagIndex<usize, ActionTag>;

/// A unique type for the processes of a [ProcessSpecification](crate::ProcessSpecification).
pub struct ProcessTag;

/// The index type of a process in
/// [ProcessSpecification::process_declarations](crate::ProcessSpecification::process_declarations).
pub type ProcessId = TagIndex<usize, ProcessTag>;

/// The declaration that an instance resolved to. It is not a [NodeId], since several `act`
/// declarations can declare the same label.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Declaration {
    Action(ActionId),
    Process(ProcessId),
}
