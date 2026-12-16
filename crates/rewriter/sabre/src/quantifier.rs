use merc_data::BinderType;
use merc_data::DataExpression;
use merc_data::DataVariable;

use crate::Rewriter;

/// Fed to a rewriter to decide `exists`/`forall` quantifiers it cannot decide
/// on its own.
///
/// The state of an enumerator is split in three:
///
/// - The enumerator itself does not change, so that threads can share it.
/// - An [Enumerator::Context] is what all searches of one rewriter on one thread share.
/// - An [Enumerator::Frame] is used by a single search. A quantifier reached while another one is
///   being decided needs a frame of its own, as that of the outer search is still in use. The
///   context is therefore passed as a shared reference.
pub trait Enumerator: Sync {
    /// The state shared by all searches of one rewriter on one thread.
    type Context;

    /// The scratch state of a single search. The rewriter keeps one per
    /// nesting depth and reuses them between searches.
    type Frame: Default;

    /// Returns a new context for this enumerator.
    fn create_context(&self) -> Self::Context;

    /// Attempts to decide `binder vars . body`, where `body` is the
    /// quantifier's body, already rewritten with `vars` held as free normal
    /// forms.
    ///
    /// Returns a normal form equivalent to the quantifier, which is a `Bool`
    /// literal once the search settles it, or `None` to keep it as given.
    /// `rewriter` decides nested quantifiers through this enumerator again, so
    /// no borrow of something in `context` may be held across a rewrite.
    ///
    /// # Preconditions
    ///
    /// `context` was created by this enumerator, and has only been used with the rewrite rules of
    /// `rewriter`. A quantifier nested in another one is decided with the same context.
    ///
    /// # Postconditions
    ///
    /// Every variable that is free in the result is free in `binder vars . body`. In particular,
    /// the fresh variables of a search do not occur free in its result, so the results of
    /// different contexts can be mixed, although these use the same fresh variables.
    fn decide<R: Rewriter>(
        &self,
        context: &Self::Context,
        frame: &mut Self::Frame,
        rewriter: &mut R,
        binder: BinderType,
        vars: &[DataVariable],
        body: &DataExpression,
    ) -> Option<DataExpression>;
}

/// The default [`Enumerator`]: never decides, so every quantifier it reaches
/// is left in place, over its rewritten body.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoQuantifierEnumerator;

impl Enumerator for NoQuantifierEnumerator {
    type Context = ();
    type Frame = ();

    fn create_context(&self) {}

    fn decide<R: Rewriter>(
        &self,
        _context: &Self::Context,
        _frame: &mut Self::Frame,
        _rewriter: &mut R,
        _binder: BinderType,
        _vars: &[DataVariable],
        _body: &DataExpression,
    ) -> Option<DataExpression> {
        None
    }
}
