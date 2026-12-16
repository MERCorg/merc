use std::collections::HashSet;
use std::convert::Infallible;
use std::hash::BuildHasher;
use std::hash::Hash;
use std::ops::ControlFlow;

/// What a traversal does below the node that its callback has just seen.
///
/// `N` is the type of a replacement node. Instantiating `N = Infallible` makes [Step::Replace]
/// impossible to construct, which is how the read-only traversals rule substitution out without
/// needing a second enum.
///
/// Terms and syntax trees are often maximally shared or repeated, so a callback whose work per
/// node is not trivial can remember the nodes it has already seen and return [Step::Prune] for
/// the repeats, which keeps the traversal linear in the size of the graph rather than of the
/// tree it unfolds to.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Step<N, C> {
    /// Replace the node with `N`. The replacement is deliberately *not* descended into, since a
    /// callback that rewrites a node into something containing that same node would otherwise
    /// never terminate. Recurse explicitly on the replacement when that is wanted.
    Replace(N),
    /// Keep the node and descend into its children, carrying this context.
    Into(C),
    /// Keep the node but skip its children.
    Prune,
}

/// The result of visiting a single node: fail with `E`, stop the traversal with `T`, or continue
/// with a [Step].
///
/// The context `C` is threaded from a node to its children, which lets a traversal track where it
/// is without maintaining a stack of its own. It is required to be `Copy`: a `Clone` context is
/// cloned at every node, which is a performance trap dressed up as flexibility. State that grows
/// along a path, such as the variables bound above the current node, belongs in the callback
/// itself (push on entry, truncate on exit) or in a `Copy` slice.
pub type Visit<N, C, T, E> = Result<ControlFlow<T, Step<N, C>>, E>;

/// A reference to a term whose children are references of the same type, such as a data or a
/// PBES expression, traversed top-down with an explicit worklist rather than the call stack.
///
/// [TermTraverse::classify] and [TermTraverse::push_children] are the only parts that know the
/// shape of a term; the traversals are provided. Each classifies every node that is reached once,
/// and calls its callback with the node and its [TermTraverse::Kind] before its children, so a
/// callback matches on the kind it is given rather than classifying the node again. A traversal
/// stops at the first break or error. The callback returns [Step::Into] to descend with a context
/// for the children, or [Step::Prune] to skip them. [Step::Replace] is uninhabited: a rewritten
/// term has to be rebuilt bottom-up.
///
/// Terms are maximally shared, so the same subterm is typically reachable along many paths. A
/// callback whose work per node is not trivial remembers the nodes it has seen and prunes the
/// repeats, which keeps the traversal linear in the size of the term graph rather than of the
/// tree it unfolds to. [TermTraverse::visit_distinct] does this for a callback without a context.
pub trait TermTraverse: Sized {
    /// The top-level shape of a term, which the callbacks and [TermTraverse::push_children]
    /// match on.
    type Kind;

    /// The top-level shape of `self`.
    fn classify(&self) -> Self::Kind;

    /// Appends the children of `self`, whose shape is `kind`, to `stack`, in the order in which
    /// they are visited.
    ///
    /// `outer` is the context that `self` was visited with and `inner` the one its callback
    /// returned. A child gets `inner`, unless it is outside the scope that `self` opens, such as
    /// the values of the declarations of a where clause, which get `outer`.
    fn push_children<C: Copy>(&self, kind: Self::Kind, outer: C, inner: C, stack: &mut Vec<(Self, C)>);

    /// Visits `self` and its subterms top-down, threading `context` from a node to its children.
    ///
    /// Returns the value that the callback broke with, or `None` when every reached node was
    /// visited.
    fn try_visit_with<C, T, E, F>(self, context: C, mut visitor: F) -> Result<Option<T>, E>
    where
        C: Copy,
        F: FnMut(&Self, &Self::Kind, C) -> Visit<Infallible, C, T, E>,
    {
        let mut stack = vec![(self, context)];
        while let Some((node, outer)) = stack.pop() {
            let kind = node.classify();
            let inner = match visitor(&node, &kind, outer)? {
                ControlFlow::Break(result) => return Ok(Some(result)),
                ControlFlow::Continue(Step::Prune) => continue,
                ControlFlow::Continue(Step::Replace(replacement)) => match replacement {},
                ControlFlow::Continue(Step::Into(inner)) => inner,
            };

            // Reversed, so that the children are popped in the order in which they were pushed.
            let start = stack.len();
            node.push_children(kind, outer, inner, &mut stack);
            stack[start..].reverse();
        }

        Ok(None)
    }

    /// See [TermTraverse::try_visit_with], for callbacks that cannot fail.
    fn visit_with<C, T, F>(self, context: C, mut visitor: F) -> Option<T>
    where
        C: Copy,
        F: FnMut(&Self, &Self::Kind, C) -> ControlFlow<T, Step<Infallible, C>>,
    {
        match self
            .try_visit_with::<C, T, Infallible, _>(context, |node, kind, context| Ok(visitor(node, kind, context)))
        {
            Ok(result) => result,
            Err(error) => match error {},
        }
    }

    /// See [TermTraverse::try_visit_with], for callbacks that visit every node and need no
    /// context.
    fn try_visit<T, E, F>(self, mut visitor: F) -> Result<Option<T>, E>
    where
        F: FnMut(&Self, &Self::Kind) -> Result<ControlFlow<T>, E>,
    {
        self.try_visit_with((), |node, kind, ()| {
            Ok(match visitor(node, kind)? {
                ControlFlow::Break(result) => ControlFlow::Break(result),
                ControlFlow::Continue(()) => ControlFlow::Continue(Step::Into(())),
            })
        })
    }

    /// See [TermTraverse::try_visit], for callbacks that cannot fail.
    fn visit<T, F>(self, mut visitor: F) -> Option<T>
    where
        F: FnMut(&Self, &Self::Kind) -> ControlFlow<T>,
    {
        match self.try_visit::<T, Infallible, _>(|node, kind| Ok(visitor(node, kind))) {
            Ok(result) => result,
            Err(error) => match error {},
        }
    }

    /// See [TermTraverse::try_visit], but visits every distinct subterm only once: a subterm that
    /// is in `visited` is skipped, and every subterm that is visited is added to it.
    ///
    /// Passing the same `visited` for several terms skips the subterms that they share.
    fn try_visit_distinct<T, E, H, F>(self, visited: &mut HashSet<Self, H>, mut visitor: F) -> Result<Option<T>, E>
    where
        Self: Clone + Eq + Hash,
        H: BuildHasher,
        F: FnMut(&Self, &Self::Kind) -> Result<ControlFlow<T>, E>,
    {
        self.try_visit_with((), |node, kind, ()| {
            if !visited.insert(node.clone()) {
                return Ok(ControlFlow::Continue(Step::Prune));
            }
            Ok(match visitor(node, kind)? {
                ControlFlow::Break(result) => ControlFlow::Break(result),
                ControlFlow::Continue(()) => ControlFlow::Continue(Step::Into(())),
            })
        })
    }

    /// See [TermTraverse::try_visit_distinct], for callbacks that cannot fail.
    fn visit_distinct<T, H, F>(self, visited: &mut HashSet<Self, H>, mut visitor: F) -> Option<T>
    where
        Self: Clone + Eq + Hash,
        H: BuildHasher,
        F: FnMut(&Self, &Self::Kind) -> ControlFlow<T>,
    {
        match self.try_visit_distinct::<T, Infallible, _, _>(visited, |node, kind| Ok(visitor(node, kind))) {
            Ok(result) => result,
            Err(error) => match error {},
        }
    }
}
