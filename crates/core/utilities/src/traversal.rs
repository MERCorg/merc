use std::collections::HashMap;
use std::collections::HashSet;
use std::convert::Infallible;
use std::hash::BuildHasher;
use std::hash::Hash;
use std::ops::ControlFlow;
use std::vec::Drain;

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
///
/// [TermTraverse::fold_with] is the bottom-up counterpart, which computes a value for a term from
/// the values of its children, once per distinct subterm.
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

    /// Computes a value for `self` bottom-up: `fold` is called with a node, its kind, its context
    /// and the values of its children, in the order of [TermTraverse::push_children].
    ///
    /// `enter` returns the inner context of a node that has children, from its kind and the context
    /// it is folded in; the children get it as described at [TermTraverse::push_children]. Unlike
    /// the contexts of the other traversals, this one only has to be [Clone].
    ///
    /// The values are memoised in `cache` under the `key` of a node and its context, so `fold` is
    /// called once for every distinct key, also over several calls with the same cache. This keeps
    /// the work linear in the number of distinct subterms (and contexts they occur in), rather than
    /// in the size of the tree they unfold to.
    ///
    /// # Preconditions
    ///
    /// - Two nodes with their contexts have the same `key` only if `fold` gives them the same value.
    /// - Every value in `cache` was computed by an earlier call with a `key`, an `enter` and a
    ///   `fold` that give the same results as these. Clear the cache before using it with others.
    fn fold_with<C, K, T, H, G, E, F>(
        self,
        context: C,
        cache: &mut HashMap<K, T, H>,
        key: G,
        mut enter: E,
        mut fold: F,
    ) -> T
    where
        C: Clone,
        K: Eq + Hash,
        T: Clone,
        H: BuildHasher,
        G: Fn(&Self, &C) -> K,
        E: FnMut(&Self::Kind, &C) -> C,
        F: FnMut(&Self, Self::Kind, C, Drain<'_, T>) -> T,
    {
        /// Whether a child gets the inner context of its parent, rather than the outer one.
        #[derive(Clone, Copy)]
        struct Inner(bool);

        let root = key(&self, &context);

        // A post-order traversal: a node with children is pushed again below them, with its inner
        // context, so that it is folded once all of them have been.
        let mut stack = vec![(self, context, None)];
        let mut children = Vec::new();
        let mut values: Vec<T> = Vec::new();
        while let Some((node, outer, expanded)) = stack.pop() {
            let node_key = key(&node, &outer);
            if cache.contains_key(&node_key) {
                continue;
            }

            node.push_children(node.classify(), Inner(false), Inner(true), &mut children);
            match (children.is_empty(), expanded) {
                (true, _) => {}
                (false, None) => {
                    let inner = enter(&node.classify(), &outer);
                    let first = stack.len() + 1;
                    stack.push((node, outer.clone(), Some(inner.clone())));
                    stack.extend(children.drain(..).map(|(child, Inner(is_inner))| {
                        let context = if is_inner { inner.clone() } else { outer.clone() };
                        (child, context, None)
                    }));
                    // Reversed, so that the first child is folded first.
                    stack[first..].reverse();
                    continue;
                }
                (false, Some(inner)) => values.extend(children.drain(..).map(|(child, Inner(is_inner))| {
                    cache
                        .get(&key(&child, if is_inner { &inner } else { &outer }))
                        .expect("the children of a node are folded before it")
                        .clone()
                })),
            }

            let kind = node.classify();
            let value = fold(&node, kind, outer, values.drain(..));
            cache.insert(node_key, value);
        }

        cache.get(&root).expect("the root is folded last").clone()
    }
}
