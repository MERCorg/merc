use std::convert::Infallible;
use std::ops::ControlFlow;

use merc_utilities::Step;
use merc_utilities::Visit;

use crate::ActFrm;
use crate::ActFrmKind;
use crate::AssignmentData;
use crate::BagElement;
use crate::ConstructorDecl;
use crate::DataExpr;
use crate::DataExprKind;
use crate::DataExprUpdate;
use crate::PbesExpr;
use crate::PbesExprKind;
use crate::PresExpr;
use crate::PresExprKind;
use crate::ProcessExpr;
use crate::ProcessExprKind;
use crate::RegFrm;
use crate::RegFrmKind;
use crate::SortExpression;
use crate::SortExpressionKind;
use crate::Spanned;
use crate::StateFrm;
use crate::StateFrmKind;
use crate::TakeRecursiveChildren;

/// The outcome of descending into a subtree: `Continue(())` when it was fully traversed, or
/// `Break(Ok(value))`/`Break(Err(error))` when it stopped early. Both outcomes share the break arm
/// so a recursive step can propagate either with a single `?`.
pub type Recursion<T, E> = ControlFlow<Result<T, E>, ()>;

/// A node from any of this crate's traversable trees, named by which one it is.
#[derive(Clone, Copy, Debug)]
pub enum MixedNode<'a> {
    SortExpression(&'a SortExpression),
    DataExpr(&'a DataExpr),
    ProcessExpr(&'a ProcessExpr),
    StateFrm(&'a StateFrm),
    RegFrm(&'a RegFrm),
    ActFrm(&'a ActFrm),
    PbesExpr(&'a PbesExpr),
    PresExpr(&'a PresExpr),
}

/// Pushes the children of `node`, of any node type, onto `stack` so that they are popped in
/// written order: first the children of another type, then those of the same type.
fn mixed_push_children<'a>(node: MixedNode<'a>, stack: &mut Vec<MixedNode<'a>>) {
    fn extend<'a, N: Traverse>(node: &'a N, into: &mut Vec<MixedNode<'a>>) {
        node.push_mixed_children(into);
        let mut children = Vec::new();
        let _ = node.push_children((), &mut children);
        into.extend(children.into_iter().map(|(child, ())| child.as_mixed()));
    }

    let mut children = Vec::new();
    match node {
        MixedNode::SortExpression(node) => extend(node, &mut children),
        MixedNode::DataExpr(node) => extend(node, &mut children),
        MixedNode::ProcessExpr(node) => extend(node, &mut children),
        MixedNode::StateFrm(node) => extend(node, &mut children),
        MixedNode::RegFrm(node) => extend(node, &mut children),
        MixedNode::ActFrm(node) => extend(node, &mut children),
        MixedNode::PbesExpr(node) => extend(node, &mut children),
        MixedNode::PresExpr(node) => extend(node, &mut children),
    }
    // Reversed, so that the stack pops them in written order.
    stack.extend(children.into_iter().rev());
}

/// A syntax tree node whose children are of the same type.
///
/// An implementation only defines the direct children ([Traverse::push_children] and
/// [Traverse::push_children_mut]); the walks are provided. Top-down walks visit in pre-order and
/// children left to right; [Traverse::try_transform] rewrites in post-order. All walks use an
/// explicit heap stack instead of native recursion, so trees of any depth can be traversed without
/// overflowing the call stack.
///
/// The walks stay within one node type, e.g. they do not enter the [RegFrm] of a [StateFrm]
/// modality, except [Traverse::visit_mixed] and [Traverse::try_visit_mixed], which visit
/// every [MixedNode].
pub trait Traverse: Sized {
    /// Appends each direct child of this node to `stack`, paired with `context`, in written order.
    fn push_children<'a, C: Copy>(
        &'a self,
        context: C,
        stack: &mut Vec<(&'a Self, C)>,
    ) -> Recursion<Infallible, Infallible>;

    /// See [Traverse::push_children]; this variant lets the callback replace nodes in place.
    fn push_children_mut<'a, C: Copy>(
        &'a mut self,
        context: C,
        stack: &mut Vec<(&'a mut Self, C)>,
    ) -> Recursion<Infallible, Infallible>;

    /// Rewrites the subtree of each direct child bottom-up with [Traverse::try_transform], left to
    /// right; this node itself is not passed to `function`. Stops at the first error, in which case
    /// the tree is left in an unspecified state.
    fn transform_children<E, F>(&mut self, function: &mut F) -> Result<(), E>
    where
        Self: Default,
        F: FnMut(&mut Self) -> Result<(), E>,
    {
        let mut children = Vec::new();
        let _ = self.push_children_mut((), &mut children);
        for (child, ()) in children {
            let mut owned = std::mem::take(child);
            owned.try_transform(function)?;
            *child = owned;
        }
        Ok(())
    }

    /// Wraps `self` in the [MixedNode] variant of its own type.
    fn as_mixed(&self) -> MixedNode<'_>;

    /// Appends the children of this node that [Traverse::visit_mixed] follows into a different
    /// [Traverse] type to `sink`, in written order: the [RegFrm] of a [StateFrm] and the [ActFrm] of
    /// a [RegFrm]. Data expressions and sorts inside another type of node are not included.
    fn push_mixed_children<'a>(&'a self, _sink: &mut Vec<MixedNode<'a>>) {}

    /// Calls `step` on the nodes of `stack` and their subtrees in pre-order, popping from the end
    /// of `stack`. Stops at the first break or error.
    fn drive<C, T, E>(
        mut stack: Vec<(&mut Self, C)>,
        mut step: impl FnMut(&mut Self, C) -> Visit<Infallible, C, T, E>,
    ) -> Recursion<T, E>
    where
        C: Copy,
    {
        while let Some((node, context)) = stack.pop() {
            let context = match step(node, context) {
                Err(error) => return ControlFlow::Break(Err(error)),
                Ok(ControlFlow::Break(value)) => return ControlFlow::Break(Ok(value)),
                Ok(ControlFlow::Continue(Step::Prune)) => continue,
                // Uninhabited: a mutating walk replaces the node inside `step`.
                Ok(ControlFlow::Continue(Step::Replace(replacement))) => match replacement {},
                Ok(ControlFlow::Continue(Step::Into(context))) => context,
            };
            let start = stack.len();
            let _ = node.push_children_mut(context, &mut stack);
            stack[start..].reverse();
        }
        ControlFlow::Continue(())
    }

    /// Visits this node and its subtree in pre-order, threading `context` from a node to its
    /// children. Stops at the first break or error; [Step::Prune] skips the children of a node.
    fn visit_subtree<'a, C, T, E, F>(&'a self, context: C, function: &mut F) -> Recursion<T, E>
    where
        C: Copy,
        F: FnMut(&'a Self, C) -> Visit<Infallible, C, T, E>,
    {
        let mut stack: Vec<(&Self, C)> = vec![(self, context)];
        while let Some((node, context)) = stack.pop() {
            let context = match function(node, context) {
                Err(error) => return ControlFlow::Break(Err(error)),
                Ok(ControlFlow::Break(value)) => return ControlFlow::Break(Ok(value)),
                Ok(ControlFlow::Continue(Step::Prune)) => continue,
                Ok(ControlFlow::Continue(Step::Replace(replacement))) => match replacement {},
                Ok(ControlFlow::Continue(Step::Into(context))) => context,
            };
            let start = stack.len();
            let _ = node.push_children(context, &mut stack);
            stack[start..].reverse();
        }
        ControlFlow::Continue(())
    }

    /// See [Traverse::visit_subtree], with `enter` as the callback; additionally calls `exit` once
    /// the subtree of a node is done, for scoped `state`.
    ///
    /// `exit` receives the node and the `context` that `enter` received. It runs for every node
    /// whose `enter` continued, including pruned nodes, innermost first; when the walk stops on a
    /// break or error, `exit` still runs for every node that is still open, but not for the node
    /// that stopped it.
    fn visit_subtree_scoped<'a, C, S, T, E, F, G>(
        &'a self,
        context: C,
        state: &mut S,
        enter: &mut F,
        exit: &mut G,
    ) -> Recursion<T, E>
    where
        C: Copy,
        F: FnMut(&'a Self, C, &mut S) -> Visit<Infallible, C, T, E>,
        G: FnMut(&'a Self, C, &mut S),
    {
        enum Frame<'a, N, C> {
            Enter(&'a N, C),
            Exit(&'a N, C),
        }

        fn unwind<'a, N, C, S>(stack: Vec<Frame<'a, N, C>>, state: &mut S, exit: &mut impl FnMut(&'a N, C, &mut S)) {
            for frame in stack.into_iter().rev() {
                if let Frame::Exit(node, context) = frame {
                    exit(node, context, state);
                }
            }
        }

        let mut stack = vec![Frame::Enter(self, context)];
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Exit(node, context) => exit(node, context, state),
                Frame::Enter(node, context) => match enter(node, context, state) {
                    Err(error) => {
                        unwind(stack, state, exit);
                        return ControlFlow::Break(Err(error));
                    }
                    Ok(ControlFlow::Break(value)) => {
                        unwind(stack, state, exit);
                        return ControlFlow::Break(Ok(value));
                    }
                    Ok(ControlFlow::Continue(Step::Replace(replacement))) => match replacement {},
                    Ok(ControlFlow::Continue(Step::Prune)) => exit(node, context, state),
                    Ok(ControlFlow::Continue(Step::Into(child_context))) => {
                        stack.push(Frame::Exit(node, context));
                        let mut children = Vec::new();
                        let _ = node.push_children(child_context, &mut children);
                        stack.extend(
                            children
                                .into_iter()
                                .rev()
                                .map(|(child, context)| Frame::Enter(child, context)),
                        );
                    }
                },
            }
        }
        ControlFlow::Continue(())
    }

    /// See [Traverse::visit_subtree_scoped]; returns the value of a break, like
    /// [Traverse::visit_with].
    fn visit_scoped<'a, C, S, T, E, F, G>(
        &'a self,
        context: C,
        state: &mut S,
        mut enter: F,
        mut exit: G,
    ) -> Result<Option<T>, E>
    where
        C: Copy,
        F: FnMut(&'a Self, C, &mut S) -> Visit<Infallible, C, T, E>,
        G: FnMut(&'a Self, C, &mut S),
    {
        match self.visit_subtree_scoped(context, state, &mut enter, &mut exit) {
            ControlFlow::Break(Ok(value)) => Ok(Some(value)),
            ControlFlow::Break(Err(error)) => Err(error),
            ControlFlow::Continue(()) => Ok(None),
        }
    }

    /// See [Traverse::visit_subtree_scoped]; `enter` may modify the node in place before its
    /// children are visited.
    ///
    /// `exit` receives only the `context` and `state`, not the node, since the node is mutably
    /// borrowed to reach its children. An `exit` that needs to know the node can have `enter` record
    /// it in `state`.
    fn apply_subtree_scoped<C, S, T, E, F, G>(
        &mut self,
        context: C,
        state: &mut S,
        enter: &mut F,
        exit: &mut G,
    ) -> Recursion<T, E>
    where
        C: Copy,
        F: FnMut(&mut Self, C, &mut S) -> Visit<Infallible, C, T, E>,
        G: FnMut(C, &mut S),
    {
        enum Frame<'a, N, C> {
            Enter(&'a mut N, C),
            Exit(C),
        }

        fn unwind<N, C, S>(stack: Vec<Frame<'_, N, C>>, state: &mut S, exit: &mut impl FnMut(C, &mut S)) {
            for frame in stack.into_iter().rev() {
                if let Frame::Exit(context) = frame {
                    exit(context, state);
                }
            }
        }

        let mut stack = vec![Frame::Enter(self, context)];
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Exit(context) => exit(context, state),
                Frame::Enter(node, context) => match enter(node, context, state) {
                    Err(error) => {
                        unwind(stack, state, exit);
                        return ControlFlow::Break(Err(error));
                    }
                    Ok(ControlFlow::Break(value)) => {
                        unwind(stack, state, exit);
                        return ControlFlow::Break(Ok(value));
                    }
                    Ok(ControlFlow::Continue(Step::Replace(replacement))) => match replacement {},
                    Ok(ControlFlow::Continue(Step::Prune)) => exit(context, state),
                    Ok(ControlFlow::Continue(Step::Into(child_context))) => {
                        stack.push(Frame::Exit(context));
                        let mut children = Vec::new();
                        let _ = node.push_children_mut(child_context, &mut children);
                        stack.extend(
                            children
                                .into_iter()
                                .rev()
                                .map(|(child, context)| Frame::Enter(child, context)),
                        );
                    }
                },
            }
        }
        ControlFlow::Continue(())
    }

    /// See [Traverse::apply_subtree_scoped]; returns the value of a break, like
    /// [Traverse::apply_with].
    fn apply_scoped<C, S, T, E, F, G>(
        &mut self,
        context: C,
        state: &mut S,
        mut enter: F,
        mut exit: G,
    ) -> Result<Option<T>, E>
    where
        C: Copy,
        F: FnMut(&mut Self, C, &mut S) -> Visit<Infallible, C, T, E>,
        G: FnMut(C, &mut S),
    {
        match self.apply_subtree_scoped(context, state, &mut enter, &mut exit) {
            ControlFlow::Break(Ok(value)) => Ok(Some(value)),
            ControlFlow::Break(Err(error)) => Err(error),
            ControlFlow::Continue(()) => Ok(None),
        }
    }

    /// See [Traverse::visit_subtree]; [Step::Replace] replaces the node in place, and the
    /// replacement is not descended into.
    fn apply_subtree<C, T, E, F>(&mut self, context: C, function: &mut F) -> Recursion<T, E>
    where
        C: Copy,
        F: FnMut(&Self, C) -> Visit<Self, C, T, E>,
    {
        let stack = vec![(self, context)];
        Self::drive(stack, |node, context| match function(node, context) {
            Err(error) => Err(error),
            Ok(ControlFlow::Break(value)) => Ok(ControlFlow::Break(value)),
            Ok(ControlFlow::Continue(Step::Prune)) => Ok(ControlFlow::Continue(Step::Prune)),
            Ok(ControlFlow::Continue(Step::Into(context))) => Ok(ControlFlow::Continue(Step::Into(context))),
            Ok(ControlFlow::Continue(Step::Replace(replacement))) => {
                *node = replacement;
                Ok(ControlFlow::Continue(Step::Prune))
            }
        })
    }

    /// Visits the subtree rooted at each direct child of this node (not this node itself).
    fn visit_children<'a, C, T, E, F>(&'a self, context: C, function: &mut F) -> Recursion<T, E>
    where
        C: Copy,
        F: FnMut(&'a Self, C) -> Visit<Infallible, C, T, E>,
    {
        let mut stack = Vec::new();
        let _ = self.push_children(context, &mut stack);
        stack.reverse();
        while let Some((node, context)) = stack.pop() {
            let context = match function(node, context) {
                Err(error) => return ControlFlow::Break(Err(error)),
                Ok(ControlFlow::Break(value)) => return ControlFlow::Break(Ok(value)),
                Ok(ControlFlow::Continue(Step::Prune)) => continue,
                Ok(ControlFlow::Continue(Step::Replace(replacement))) => match replacement {},
                Ok(ControlFlow::Continue(Step::Into(context))) => context,
            };
            let start = stack.len();
            let _ = node.push_children(context, &mut stack);
            stack[start..].reverse();
        }
        ControlFlow::Continue(())
    }

    /// See [Traverse::visit_children]; this variant lets the callback replace nodes in place.
    fn apply_children<C, T, E, F>(&mut self, context: C, function: &mut F) -> Recursion<T, E>
    where
        C: Copy,
        F: FnMut(&Self, C) -> Visit<Self, C, T, E>,
    {
        let mut stack = Vec::new();
        let _ = self.push_children_mut(context, &mut stack);
        stack.reverse();
        Self::drive(stack, |node, context| match function(node, context) {
            Err(error) => Err(error),
            Ok(ControlFlow::Break(value)) => Ok(ControlFlow::Break(value)),
            Ok(ControlFlow::Continue(Step::Prune)) => Ok(ControlFlow::Continue(Step::Prune)),
            Ok(ControlFlow::Continue(Step::Into(context))) => Ok(ControlFlow::Continue(Step::Into(context))),
            Ok(ControlFlow::Continue(Step::Replace(replacement))) => {
                *node = replacement;
                Ok(ControlFlow::Continue(Step::Prune))
            }
        })
    }

    /// Visits this node and its subtree top-down, threading `context` from a node to its children.
    ///
    /// Returns the value the callback broke with, or `None` when the whole subtree was visited.
    fn visit_with<'a, C, T, E, F>(&'a self, context: C, mut function: F) -> Result<Option<T>, E>
    where
        C: Copy,
        F: FnMut(&'a Self, C) -> Visit<Infallible, C, T, E>,
    {
        match self.visit_subtree(context, &mut function) {
            ControlFlow::Break(Ok(value)) => Ok(Some(value)),
            ControlFlow::Break(Err(error)) => Err(error),
            ControlFlow::Continue(()) => Ok(None),
        }
    }

    /// See [Traverse::visit_with], for callbacks that need neither a context nor pruning.
    fn try_visit<'a, T, E, F>(&'a self, mut function: F) -> Result<Option<T>, E>
    where
        F: FnMut(&'a Self) -> Result<ControlFlow<T>, E>,
    {
        self.visit_with((), |node, context| {
            Ok(match function(node)? {
                ControlFlow::Break(value) => ControlFlow::Break(value),
                ControlFlow::Continue(()) => ControlFlow::Continue(Step::Into(context)),
            })
        })
    }

    /// See [Traverse::try_visit], for callbacks that cannot fail.
    fn visit<'a, T, F>(&'a self, mut function: F) -> Option<T>
    where
        F: FnMut(&'a Self) -> ControlFlow<T>,
    {
        match self.try_visit::<T, Infallible, _>(|node| Ok(function(node))) {
            Ok(result) => result,
            Err(error) => match error {},
        }
    }

    /// Visits `self` and its subtree in pre-order, including the children of another node type
    /// (e.g. [StateFrm] to [RegFrm] to [ActFrm]). The children of another type of a node are
    /// visited before its children of the same type. Stops at the first break or error.
    ///
    /// Data expressions and sorts that occur inside another type of node are not visited.
    ///
    /// There is no context and no pruning or replacement.
    fn try_visit_mixed<'a, T, E>(
        &'a self,
        mut function: impl FnMut(MixedNode<'a>) -> Result<ControlFlow<T>, E>,
    ) -> Result<Option<T>, E> {
        let mut stack = vec![self.as_mixed()];
        while let Some(node) = stack.pop() {
            if let ControlFlow::Break(value) = function(node)? {
                return Ok(Some(value));
            }
            mixed_push_children(node, &mut stack);
        }
        Ok(None)
    }

    /// See [Traverse::try_visit_mixed], for callbacks that cannot fail.
    fn visit_mixed<'a, T>(&'a self, mut function: impl FnMut(MixedNode<'a>) -> ControlFlow<T>) -> Option<T> {
        match self.try_visit_mixed::<T, Infallible>(|node| Ok(function(node))) {
            Ok(result) => result,
            Err(error) => match error {},
        }
    }

    /// Rewrites this node and its subtree top-down, threading `context` from a node to its
    /// children.
    ///
    /// Returns the value the callback broke with, in which case the tree is left partially
    /// rewritten.
    fn apply_with<C, T, E, F>(&mut self, context: C, mut function: F) -> Result<Option<T>, E>
    where
        C: Copy,
        F: FnMut(&Self, C) -> Visit<Self, C, T, E>,
    {
        match self.apply_subtree(context, &mut function) {
            ControlFlow::Break(Ok(value)) => Ok(Some(value)),
            ControlFlow::Break(Err(error)) => Err(error),
            ControlFlow::Continue(()) => Ok(None),
        }
    }

    /// Replaces every node for which `function` returns `Some(replacement)`, in place.
    ///
    /// A replacement is not descended into, so a callback that rewrites a node into a tree
    /// containing that same node terminates.
    fn apply_mut<E, F>(&mut self, mut function: F) -> Result<(), E>
    where
        F: FnMut(&Self) -> Result<Option<Self>, E>,
    {
        let broken = self.apply_with::<(), Infallible, E, _>((), |node, context| {
            Ok(ControlFlow::Continue(match function(node)? {
                Some(replacement) => Step::Replace(replacement),
                None => Step::Into(context),
            }))
        })?;

        match broken {
            Some(value) => match value {},
            None => Ok(()),
        }
    }

    /// See [Traverse::apply_mut], for callers that own the node.
    fn apply<E, F>(mut self, function: F) -> Result<Self, E>
    where
        F: FnMut(&Self) -> Result<Option<Self>, E>,
    {
        self.apply_mut(function)?;
        Ok(self)
    }

    /// Rewrites this node and its subtree in post-order, children left to right: `function` is
    /// called on a node after its children have been rewritten and put back. Stops at the first
    /// error, in which case the tree is left in an unspecified state.
    fn try_transform<E, F>(&mut self, function: &mut F) -> Result<(), E>
    where
        Self: Default,
        F: FnMut(&mut Self) -> Result<(), E>,
    {
        enum Frame<N> {
            Enter(N),
            Assemble(N, usize),
        }

        let mut stack = vec![Frame::Enter(std::mem::take(self))];
        let mut results: Vec<Self> = Vec::new();

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(mut node) => {
                    let mut child_refs = Vec::new();
                    let _ = node.push_children_mut((), &mut child_refs);
                    let children: Vec<Self> = child_refs
                        .into_iter()
                        .map(|(child, ())| std::mem::take(child))
                        .collect();
                    stack.push(Frame::Assemble(node, children.len()));
                    stack.extend(children.into_iter().rev().map(Frame::Enter));
                }
                Frame::Assemble(mut node, count) => {
                    let start = results.len() - count;
                    let mut transformed = results.split_off(start).into_iter();
                    let mut child_refs = Vec::new();
                    let _ = node.push_children_mut((), &mut child_refs);
                    for (child, ()) in child_refs {
                        *child = transformed.next().expect(
                            "Assemble's own child_count matches how many children Enter detached from this same node",
                        );
                    }
                    function(&mut node)?;
                    results.push(node);
                }
            }
        }

        *self = results
            .pop()
            .expect("stack only ever empties with exactly one result: the transformed root");
        Ok(())
    }

    /// See [Traverse::try_transform], for callbacks that cannot fail.
    fn transform<F>(&mut self, mut function: F)
    where
        Self: Default,
        F: FnMut(&mut Self),
    {
        match self.try_transform::<Infallible, _>(&mut |node| {
            function(node);
            Ok(())
        }) {
            Ok(()) => {}
            Err(error) => match error {},
        }
    }
}

/// Implements [Traverse] for a node type from a description of its children.
///
/// Every node type is a [crate::Spanned] wrapper around a `Kind` enum; match arms are written
/// against the kind, with the span carried along untouched.
///
/// The `children` list calls `recurse` on every child; it's shared between the shared and mutable
/// recursion, so it must bind through match ergonomics, never `&x.field`/`&mut x.field`. `Box`
/// fields aren't visible to match ergonomics, so an arm that dereferences one is written twice, in
/// `shared_only`/`mut_only`.
///
/// An optional `mixed: { ... }` section describes children of a *different* node type, for
/// [Traverse::push_mixed_children]; omitting it leaves that method at its empty default.
///
/// It also implements [TakeRecursiveChildren] for `$Kind` from the same arms, so that dropping a deep
/// tree does not recurse; this needs `$Kind: Default`.
macro_rules! define_traversal {
    (
        node: $Node:ident,
        kind: $Kind:ident,
        children: |$recurse:ident| { $($child:tt)* },
    ) => {
        define_traversal! {
            node: $Node,
            kind: $Kind,
            children: |$recurse| { $($child)* },
            shared_only: {},
            mut_only: {},
        }
    };
    (
        node: $Node:ident,
        kind: $Kind:ident,
        children: |$recurse:ident| { $($child:tt)* },
        mixed: { $($mixed_child:tt)* },
    ) => {
        define_traversal! {
            node: $Node,
            kind: $Kind,
            children: |$recurse| { $($child)* },
            shared_only: {},
            mut_only: {},
            mixed: { $($mixed_child)* },
        }
    };
    (
        node: $Node:ident,
        kind: $Kind:ident,
        children: |$recurse:ident| { $($child:tt)* },
        shared_only: { $($shared_child:tt)* },
        mut_only: { $($mut_child:tt)* },
    ) => {
        impl Traverse for $Node {
            fn as_mixed(&self) -> MixedNode<'_> {
                MixedNode::$Node(self)
            }

            fn push_children<'a, C: Copy>(
                &'a self,
                context: C,
                stack: &mut Vec<(&'a Self, C)>,
            ) -> Recursion<Infallible, Infallible> {
                let mut $recurse = |child: &'a $Node| -> Recursion<Infallible, Infallible> {
                    stack.push((child, context));
                    ControlFlow::Continue(())
                };

                match &self.node {
                    $($child)*
                    $($shared_child)*
                }

                ControlFlow::Continue(())
            }

            fn push_children_mut<'a, C: Copy>(
                &'a mut self,
                context: C,
                stack: &mut Vec<(&'a mut Self, C)>,
            ) -> Recursion<Infallible, Infallible> {
                let mut $recurse = |child: &'a mut $Node| -> Recursion<Infallible, Infallible> {
                    stack.push((child, context));
                    ControlFlow::Continue(())
                };

                match &mut self.node {
                    $($child)*
                    $($mut_child)*
                }

                ControlFlow::Continue(())
            }
        }

        impl TakeRecursiveChildren for $Kind {
            fn take_recursive_children(&mut self, stack: &mut Vec<Self>) {
                // `inner` gives the `?` in the arms a function returning `Recursion`.
                fn inner(this: &mut $Kind, stack: &mut Vec<$Kind>) -> Recursion<Infallible, Infallible> {
                    let mut $recurse = |child: &mut $Node| -> Recursion<Infallible, Infallible> {
                        stack.push(std::mem::take(child).into_node());
                        ControlFlow::Continue(())
                    };

                    match this {
                        $($child)*
                        $($mut_child)*
                    }

                    ControlFlow::Continue(())
                }
                let _ = inner(self, stack);
            }
        }
    };
    (
        node: $Node:ident,
        kind: $Kind:ident,
        children: |$recurse:ident| { $($child:tt)* },
        shared_only: { $($shared_child:tt)* },
        mut_only: { $($mut_child:tt)* },
        mixed: { $($mixed_child:tt)* },
    ) => {
        impl Traverse for $Node {
            fn as_mixed(&self) -> MixedNode<'_> {
                MixedNode::$Node(self)
            }

            fn push_children<'a, C: Copy>(
                &'a self,
                context: C,
                stack: &mut Vec<(&'a Self, C)>,
            ) -> Recursion<Infallible, Infallible> {
                let mut $recurse = |child: &'a $Node| -> Recursion<Infallible, Infallible> {
                    stack.push((child, context));
                    ControlFlow::Continue(())
                };

                match &self.node {
                    $($child)*
                    $($shared_child)*
                }

                ControlFlow::Continue(())
            }

            fn push_children_mut<'a, C: Copy>(
                &'a mut self,
                context: C,
                stack: &mut Vec<(&'a mut Self, C)>,
            ) -> Recursion<Infallible, Infallible> {
                let mut $recurse = |child: &'a mut $Node| -> Recursion<Infallible, Infallible> {
                    stack.push((child, context));
                    ControlFlow::Continue(())
                };

                match &mut self.node {
                    $($child)*
                    $($mut_child)*
                }

                ControlFlow::Continue(())
            }

            fn push_mixed_children<'a>(&'a self, sink: &mut Vec<MixedNode<'a>>) {
                let mut $recurse = |child: MixedNode<'a>| sink.push(child);

                match &self.node {
                    $($mixed_child)*
                    #[allow(unreachable_patterns)]
                    _ => {}
                }
            }
        }

        impl TakeRecursiveChildren for $Kind {
            fn take_recursive_children(&mut self, stack: &mut Vec<Self>) {
                // `inner` gives the `?` in the arms a function returning `Recursion`.
                fn inner(this: &mut $Kind, stack: &mut Vec<$Kind>) -> Recursion<Infallible, Infallible> {
                    let mut $recurse = |child: &mut $Node| -> Recursion<Infallible, Infallible> {
                        stack.push(std::mem::take(child).into_node());
                        ControlFlow::Continue(())
                    };

                    match this {
                        $($child)*
                        $($mut_child)*
                    }

                    ControlFlow::Continue(())
                }
                let _ = inner(self, stack);
            }
        }
    };
}

define_traversal! {
    node: SortExpression,
    kind: SortExpressionKind,
    children: |recurse| {
        SortExpressionKind::Product { lhs, rhs } => {
            recurse(lhs)?;
            recurse(rhs)?;
        }
        SortExpressionKind::Function { domain, range } => {
            recurse(domain)?;
            recurse(range)?;
        }
        SortExpressionKind::FlattenedFunction { domain, range } => {
            for sort in domain {
                recurse(sort)?;
            }
            recurse(range)?;
        }
        SortExpressionKind::Struct { inner } => {
            for constructor in inner {
                let ConstructorDecl { args, .. } = constructor;
                for (_name, sort) in args {
                    recurse(sort)?;
                }
            }
        }
        SortExpressionKind::Complex(_complex_sort, sort) => {
            recurse(sort)?;
        }
        SortExpressionKind::Reference(_)
        | SortExpressionKind::TypeVar(_)
        | SortExpressionKind::ResolvedTypeVar(_)
        | SortExpressionKind::Simple(_)
        | SortExpressionKind::Resolved(_, _) => {}
    },
}

define_traversal! {
    node: DataExpr,
    kind: DataExprKind,
    children: |recurse| {
        DataExprKind::Application { function, arguments } => {
            recurse(function)?;
            for argument in arguments {
                recurse(argument)?;
            }
        }
        DataExprKind::List(exprs) | DataExprKind::Set(exprs) => {
            for expr in exprs {
                recurse(expr)?;
            }
        }
        DataExprKind::Bag(elements) => {
            for element in elements {
                let BagElement { expr, multiplicity } = element;
                recurse(expr)?;
                recurse(multiplicity)?;
            }
        }
        DataExprKind::SetBagComp { predicate, .. } => {
            recurse(predicate)?;
        }
        DataExprKind::Lambda { body, .. } | DataExprKind::Quantifier { body, .. } => {
            recurse(body)?;
        }
        DataExprKind::Unary { expr, .. } => {
            recurse(expr)?;
        }
        DataExprKind::Binary { lhs, rhs, .. } => {
            recurse(lhs)?;
            recurse(rhs)?;
        }
        DataExprKind::Whr { expr, assignments } => {
            recurse(expr)?;
            for assignment in assignments {
                let Spanned {
                    node: AssignmentData { expr: value, .. },
                    ..
                } = assignment;
                recurse(value)?;
            }
        }
        DataExprKind::Id(_)
        | DataExprKind::Resolved(_, _)
        | DataExprKind::Number(_)
        | DataExprKind::Bool(_)
        | DataExprKind::EmptyList
        | DataExprKind::EmptySet
        | DataExprKind::EmptyBag => {}
    },
    // The update of a function update sits behind a `Box`, which match ergonomics do not see
    // through, so its two children have to be reached by an explicit dereference.
    shared_only: {
        DataExprKind::FunctionUpdate { expr, update } => {
            recurse(expr)?;
            let DataExprUpdate { expr: index, update: value } = &**update;
            recurse(index)?;
            recurse(value)?;
        }
    },
    mut_only: {
        DataExprKind::FunctionUpdate { expr, update } => {
            recurse(expr)?;
            let DataExprUpdate { expr: index, update: value } = &mut **update;
            recurse(index)?;
            recurse(value)?;
        }
    },
}

define_traversal! {
    node: ProcessExpr,
    kind: ProcessExprKind,
    children: |recurse| {
        ProcessExprKind::Sum { operand, .. }
        | ProcessExprKind::Dist { operand, .. }
        | ProcessExprKind::Hide { operand, .. }
        | ProcessExprKind::Rename { operand, .. }
        | ProcessExprKind::Allow { operand, .. }
        | ProcessExprKind::Block { operand, .. }
        | ProcessExprKind::Comm { operand, .. } => {
            recurse(operand)?;
        }
        ProcessExprKind::Binary { lhs, rhs, .. } => {
            recurse(lhs)?;
            recurse(rhs)?;
        }
        ProcessExprKind::Condition { then, else_, .. } => {
            recurse(then)?;
            if let Some(operand) = else_ {
                recurse(operand)?;
            }
        }
        ProcessExprKind::At { expr, .. } => {
            recurse(expr)?;
        }
        ProcessExprKind::Id(_, _)
        | ProcessExprKind::Action(_, _)
        | ProcessExprKind::Delta
        | ProcessExprKind::Tau => {}
    },
}

define_traversal! {
    node: StateFrm,
    kind: StateFrmKind,
    children: |recurse| {
        StateFrmKind::Binary { lhs, rhs, .. } => {
            recurse(lhs)?;
            recurse(rhs)?;
        }
        StateFrmKind::Unary { expr, .. } | StateFrmKind::Modality { expr, .. } => {
            recurse(expr)?;
        }
        StateFrmKind::FixedPoint { body, .. }
        | StateFrmKind::Bound { body, .. }
        | StateFrmKind::Quantifier { body, .. } => {
            recurse(body)?;
        }
        StateFrmKind::DataValExprRightMult(expr, _data_val) => {
            recurse(expr)?;
        }
        StateFrmKind::DataValExprLeftMult(_data_val, expr) => {
            recurse(expr)?;
        }
        StateFrmKind::True
        | StateFrmKind::False
        | StateFrmKind::Delay(_)
        | StateFrmKind::Yaled(_)
        | StateFrmKind::Id(_, _)
        | StateFrmKind::Resolved(_, _, _)
        | StateFrmKind::DataValExpr(_) => {}
    },
    // A modality's own `expr` is a `StateFrm` (handled above, same as every other child); its
    // `formula` is a `RegFrm`, a different node type entirely, only reachable through `visit_mixed`.
    mixed: {
        StateFrmKind::Modality { formula, .. } => {
            recurse(MixedNode::RegFrm(formula));
        }
    },
}

define_traversal! {
    node: RegFrm,
    kind: RegFrmKind,
    children: |recurse| {
        RegFrmKind::Iteration(inner) | RegFrmKind::Plus(inner) => {
            recurse(inner)?;
        }
        RegFrmKind::Sequence { lhs, rhs } | RegFrmKind::Choice { lhs, rhs } => {
            recurse(lhs)?;
            recurse(rhs)?;
        }
        RegFrmKind::Action(_act_frm) => {}
    },
    // An `Action`'s payload is an `ActFrm`, a different node type, only reachable through
    // `visit_mixed`; every other `RegFrm` variant's children are already `RegFrm` (handled above).
    mixed: {
        RegFrmKind::Action(act_frm) => {
            recurse(MixedNode::ActFrm(act_frm));
        }
    },
}

define_traversal! {
    node: ActFrm,
    kind: ActFrmKind,
    children: |recurse| {
        ActFrmKind::Negation(inner) => {
            recurse(inner)?;
        }
        ActFrmKind::Quantifier { body, .. } => {
            recurse(body)?;
        }
        ActFrmKind::Binary { lhs, rhs, .. } => {
            recurse(lhs)?;
            recurse(rhs)?;
        }
        ActFrmKind::At { expr, .. } => {
            recurse(expr)?;
        }
        ActFrmKind::True | ActFrmKind::False | ActFrmKind::MultAct(_) | ActFrmKind::DataExprVal(_) => {}
    },
}

define_traversal! {
    node: PbesExpr,
    kind: PbesExprKind,
    children: |recurse| {
        PbesExprKind::Quantifier { body, .. } => {
            recurse(body)?;
        }
        PbesExprKind::Negation(inner) => {
            recurse(inner)?;
        }
        PbesExprKind::Binary { lhs, rhs, .. } => {
            recurse(lhs)?;
            recurse(rhs)?;
        }
        PbesExprKind::DataValExpr(_)
        | PbesExprKind::PropVarInst(_)
        | PbesExprKind::True
        | PbesExprKind::False => {}
    },
}

define_traversal! {
    node: PresExpr,
    kind: PresExprKind,
    children: |recurse| {
        PresExprKind::RightConstantMultiply { expr, .. }
        | PresExprKind::LeftConstantMultiply { expr, .. }
        | PresExprKind::Bound { expr, .. } => {
            recurse(expr)?;
        }
        PresExprKind::Equal { body, .. } => {
            recurse(body)?;
        }
        PresExprKind::Condition { lhs, then, else_, .. } => {
            recurse(lhs)?;
            recurse(then)?;
            recurse(else_)?;
        }
        PresExprKind::Negation(inner) => {
            recurse(inner)?;
        }
        PresExprKind::Binary { lhs, rhs, .. } => {
            recurse(lhs)?;
            recurse(rhs)?;
        }
        PresExprKind::DataValExpr(_)
        | PresExprKind::PropVarInst(_)
        | PresExprKind::True
        | PresExprKind::False => {}
    },
}

#[cfg(test)]
mod tests {
    use std::convert::Infallible;
    use std::fmt::Display;
    use std::ops::ControlFlow;

    use merc_utilities::Step;

    use crate::ActFrm;
    use crate::ActFrmKind;
    use crate::ComplexSort;
    use crate::DataExpr;
    use crate::DataExprBinaryOp;
    use crate::DataExprKind;
    use crate::DataExprUnaryOp;
    use crate::MixedNode;
    use crate::ModalityOperator;
    use crate::PbesExpr;
    use crate::PbesExprKind;
    use crate::PresExpr;
    use crate::PresExprKind;
    use crate::ProcessExpr;
    use crate::ProcessExprKind;
    use crate::Recursion;
    use crate::RegFrm;
    use crate::RegFrmKind;
    use crate::SortExpression;
    use crate::SortExpressionKind;
    use crate::StateFrm;
    use crate::StateFrmKind;
    use crate::StateFrmUnaryOp;
    use crate::Traverse;
    use crate::UntypedDataSpecification;
    use crate::UntypedPbes;
    use crate::UntypedPres;
    use crate::UntypedProcessSpecification;
    use crate::UntypedStateFrmSpec;

    /// Parses a state formula, for example `mu X. [a]X`.
    fn state_formula(input: &str) -> StateFrm {
        UntypedStateFrmSpec::parse(input)
            .expect("the state formula should parse")
            .formula
    }

    /// Parses a regular formula by putting it inside a modality, for example `a . b*`.
    fn regular_formula(input: &str) -> RegFrm {
        match state_formula(&format!("[{input}]true")).into_node() {
            StateFrmKind::Modality { formula, .. } => formula,
            other => panic!("expected a modality, got {other:?}"),
        }
    }

    /// Parses an action formula, for example `a && b`.
    fn action_formula(input: &str) -> ActFrm {
        match regular_formula(input).into_node() {
            RegFrmKind::Action(act_frm) => act_frm,
            other => panic!("expected an action formula, got {other:?}"),
        }
    }

    #[test]
    fn test_visit_with_threads_the_context_from_parent_to_children() {
        let expr = sample();

        let mut depths = Vec::new();
        let result = expr.visit_with::<usize, (), Infallible, _>(0, |node, depth| {
            if let DataExprKind::Id(name) = &node.node {
                depths.push((name.clone(), depth));
            }
            Ok(ControlFlow::Continue(Step::Into(depth + 1)))
        });

        assert_eq!(result, Ok(None));
        assert_eq!(
            depths,
            [
                ("f".to_string(), 1),
                ("g".to_string(), 2),
                ("a".to_string(), 2),
                ("b".to_string(), 3),
                ("c".to_string(), 2)
            ]
        );
    }

    #[test]
    fn test_apply_with_breaks_and_keeps_what_was_rewritten() {
        let mut expr = app("f", vec![id("a"), id("b"), id("a")]);

        let found = expr.apply_with::<usize, &str, Infallible, _>(0, |node, depth| {
            Ok(match &node.node {
                DataExprKind::Id(name) if name == "a" => ControlFlow::Continue(Step::Replace(id(&format!("a{depth}")))),
                DataExprKind::Id(name) if name == "b" => ControlFlow::Break("stopped"),
                _ => ControlFlow::Continue(Step::Into(depth + 1)),
            })
        });

        assert_eq!(found, Ok(Some("stopped")));
        assert_eq!(expr.to_string(), "f(a1, b, a)");
    }

    #[test]
    fn test_visit_children_visits_the_subtrees_below_the_root_only() {
        let expr = sample();

        let mut visited = Vec::new();
        let outcome: Recursion<Infallible, Infallible> = expr.visit_children((), &mut |node, context| {
            visited.push(node.to_string());
            Ok(ControlFlow::Continue(Step::Into(context)))
        });

        assert!(matches!(outcome, ControlFlow::Continue(())));
        assert_eq!(visited, ["f", "g(a)", "g", "a", "((! b) && c)", "(! b)", "b", "c"]);
    }

    /// A realistic use of the scoped walk: a fixpoint variable is in scope in the body of its
    /// fixpoint only, so an inner fixpoint's variable is invisible to a sibling formula.
    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_visit_scoped_tracks_the_fixpoint_variables_in_scope() {
        let formula = state_formula("mu X. (mu Y. X) && Z");

        // The scoped state may borrow from the tree being walked.
        let mut state_vars: Vec<&str> = Vec::new();
        let mut scope_at_each_id: Vec<(&str, Vec<&str>)> = Vec::new();

        let result = formula.visit_scoped::<(), Vec<&str>, Infallible, Infallible, _, _>(
            (),
            &mut state_vars,
            |formula, context, state_vars| {
                if let StateFrmKind::FixedPoint { variable, .. } = &formula.node {
                    state_vars.push(variable.identifier.node.as_str());
                }
                if let StateFrmKind::Id(name, _) = &formula.node {
                    scope_at_each_id.push((name.node.as_str(), state_vars.clone()));
                }
                Ok(ControlFlow::Continue(Step::Into(context)))
            },
            |formula, _context, state_vars| {
                if let StateFrmKind::FixedPoint { .. } = &formula.node {
                    state_vars.pop();
                }
            },
        );

        assert_eq!(result, Ok(None));
        assert_eq!(scope_at_each_id, [("X", vec!["X", "Y"]), ("Z", vec!["X"])]);
        assert!(state_vars.is_empty());
    }

    #[test]
    fn test_visit_apply_and_transform_orders_on_a_data_expression() {
        check_orders(
            &sample(),
            &[
                "f(g(a), ((! b) && c))",
                "f",
                "g(a)",
                "g",
                "a",
                "((! b) && c)",
                "(! b)",
                "b",
                "c",
            ],
            &[
                "f",
                "g",
                "a",
                "g(a)",
                "b",
                "(! b)",
                "c",
                "((! b) && c)",
                "f(g(a), ((! b) && c))",
            ],
        );
    }

    #[test]
    fn test_visit_break_stops_at_once_and_returns_the_value() {
        let expr = sample();

        let mut visited = Vec::new();
        let found = expr.visit(|node| {
            visited.push(node.to_string());
            match &node.node {
                DataExprKind::Id(name) if name == "a" => ControlFlow::Break(name.clone()),
                _ => ControlFlow::Continue(()),
            }
        });

        assert_eq!(found.as_deref(), Some("a"));
        assert_eq!(visited, ["f(g(a), ((! b) && c))", "f", "g(a)", "g", "a"]);
    }

    #[test]
    fn test_visit_without_break_returns_none() {
        assert_eq!(sample().visit::<(), _>(|_| ControlFlow::Continue(())), None);
    }

    #[test]
    fn test_try_visit_stops_at_the_first_error() {
        let expr = sample();

        let mut visited = 0;
        let result: Result<Option<()>, String> = expr.try_visit(|node| {
            visited += 1;
            match &node.node {
                DataExprKind::Id(name) if name == "g" => Err(format!("error at {name}")),
                _ => Ok(ControlFlow::Continue(())),
            }
        });

        assert_eq!(result, Err("error at g".to_string()));
        assert_eq!(visited, 4);
    }

    #[test]
    fn test_visit_with_prune_skips_only_the_children_of_the_pruned_node() {
        let expr = sample();

        let mut visited = Vec::new();
        let result = expr.visit_with::<(), (), Infallible, _>((), |node, context| {
            visited.push(node.to_string());
            Ok(ControlFlow::Continue(match &node.node {
                DataExprKind::Application { function, .. } if function.to_string() == "g" => Step::Prune,
                _ => Step::Into(context),
            }))
        });

        assert_eq!(result, Ok(None));
        assert_eq!(
            visited,
            ["f(g(a), ((! b) && c))", "f", "g(a)", "((! b) && c)", "(! b)", "b", "c"]
        );
    }

    #[test]
    fn test_visit_with_reports_break_and_error() {
        let expr = sample();

        let found = expr.visit_with::<(), &str, Infallible, _>((), |node, _| {
            Ok(match &node.node {
                DataExprKind::Unary { .. } => ControlFlow::Break("unary"),
                _ => ControlFlow::Continue(Step::Into(())),
            })
        });
        assert_eq!(found, Ok(Some("unary")));

        let failed = expr.visit_with::<(), Infallible, &str, _>((), |node, _| match &node.node {
            DataExprKind::Binary { .. } => Err("binary"),
            _ => Ok(ControlFlow::Continue(Step::Into(()))),
        });
        assert_eq!(failed, Err("binary"));
    }

    #[test]
    fn test_apply_replaces_every_match_and_does_not_descend_into_a_replacement() {
        // The replacement of `a` contains `a` again, which must not be replaced a second time.
        let expr = app("f", vec![id("a"), and(id("a"), id("b"))]);

        let mut seen = Vec::new();
        let result = expr.apply::<Infallible, _>(|node| {
            seen.push(node.to_string());
            assert!(seen.len() < 100, "apply descends into the replacements");
            Ok(match &node.node {
                DataExprKind::Id(name) if name == "a" => Some(app("h", vec![id("a")])),
                _ => None,
            })
        });

        assert_eq!(
            result.expect("the callback cannot fail").to_string(),
            "f(h(a), (h(a) && b))"
        );
        assert_eq!(seen, ["f(a, (a && b))", "f", "a", "(a && b)", "a", "b"]);
    }

    #[test]
    fn test_apply_of_the_root_replaces_the_whole_tree() {
        let result = sample().apply::<Infallible, _>(|_| Ok(Some(id("z"))));
        assert_eq!(result, Ok(id("z")));
    }

    #[test]
    fn test_apply_mut_stops_at_the_first_error() {
        let mut expr = app("f", vec![id("a"), id("b"), id("c")]);

        let result = expr.apply_mut(|node| match &node.node {
            DataExprKind::Id(name) if name == "a" => Ok(Some(id("x"))),
            DataExprKind::Id(name) if name == "b" => Err("b"),
            DataExprKind::Id(name) if name == "c" => Ok(Some(id("y"))),
            _ => Ok(None),
        });

        assert_eq!(result, Err("b"));
        assert_eq!(expr.to_string(), "f(x, b, c)");
    }

    #[test]
    fn test_apply_with_prune_leaves_the_subtree_unchanged() {
        let mut expr = app("f", vec![app("g", vec![id("a")]), id("a")]);

        let result = expr.apply_with::<(), Infallible, Infallible, _>((), |node, context| {
            Ok(ControlFlow::Continue(match &node.node {
                DataExprKind::Application { function, .. } if function.to_string() == "g" => Step::Prune,
                DataExprKind::Id(name) if name == "a" => Step::Replace(id("z")),
                _ => Step::Into(context),
            }))
        });

        assert_eq!(result, Ok(None));
        assert_eq!(expr.to_string(), "f(g(a), z)");
    }

    #[test]
    fn test_apply_children_never_replaces_the_root() {
        let mut expr = app("f", vec![id("a"), id("b")]);

        let mut seen = Vec::new();
        let outcome: Recursion<Infallible, Infallible> = expr.apply_children((), &mut |node, context| {
            seen.push(node.to_string());
            Ok(ControlFlow::Continue(match &node.node {
                DataExprKind::Id(name) => Step::Replace(id(&name.to_uppercase())),
                _ => Step::Into(context),
            }))
        });

        assert!(matches!(outcome, ControlFlow::Continue(())));
        assert_eq!(seen, ["f", "a", "b"]);
        assert_eq!(expr.to_string(), "F(A, B)");

        let outcome: Recursion<Infallible, Infallible> =
            expr.apply_children((), &mut |_, _| Ok(ControlFlow::Continue(Step::Replace(id("z")))));
        assert!(matches!(outcome, ControlFlow::Continue(())));
        assert_eq!(expr.to_string(), "z(z, z)");
    }

    #[test]
    fn test_visit_scoped_exits_every_node_innermost_first_including_pruned_ones() {
        let expr = app("f", vec![app("g", vec![id("a")]), id("b")]);

        let mut events = Vec::new();
        let result = expr.visit_scoped::<usize, Vec<Event>, (), Infallible, _, _>(
            0,
            &mut events,
            |node, depth, events| {
                events.push(Event::Enter(node.to_string(), depth));
                Ok(ControlFlow::Continue(match &node.node {
                    DataExprKind::Application { function, .. } if function.to_string() == "g" => Step::Prune,
                    _ => Step::Into(depth + 1),
                }))
            },
            |node, depth, events| events.push(Event::Exit(node.to_string(), depth)),
        );

        assert_eq!(result, Ok(None));
        assert_eq!(
            events,
            [
                enter("f(g(a), b)", 0),
                enter("f", 1),
                exit("f", 1),
                enter("g(a)", 1),
                exit("g(a)", 1),
                enter("b", 1),
                exit("b", 1),
                exit("f(g(a), b)", 0),
            ]
        );
    }

    #[test]
    fn test_visit_scoped_unwinds_the_open_scopes_on_break_and_on_error() {
        let expr = app("f", vec![app("g", vec![id("a"), id("c")]), id("b")]);

        for fail in [false, true] {
            let mut events = Vec::new();
            let result = expr.visit_scoped::<usize, Vec<Event>, &str, &str, _, _>(
                0,
                &mut events,
                |node, depth, events| {
                    events.push(Event::Enter(node.to_string(), depth));
                    match &node.node {
                        DataExprKind::Id(name) if name == "a" && fail => Err("failed"),
                        DataExprKind::Id(name) if name == "a" => Ok(ControlFlow::Break("stopped")),
                        _ => Ok(ControlFlow::Continue(Step::Into(depth + 1))),
                    }
                },
                |node, depth, events| events.push(Event::Exit(node.to_string(), depth)),
            );

            assert_eq!(result, if fail { Err("failed") } else { Ok(Some("stopped")) });
            // The stopping node itself was never entered successfully, so it is not exited; `c` and
            // `b` were never entered at all.
            assert_eq!(
                events,
                [
                    enter("f(g(a, c), b)", 0),
                    enter("f", 1),
                    exit("f", 1),
                    enter("g(a, c)", 1),
                    enter("g", 2),
                    exit("g", 2),
                    enter("a", 2),
                    exit("g(a, c)", 1),
                    exit("f(g(a, c), b)", 0),
                ]
            );
        }
    }

    #[test]
    fn test_apply_scoped_rewrites_in_place_and_exits_innermost_first() {
        let mut expr = app("f", vec![app("g", vec![id("a")]), id("b")]);

        // `state` is the stack of open scopes; `exit` records which scope it closes.
        let mut state: (Vec<usize>, Vec<usize>) = (Vec::new(), Vec::new());
        let result = expr.apply_scoped::<usize, (Vec<usize>, Vec<usize>), (), Infallible, _, _>(
            0,
            &mut state,
            |node, depth, (open, _)| {
                open.push(depth);
                Ok(ControlFlow::Continue(match &mut node.node {
                    DataExprKind::Id(name) => {
                        *name = format!("{name}{depth}");
                        Step::Into(depth + 1)
                    }
                    DataExprKind::Application { function, .. } if function.to_string() == "g" => Step::Prune,
                    _ => Step::Into(depth + 1),
                }))
            },
            |depth, (open, closed)| {
                assert_eq!(open.pop(), Some(depth), "exit must close the innermost open scope");
                closed.push(depth);
            },
        );

        assert_eq!(result, Ok(None));
        assert_eq!(expr.to_string(), "f1(g(a), b1)");
        assert!(state.0.is_empty());
        assert_eq!(state.1, [1, 1, 1, 0]);
    }

    #[test]
    fn test_apply_scoped_unwinds_the_open_scopes_on_break_and_on_error() {
        for fail in [false, true] {
            let mut expr = app("f", vec![app("g", vec![id("a")]), id("b")]);

            let mut closed = Vec::new();
            let result = expr.apply_scoped::<usize, Vec<usize>, &str, &str, _, _>(
                0,
                &mut closed,
                |node, depth, _| match &node.node {
                    DataExprKind::Id(name) if name == "a" && fail => Err("failed"),
                    DataExprKind::Id(name) if name == "a" => Ok(ControlFlow::Break("stopped")),
                    _ => Ok(ControlFlow::Continue(Step::Into(depth + 1))),
                },
                |depth, closed| closed.push(depth),
            );

            assert_eq!(result, if fail { Err("failed") } else { Ok(Some("stopped")) });
            // `f` (depth 1) and `g` (depth 2) closed normally, then `g(a)` and the root are unwound.
            assert_eq!(closed, [1, 2, 1, 0]);
        }
    }

    #[test]
    fn test_transform_sees_rewritten_children_and_rewrites_the_root() {
        let mut expr = sample();

        let mut seen = Vec::new();
        expr.transform(|node| {
            seen.push(node.to_string());
            if let DataExprKind::Id(name) = &mut node.node {
                *name = name.to_uppercase();
            }
        });

        assert_eq!(expr.to_string(), "F(G(A), ((! B) && C))");
        assert_eq!(
            seen,
            [
                "f",
                "g",
                "a",
                "G(A)",
                "b",
                "(! B)",
                "c",
                "((! B) && C)",
                "F(G(A), ((! B) && C))"
            ]
        );
    }

    #[test]
    fn test_transform_children_rewrites_the_children_but_not_the_root() {
        let mut expr = app("f", vec![id("a"), not(id("b"))]);

        let mut seen = Vec::new();
        let result: Result<(), Infallible> = expr.transform_children(&mut |node| {
            seen.push(node.to_string());
            *node = id("z");
            Ok(())
        });

        assert_eq!(result, Ok(()));
        assert_eq!(seen, ["f", "a", "b", "(! z)"]);
        assert_eq!(expr.to_string(), "z(z, z)");
    }

    #[test]
    fn test_try_transform_stops_at_the_first_error() {
        let mut expr = app("f", vec![id("a"), id("b"), id("c")]);

        let mut seen = Vec::new();
        let result: Result<(), &str> = expr.try_transform(&mut |node| {
            seen.push(node.to_string());
            match &node.node {
                DataExprKind::Id(name) if name == "b" => Err("b"),
                _ => Ok(()),
            }
        });

        assert_eq!(result, Err("b"));
        assert_eq!(seen, ["f", "a", "b"]);
    }

    #[test]
    fn test_visit_mixed_crosses_into_regular_and_action_formulas_in_preorder() {
        let formula = modality();

        let mut visited = Vec::new();
        let result = formula.visit_mixed::<Infallible>(|node| {
            visited.push(describe(node));
            ControlFlow::Continue(())
        });

        assert_eq!(result, None);
        // The regular formula of a modality comes before its state formula operand.
        assert_eq!(
            visited,
            [
                "state [((!true) . (false)*)](! true)",
                "reg ((!true) . (false)*)",
                "reg (!true)",
                "act (!true)",
                "act true",
                "reg (false)*",
                "reg false",
                "act false",
                "state (! true)",
                "state true",
            ]
        );
    }

    #[test]
    fn test_try_visit_mixed_stops_at_break_and_error() {
        let formula = modality();

        let mut visited = 0;
        let found: Result<Option<String>, Infallible> = formula.try_visit_mixed(|node| {
            visited += 1;
            Ok(match node {
                MixedNode::ActFrm(act) => ControlFlow::Break(act.to_string()),
                _ => ControlFlow::Continue(()),
            })
        });
        assert_eq!(found, Ok(Some("(!true)".to_string())));
        assert_eq!(visited, 4);

        let failed: Result<Option<Infallible>, &str> = formula.try_visit_mixed(|node| match node {
            MixedNode::RegFrm(_) => Err("reg"),
            _ => Ok(ControlFlow::Continue(())),
        });
        assert_eq!(failed, Err("reg"));
    }

    #[test]
    fn test_deep_tree_visit_and_visit_with() {
        let expr = deep_negation(DEPTH);

        let mut count = 0;
        assert_eq!(
            expr.visit::<(), _>(|_| {
                count += 1;
                ControlFlow::Continue(())
            }),
            None
        );
        assert_eq!(count, DEPTH + 1);

        let leaf_depth = expr.visit_with::<usize, usize, Infallible, _>(0, |node, depth| {
            Ok(match &node.node {
                DataExprKind::Id(_) => ControlFlow::Break(depth),
                _ => ControlFlow::Continue(Step::Into(depth + 1)),
            })
        });
        assert_eq!(leaf_depth, Ok(Some(DEPTH)));

        let mut children = 0;
        let outcome: Recursion<Infallible, Infallible> = expr.visit_children((), &mut |_, context| {
            children += 1;
            Ok(ControlFlow::Continue(Step::Into(context)))
        });
        assert!(matches!(outcome, ControlFlow::Continue(())));
        assert_eq!(children, DEPTH);
    }

    #[test]
    fn test_deep_tree_visit_scoped_exits_innermost_first_also_after_break() {
        let expr = deep_negation(DEPTH);

        // Without stopping: every node is exited, deepest first.
        let mut exits = Vec::new();
        let result = expr.visit_scoped::<usize, Vec<usize>, (), Infallible, _, _>(
            0,
            &mut exits,
            |_, depth, _| Ok(ControlFlow::Continue(Step::Into(depth + 1))),
            |_, depth, exits| exits.push(depth),
        );
        assert_eq!(result, Ok(None));
        assert!(exits.iter().copied().eq((0..=DEPTH).rev()));

        // Stopping at the leaf: every enclosing node is still exited, deepest first.
        let mut exits = Vec::new();
        let result = expr.visit_scoped::<usize, Vec<usize>, (), Infallible, _, _>(
            0,
            &mut exits,
            |node, depth, _| {
                Ok(match &node.node {
                    DataExprKind::Id(_) => ControlFlow::Break(()),
                    _ => ControlFlow::Continue(Step::Into(depth + 1)),
                })
            },
            |_, depth, exits| exits.push(depth),
        );
        assert_eq!(result, Ok(Some(())));
        assert!(exits.iter().copied().eq((0..DEPTH).rev()));
    }

    #[test]
    fn test_deep_tree_apply_and_apply_scoped() {
        let mut expr = deep_negation(DEPTH);

        expr.apply_mut::<Infallible, _>(|node| {
            Ok(match &node.node {
                DataExprKind::Id(_) => Some(id("y")),
                _ => None,
            })
        })
        .expect("the callback cannot fail");

        let mut closed = 0;
        let result = expr.apply_scoped::<(), usize, (), Infallible, _, _>(
            (),
            &mut closed,
            |node, (), _| {
                if let DataExprKind::Id(name) = &mut node.node {
                    name.push('!');
                }
                Ok(ControlFlow::Continue(Step::Into(())))
            },
            |(), closed| *closed += 1,
        );
        assert_eq!(result, Ok(None));
        assert_eq!(closed, DEPTH + 1);

        let leaf = expr.visit(|node| match &node.node {
            DataExprKind::Id(name) => ControlFlow::Break(name.clone()),
            _ => ControlFlow::Continue(()),
        });
        assert_eq!(leaf.as_deref(), Some("y!"));
    }

    #[test]
    fn test_deep_tree_transform_is_bottom_up() {
        let mut expr = deep_negation(DEPTH);

        let mut ids = 0;
        let mut first = None;
        expr.transform(|node| {
            if first.is_none() {
                first = Some(matches!(node.node, DataExprKind::Id(_)));
            }
            if let DataExprKind::Id(name) = &mut node.node {
                ids += 1;
                *name = "y".to_string();
            }
        });
        assert_eq!(first, Some(true), "the leaf is transformed first");
        assert_eq!(ids, 1);

        let mut children = 0;
        let result: Result<(), Infallible> = expr.transform_children(&mut |_| {
            children += 1;
            Ok(())
        });
        assert_eq!(result, Ok(()));
        assert_eq!(children, DEPTH);

        let leaf = expr.visit(|node| match &node.node {
            DataExprKind::Id(name) => ControlFlow::Break(name.clone()),
            _ => ControlFlow::Continue(()),
        });
        assert_eq!(leaf.as_deref(), Some("y"));
    }

    #[test]
    fn test_deep_trees_of_every_node_type() {
        check_deep(
            SortExpression::from(SortExpressionKind::Reference("S".to_string())),
            |sort| SortExpressionKind::Complex(ComplexSort::List, Box::new(sort)).into(),
            DEPTH,
            0,
        );
        check_deep(id("x"), not, DEPTH, 0);
        check_deep(
            ProcessExpr::from(ProcessExprKind::Tau),
            |process| {
                ProcessExprKind::Sum {
                    variables: Vec::new(),
                    operand: Box::new(process),
                }
                .into()
            },
            DEPTH,
            0,
        );
        check_deep(
            StateFrm::from(StateFrmKind::True),
            |formula| {
                StateFrmKind::Unary {
                    op: StateFrmUnaryOp::Negation,
                    expr: Box::new(formula),
                }
                .into()
            },
            DEPTH,
            0,
        );
        check_deep(
            RegFrm::from(RegFrmKind::Action(ActFrmKind::True.into())),
            |formula| RegFrmKind::Iteration(Box::new(formula)).into(),
            DEPTH,
            1,
        );
        check_deep(
            ActFrm::from(ActFrmKind::True),
            |formula| ActFrmKind::Negation(Box::new(formula)).into(),
            DEPTH,
            0,
        );
        check_deep(
            PbesExpr::from(PbesExprKind::True),
            |expr| PbesExprKind::Negation(Box::new(expr)).into(),
            DEPTH,
            0,
        );
        check_deep(
            PresExpr::from(PresExprKind::True),
            |expr| PresExprKind::Negation(Box::new(expr)).into(),
            DEPTH,
            0,
        );
    }

    #[test]
    fn test_deep_modalities_are_crossed_by_visit_mixed() {
        let mut formula = StateFrm::from(StateFrmKind::True);
        for _ in 0..DEPTH {
            formula = StateFrmKind::Modality {
                operator: ModalityOperator::Diamond,
                formula: RegFrmKind::Action(ActFrmKind::True.into()).into(),
                expr: Box::new(formula),
            }
            .into();
        }

        let mut actions = 0;
        formula.visit_mixed::<Infallible>(|node| {
            if let MixedNode::ActFrm(_) = node {
                actions += 1;
            }
            ControlFlow::Continue(())
        });
        assert_eq!(actions, DEPTH);
    }

    #[test]
    fn test_wide_tree_children_are_visited_in_order() {
        let names: Vec<String> = (0..WIDTH).map(|i| format!("x{i}")).collect();
        let expr = app("f", names.iter().map(|name| id(name)).collect());

        let mut visited = Vec::new();
        expr.visit::<(), _>(|node| {
            if let DataExprKind::Id(name) = &node.node {
                visited.push(name.clone());
            }
            ControlFlow::Continue(())
        });
        assert_eq!(visited[0], "f");
        assert_eq!(visited[1..], names[..]);

        let mut transformed = Vec::new();
        let mut expr = expr;
        expr.transform(|node| {
            if let DataExprKind::Id(name) = &mut node.node {
                transformed.push(name.clone());
                name.push('\'');
            }
        });
        assert_eq!(transformed, visited);

        let DataExprKind::Application { arguments, .. } = &expr.node else {
            panic!("the root is still an application");
        };
        assert!(
            arguments
                .iter()
                .zip(&names)
                .all(|(argument, name)| argument.to_string() == format!("{name}'"))
        );
    }

    #[test]
    fn test_repeated_subtrees_are_each_visited_and_rewritten() {
        // Syntax trees own their children, so equal subtrees are distinct occurrences.
        let shared = and(id("a"), not(id("a")));
        let expr = app("f", vec![shared.clone(), shared.clone(), shared]);

        let mut occurrences = 0;
        expr.visit::<(), _>(|node| {
            if matches!(&node.node, DataExprKind::Id(name) if name == "a") {
                occurrences += 1;
            }
            ControlFlow::Continue(())
        });
        assert_eq!(occurrences, 6);

        let result = expr
            .apply::<Infallible, _>(|node| {
                Ok(match &node.node {
                    DataExprKind::Unary { .. } => Some(id("n")),
                    _ => None,
                })
            })
            .expect("the callback cannot fail");
        assert_eq!(result.to_string(), "f((a && n), (a && n), (a && n))");
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_orders_on_a_parsed_sort_expression() {
        let sort = UntypedDataSpecification::parse("sort S = A # List(B) -> struct c(x: C, y: D) | d(E);")
            .expect("the sort expression should parse")
            .sort_declarations
            .remove(0)
            .expr
            .expect("the declaration is an alias");

        check_orders(
            &sort,
            &[
                "((A # List(B)) -> struct c(x : C, y : D) | d(E))",
                "(A # List(B))",
                "A",
                "List(B)",
                "B",
                "struct c(x : C, y : D) | d(E)",
                "C",
                "D",
                "E",
            ],
            &[
                "A",
                "B",
                "List(B)",
                "(A # List(B))",
                "C",
                "D",
                "E",
                "struct c(x : C, y : D) | d(E)",
                "((A # List(B)) -> struct c(x : C, y : D) | d(E))",
            ],
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_orders_on_a_parsed_data_expression() {
        let expr = DataExpr::parse(
            "f([a], {b}, {c: 1}, { x: Nat | p }, lambda y: Nat . -q, g[h -> i], j whr k = l end, forall z: Nat . m)",
        )
        .expect("the data expression should parse");

        check_orders(
            &expr,
            &[
                "f([a], { b }, { c: 1 }, { x: Nat | p }, (lambda y: Nat . (- q)), g[h -> i], (j whr k = l end), (forall z: Nat . m))",
                "f",
                "[a]",
                "a",
                "{ b }",
                "b",
                "{ c: 1 }",
                "c",
                "1",
                "{ x: Nat | p }",
                "p",
                "(lambda y: Nat . (- q))",
                "(- q)",
                "q",
                "g[h -> i]",
                "g",
                "h",
                "i",
                "(j whr k = l end)",
                "j",
                "l",
                "(forall z: Nat . m)",
                "m",
            ],
            &[
                "f",
                "a",
                "[a]",
                "b",
                "{ b }",
                "c",
                "1",
                "{ c: 1 }",
                "p",
                "{ x: Nat | p }",
                "q",
                "(- q)",
                "(lambda y: Nat . (- q))",
                "g",
                "h",
                "i",
                "g[h -> i]",
                "j",
                "l",
                "(j whr k = l end)",
                "m",
                "(forall z: Nat . m)",
                "f([a], { b }, { c: 1 }, { x: Nat | p }, (lambda y: Nat . (- q)), g[h -> i], (j whr k = l end), (forall z: Nat . m))",
            ],
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_orders_on_a_parsed_process_expression() {
        let text = "act a, b, c; \
            init sum n: Nat . \
              (b -> a <> c) . hide({a}, allow({b}, block({c}, rename({a -> b}, comm({a | b -> c}, a @ 1))))) \
              || dist x: Bool[1/2] . tau + delta;";
        let spec = UntypedProcessSpecification::parse(text).expect("the process specification should parse");

        check_orders(
            &spec.init.expect("the specification has an init"),
            &[
                "((sum n: Nat . (((b -> (a) <> (c)) . hide({a}, allow({b}, block({c}, rename({a -> b}, comm({a|b -> c}, ((a)@(1)))))))) || (dist x: Bool [(1 / 2)] . tau))) + delta)",
                "(sum n: Nat . (((b -> (a) <> (c)) . hide({a}, allow({b}, block({c}, rename({a -> b}, comm({a|b -> c}, ((a)@(1)))))))) || (dist x: Bool [(1 / 2)] . tau)))",
                "(((b -> (a) <> (c)) . hide({a}, allow({b}, block({c}, rename({a -> b}, comm({a|b -> c}, ((a)@(1)))))))) || (dist x: Bool [(1 / 2)] . tau))",
                "((b -> (a) <> (c)) . hide({a}, allow({b}, block({c}, rename({a -> b}, comm({a|b -> c}, ((a)@(1))))))))",
                "(b -> (a) <> (c))",
                "a",
                "c",
                "hide({a}, allow({b}, block({c}, rename({a -> b}, comm({a|b -> c}, ((a)@(1)))))))",
                "allow({b}, block({c}, rename({a -> b}, comm({a|b -> c}, ((a)@(1))))))",
                "block({c}, rename({a -> b}, comm({a|b -> c}, ((a)@(1)))))",
                "rename({a -> b}, comm({a|b -> c}, ((a)@(1))))",
                "comm({a|b -> c}, ((a)@(1)))",
                "((a)@(1))",
                "a",
                "(dist x: Bool [(1 / 2)] . tau)",
                "tau",
                "delta",
            ],
            &[
                "a",
                "c",
                "(b -> (a) <> (c))",
                "a",
                "((a)@(1))",
                "comm({a|b -> c}, ((a)@(1)))",
                "rename({a -> b}, comm({a|b -> c}, ((a)@(1))))",
                "block({c}, rename({a -> b}, comm({a|b -> c}, ((a)@(1)))))",
                "allow({b}, block({c}, rename({a -> b}, comm({a|b -> c}, ((a)@(1))))))",
                "hide({a}, allow({b}, block({c}, rename({a -> b}, comm({a|b -> c}, ((a)@(1)))))))",
                "((b -> (a) <> (c)) . hide({a}, allow({b}, block({c}, rename({a -> b}, comm({a|b -> c}, ((a)@(1))))))))",
                "tau",
                "(dist x: Bool [(1 / 2)] . tau)",
                "(((b -> (a) <> (c)) . hide({a}, allow({b}, block({c}, rename({a -> b}, comm({a|b -> c}, ((a)@(1)))))))) || (dist x: Bool [(1 / 2)] . tau))",
                "(sum n: Nat . (((b -> (a) <> (c)) . hide({a}, allow({b}, block({c}, rename({a -> b}, comm({a|b -> c}, ((a)@(1)))))))) || (dist x: Bool [(1 / 2)] . tau)))",
                "delta",
                "((sum n: Nat . (((b -> (a) <> (c)) . hide({a}, allow({b}, block({c}, rename({a -> b}, comm({a|b -> c}, ((a)@(1)))))))) || (dist x: Bool [(1 / 2)] . tau))) + delta)",
            ],
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_orders_on_a_parsed_state_formula() {
        let formula = state_formula("mu X. [a]X && (forall n: Nat . !delay => sup m: Nat . val(m) * X)");

        check_orders(
            &formula,
            &[
                "(mu X . ([a]X && (forall n: Nat . ((! delay) => (sup m: Nat . (val(m) * X))))))",
                "([a]X && (forall n: Nat . ((! delay) => (sup m: Nat . (val(m) * X)))))",
                "[a]X",
                "X",
                "(forall n: Nat . ((! delay) => (sup m: Nat . (val(m) * X))))",
                "((! delay) => (sup m: Nat . (val(m) * X)))",
                "(! delay)",
                "delay",
                "(sup m: Nat . (val(m) * X))",
                "(val(m) * X)",
                "X",
            ],
            &[
                "X",
                "[a]X",
                "delay",
                "(! delay)",
                "X",
                "(val(m) * X)",
                "(sup m: Nat . (val(m) * X))",
                "((! delay) => (sup m: Nat . (val(m) * X)))",
                "(forall n: Nat . ((! delay) => (sup m: Nat . (val(m) * X))))",
                "([a]X && (forall n: Nat . ((! delay) => (sup m: Nat . (val(m) * X)))))",
                "(mu X . ([a]X && (forall n: Nat . ((! delay) => (sup m: Nat . (val(m) * X))))))",
            ],
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_orders_on_a_state_formula_multiplied_on_the_right() {
        check_orders(
            &state_formula("X * val(2)"),
            &["(X * val(2))", "X"],
            &["X", "(X * val(2))"],
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_orders_on_a_parsed_regular_formula() {
        check_orders(
            &regular_formula("a . (b* + c+)"),
            &["(a . ((b)* + (c)+))", "a", "((b)* + (c)+)", "(b)*", "b", "(c)+", "c"],
            &["a", "b", "(b)*", "c", "(c)+", "((b)* + (c)+)", "(a . ((b)* + (c)+))"],
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_orders_on_a_parsed_action_formula() {
        check_orders(
            &action_formula("a && (!b || exists n: Nat . c(n) @ 1) => true"),
            &[
                "((a && ((!b) || (exists n: Nat . ((c(n))@(1))))) => true)",
                "(a && ((!b) || (exists n: Nat . ((c(n))@(1)))))",
                "a",
                "((!b) || (exists n: Nat . ((c(n))@(1))))",
                "(!b)",
                "b",
                "(exists n: Nat . ((c(n))@(1)))",
                "((c(n))@(1))",
                "c(n)",
                "true",
            ],
            &[
                "a",
                "b",
                "(!b)",
                "c(n)",
                "((c(n))@(1))",
                "(exists n: Nat . ((c(n))@(1)))",
                "((!b) || (exists n: Nat . ((c(n))@(1))))",
                "(a && ((!b) || (exists n: Nat . ((c(n))@(1)))))",
                "true",
                "((a && ((!b) || (exists n: Nat . ((c(n))@(1))))) => true)",
            ],
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_orders_on_a_parsed_pbes_expression() {
        let pbes = UntypedPbes::parse("pbes mu X = forall n: Nat . (val(n < 3) => !X) && true; init X;")
            .expect("the PBES should parse");

        check_orders(
            &pbes.equations[0].formula,
            &[
                "(forall n: Nat . ((val((n < 3)) => (! X)) && true))",
                "((val((n < 3)) => (! X)) && true)",
                "(val((n < 3)) => (! X))",
                "val((n < 3))",
                "(! X)",
                "X",
                "true",
            ],
            &[
                "val((n < 3))",
                "X",
                "(! X)",
                "(val((n < 3)) => (! X))",
                "true",
                "((val((n < 3)) => (! X)) && true)",
                "(forall n: Nat . ((val((n < 3)) => (! X)) && true))",
            ],
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_orders_on_a_parsed_pres_expression() {
        let pres = UntypedPres::parse(
            "pres mu X = sup n: Nat . (val(2) * X + condsm(X, -X, eqinf(X * val(3)))) && true; init X;",
        )
        .expect("the PRES should parse");

        check_orders(
            &pres.equations[0].formula,
            &[
                "(sup n: Nat . (((val(2) * X) + condsm(X, (- X), eqinf((X * val(3))))) && true))",
                "(((val(2) * X) + condsm(X, (- X), eqinf((X * val(3))))) && true)",
                "((val(2) * X) + condsm(X, (- X), eqinf((X * val(3)))))",
                "(val(2) * X)",
                "X",
                "condsm(X, (- X), eqinf((X * val(3))))",
                "X",
                "(- X)",
                "X",
                "eqinf((X * val(3)))",
                "(X * val(3))",
                "X",
                "true",
            ],
            &[
                "X",
                "(val(2) * X)",
                "X",
                "X",
                "(- X)",
                "X",
                "(X * val(3))",
                "eqinf((X * val(3)))",
                "condsm(X, (- X), eqinf((X * val(3))))",
                "((val(2) * X) + condsm(X, (- X), eqinf((X * val(3)))))",
                "true",
                "(((val(2) * X) + condsm(X, (- X), eqinf((X * val(3))))) && true)",
                "(sup n: Nat . (((val(2) * X) + condsm(X, (- X), eqinf((X * val(3))))) && true))",
            ],
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_visit_mixed_on_a_parsed_modality() {
        let formula = state_formula("[a . b*]X");

        let mut visited = Vec::new();
        formula.visit_mixed::<Infallible>(|node| {
            visited.push(describe(node));
            ControlFlow::Continue(())
        });

        // The modality's own operand `X` is only reached after its whole regular formula.
        assert_eq!(
            visited,
            [
                "state [(a . (b)*)]X",
                "reg (a . (b)*)",
                "reg a",
                "act a",
                "reg (b)*",
                "reg b",
                "act b",
                "state X",
            ]
        );
    }

    /// Depth of the deep-tree tests: deep enough to overflow the default 2 MiB test thread stack under
    /// native recursion, reduced under miri, which is far slower.
    const DEPTH: usize = if cfg!(miri) { 200 } else { 100_000 };

    /// Number of children of the wide-tree tests.
    const WIDTH: usize = if cfg!(miri) { 50 } else { 10_000 };

    fn id(name: &str) -> DataExpr {
        DataExprKind::Id(name.to_string()).into()
    }

    fn app(function: &str, arguments: Vec<DataExpr>) -> DataExpr {
        DataExprKind::Application {
            function: Box::new(id(function)),
            arguments,
        }
        .into()
    }

    fn not(expr: DataExpr) -> DataExpr {
        DataExprKind::Unary {
            op: DataExprUnaryOp::Negation,
            expr: Box::new(expr),
        }
        .into()
    }

    fn and(lhs: DataExpr, rhs: DataExpr) -> DataExpr {
        DataExprKind::Binary {
            op: DataExprBinaryOp::Conj,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
        .into()
    }

    /// `f(g(a), (! b) && c)`, printed as `f(g(a), ((! b) && c))`.
    fn sample() -> DataExpr {
        app("f", vec![app("g", vec![id("a")]), and(not(id("b")), id("c"))])
    }

    /// `!!...!x` with `depth` negations.
    fn deep_negation(depth: usize) -> DataExpr {
        let mut expr = id("x");
        for _ in 0..depth {
            expr = not(expr);
        }
        expr
    }

    /// The pre-order of `node` according to [Traverse::visit], each node printed.
    fn visit_order<N: Traverse + Display>(node: &N) -> Vec<String> {
        let mut order = Vec::new();
        node.visit::<(), _>(|node| {
            order.push(node.to_string());
            ControlFlow::Continue(())
        });
        order
    }

    /// The pre-order of `node` according to [Traverse::apply], which walks the mutable children.
    /// Without replacements, `apply` must return the tree unchanged.
    fn apply_order<N: Traverse + Display + Clone + PartialEq + std::fmt::Debug>(node: &N) -> Vec<String> {
        let mut order = Vec::new();
        let result = node.clone().apply::<Infallible, _>(|node| {
            order.push(node.to_string());
            Ok(None)
        });
        assert_eq!(result.as_ref(), Ok(node));
        order
    }

    /// The post-order of `node` according to [Traverse::transform].
    fn transform_order<N: Traverse + Display + Clone + Default>(node: &N) -> Vec<String> {
        let mut order = Vec::new();
        let mut node = node.clone();
        node.transform(|node| order.push(node.to_string()));
        order
    }

    /// Checks the pre-order of [Traverse::visit] and [Traverse::apply] and the post-order of
    /// [Traverse::transform] of `node`, and that without rewriting all three leave the tree unchanged.
    #[track_caller]
    fn check_orders<N>(node: &N, preorder: &[&str], postorder: &[&str])
    where
        N: Traverse + Display + Clone + Default + PartialEq + std::fmt::Debug,
    {
        assert_eq!(visit_order(node), preorder, "visit order");
        assert_eq!(apply_order(node), preorder, "apply order");
        assert_eq!(transform_order(node), postorder, "transform order");

        let mut transformed = node.clone();
        transformed.transform(|_| {});
        assert_eq!(&transformed, node, "a no-op transform must reassemble the same tree");
    }

    /// An event of a scoped walk: `enter`/`exit` of a printed node with its context.
    #[derive(Debug, PartialEq)]
    enum Event {
        Enter(String, usize),
        Exit(String, usize),
    }

    fn enter(node: &str, context: usize) -> Event {
        Event::Enter(node.to_string(), context)
    }

    fn exit(node: &str, context: usize) -> Event {
        Event::Exit(node.to_string(), context)
    }

    /// Prints a [MixedNode] with the name of its node type.
    fn describe(node: MixedNode<'_>) -> String {
        match node {
            MixedNode::SortExpression(node) => format!("sort {node}"),
            MixedNode::DataExpr(node) => format!("data {node}"),
            MixedNode::ProcessExpr(node) => format!("process {node}"),
            MixedNode::StateFrm(node) => format!("state {node}"),
            MixedNode::RegFrm(node) => format!("reg {node}"),
            MixedNode::ActFrm(node) => format!("act {node}"),
            MixedNode::PbesExpr(node) => format!("pbes {node}"),
            MixedNode::PresExpr(node) => format!("pres {node}"),
        }
    }

    /// `[!true . false*](! true)`, built without the parser.
    fn modality() -> StateFrm {
        let regular: RegFrm = RegFrmKind::Sequence {
            lhs: Box::new(RegFrmKind::Action(ActFrmKind::Negation(Box::new(ActFrmKind::True.into())).into()).into()),
            rhs: Box::new(RegFrmKind::Iteration(Box::new(RegFrmKind::Action(ActFrmKind::False.into()).into())).into()),
        }
        .into();
        StateFrmKind::Modality {
            operator: ModalityOperator::Box,
            formula: regular,
            expr: Box::new(
                StateFrmKind::Unary {
                    op: StateFrmUnaryOp::Negation,
                    expr: Box::new(StateFrmKind::True.into()),
                }
                .into(),
            ),
        }
        .into()
    }

    /// Builds a chain of `depth` nodes on top of `leaf`, visits and transforms it, and drops it.
    /// `other_type_nodes` counts the nodes of another type that only [Traverse::visit_mixed] reaches.
    #[track_caller]
    fn check_deep<N: Traverse + Default>(leaf: N, wrap: impl Fn(N) -> N, depth: usize, other_type_nodes: usize) {
        let mut node = leaf;
        for _ in 0..depth {
            node = wrap(node);
        }

        let mut count = 0;
        node.visit::<(), _>(|_| {
            count += 1;
            ControlFlow::Continue(())
        });
        assert_eq!(count, depth + 1, "visit");

        let mut count = 0;
        node.transform(|_| count += 1);
        assert_eq!(count, depth + 1, "transform");

        let mut count = 0;
        let result = node.visit_mixed::<Infallible>(|_| {
            count += 1;
            ControlFlow::Continue(())
        });
        assert!(result.is_none());
        assert_eq!(count, depth + 1 + other_type_nodes, "visit_mixed");
    }
}
