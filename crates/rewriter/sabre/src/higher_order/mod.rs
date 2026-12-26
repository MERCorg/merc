//! Rewriting applications whose head is not a function symbol, such as `(lambda x . x + 1)(2)`,
//! `f(2)` for a variable `f`, and the function update `f[0 -> 2](0)`.
//!
//! The rest of the rewriting machine is first order. This module is what it needs besides that:
//!
//! - [HigherOrder] turns the rules into rules that a first-order matcher can use.
//! - `apply_value` applies a head to its arguments, once both are normal forms, for the rewriting
//!   machine. The naive, Sabre and compiling rewriters use [apply_normal_forms] and [rewrite_value],
//!   which work on terms instead of on the stacks of the machine.
//! - `Bindings` says what the free variables of a term stand for, such as the variables of a lambda
//!   that is being applied.
//!
//! # Applying a lambda
//!
//! The normal form of `(lambda x . b)(v)` is that of `b` with `v` for `x`, but that term is never
//! built: `b` is rewritten while `v` stays on the stack, where `x` is looked up. The value of a
//! variable is a normal form, which takes its place without being rewritten.
//!
//! A variable can only be captured by a binder in `b`, and such a binder is rewritten as any other
//! one, which renames its variables when a value contains them.
//!
//! # Where clauses
//!
//! The normal form of `b whr x = e end` is that of `b` with the normal form of `e` for `x`. A where
//! clause is therefore a lambda that is applied on the spot, except that its body is only rewritten
//! once, when the value of `x` is known. For example, `f(x) whr x = 0 end` terminates for a recursive
//! `f` that only stops at `0`.
//!
//! The substitution that the input term is rewritten under has already been applied to the lambda
//! and to its arguments, so it is not consulted for the variables of `b`. For example, rewriting
//! `f(y)` under `f := lambda z . g(z, y)` and `y := a` gives `g(a, y)`: the `y` in the image of `f`
//! is not the `y` of the input term.

mod apply;
mod bindings;
mod rules;
mod value;

pub(crate) use apply::*;
pub(crate) use bindings::*;
pub use rules::*;
pub use value::*;

pub use crate::binder::BinderRewriter;
