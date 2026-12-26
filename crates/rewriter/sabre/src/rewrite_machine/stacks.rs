use merc_aterm::ATermList;
use merc_aterm::ATermRef;
use merc_aterm::ProtectedWriteGuard;
use merc_data::DataAbstractionRef;
use merc_data::DataExpression;
use merc_data::DataExpressionRef;
use merc_data::DataFunctionSymbolRef;
use merc_data::DataVariable;
use merc_data::DataVariableRef;

use super::Config;
use super::Evaluate;
use super::Scheduler;
use crate::higher_order::Bindings;
use crate::higher_order::LambdaFrame;
use crate::strategies::TermStackId;
use crate::subject::subterm;
use crate::utilities::DataPosition;

/// The two stacks of the rewriting machine, while the guards on them are held.
///
/// What is done to the terms happens immediately. What is scheduled happens after the current
/// step, the last one scheduled first: to rewrite `a` and then `b`, schedule `b` first.
///
/// A slot is an index in the terms, and can be empty for an argument that is filled in later.
pub(crate) struct Stacks<'c, 't, S: Scheduler> {
    pub(super) configs: &'c mut ProtectedWriteGuard<'c, 'static, Vec<Config<'c, S>>>,
    pub(super) terms: &'t mut ProtectedWriteGuard<'t, 'static, Vec<Option<DataExpressionRef<'t>>>>,
}

impl<S: Scheduler> Stacks<'_, '_, S> {
    /// Schedules pushing the normal form of `term`, whose free variables stand for what `bindings`
    /// says.
    pub fn schedule_rewrite(&mut self, term: &DataExpressionRef<'_>, bindings: Bindings) {
        // SAFETY: term is pushed into the container on the next line.
        let term = unsafe { self.configs.protect(term) };
        self.configs.push(Config::Rewrite {
            term: term.into(),
            bindings,
        });
    }

    /// Schedules pushing the normal form of the term in `slot`, which is left empty.
    pub fn schedule_rewrite_slot(&mut self, slot: usize, bindings: Bindings) {
        let term = self.terms[slot].take().expect("the slot holds a term");
        self.schedule_rewrite(&term, bindings);
    }

    /// Schedules applying the term that is then on top to the `arity` terms below it, see
    /// [apply_value](crate::higher_order::apply_value).
    pub fn schedule_apply_value(&mut self, arity: usize) {
        self.configs.push(Config::ApplyValue { arity });
    }

    /// Schedules replacing the terms from slot `base` on by the normal form of the body of
    /// `lambda`, whose variables stand for these terms.
    pub fn schedule_body(&mut self, lambda: &DataAbstractionRef<'_>, base: usize) {
        let frame = LambdaFrame::new(self.configs.len());
        // SAFETY: lambda is pushed into the container on the next line.
        let protected = unsafe { self.configs.protect(lambda) };
        self.configs.push(Config::Body {
            lambda: protected.into(),
            base,
        });
        self.schedule_rewrite(&lambda.body(), Bindings::Lambda(frame));
    }

    /// Returns the variables of the lambda of `frame`, and the slot of its first argument.
    pub fn lambda_variables(&self, frame: LambdaFrame) -> (ATermList<DataVariable>, usize) {
        match &self.configs[frame.index()] {
            Config::Body { lambda, base } => (lambda.variables(), *base),
            _ => unreachable!("the lambda of a frame is on the stack while its body is rewritten"),
        }
    }

    /// Pushes what `variable` stands for in `frame`: an argument of the lambda if it is one of its
    /// variables, and the variable itself otherwise.
    pub fn push_variable(&mut self, frame: LambdaFrame, variable: &DataVariableRef<'_>) {
        let (variables, base) = self.lambda_variables(frame);
        match variables.iter().position(|bound| bound.copy() == *variable) {
            Some(index) => {
                // SAFETY: the value is pushed into the container on the next line.
                let value = unsafe { self.terms.protect(&self.argument(base + index)) };
                self.terms.push(Some(value.into()));
            }
            None => self.push(&DataExpressionRef::from(ATermRef::from(variable.copy()))),
        }
    }

    /// Schedules replacing the `arity` terms that are then on top by the normal form of `symbol`
    /// applied to them.
    pub fn schedule_construct(&mut self, symbol: &DataFunctionSymbolRef<'_>, arity: usize) {
        // SAFETY: symbol is pushed into the container on the next line.
        let symbol = unsafe { self.configs.protect(symbol) };
        self.configs.push(Config::Construct {
            symbol: symbol.into(),
            arity,
        });
    }

    /// Schedules replacing the terms from slot `base` on by the value of `term_stack` in `scope`.
    pub fn schedule_evaluate(&mut self, term_stack: TermStackId, base: usize, scope: S::Scope) {
        self.configs
            .push(Config::Evaluate(Evaluate::new(term_stack, base, scope)));
    }

    /// Schedules [Scheduler::resume] with `continuation`.
    pub fn schedule_resume(&mut self, continuation: S::Continuation) {
        self.configs.push(Config::Resume(continuation));
    }

    /// Returns the slot that the next term is pushed to.
    pub fn len(&self) -> usize {
        self.terms.len()
    }

    /// Returns the term in `slot`, which must not be empty.
    pub fn argument(&self, slot: usize) -> DataExpressionRef<'_> {
        self.terms[slot].as_ref().expect("the slot holds a term").copy()
    }

    /// Pushes `value`.
    pub fn push(&mut self, value: &DataExpressionRef<'_>) {
        // SAFETY: value is pushed into the container on the next line.
        let value = unsafe { self.terms.protect(value) };
        self.terms.push(Some(value.into()));
    }

    /// Takes the term on top off the stack.
    pub fn pop(&mut self) -> DataExpression {
        self.terms
            .pop()
            .expect("there is a term on the stack")
            .expect("the slot on top holds a term")
            .protect()
    }

    /// Inserts `values` before the term in slot `base`.
    pub fn insert(&mut self, base: usize, values: &[DataExpression]) {
        for value in values {
            self.push(&value.copy());
        }
        self.terms[base..].rotate_right(values.len());
    }

    /// Pushes an empty slot.
    pub fn push_empty(&mut self) {
        self.terms.push(None);
    }

    /// Pushes the subterm at `position` of the arguments from slot `base` on.
    pub fn push_argument(&mut self, base: usize, position: &DataPosition) {
        // SAFETY: the value is pushed into the container on the next line.
        let value = unsafe { self.terms.protect(&subterm(&self.terms[base..], position)) };
        self.terms.push(Some(value.into()));
    }

    /// Moves the term on top to `slot`.
    pub fn move_top_to(&mut self, slot: usize) {
        let value = self.terms.pop().expect("there is a term to move");
        self.terms[slot] = value;
    }

    /// Replaces the slots from `base` on by the term on top.
    pub(super) fn keep_top_from(&mut self, base: usize) {
        let value = self.terms.pop().expect("there is a term to keep");
        debug_assert!(value.is_some(), "the slot on top holds a term");
        self.terms.truncate(base);
        self.terms.push(value);
    }

    /// Removes the slots from `base` on.
    pub fn truncate(&mut self, base: usize) {
        self.terms.truncate(base);
    }

    /// Returns the `arity` slots from `base` on.
    pub fn arguments(&self, base: usize, arity: usize) -> &[Option<DataExpressionRef<'_>>] {
        &self.terms[base..base + arity]
    }

    /// Returns the `arity` terms from slot `base` on, protected.
    pub(super) fn protect_arguments(&self, base: usize, arity: usize) -> Vec<DataExpression> {
        self.arguments(base, arity)
            .iter()
            .flatten()
            .map(|value| value.protect())
            .collect()
    }

    /// Replaces the slots from `base` on by `value`.
    pub fn replace_from(&mut self, base: usize, value: &DataExpressionRef<'_>) {
        // SAFETY: value is pushed into the container below, before the guard is dropped.
        let value = unsafe { self.terms.protect(value) };
        self.terms.truncate(base);
        self.terms.push(Some(value.into()));
    }

    /// Checks in debug builds that what this step protected is on the stacks, see
    /// [ProtectedWriteGuard::checkpoint].
    pub(super) fn checkpoint(&self) {
        self.configs.checkpoint();
        self.terms.checkpoint();
    }
}
