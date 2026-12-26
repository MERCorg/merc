use std::cell::OnceCell;

use merc_aterm::Term;
use merc_data::BinderType;
use merc_data::DataAbstraction;
use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::DataExpressionKind;
use merc_data::DataExpressionRef;
use merc_data::DataFunctionSymbol;
use merc_data::DataVariable;
use merc_data::is_data_function_symbol;
use merc_utilities::debug_trace;

use super::Config;
use super::Evaluate;
use super::InnermostStack;
use super::Resumed;
use super::Scheduler;
use super::Stacks;

use crate::Enumerator;
use crate::RewriteMetrics;
use crate::Rewriter;
use crate::binder::BinderRewriter;
use crate::binder::BinderState;
use crate::binder::rewrite_scope;
use crate::higher_order::Bindings;
use crate::higher_order::Curried;
use crate::higher_order::HigherOrder;
use crate::higher_order::apply_value;
use crate::matching::condition_cache::ConditionCache;
use crate::matching::conditions::EMACondition;
use crate::matching::nonlinear::check_equivalence_classes;
use crate::rewriter::OwnerId;
use crate::set_automaton::MatchAnnouncement;
use crate::set_automaton::MatchResult;
use crate::set_automaton::SetAutomaton;
use crate::strategies::Annotation;
use crate::strategies::TermStacks;
use crate::subject::Subject;
use crate::utilities::EmptySubstitution;
use crate::utilities::Instruction;
use crate::utilities::RewriteSubstitution;
use crate::utilities::SliceSubstitution;
use crate::utilities::TermStackBuilder;

/// What [rewrite_aux] does next, after the configuration on top has been looked at.
enum Step<'p, S: Scheduler> {
    Continue,

    /// Match the redex on top of the stack, which applies `head` to `arity` arguments.
    Match {
        head: Head<'p>,
        arity: usize,
    },

    /// Check the conditions of the rule at which `walk` stopped for the redex on top, see
    /// [find_match], and continue as `then` says.
    Conditions {
        automaton: &'p SetAutomaton<Annotation>,
        head: Head<'p>,
        arity: usize,
        walk: Walk<'p>,
        then: Then<S::Continuation>,
    },

    /// Continue the work of the scheduler, see [Scheduler::resume].
    Resume(S::Continuation),

    /// Evaluate a hook of a term stack, see [Scheduler::hook].
    Hook {
        hook: &'p S::Hook,
        scope: S::Scope,
    },

    /// Apply the term on top to the `arity` terms below it, see [apply_value].
    ApplyValue {
        arity: usize,
    },

    /// Rewrite a binder or where clause that is not in a right-hand side, whose free variables stand
    /// for what `bindings` says.
    SubjectBinder {
        binder: DataExpression,
        bindings: Bindings,
    },

    /// Rewrite the binder or where clause `b` of a right-hand side, given as the `template` `lambda x0, .., xn .
    /// b` over its free variables, under `xi := v_i` for the `arity` terms `v_i` on top.
    RhsBinder {
        template: &'p DataAbstraction,
        arity: usize,
    },

    /// The normal form of the input term.
    Return(DataExpression),
}

/// What happens with the rule that is found after checking conditions.
enum Then<K> {
    /// The machine replaces the redex.
    Reduce,
    /// The scheduler continues, see [Scheduler::matched].
    Resume(K),
}

/// The rewriting machine shared by the rewriters, which differ only in their [Scheduler]. It
/// holds what does not change while rewriting; the stacks and caches that rewriting reuses are in
/// a [MachineContext].
///
/// The right-hand sides of the rules are term stacks (see
/// [TermStack](crate::utilities::TermStack)), which the machine evaluates in place.
pub(crate) struct RewriteMachine<E: Enumerator, S: Scheduler> {
    id: OwnerId,
    /// Matches the symbols that the scheduler leaves to the machine.
    automaton: SetAutomaton<Annotation>,
    term_stacks: TermStacks<S::Hook>,
    higher_order: HigherOrder,
    scheduler: S,
    /// Decides `exists`/`forall` quantifiers the rewriter reaches; see [Enumerator].
    enumerator: E,
    /// The capacity of the condition cache of a context.
    max_entries: Option<usize>,
}

/// What a [RewriteMachine] changes while rewriting.
pub(crate) struct MachineContext<E: Enumerator, S: Scheduler> {
    /// The machine that created this context.
    machine: OwnerId,
    state: S::State,
    stack: InnermostStack<S>,
    builder: TermStackBuilder,
    /// Caches condition-side normal forms across all rewrites with this context.
    condition_cache: ConditionCache,
    enumerator_context: E::Context,
    /// The state for rewriting binders, see [BinderState].
    binders: BinderState<E::Frame>,
    /// The metrics of the last rewrite.
    metrics: RewriteMetrics,
}

impl<E: Enumerator, S: Scheduler> RewriteMachine<E, S> {
    pub fn new(
        automaton: SetAutomaton<Annotation>,
        term_stacks: TermStacks<S::Hook>,
        higher_order: HigherOrder,
        scheduler: S,
        max_entries: Option<usize>,
        enumerator: E,
    ) -> Self {
        RewriteMachine {
            id: OwnerId::unique(),
            automaton,
            term_stacks,
            higher_order,
            scheduler,
            enumerator,
            max_entries,
        }
    }

    /// Returns a new context for this machine.
    pub fn create_context(&self) -> MachineContext<E, S> {
        MachineContext {
            machine: self.id,
            state: S::State::default(),
            stack: InnermostStack::default(),
            builder: TermStackBuilder::new(),
            condition_cache: ConditionCache::new(self.max_entries),
            enumerator_context: self.enumerator.create_context(),
            binders: BinderState::default(),
            metrics: RewriteMetrics::default(),
        }
    }

    /// Replaces the free variables of `t` according to `sigma` and rewrites the result to normal
    /// form, see [crate::InnerRewriter::rewrite_with].
    pub fn rewrite_under<Sigma: RewriteSubstitution>(
        &self,
        context: &mut MachineContext<E, S>,
        t: &DataExpression,
        sigma: &Sigma,
    ) -> DataExpression {
        debug_assert_eq!(context.machine, self.id, "the context belongs to another rewriter");
        context.metrics.reset();

        debug_trace!("input: {}", t);

        let mut context = RewriteContext {
            stack: &mut context.stack,
            builder: &mut context.builder,
            metrics: &mut context.metrics,
            automaton: &self.automaton,
            term_stacks: &self.term_stacks,
            higher_order: &self.higher_order,
            state: &mut context.state,
            scheduler: &self.scheduler,
            condition_cache: &mut context.condition_cache,
            enumerator: &self.enumerator,
            enumerator_context: &context.enumerator_context,
            binders: &mut context.binders,
        };
        rewrite_aux(&mut context, t, sigma)
    }
}

impl<E: Enumerator, S: Scheduler> MachineContext<E, S> {
    /// Returns the metrics of the last rewrite.
    pub fn metrics(&self) -> &RewriteMetrics {
        &self.metrics
    }
}

/// The [RewriteMachine] during one step, with the guards on its stacks held. This is all that a
/// [Scheduler] can reach.
///
/// The fields are public so that they can be borrowed separately, for example to schedule a term
/// that is read from `state`.
pub(crate) struct MachineView<'c, 't, 'a, S: Scheduler> {
    pub stacks: Stacks<'c, 't, S>,
    pub term_stacks: &'a TermStacks<S::Hook>,
    pub state: &'a mut S::State,
    pub metrics: &'a mut RewriteMetrics,
}

impl<S: Scheduler> MachineView<'_, '_, '_, S> {
    /// Walks `automaton` from its start for `symbol` applied to the `arity` terms from slot
    /// `base` on, see [Walk].
    pub fn walk<'w>(
        &mut self,
        automaton: &'w SetAutomaton<Annotation>,
        symbol: &DataFunctionSymbol,
        base: usize,
        arity: usize,
    ) -> Walk<'w> {
        let subject = Subject::Arguments(symbol.copy(), self.stacks.arguments(base, arity));
        walk(automaton, &subject, self.metrics, Cursor::START)
    }
}

/// The state that rewriting a term needs, borrowed from the [RewriteMachine] and its
/// [MachineContext].
///
/// The fields are borrowed separately, rather than through `&mut MachineContext`, so that a nested
/// rewrite (a condition, or a quantifier's candidate body) can reuse the same stack while the
/// automaton is borrowed. It is also the [Rewriter] through which a binder is rewritten
/// (see [rewrite_scope]), with the same stack, automaton and enumerator.
///
/// A nested quantifier is therefore first tried while rewriting the outer body, with the outer
/// variables still free. If that does not settle it, it remains in the outer body, and is tried
/// again each time the outer search rewrites that body under a candidate value, on a frame of
/// its own.
struct RewriteContext<'a, E: Enumerator, S: Scheduler> {
    stack: &'a mut InnermostStack<S>,
    builder: &'a mut TermStackBuilder,
    metrics: &'a mut RewriteMetrics,
    automaton: &'a SetAutomaton<Annotation>,
    term_stacks: &'a TermStacks<S::Hook>,
    higher_order: &'a HigherOrder,
    state: &'a mut S::State,
    scheduler: &'a S,
    condition_cache: &'a mut ConditionCache,
    enumerator: &'a E,
    enumerator_context: &'a E::Context,
    binders: &'a mut BinderState<E::Frame>,
}

impl<E: Enumerator, S: Scheduler> RewriteContext<'_, E, S> {
    /// Calls `f` with the guards on both stacks held.
    fn with_machine<F, R>(&mut self, f: F) -> R
    where
        F: for<'c, 't, 'm> FnOnce(&mut MachineView<'c, 't, 'm, S>) -> R,
    {
        let RewriteContext {
            stack,
            term_stacks,
            state,
            metrics,
            ..
        } = self;
        stack.configs.write(|configs| {
            stack.terms.write(|terms| {
                f(&mut MachineView {
                    stacks: Stacks { configs, terms },
                    term_stacks: *term_stacks,
                    state: &mut **state,
                    metrics,
                })
            })
        })
    }
}

/// Rewrites `input_term` to normal form, replacing its free variables by their image under
/// `sigma`.
///
/// Uses a stack of terms and configurations to avoid recursion and to keep track of terms in
/// normal form without explicit tagging. Every configuration leaves its result on top of the
/// term stack:
///     - Rewrite { term, bindings }: Pushes the normal form of `term`, by rewriting its arguments
///       from left to right and then matching the redex, unless the scheduler takes it over.
///     - ApplyValue { arity } and Body { lambda, base }: Apply a term that is not a function
///       symbol, see [apply_value].
///     - Construct { symbol, arity }: Matches `symbol` applied to the `arity` terms on top, and
///       replaces them by its normal form.
///     - Evaluate: Evaluates the term stack of a right-hand side in place, keeping the index of
///       its next instruction; see [Evaluate].
///     - Resume: Continues the work of the scheduler.
///     - Return: Pops the normal form of the input term.
///
/// Free variables of `input_term` are replaced by their image under `sigma` when they are
/// reached, which is the point where the substitution is consumed: every term that is
/// matched, constructed or used to instantiate a condition afterwards is already
/// substituted.
///
/// Free variables of the body of a lambda that is being applied are its arguments instead, which
/// is what the [Bindings] of a `Rewrite` keep apart.
///
/// A binder or where clause is rewritten by [rewrite_scope] under a substitution for its free variables, and
/// which one depends on where it comes from:
///     - A binder of the input term is reached through `Rewrite`, while `sigma` is not yet
///       consumed for its free variables, so its body is rewritten under `sigma`.
///     - A binder in the body of a lambda that is being applied is reached through `Rewrite` too,
///       and its body is rewritten under the arguments of that lambda.
///     - A binder of a right-hand side is reached by its term stack. Its free variables are
///       variables of the rule, and their values are the normal forms of the matched subterms,
///       which are rewritten like any other argument first. These are already substituted, so
///       its body is rewritten under the values instead of `sigma`.
fn rewrite_aux<Sigma: RewriteSubstitution, E: Enumerator, S: Scheduler>(
    context: &mut RewriteContext<'_, E, S>,
    input_term: &DataExpression,
    sigma: &Sigma,
) -> DataExpression {
    context.metrics.recursion();

    // Every binder of input_term is rewritten under sigma, so its range is computed once, when
    // the first one is reached.
    let sigma_range = OnceCell::new();

    context.with_machine(|machine| {
        machine.stacks.configs.push(Config::Return);
        machine.stacks.schedule_rewrite(&input_term.copy(), Bindings::Input);
    });

    loop {
        debug_trace!("{}", context.stack);

        /// The number of steps that are taken without leaving the guards on the stacks.
        const LOCAL_STEPS: usize = 256;

        let scheduler = context.scheduler;
        let automaton = context.automaton;
        let term_stacks = context.term_stacks;
        let higher_order = context.higher_order;
        let step = context.with_machine(|machine| {
            // The steps that only change the stacks are taken without leaving the guards. The
            // guards postpone garbage collection, so they are left after a bounded number.
            for _ in 0..LOCAL_STEPS {
                let step = 'step: {
                    match machine.stacks.configs.last() {
                        // A construct stays on the stack while its redex is matched, which keeps
                        // its symbol protected; its arguments are already the terms on top.
                        Some(Config::Construct { arity, .. }) => {
                            break 'step Step::Match {
                                head: Head::Construct,
                                arity: *arity,
                            };
                        }
                        Some(Config::Evaluate(_)) => {
                            break 'step evaluate_term_stack(machine, scheduler, term_stacks);
                        }
                        _ => {}
                    }

                    match machine
                        .stacks
                        .configs
                        .pop()
                        .expect("The stack always ends with a Return configuration")
                    {
                        Config::Rewrite { term, bindings } => {
                            decompose(machine, scheduler, higher_order, &term, bindings, sigma)
                        }
                        Config::ApplyValue { arity } => Step::ApplyValue { arity },
                        Config::Body { base, .. } => {
                            machine.stacks.keep_top_from(base);
                            Step::Continue
                        }
                        Config::Resume(continuation) => Step::Resume(continuation),
                        Config::Return => Step::Return(machine.stacks.pop()),
                        Config::Construct { .. } | Config::Evaluate(_) => {
                            unreachable!("these configurations are handled before they are taken from the stack")
                        }
                    }
                };

                // A step leaves what it protects on the stacks, but a later step may take it off.
                machine.stacks.checkpoint();

                let step = match step {
                    Step::ApplyValue { arity } => match apply_value(machine, scheduler, higher_order, arity) {
                        None => Step::Continue,
                        Some(curried) => {
                            // The match takes off the arguments that this pushed.
                            machine.stacks.checkpoint();
                            Step::Match {
                                head: Head::Curried(curried),
                                arity: curried.arity(),
                            }
                        }
                    },
                    step => step,
                };

                match step {
                    Step::Continue => {}
                    Step::Match { head, arity } => match walk_redex(machine, automaton, head, arity) {
                        Walk::Done(found) => reduce(machine, scheduler, head, arity, found),
                        // Checking conditions rewrites, which needs the stacks.
                        walk => {
                            return Step::Conditions {
                                automaton,
                                head,
                                arity,
                                walk,
                                then: Then::Reduce,
                            };
                        }
                    },
                    Step::Resume(continuation) => match scheduler.resume(machine, continuation) {
                        Resumed::Done => {}
                        Resumed::Conditions {
                            automaton,
                            head,
                            arity,
                            walk,
                            continuation,
                        } => {
                            return Step::Conditions {
                                automaton,
                                head,
                                arity,
                                walk,
                                then: Then::Resume(continuation),
                            };
                        }
                    },
                    Step::Hook { hook, scope } => scheduler.hook(machine, hook, scope),
                    step => return step,
                }
                machine.stacks.checkpoint();
            }
            Step::Continue
        });

        match step {
            Step::Continue => {}
            Step::Match { .. } | Step::ApplyValue { .. } | Step::Resume(_) | Step::Hook { .. } => {
                unreachable!("these are handled within the guards on the stacks")
            }
            Step::Conditions {
                automaton,
                head,
                arity,
                walk,
                then,
            } => {
                let found = find_match(context, automaton, head, arity, walk);
                context.with_machine(|machine| match then {
                    Then::Reduce => reduce(machine, scheduler, head, arity, found),
                    Then::Resume(continuation) => scheduler.matched(machine, continuation, found),
                });
            }
            Step::SubjectBinder { binder, bindings } => {
                let value = match bindings {
                    Bindings::Input => {
                        let range = sigma_range.get_or_init(|| sigma.range());
                        rewrite_scope(context, &binder, sigma, range)
                    }
                    Bindings::Lambda(frame) => {
                        let (variables, values) = context.with_machine(|machine| {
                            let (variables, base) = machine.stacks.lambda_variables(frame);
                            let variables = variables.to_vec();
                            let values = machine.stacks.protect_arguments(base, variables.len());
                            (variables, values)
                        });
                        let values = SliceSubstitution::new(&variables, &values);
                        rewrite_scope(context, &binder, &values, &values.range())
                    }
                    Bindings::NormalForm => unreachable!("a normal form is not taken apart"),
                };
                context.with_machine(|machine| machine.stacks.push(&value.copy()));
            }
            Step::RhsBinder { template, arity } => {
                let values: Vec<DataExpression> = context.with_machine(|machine| {
                    let first = machine.stacks.len() - arity;
                    let values = machine.stacks.protect_arguments(first, arity);
                    machine.stacks.truncate(first);
                    values
                });

                // The lambda only records which variables the values are for.
                let variables: Vec<DataVariable> = template.variables().into_iter().collect();

                let values = SliceSubstitution::new(&variables, &values);
                let value = rewrite_scope(context, &template.body().protect(), &values, &values.range());
                context.with_machine(|machine| machine.stacks.push(&value.copy()));
            }
            Step::Return(result) => return result,
        }
    }
}

/// Takes `term` apart, to push its normal form. Its free variables stand for what `bindings` says,
/// where `sigma` is the substitution of the input term.
fn decompose<'p, S: Scheduler, Sigma: RewriteSubstitution>(
    machine: &mut MachineView<'_, '_, '_, S>,
    scheduler: &S,
    higher_order: &HigherOrder,
    term: &DataExpressionRef<'_>,
    bindings: Bindings,
    sigma: &Sigma,
) -> Step<'p, S> {
    if bindings == Bindings::NormalForm {
        machine.stacks.push(term);
        return Step::Continue;
    }

    match term.kind() {
        // A machine number is a value in normal form, without a head symbol to match.
        DataExpressionKind::MachineNumber(_) => machine.stacks.push(term),
        // A binder or where clause has no head function symbol either, and is not addressed by the
        // set automaton.
        DataExpressionKind::Abstraction(_) | DataExpressionKind::WhereClause(_) => {
            return Step::SubjectBinder {
                binder: term.protect(),
                bindings,
            };
        }
        DataExpressionKind::Application(application)
            if !is_data_function_symbol(&application.arg(0)) || higher_order.is_rewritten_head(term) =>
        {
            let arity = term.data_arguments().len();
            machine.stacks.schedule_apply_value(arity);
            machine.stacks.schedule_rewrite(&term.data_head(), bindings);
            for index in (0..arity).rev() {
                machine.stacks.schedule_rewrite(&term.data_arg(index), bindings);
            }
        }
        DataExpressionKind::Application(_) | DataExpressionKind::FunctionSymbol(_) => {
            if scheduler.decompose(machine, term, bindings) {
                return Step::Continue;
            }

            let arity = term.data_arguments().len();
            machine.stacks.schedule_construct(&term.data_function_symbol(), arity);
            // The last configuration runs first, so the arguments are scheduled from right to
            // left to be rewritten from left to right.
            for index in (0..arity).rev() {
                machine.stacks.schedule_rewrite(&term.data_arg(index), bindings);
            }
        }
        // A variable has no head symbol to match on. It is replaced by its image under sigma,
        // which is assumed to be in normal form. Variables outside the domain of sigma are their
        // own normal form.
        DataExpressionKind::Variable(variable) => {
            if let Bindings::Lambda(frame) = bindings {
                machine.stacks.push_variable(frame, &variable);
            } else {
                match sigma.get(&variable) {
                    Some(replacement) => machine.stacks.push(&replacement.copy()),
                    None => machine.stacks.push(term),
                }
            }
        }
    }
    Step::Continue
}

/// Evaluates the term stack of the [Config::Evaluate] on top of the stack until it reaches an
/// instruction that needs more than the stacks, or its end.
fn evaluate_term_stack<'p, S: Scheduler>(
    machine: &mut MachineView<'_, '_, '_, S>,
    scheduler: &S,
    term_stacks: &'p TermStacks<S::Hook>,
) -> Step<'p, S> {
    let Some(Config::Evaluate(top)) = machine.stacks.configs.last() else {
        unreachable!("the configuration on top is an evaluation");
    };
    let Evaluate {
        term_stack,
        mut pc,
        base,
        scope,
    } = *top;
    let instructions = &term_stacks.get(term_stack).instructions;

    let suspended = loop {
        let Some(instruction) = instructions.get(pc as usize) else {
            break None;
        };
        pc += 1;
        match instruction {
            Instruction::Variable(position) => scheduler.variable(machine, scope, base, position),
            Instruction::Term(term) => machine.stacks.push(&term.copy()),
            Instruction::Apply { symbol, arity } => {
                break Some(Step::Match {
                    head: Head::Symbol(symbol),
                    arity: *arity,
                });
            }
            Instruction::ApplyValue { arity } => break Some(Step::ApplyValue { arity: *arity }),
            Instruction::Binder { template, arity } => {
                break Some(Step::RhsBinder {
                    template,
                    arity: *arity,
                });
            }
            Instruction::Hook(hook) => break Some(Step::Hook { hook, scope }),
        }
    };

    if let Some(step) = suspended {
        let Some(Config::Evaluate(top)) = machine.stacks.configs.last_mut() else {
            unreachable!("the configuration on top is an evaluation");
        };
        top.pc = pc;
        return step;
    }

    // The value of the term stack replaces the arguments of the matched term, if they are still
    // there.
    machine.stacks.configs.pop();
    machine.stacks.keep_top_from(base);
    scheduler.leave(machine, scope);
    Step::Continue
}

/// The head symbol of the redex on top of the stack, which is applied to the terms on top.
#[derive(Clone, Copy)]
pub(crate) enum Head<'a> {
    /// The symbol of the [Config::Construct] on top of the configurations.
    Construct,
    /// The symbol of an application in a term stack that is being evaluated, or of a scheduler.
    Symbol(&'a DataFunctionSymbol),
    /// A curried application, which is matched as its symbol applied to the arguments of all its
    /// applications.
    Curried(&'a Curried),
}

/// Replaces the redex on top of the stack by the native value or the right-hand side of the rule
/// that `found` is, or by its normal form if it is `None`.
fn reduce<S: Scheduler>(
    machine: &mut MachineView<'_, '_, '_, S>,
    scheduler: &S,
    head: Head<'_>,
    arity: usize,
    found: Option<MatchResult<'_, Annotation>>,
) {
    let symbol = match head {
        Head::Construct => {
            let Some(Config::Construct { symbol, .. }) = machine.stacks.configs.pop() else {
                unreachable!("the redex is that of the construct on top of the stack");
            };
            symbol
        }
        Head::Symbol(symbol) => symbol.copy(),
        Head::Curried(curried) => curried.symbol.copy(),
    };

    let first = machine.stacks.len() - arity;
    match found {
        Some(MatchResult::Native(result)) => {
            debug_trace!("native rewrite {} => {}", symbol, result);
            machine.metrics.native_applied(&symbol);
            machine.stacks.replace_from(first, &result.copy());
        }
        Some(MatchResult::Rule(announcement, annotation)) => {
            debug_trace!("rewrite {} using rule {}", symbol, announcement.rule);
            machine.metrics.rule_applied(&announcement.rule);
            let scope = scheduler.enter(machine, annotation.right_hand_side, arity);
            machine
                .stacks
                .schedule_evaluate(annotation.right_hand_side, first, scope);
        }
        None => {
            // No rule applies, so the redex is a normal form, which is only constructed now.
            let term: DataExpression = if let Head::Curried(curried) = head {
                let arguments = machine.stacks.arguments(first, arity).iter().flatten();
                curried.apply(arguments.map(|argument| argument.copy()))
            } else if arity == 0 {
                symbol.protect().into()
            } else {
                DataApplication::with_iter(&symbol, arity, machine.stacks.arguments(first, arity).iter().flatten())
                    .into()
            };
            machine.stacks.replace_from(first, &term.copy());
        }
    }
}

/// Walks the automaton for the redex on top of the stack, within the guards on the stacks.
fn walk_redex<'a, S: Scheduler>(
    machine: &mut MachineView<'_, '_, '_, S>,
    automaton: &'a SetAutomaton<Annotation>,
    head: Head<'_>,
    arity: usize,
) -> Walk<'a> {
    let symbol = match head {
        Head::Construct => match machine.stacks.configs.last() {
            Some(Config::Construct { symbol, .. }) => symbol.copy(),
            _ => unreachable!("the redex belongs to the construct on top of the stack"),
        },
        Head::Symbol(symbol) => symbol.copy(),
        Head::Curried(curried) => curried.symbol.copy(),
    };
    let first = machine.stacks.len() - arity;
    walk(
        automaton,
        &Subject::Arguments(symbol, machine.stacks.arguments(first, arity)),
        machine.metrics,
        Cursor::START,
    )
}

impl<E: Enumerator, S: Scheduler> Rewriter for RewriteContext<'_, E, S> {
    fn rewrite(&mut self, t: &DataExpression) -> DataExpression {
        self.rewrite_with(t, &EmptySubstitution)
    }

    fn rewrite_with<Sigma: RewriteSubstitution>(&mut self, t: &DataExpression, sigma: &Sigma) -> DataExpression {
        rewrite_aux(self, t, sigma)
    }
}

impl<E: Enumerator, S: Scheduler> BinderRewriter for RewriteContext<'_, E, S> {
    fn decide(
        &mut self,
        binder: BinderType,
        variables: &[DataVariable],
        body: &DataExpression,
    ) -> Option<DataExpression> {
        // The frames of the enclosing searches are taken off the stack while they
        // run, so the one on top is free to reuse.
        let enumerator = self.enumerator;
        let enumerator_context = self.enumerator_context;
        let mut frame = self.binders.frames.pop().unwrap_or_default();
        let result = enumerator.decide(enumerator_context, &mut frame, self, binder, variables, body);
        self.binders.frames.push(frame);
        result
    }
}

/// Uses the automaton to find a match for the redex on top of the stack: either a rewrite rule,
/// or — when its head symbol is a machine-word operation — the natively-evaluated result.
///
/// Continues from `walk`, where the walk for the redex on top stopped.
///
/// The automaton is passed separately from the context, so that the match it returns does not
/// borrow the context.
fn find_match<'a, E: Enumerator, S: Scheduler>(
    context: &mut RewriteContext<'_, E, S>,
    automaton: &'a SetAutomaton<Annotation>,
    head: Head<'_>,
    arity: usize,
    mut walk: Walk<'a>,
) -> Option<MatchResult<'a, Annotation>> {
    // The redex is read from the term stack, which checking conditions rewrites on. The walk
    // therefore stops at a rule with conditions, which are checked outside of it, and continues
    // after that rule when they do not hold.
    loop {
        match walk {
            Walk::Done(result) => return result,
            Walk::Conditional {
                announcement,
                annotation,
                next,
            } => {
                if check_conditions(context, &annotation.conditions, head, arity) {
                    return Some(MatchResult::Rule(announcement, annotation));
                }
                let metrics = &mut *context.metrics;
                walk = with_redex(context.stack, head, arity, |subject| {
                    self::walk(automaton, subject, metrics, next)
                });
            }
        }
    }
}

/// Where [walk] continues: at a state, from one of the announcements of its transition.
#[derive(Clone, Copy)]
pub(crate) struct Cursor {
    state: usize,
    announcement: usize,
}

impl Cursor {
    /// The start of the walk.
    const START: Cursor = Cursor {
        state: 0,
        announcement: 0,
    };
}

/// Where [walk] stops.
pub(crate) enum Walk<'a> {
    /// The redex matches this rule, or is natively evaluated, or nothing matches.
    Done(Option<MatchResult<'a, Annotation>>),
    /// The redex matches this rule if its conditions hold; otherwise the walk continues at `next`.
    Conditional {
        announcement: &'a MatchAnnouncement,
        annotation: &'a Annotation,
        next: Cursor,
    },
}

/// Walks the automaton for `subject` from `cursor`, up to the first rule that matches it
/// without conditions, or the first rule with conditions.
fn walk<'a>(
    automaton: &'a SetAutomaton<Annotation>,
    subject: &Subject<'_>,
    metrics: &mut RewriteMetrics,
    mut cursor: Cursor,
) -> Walk<'a> {
    loop {
        let state = &automaton.states()[cursor.state];

        // A state that the walk continues at has been compared already.
        if cursor.announcement == 0 {
            metrics.symbol_compared();
        }

        let Some(transition) = subject
            .operation_at(state.label())
            .and_then(|(operation, arity)| automaton.get_transition_with_arity(cursor.state, operation, arity))
        else {
            // No rule has this symbol here, or the label holds a variable: only the match goals
            // that do not inspect the label remain.
            let Some((_, destination)) = automaton.fallback_destinations(cursor.state).first() else {
                return Walk::Done(None);
            };
            cursor = Cursor {
                state: *destination,
                announcement: 0,
            };
            continue;
        };

        // The very first transition observes the redex's own head symbol (state 0's label is
        // always the root position ε). That is the only point at which `native` refers to
        // the redex as a whole, rather than to some other subterm the automaton happens to
        // inspect while narrowing down candidate rules.
        if cursor.state == 0
            && let Some(op) = transition.native
        {
            return Walk::Done(op.evaluate(subject.arguments()).map(MatchResult::Native));
        }

        for (index, (announcement, annotation)) in transition.announcements.iter().enumerate().skip(cursor.announcement)
        {
            if check_equivalence_classes(subject, &annotation.equivalence_classes) {
                if annotation.conditions.is_empty() {
                    return Walk::Done(Some(MatchResult::Rule(announcement, annotation)));
                }
                return Walk::Conditional {
                    announcement,
                    annotation,
                    next: Cursor {
                        state: cursor.state,
                        announcement: index + 1,
                    },
                };
            }
        }

        // Without a destination state there is no match.
        let Some((_, destination)) = transition.destinations.first() else {
            return Walk::Done(None);
        };
        cursor = Cursor {
            state: *destination,
            announcement: 0,
        };
    }
}

/// Calls `f` with the redex on top of the stack.
fn with_redex<S: Scheduler, R, F>(stack: &InnermostStack<S>, head: Head<'_>, arity: usize, f: F) -> R
where
    F: FnOnce(&Subject<'_>) -> R,
{
    let read_terms = stack.terms.read();
    let arguments = &read_terms[read_terms.len() - arity..];
    match head {
        Head::Construct => {
            let read_configs = stack.configs.read();
            let Some(Config::Construct { symbol, .. }) = read_configs.last() else {
                unreachable!("the redex belongs to the construct on top of the stack");
            };
            f(&Subject::Arguments(symbol.copy(), arguments))
        }
        Head::Symbol(symbol) => f(&Subject::Arguments(symbol.copy(), arguments)),
        Head::Curried(curried) => f(&Subject::Arguments(curried.symbol.copy(), arguments)),
    }
}

/// Checks whether the condition holds for given match announcement.
///
/// The condition sides are built from the arguments of the redex, which are already substituted
/// normal forms, so the nested normalisations must not apply the substitution a second time.
fn check_conditions<E: Enumerator, S: Scheduler>(
    context: &mut RewriteContext<'_, E, S>,
    conditions: &[EMACondition],
    head: Head<'_>,
    arity: usize,
) -> bool {
    for c in conditions {
        let builder = &mut *context.builder;
        let (lhs, rhs) = with_redex(context.stack, head, arity, |subject| {
            (
                c.lhs_term_stack.instantiate(subject, builder),
                c.rhs_term_stack.instantiate(subject, builder),
            )
        });

        // Syntactically equal sides have the same normal form, so neither needs normalising.
        if lhs == rhs {
            if c.equality {
                continue;
            }
            return false;
        }

        let rhs_normal = normalise_condition_side(context, &rhs);
        let lhs_normal = normalise_condition_side(context, &lhs);

        if (lhs_normal != rhs_normal && c.equality) || (lhs_normal == rhs_normal && !c.equality) {
            return false;
        }
    }

    true
}

/// Normalises `term` as a condition side, returning `condition_cache`'s
/// stored normal form for it if present, and storing the result there
/// for reuse otherwise.
fn normalise_condition_side<E: Enumerator, S: Scheduler>(
    context: &mut RewriteContext<'_, E, S>,
    term: &DataExpression,
) -> DataExpression {
    if let Some(normal_form) = context.condition_cache.get(term) {
        context.metrics.condition_cache_hit();
        return normal_form;
    }

    let normal_form = rewrite_aux(context, term, &EmptySubstitution);
    context.condition_cache.insert(term.clone(), normal_form.clone());
    normal_form
}
