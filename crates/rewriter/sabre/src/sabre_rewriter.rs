#![forbid(unsafe_code)]

use merc_aterm::storage::THREAD_TERM_POOL;
use merc_aterm::storage::ThreadTermPool;
use merc_data::BinderType;
use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::DataExpressionRef;
use merc_data::DataVariable;
use merc_data::NativeOperation;
use merc_utilities::debug_trace;
use rustc_hash::FxHashMap;

use crate::Enumerator;
use crate::InnerRewriter;
use crate::NoQuantifierEnumerator;
use crate::RewriteMetrics;
use crate::RewriteSpecification;
use crate::Rewriter;
use crate::binder::BinderState;
use crate::higher_order::BinderRewriter;
use crate::higher_order::HigherOrder;
use crate::higher_order::RedexRewriter;
use crate::higher_order::rewrite_value;
use crate::matching::condition_cache::ConditionCache;
use crate::matching::condition_cache::DEFAULT_MAX_ENTRIES;
use crate::matching::nonlinear::check_equivalence_classes;
use crate::rewriter::OwnerId;
use crate::set_automaton::LazyAutomaton;
use crate::set_automaton::LazyRules;
use crate::set_automaton::LazyState;
use crate::set_automaton::MatchAnnouncement;
use crate::utilities::AnnouncementSabre;
use crate::utilities::ConfigurationStack;
use crate::utilities::DataPositionIndexed;
use crate::utilities::EmptySubstitution;
use crate::utilities::SharedTermStack;
use crate::utilities::SideInfo;
use crate::utilities::SideInfoType;
use crate::utilities::TermStackBuilder;
use crate::utilities::data_substitute_with;

/// The Set Automaton based Rewrite Engine implementation.
///
/// The set automaton of the rules of the standard sorts is too large to construct, so every context
/// constructs the part that it reaches.
pub struct SabreRewriter<E: Enumerator = NoQuantifierEnumerator> {
    id: OwnerId,
    rules: LazyRules<AnnouncementSabre>,
    higher_order: HigherOrder,
    /// The operations that are evaluated natively, by the operation id of their symbol.
    native: FxHashMap<usize, NativeOperation>,
    /// Decides the `exists` and `forall` quantifiers.
    enumerator: E,
    /// The capacity of the condition cache of a context.
    max_entries: Option<usize>,
}

/// The [InnerRewriter::Context] of a [SabreRewriter].
pub struct SabreContext<E: Enumerator = NoQuantifierEnumerator> {
    /// The rewriter that created this context.
    rewriter: OwnerId,
    /// The part of the set automaton that has been reached.
    automaton: LazyAutomaton<AnnouncementSabre>,
    /// A reusable builder for evaluating right-hand side term stacks, kept to
    /// avoid allocating a fresh one on every rewrite step.
    builder: TermStackBuilder,
    /// The shared LIFO term stack reused by every normalisation, including the
    /// nested ones performed while checking conditions. Keeping a single
    /// instance means only one protected container is ever registered, instead
    /// of one per configuration stack.
    term_stack: SharedTermStack,
    /// Caches condition-side normal forms across the whole computation —
    /// every top-level rewrite call, not just one —
    /// keyed by the substituted term; see `matching::condition_cache`.
    condition_cache: ConditionCache,
    /// The normal forms of the terms that are normalised before they are observed, see
    /// [SabreRun::is_evaluated]. Such a term can be observed again after it has been normalised, for
    /// example as part of the right-hand side of a rule, and this avoids looking inside it every
    /// time.
    values: ConditionCache,
    enumerator: E::Context,
    binders: BinderState<E::Frame>,
    /// The metrics of the last rewrite.
    metrics: RewriteMetrics,
}

impl<E: Enumerator> SabreContext<E> {
    /// Returns the metrics of the last rewrite, see [RewriteMetrics].
    pub fn metrics(&self) -> &RewriteMetrics {
        &self.metrics
    }
}

impl<E: Enumerator> InnerRewriter for SabreRewriter<E> {
    type Context = SabreContext<E>;

    fn create_context(&self) -> SabreContext<E> {
        SabreContext {
            rewriter: self.id,
            automaton: LazyAutomaton::new(&self.rules),
            builder: TermStackBuilder::new(),
            term_stack: SharedTermStack::new(),
            condition_cache: ConditionCache::new(self.max_entries),
            values: ConditionCache::default(),
            enumerator: self.enumerator.create_context(),
            binders: BinderState::default(),
            metrics: RewriteMetrics::default(),
        }
    }

    fn rewrite(&self, context: &mut SabreContext<E>, term: &DataExpression) -> DataExpression {
        debug_assert_eq!(context.rewriter, self.id, "the context belongs to another rewriter");
        context.metrics.reset();

        THREAD_TERM_POOL.with(|tp| {
            SabreRun {
                tp,
                rewriter: self,
                automaton: &context.automaton,
                enumerator_context: &context.enumerator,
                binders: &mut context.binders,
                builder: &mut context.builder,
                term_stack: &mut context.term_stack,
                condition_cache: &mut context.condition_cache,
                values: &mut context.values,
                metrics: &mut context.metrics,
            }
            .normalise(term, None)
        })
    }
}

/// What rewriting a term needs, borrowed from a [SabreRewriter] and its [SabreContext]. The parts of
/// the context are separate fields, so that they can be borrowed separately.
struct SabreRun<'a, E: Enumerator> {
    tp: &'a ThreadTermPool,
    rewriter: &'a SabreRewriter<E>,
    automaton: &'a LazyAutomaton<AnnouncementSabre>,
    enumerator_context: &'a E::Context,
    binders: &'a mut BinderState<E::Frame>,
    builder: &'a mut TermStackBuilder,
    term_stack: &'a mut SharedTermStack,
    condition_cache: &'a mut ConditionCache,
    values: &'a mut ConditionCache,
    metrics: &'a mut RewriteMetrics,
}

impl SabreRewriter<NoQuantifierEnumerator> {
    /// Creates a new rewriter for the given rewrite specification, which leaves quantifiers
    /// undecided, see [crate::InnermostRewriter::new].
    pub fn new(spec: &RewriteSpecification) -> Self {
        Self::with_condition_cache_capacity(spec, Some(DEFAULT_MAX_ENTRIES))
    }

    /// Like [SabreRewriter::new], but `max_entries` sets the condition
    /// cache's capacity instead of the default, and `None` disables it (see
    /// `ConditionCache::new`).
    pub fn with_condition_cache_capacity(spec: &RewriteSpecification, max_entries: Option<usize>) -> Self {
        Self::with_enumerator_and_condition_cache_capacity(spec, NoQuantifierEnumerator, max_entries)
    }
}

impl<E: Enumerator> SabreRewriter<E> {
    /// Like [SabreRewriter::new], but `enumerator` decides the `exists`/`forall` quantifiers
    /// that the rewriter reaches.
    pub fn with_enumerator(spec: &RewriteSpecification, enumerator: E) -> Self {
        Self::with_enumerator_and_condition_cache_capacity(spec, enumerator, Some(DEFAULT_MAX_ENTRIES))
    }

    /// Like [SabreRewriter::with_enumerator], with the condition cache capacity of
    /// [SabreRewriter::with_condition_cache_capacity].
    pub fn with_enumerator_and_condition_cache_capacity(
        spec: &RewriteSpecification,
        enumerator: E,
        max_entries: Option<usize>,
    ) -> Self {
        let (spec, higher_order) = HigherOrder::prepare(spec);
        SabreRewriter {
            id: OwnerId::unique(),
            rules: LazyRules::new(&spec, AnnouncementSabre::new),
            higher_order,
            native: spec
                .native_symbols()
                .iter()
                .map(|(symbol, operation)| (symbol.operation_id(), *operation))
                .collect(),
            enumerator,
            max_entries,
        }
    }
}

impl<'r, E: Enumerator> SabreRun<'r, E> {
    /// Rewrites `t` to normal form using an explicit configuration stack instead of recursion.
    ///
    /// If `t` is a function symbol applied to normal forms, `redex` can be `t` as well, so that the
    /// rules for the symbol itself are not tried again, see [RedexRewriter::rewrite_redex].
    fn normalise(&mut self, t: &DataExpression, redex: Option<&DataExpression>) -> DataExpression {
        self.metrics.recursion();

        // We explore the configuration tree depth first using a ConfigurationStack
        let mut cs = ConfigurationStack::new(self.term_stack, self.automaton, t);

        // Big loop until we know we have a normal form
        'outer: loop {
            // Inner loop so that we can easily break; to the next iteration
            'skip_point: loop {
                debug_trace!("{}", cs);

                // Check if there is any configuration leaf left to explore, if not we have found a normal form
                if let Some(leaf_index) = cs.get_unexplored_leaf() {
                    let leaf_state = cs.stack[leaf_index].state;

                    match ConfigurationStack::pop_side_branch_leaf(&mut cs.side_branch_stack, leaf_index) {
                        None => {
                            if self.observe_leaf_transition(&mut cs, leaf_index, leaf_state, redex) {
                                break 'skip_point;
                            }
                        }
                        Some(sit) => {
                            self.handle_side_info(&mut cs, leaf_index, sit);
                        }
                    }
                } else {
                    // No configuration left to explore, we have found a normal form
                    break 'outer;
                }
            }
        }

        cs.compute_final_term(self.term_stack, self.tp)
    }

    /// Observes a leaf's symbol in the set automaton.
    ///
    /// A term for which [SabreRun::is_evaluated] holds is replaced by its normal form before it is
    /// observed. No pattern has inspected it yet, so the configurations above it stay as they are.
    ///
    /// Returns `true` when that changed the term, or a rewrite rule was applied on the spot, in which
    /// case the caller restarts the configuration exploration (`break 'skip_point`).
    /// Returning `false` means the configuration only advanced (or backtracked),
    /// so the exploration loop can continue.
    fn observe_leaf_transition(
        &mut self,
        cs: &mut ConfigurationStack<'r>,
        leaf_index: usize,
        leaf_state: &'r LazyState<AnnouncementSabre>,
        redex: Option<&DataExpression>,
    ) -> bool {
        let rewriter = self.rewriter;
        let automaton = self.automaton;
        let mut read_terms = self.term_stack.terms.read();
        let mut leaf_term = &read_terms[cs.terms_base + leaf_index];

        // Observe a symbol according to the state label of the set automaton.
        let label = leaf_state.label();
        let mut pos: DataExpressionRef = leaf_term.get_data_position(label);

        let mut is_normal_value = false;
        if self.is_evaluated(&pos, redex) {
            let value = pos.protect();
            is_normal_value = value.try_data_function_symbol().is_none() || self.native_operation(&pos).is_some();
            drop(read_terms);

            let normal_form = self.normalise_value(&value);
            if normal_form != value {
                cs.prune(self.term_stack, self.tp, leaf_index, normal_form);
                return true;
            }
            read_terms = self.term_stack.terms.read();
            leaf_term = &read_terms[cs.terms_base + leaf_index];
            pos = leaf_term.get_data_position(label);
        }

        self.metrics.symbol_compared();

        // Get the transition belonging to the observed symbol, which must have been derived for
        // the same number of arguments. A variable has no head symbol and therefore has none, and
        // neither does an application of a term that is not a function symbol. The arguments of the
        // latter are normal forms already, so they are not explored.
        let symbol = pos.try_data_function_symbol();
        let arity = pos.data_arguments().len();
        let transition = symbol.and_then(|symbol| automaton.transition(&rewriter.rules, leaf_state, &symbol, arity));
        let arity = if is_normal_value { 0 } else { arity };

        if let Some(tr) = transition {
            // Loop over the match announcements of the transition
            for (announcement, annotation) in &tr.announcements {
                if annotation.conditions.is_empty() && annotation.equivalence_classes.is_empty() {
                    if annotation.is_duplicating {
                        debug_trace!("Delaying duplicating rule {}", announcement.rule);

                        // We do not want to apply duplicating rules straight away
                        cs.side_branch_stack.push(SideInfo {
                            corresponding_configuration: leaf_index,
                            info: SideInfoType::DelayedRewriteRule(announcement, annotation),
                        });
                    } else {
                        // For a rewrite rule that is not duplicating or has a condition we just apply it straight away
                        drop(read_terms);
                        self.apply_rewrite_rule(announcement, annotation, leaf_index, None, cs);
                        return true;
                    }
                } else {
                    // We delay the condition checks
                    debug_trace!("Delaying condition check for rule {}", announcement.rule);

                    cs.side_branch_stack.push(SideInfo {
                        corresponding_configuration: leaf_index,
                        info: SideInfoType::EquivalenceAndConditionCheck(announcement, annotation),
                    });
                }
            }

            drop(read_terms);
            if tr.destinations.is_empty() {
                // If there is no destination we are done matching and go back to the previous
                // configuration on the stack with information on the side stack.
                // Note, it could be that we stay at the same configuration and apply a rewrite
                // rule that was just discovered whilst exploring this configuration.
                let prev = cs.get_prev_with_side_info();
                cs.current_node = prev;
                if let Some(n) = prev {
                    cs.jump_back(self.term_stack, n, self.tp);
                }
            } else {
                // Grow the bud; if there is more than one destination a SideBranch object will be placed on the side stack
                let tr_slice = tr.destinations.as_slice();
                cs.grow(self.term_stack, leaf_index, tr_slice);
            }
        } else {
            // No rule has this symbol here. The match goals that do not inspect the label
            // continue in the fallback destinations, and the arguments of the term at the label,
            // which no destination covers, are explored from the initial state afterwards.
            drop(read_terms);
            let fallback = automaton.fallback(&rewriter.rules, leaf_state);
            if fallback.is_empty() {
                if arity > 0 {
                    cs.grow_argument(self.term_stack, leaf_index, label, 1, arity);
                } else {
                    let prev = cs.get_prev_with_side_info();
                    cs.current_node = prev;
                    if let Some(n) = prev {
                        cs.jump_back(self.term_stack, n, self.tp);
                    }
                }
            } else {
                if arity > 0 {
                    cs.side_branch_stack.push(SideInfo {
                        corresponding_configuration: leaf_index,
                        info: SideInfoType::Arguments(label, 1, arity),
                    });
                }
                cs.grow(self.term_stack, leaf_index, fallback);
            }
        }

        false
    }

    /// Handles a [SideInfoType] entry popped by the configuration stack, either
    /// picking the next child configuration, applying a delayed rewrite rule, or
    /// checking the delayed conditions (and then applying or backtracking).
    fn handle_side_info(&mut self, cs: &mut ConfigurationStack<'r>, leaf_index: usize, sit: SideInfoType<'r>) {
        match sit {
            SideInfoType::SideBranch(sb) => {
                // If there is a SideBranch pick the next child configuration
                cs.grow(self.term_stack, leaf_index, sb);
            }
            SideInfoType::Arguments(label, index, arity) => {
                cs.grow_argument(self.term_stack, leaf_index, label, index, arity);
            }
            SideInfoType::DelayedRewriteRule(announcement, annotation) => {
                // apply the delayed rewrite rule
                self.apply_rewrite_rule(announcement, annotation, leaf_index, None, cs);
            }
            SideInfoType::EquivalenceAndConditionCheck(announcement, annotation) => {
                // The equivalence classes and conditions are checked relative to
                // the match root, which sits at `announcement.position` inside the
                // leaf term (the same root used by `apply_rewrite_rule`). Protect
                // it so the shared term stack can be reused by the recursive
                // condition normalisation once the read guard is dropped.
                let read_terms = self.term_stack.terms.read();
                let leaf_term = &read_terms[cs.terms_base + leaf_index];
                let matched: DataExpression = leaf_term.get_data_position(&announcement.position).protect();
                drop(read_terms);

                // Apply the delayed rewrite rule if the conditions hold
                if let Some(matched) = self.equivalence_classes_hold(annotation, matched)
                    && self.conditions_hold(annotation, &matched)
                {
                    self.apply_rewrite_rule(announcement, annotation, leaf_index, Some(&matched), cs);
                } else {
                    // The check failed, so this announcement does not apply. The
                    // side info was already popped, so move back to the previous
                    // configuration that still has side info.
                    let prev = cs.get_prev_with_side_info();
                    cs.current_node = prev;
                    if let Some(n) = prev {
                        cs.jump_back(self.term_stack, n, self.tp);
                    }
                }
            }
        }
    }

    /// Apply a rewrite rule and prune back.
    ///
    /// The right-hand side is instantiated from `matched` when given, which must be the term at
    /// the match root up to replacing subterms by their normal forms, and from the match root
    /// in the leaf's subterm otherwise.
    fn apply_rewrite_rule(
        &mut self,
        announcement: &MatchAnnouncement,
        annotation: &AnnouncementSabre,
        leaf_index: usize,
        matched: Option<&DataExpression>,
        cs: &mut ConfigurationStack<'_>,
    ) {
        self.metrics.rule_applied(&announcement.rule);

        let read_terms = self.term_stack.terms.read();
        let leaf_subterm: &DataExpressionRef<'_> = &read_terms[cs.terms_base + leaf_index];

        // Computes the new subterm of the configuration
        let new_subterm = match matched {
            Some(matched) => annotation.rhs_term_stack.evaluate_with(matched, self.builder),
            None => annotation
                .rhs_term_stack
                .evaluate_with(&leaf_subterm.get_data_position(&announcement.position), self.builder),
        };

        debug_trace!(
            "rewrote {} to {} using rule {}",
            &leaf_subterm,
            &new_subterm,
            announcement.rule
        );

        // The match announcement tells us how far we need to prune back.
        let prune_point = leaf_index - announcement.symbols_seen;
        drop(read_terms);
        cs.prune(self.term_stack, self.tp, prune_point, new_subterm);
    }

    /// Checks that the subterms at the positions of each equivalence class of a non-linear
    /// pattern have the same normal form, and returns `matched` with these subterms replaced by
    /// that normal form if they do.
    ///
    /// When the check is reached, the subterms below the leaf configuration are in normal form,
    /// but subterms that are only explored from an ancestor configuration, such as the `x` at
    /// position 1 of `f(x, h(x))` when the match ends in `h(x)`, may not be yet. So subterms that
    /// differ are normalised (through `condition_cache`, as condition sides are) before they are
    /// compared.
    fn equivalence_classes_hold(
        &mut self,
        annotation: &AnnouncementSabre,
        mut matched: DataExpression,
    ) -> Option<DataExpression> {
        if check_equivalence_classes(&matched, &annotation.equivalence_classes) {
            return Some(matched);
        }

        for class in &annotation.equivalence_classes {
            if check_equivalence_classes(&matched, std::slice::from_ref(class)) {
                continue;
            }

            let mut normal_form: Option<DataExpression> = None;
            for position in &class.positions {
                let subterm: DataExpression = matched.get_data_position(position).protect();
                let subterm_normal = self.normalise_condition_side(&subterm);

                match &normal_form {
                    Some(normal_form) if *normal_form != subterm_normal => return None,
                    Some(_) => {}
                    None => normal_form = Some(subterm_normal),
                }
            }

            let normal_form = normal_form.expect("An equivalence class has at least one position");
            for position in &class.positions {
                matched = data_substitute_with(
                    &mut self.term_stack.substitution_builder,
                    self.tp,
                    &matched.copy(),
                    normal_form.clone(),
                    position,
                );
            }
        }

        Some(matched)
    }

    /// Checks the conditions of a match.
    ///
    /// `matched` is the subterm at the match root (`announcement.position`), which
    /// the caller has already resolved. The recursive normalisation reuses the
    /// shared `term_stack` (the parent frame's subterms sit below it, LIFO).
    fn conditions_hold(&mut self, annotation: &AnnouncementSabre, matched: &DataExpression) -> bool {
        for c in &annotation.conditions {
            let rhs: DataExpression = c.rhs_term_stack.evaluate_with(matched, self.builder);
            let lhs: DataExpression = c.lhs_term_stack.evaluate_with(matched, self.builder);

            // Equality => lhs == rhs.
            if !c.equality || lhs != rhs {
                let rhs_normal = self.normalise_condition_side(&rhs);
                let lhs_normal = self.normalise_condition_side(&lhs);

                // If lhs != rhs && !equality OR equality && lhs == rhs.
                if (!c.equality && lhs_normal == rhs_normal) || (c.equality && lhs_normal != rhs_normal) {
                    return false;
                }
            }
        }

        true
    }

    /// Returns true iff `term` must be replaced by its normal form before it is observed: it is a term
    /// for which [HigherOrder::is_value] holds, or an operation that is evaluated natively.
    ///
    /// The rules for the head symbol of `redex` itself are not tried, see [SabreRun::normalise].
    fn is_evaluated(&self, term: &DataExpressionRef<'_>, redex: Option<&DataExpression>) -> bool {
        self.native_operation(term).is_some()
            || (self.rewriter.higher_order.is_value(term) && redex.is_none_or(|redex| redex.copy() != *term))
    }

    /// Returns the operation of which `term` is an application, if it is evaluated natively.
    fn native_operation(&self, term: &DataExpressionRef<'_>) -> Option<NativeOperation> {
        if self.rewriter.native.is_empty() {
            return None;
        }
        let operation = self
            .rewriter
            .native
            .get(&term.try_data_function_symbol()?.operation_id())?;
        (term.data_arguments().len() == operation.arity()).then_some(*operation)
    }

    /// Evaluates `term`, an application of the native `operation`, and returns its normal form.
    fn evaluate_native(&mut self, operation: NativeOperation, term: &DataExpression) -> DataExpression {
        let arguments: Vec<DataExpression> = term
            .data_arguments()
            .map(|argument| self.normalise(&argument.protect(), None))
            .collect();
        match operation.evaluate(arguments.iter().map(|argument| argument.copy())) {
            Some(result) => {
                self.metrics.native_applied(&term.data_function_symbol());
                result
            }
            None if arguments.is_empty() => term.clone(),
            None => DataApplication::with_args(&term.data_function_symbol().protect(), &arguments).into(),
        }
    }

    /// Returns the normal form of `value`, for which [SabreRun::is_evaluated] holds.
    fn normalise_value(&mut self, value: &DataExpression) -> DataExpression {
        if let Some(normal_form) = self.values.get(value) {
            return normal_form;
        }

        let rewriter = self.rewriter;
        let normal_form = match self.native_operation(&value.copy()) {
            Some(operation) => self.evaluate_native(operation, value),
            None => rewrite_value(self, &rewriter.higher_order, value, &EmptySubstitution),
        };
        self.values.insert(value.clone(), normal_form.clone());
        if self.is_evaluated(&normal_form.copy(), None) {
            self.values.insert(normal_form.clone(), normal_form.clone());
        }
        normal_form
    }

    /// Normalises `term` as a condition side, returning `condition_cache`'s
    /// stored normal form for it if present, and storing the result there
    /// for reuse otherwise.
    fn normalise_condition_side(&mut self, term: &DataExpression) -> DataExpression {
        if let Some(normal_form) = self.condition_cache.get(term) {
            self.metrics.condition_cache_hit();
            return normal_form;
        }

        let normal_form = self.normalise(term, None);
        self.condition_cache.insert(term.clone(), normal_form.clone());
        normal_form
    }
}

impl<E: Enumerator> Rewriter for SabreRun<'_, E> {
    fn rewrite(&mut self, term: &DataExpression) -> DataExpression {
        self.normalise(term, None)
    }
}

impl<E: Enumerator> BinderRewriter for SabreRun<'_, E> {
    fn decide(
        &mut self,
        binder: BinderType,
        variables: &[DataVariable],
        body: &DataExpression,
    ) -> Option<DataExpression> {
        // The frames of the enclosing searches are taken off the stack while they run, so the one on
        // top is free to reuse.
        let mut frame = self.binders.frames.pop().unwrap_or_default();
        let enumerator = &self.rewriter.enumerator;
        let result = enumerator.decide(self.enumerator_context, &mut frame, self, binder, variables, body);
        self.binders.frames.push(frame);
        result
    }
}

impl<E: Enumerator> RedexRewriter for SabreRun<'_, E> {
    fn rewrite_redex(&mut self, redex: &DataExpression) -> DataExpression {
        self.normalise(redex, Some(redex))
    }
}
