use std::ops::ControlFlow;

use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_enumerate::EnumerationPlans;
use merc_enumerate::Enumerator;
use merc_enumerate::EnumeratorContext;
use merc_enumerate::EnumeratorFrame;
use merc_enumerate::FreshVariableGenerator;
use merc_enumerate::Outcome;
use merc_enumerate::Solution;
use merc_sabre::InnerRewriter;
use merc_sabre::RewriteMetrics;
use merc_sabre::RewriteSpecification;
use merc_sabre::Rewriter;
use merc_sabre::utilities::RewriteSubstitution;
use merc_unsafety::NoCloneArc;
use merc_utilities::MercError;

use crate::RewriterEngine;
use crate::RewriterEngineContext;
use crate::RewriterKind;

/// Rewrites the data expressions of a data specification, and enumerates the solutions of its
/// conditions.
///
/// It does not change while rewriting, so threads can share it by reference, each with a
/// [DataRewriterContext] of its own. A [DataRewriter] is easier to use on a single thread.
pub struct InnerDataRewriter {
    engine: RewriterEngine,
    /// Enumerates for [InnerDataRewriter::enumerate]. The engine has an enumerator of its own for
    /// quantifiers, whose fresh variables have another prefix, since it searches while a search of
    /// this one is running.
    enumerator: Enumerator,
}

/// The [InnerRewriter::Context] of an [InnerDataRewriter].
pub struct DataRewriterContext {
    engine: RewriterEngineContext,
    /// The states of the searches that are not running. The consumer of a search gets this context as
    /// well, and a search that it starts needs a state of its own.
    searches: Vec<(EnumeratorContext, EnumeratorFrame)>,
}

impl DataRewriterContext {
    /// Returns the metrics of the last rewrite, for the engines that gather them.
    pub fn metrics(&self) -> Option<&RewriteMetrics> {
        self.engine.metrics()
    }
}

impl InnerDataRewriter {
    /// Constructs a rewriter of the given `kind` for the rules and the sorts of
    /// `data_specification`.
    ///
    /// # Errors
    ///
    /// Only compiling the rules can fail.
    pub fn new(kind: RewriterKind, data_specification: &Mcrl2DataSpecification) -> Result<Self, MercError> {
        Self::build(
            kind,
            &RewriteSpecification::from_data_specification(data_specification),
            EnumerationPlans::build(data_specification),
        )
    }

    /// Constructs a rewriter of the given `kind` for rules without a data specification, such as
    /// those of a REC file. No sort can be enumerated, so a quantifier is only decided when its
    /// body does not depend on the bound variables.
    ///
    /// # Errors
    ///
    /// As [InnerDataRewriter::new].
    pub fn from_rules(kind: RewriterKind, specification: &RewriteSpecification) -> Result<Self, MercError> {
        Self::build(
            kind,
            specification,
            EnumerationPlans::build(&Mcrl2DataSpecification::default()),
        )
    }

    fn build(
        kind: RewriterKind,
        specification: &RewriteSpecification,
        plans: EnumerationPlans,
    ) -> Result<Self, MercError> {
        let mut plans = NoCloneArc::new(plans);
        let quantifiers = Enumerator::new(plans.share(), FreshVariableGenerator::new("@d", std::iter::empty()));
        Ok(InnerDataRewriter {
            engine: RewriterEngine::new(kind, specification, quantifiers)?,
            enumerator: Enumerator::new(plans, FreshVariableGenerator::new("@p", std::iter::empty())),
        })
    }

    /// Enumerates the values of `vars` for which `body` rewrites to `true`, see
    /// [Enumerator::enumerate]. `consume` gets `context`, with which it can use this rewriter,
    /// also for a nested enumeration.
    ///
    /// # Preconditions
    ///
    /// `context` was created by this rewriter, as for [InnerRewriter::rewrite_with].
    pub fn enumerate<F, B>(
        &self,
        context: &mut DataRewriterContext,
        vars: &[DataVariable],
        body: &DataExpression,
        consume: F,
    ) -> Outcome<B>
    where
        F: FnMut(&mut DataRewriterContext, &Solution<'_>) -> ControlFlow<B>,
    {
        let body = self.rewrite(context, body);
        self.enumerate_normalized(context, vars, body, consume)
    }

    /// As [InnerDataRewriter::enumerate], for a `body` that is in normal form already.
    pub fn enumerate_normalized<F, B>(
        &self,
        context: &mut DataRewriterContext,
        vars: &[DataVariable],
        body: DataExpression,
        consume: F,
    ) -> Outcome<B>
    where
        F: FnMut(&mut DataRewriterContext, &Solution<'_>) -> ControlFlow<B>,
    {
        // A nested search can generate the same fresh variables as the outer one, since these do not
        // occur in the solutions that the consumer gets.
        let (enumerator_context, mut frame) = context
            .searches
            .pop()
            .unwrap_or_else(|| (self.enumerator.create_context(), EnumeratorFrame::default()));
        let outcome =
            self.enumerator
                .enumerate_normalized(&enumerator_context, &mut frame, self, context, vars, body, consume);
        context.searches.push((enumerator_context, frame));
        outcome
    }
}

impl InnerRewriter for InnerDataRewriter {
    type Context = DataRewriterContext;

    fn create_context(&self) -> DataRewriterContext {
        DataRewriterContext {
            engine: self.engine.create_context(),
            searches: Vec::new(),
        }
    }

    fn rewrite(&self, context: &mut DataRewriterContext, term: &DataExpression) -> DataExpression {
        self.engine.rewrite(&mut context.engine, term)
    }

    fn rewrite_with<S: RewriteSubstitution>(
        &self,
        context: &mut DataRewriterContext,
        term: &DataExpression,
        sigma: &S,
    ) -> DataExpression {
        self.engine.rewrite_with(&mut context.engine, term, sigma)
    }
}

/// An [InnerDataRewriter] together with one context, for use on a single thread.
pub struct DataRewriter {
    rewriter: InnerDataRewriter,
    context: DataRewriterContext,
}

impl DataRewriter {
    /// Constructs a rewriter of the given `kind`, see [InnerDataRewriter::new].
    pub fn new(kind: RewriterKind, data_specification: &Mcrl2DataSpecification) -> Result<Self, MercError> {
        InnerDataRewriter::new(kind, data_specification).map(Self::from)
    }

    /// Enumerates the values of `vars` for which `body` rewrites to `true`, see
    /// [InnerDataRewriter::enumerate]. `consume` also gets the inner rewriter, since this one is
    /// borrowed by the enumeration.
    pub fn enumerate<F, B>(&mut self, vars: &[DataVariable], body: &DataExpression, mut consume: F) -> Outcome<B>
    where
        F: FnMut(&InnerDataRewriter, &mut DataRewriterContext, &Solution<'_>) -> ControlFlow<B>,
    {
        let rewriter = &self.rewriter;
        rewriter.enumerate(&mut self.context, vars, body, |context, solution| {
            consume(rewriter, context, solution)
        })
    }

    /// Returns the metrics of the last rewrite, for the engines that gather them.
    pub fn metrics(&self) -> Option<&RewriteMetrics> {
        self.context.metrics()
    }
}

impl From<InnerDataRewriter> for DataRewriter {
    fn from(rewriter: InnerDataRewriter) -> Self {
        let context = rewriter.create_context();
        DataRewriter { rewriter, context }
    }
}

impl Rewriter for DataRewriter {
    fn rewrite(&mut self, term: &DataExpression) -> DataExpression {
        self.rewriter.rewrite(&mut self.context, term)
    }

    fn rewrite_with<S: RewriteSubstitution>(&mut self, term: &DataExpression, sigma: &S) -> DataExpression {
        self.rewriter.rewrite_with(&mut self.context, term, sigma)
    }
}
