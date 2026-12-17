use log::info;

use merc_aterm::ATerm;
use merc_data::DataExpression;
use merc_data::to_untyped_data_expression;
use merc_rewriter::DataRewriter;
use merc_rewriter::InnerDataRewriter;
use merc_rewriter::RewriterKind;
use merc_sabre::RewriteSpecification;
use merc_sabre::Rewriter;
use merc_utilities::MercError;
use merc_utilities::Timing;

/// Rewrites the given REC specification.
///
/// The terms of a REC specification are untyped aterms, so each is first
/// converted into the untyped [DataExpression] form the rewriters expect; an
/// mCRL2 specification instead supplies already type-checked and lowered terms
/// to [rewrite_terms] directly.
pub fn rewrite_rec(
    kind: RewriterKind,
    spec: &RewriteSpecification,
    syntax_terms: &[ATerm],
    output: bool,
    timing: &Timing,
) -> Result<(), MercError> {
    let terms: Vec<DataExpression> = syntax_terms
        .iter()
        .map(|term| to_untyped_data_expression(term.clone(), None))
        .collect();

    let rewriter = timing.measure("rewriter_construction", || InnerDataRewriter::from_rules(kind, spec))?;
    rewrite_terms(&mut DataRewriter::from(rewriter), &terms, output, timing);
    Ok(())
}

/// Rewrites every term to normal form with `rewriter`, printing the results when `output` is set,
/// and logs the metrics of each rewrite for an engine that gathers them.
pub fn rewrite_terms(rewriter: &mut DataRewriter, terms: &[DataExpression], output: bool, timing: &Timing) {
    timing.measure("rewrite_rec", || {
        for term in terms {
            let result = rewriter.rewrite(term);
            if output {
                println!("{}", result)
            }
            if cfg!(feature = "metrics")
                && let Some(metrics) = rewriter.metrics()
            {
                info!("metrics: {metrics:#}");
            }
        }
    });
}
