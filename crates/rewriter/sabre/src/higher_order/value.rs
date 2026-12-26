#![forbid(unsafe_code)]

use merc_data::BinderType;
use merc_data::DataAbstraction;
use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::DataExpressionKind;

use super::Application;
use super::HigherOrder;
use super::curried_arguments;
use crate::binder::BinderRewriter;
use crate::binder::rewrite_scope;
use crate::utilities::RewriteSubstitution;
use crate::utilities::SliceSubstitution;

/// A rewriter for terms that apply function symbols, which [rewrite_value] and
/// [apply_normal_forms] extend to all terms.
///
/// This is for the rewriters that build every term that they rewrite. The rewriting machine has the
/// arguments of a redex on its stack instead.
pub trait RedexRewriter: BinderRewriter {
    /// Returns the normal form of `redex`, a function symbol applied to normal forms, which is
    /// `redex` itself if no rule matches it.
    ///
    /// The rules for the symbol itself, such as `f = lambda x . x`, are not tried for its
    /// application.
    fn rewrite_redex(&mut self, redex: &DataExpression) -> DataExpression;
}

/// Returns the normal form of `term` under `sigma`, for a term for which
/// [HigherOrder::is_value] holds.
pub fn rewrite_value<R: RedexRewriter, S: RewriteSubstitution>(
    rewriter: &mut R,
    higher_order: &HigherOrder,
    term: &DataExpression,
    sigma: &S,
) -> DataExpression {
    debug_assert!(higher_order.is_value(&term.copy()), "{term} is not a value");
    if !matches!(term.kind(), DataExpressionKind::Application(_)) {
        return rewrite_scope(rewriter, term, sigma, &sigma.range());
    }

    let arguments: Vec<DataExpression> = term
        .data_arguments()
        .map(|argument| rewriter.rewrite_with(&argument.protect(), sigma))
        .collect();
    let head = rewriter.rewrite_with(&term.data_head().protect(), sigma);
    apply_normal_forms(rewriter, higher_order, &head, &arguments)
}

/// Returns the normal form of `head` applied to `arguments`.
///
/// # Preconditions
///
/// The head and its arguments are normal forms.
pub fn apply_normal_forms<R: RedexRewriter>(
    rewriter: &mut R,
    higher_order: &HigherOrder,
    head: &DataExpression,
    arguments: &[DataExpression],
) -> DataExpression {
    match higher_order.classify(&head.copy(), arguments.len()) {
        Application::Lambda => {
            let lambda = DataAbstraction::from(head.clone());
            debug_assert_eq!(lambda.binder_type(), BinderType::Lambda);
            let variables = lambda.variables().to_vec();
            rewriter.rewrite_with(&lambda.body().protect(), &SliceSubstitution::new(&variables, arguments))
        }
        Application::Symbol => rewriter.rewrite_redex(&DataApplication::with_args(head, arguments).into()),
        Application::Curried(curried) => {
            let mut all = curried_arguments(&head.copy());
            all.extend_from_slice(arguments);
            let redex: DataExpression = DataApplication::with_args(&curried.symbol, &all).into();

            // The symbol occurs in no right-hand side, so the redex is only returned if no rule
            // matches it.
            let result = rewriter.rewrite_redex(&redex);
            if result == redex {
                DataApplication::with_args(head, arguments).into()
            } else {
                result
            }
        }
        Application::NormalForm => DataApplication::with_args(head, arguments).into(),
    }
}
