use std::borrow::Cow;

use ahash::AHashSet;
use merc_aterm::Term;
use merc_data::BinderType;
use merc_data::DataAbstraction;
use merc_data::DataExpression;
use merc_data::DataExpressionKind;
use merc_data::DataExpressionRef;
use merc_data::DataVariable;
use merc_data::DataVariableRef;
use merc_data::DataWhereClause;
use merc_data::DataWhrDecl;
use merc_data::collect_variables;
use merc_data::free_variables;
use merc_data::is_closed;

use crate::Rewriter;
use crate::utilities::RewriteSubstitution;
use crate::utilities::apply_substitution;

/// A rewriter that can rewrite the body of a binder and decide the quantifiers among them.
pub trait BinderRewriter: Rewriter {
    /// Returns a term equivalent to `binder variables . body`, where `body` is in normal form,
    /// or `None` to keep the quantifier as it is, which is the default. See
    /// [crate::Enumerator::decide].
    fn decide(
        &mut self,
        _binder: BinderType,
        _variables: &[DataVariable],
        _body: &DataExpression,
    ) -> Option<DataExpression> {
        None
    }
}

/// The state a rewriter keeps for the binders it rewrites.
pub(crate) struct BinderState<F> {
    /// One search frame per quantifier nesting depth, reused between searches.
    pub frames: Vec<F>,
}

impl<F> Default for BinderState<F> {
    fn default() -> Self {
        BinderState { frames: Vec::new() }
    }
}

/// Returns the variable of the sort of `variable` that is named `<name>@<k>` for the smallest `k`
/// for which `is_used` does not hold, where `<name>` is the name of `variable` without such a
/// suffix.
///
/// It only depends on its arguments, so rewriting a term twice gives the same term. The `@` cannot
/// occur there in a parsed identifier.
fn fresh_variable<F: Fn(&DataVariable) -> bool>(variable: &DataVariable, is_used: F) -> DataVariable {
    let name = variable.name();
    let name = match name.rsplit_once('@') {
        Some((prefix, index)) if !prefix.is_empty() && index.parse::<usize>().is_ok() => prefix,
        _ => name,
    };

    (0..)
        .map(|index: usize| DataVariable::with_sort(format!("{name}@{index}").as_str(), variable.sort()))
        .find(|candidate| !is_used(candidate))
        .expect("finitely many variables are used")
}

/// Rewrites `term`, a binder or a where clause, under `sigma`, and returns its normal form.
///
/// `range` must be `sigma.range()`, see [rewrite_binder].
pub(crate) fn rewrite_scope<R: BinderRewriter, S: RewriteSubstitution>(
    rewriter: &mut R,
    term: &DataExpression,
    sigma: &S,
    range: &AHashSet<DataVariable>,
) -> DataExpression {
    match term.kind() {
        DataExpressionKind::Abstraction(binder) => rewrite_binder(rewriter, &binder.protect(), sigma, range),
        DataExpressionKind::WhereClause(clause) => rewrite_where_clause(rewriter, &clause.protect(), sigma, range),
        _ => unreachable!("only binders and where clauses have a scope: {term}"),
    }
}

/// Rewrites `body whr x1 = e1, .., xn = en end` under `sigma`, to the normal form of `body` in which
/// `xi` stands for the normal form of `ei` and any other variable for its image under `sigma`. The
/// `xi` are not bound in the result, so nothing has to be renamed for them.
fn rewrite_where_clause<R: BinderRewriter, S: RewriteSubstitution>(
    rewriter: &mut R,
    clause: &DataWhereClause,
    sigma: &S,
    range: &AHashSet<DataVariable>,
) -> DataExpression {
    let mut bound = Vec::new();
    let mut images = Vec::new();
    for declaration in clause.declarations().iter() {
        bound.push(declaration.variable().protect());
        images.push(rewriter.rewrite_with(&declaration.expression().protect(), sigma));
    }

    let mut range = Cow::Borrowed(range);
    for image in &images {
        if !is_closed(image) {
            collect_variables(image, range.to_mut());
        }
    }
    let scope = Scope {
        bound,
        images,
        outer: sigma,
        range,
    };
    rewriter.rewrite_with(&clause.body().protect(), &scope)
}

/// Replaces the free variables of `term`, a binder or a where clause, by their images under `outer`,
/// without capturing the variables of these images. The result is not rewritten.
pub(crate) fn substitute_scope(term: &DataExpression, outer: &dyn RewriteSubstitution) -> DataExpression {
    let range = outer.range();
    match term.kind() {
        DataExpressionKind::Abstraction(binder) => {
            let scope = Scope::new(binder.variables().to_vec(), term, outer, &range);
            let body = apply_substitution(&binder.body().protect(), &scope);
            DataAbstraction::new(binder.binder_type(), &scope.renamed(), body).into()
        }
        DataExpressionKind::WhereClause(clause) => {
            let declarations = clause.declarations();
            let bound = declarations.iter().map(|x| x.variable().protect()).collect();
            let scope = Scope::new(bound, term, outer, &range);
            let body = apply_substitution(&clause.body().protect(), &scope);
            let declarations: Vec<DataWhrDecl> = declarations
                .iter()
                .zip(scope.renamed())
                .map(|(declaration, variable)| {
                    DataWhrDecl::new(variable, apply_substitution(&declaration.expression().protect(), outer))
                })
                .collect();
            DataWhereClause::new(body, &declarations).into()
        }
        _ => unreachable!("only binders and where clauses have a scope: {term}"),
    }
}

/// Rewrites a binder `Q x1, .., xn . body` (`Q` being `exists`, `forall`, `lambda`, ...) under
/// `sigma`, and returns a normal form of the binder with `sigma` applied to it.
///
/// The body is rewritten under the [Scope] of the binder, which applies `sigma` without
/// capturing its images, after which an `exists`/`forall` is handed to
/// [BinderRewriter::decide]. Lambdas and comprehensions are rebuilt over their rewritten body. A
/// lambda is applied elsewhere, once it is a normal form.
///
/// The result only depends on the binder, the images of its free variables and the rewrite rules.
///
/// `range` must be `sigma.range()`. It is passed in so that a caller that rewrites several
/// binders under the same `sigma`, such as the siblings in `f(exists x . g(x), exists y . h(y))`,
/// computes it only once.
fn rewrite_binder<R: BinderRewriter, S: RewriteSubstitution>(
    rewriter: &mut R,
    abstraction: &DataAbstraction,
    sigma: &S,
    range: &AHashSet<DataVariable>,
) -> DataExpression {
    let binder = abstraction.binder_type();
    let body = abstraction.body().protect();

    let scope = Scope::new(abstraction.variables().to_vec(), abstraction, sigma, range);
    let body = rewriter.rewrite_with(&body, &scope);
    let renamed = scope.renamed();

    if matches!(binder, BinderType::Exists | BinderType::Forall)
        && let Some(result) = rewriter.decide(binder, &renamed, &body)
    {
        return result;
    }

    DataAbstraction::new(binder, &renamed, body).into()
}

/// The substitution under which the body of a binder `Q x1, .., xn . body` is rewritten. It
/// is a new substitution that wraps the enclosing one, `outer`, which is left unchanged:
///
/// - a bound variable `xi` is mapped to `images[i]`, and `outer` is never asked for it;
/// - any other variable is mapped as by `outer`.
///
/// For a where clause, `images[i]` is the value of `xi`. For a binder, each `images[i]` is `xi` itself, unless `xi` occurs free in the image under `outer` of a free
/// variable of the binder. Then a bound `xi` would capture that occurrence, so it is renamed to an
/// `xi@k` that occurs in none of these images, nor in the binder.
/// For example, `exists y . f(x, y)` under `outer = {x := y}` is
/// rewritten as `exists y@0 . f(y, y@0)`: `x` gets its image `y` from `outer`, and the bound `y`
/// is mapped to `y@0`. Mapping an unrenamed `xi` to itself is what keeps `outer` from replacing
/// it.
///
/// `range` holds the variables that occur in the images of this substitution: those of
/// `outer`, plus the fresh names. It borrows the range of `outer`, and is only copied when a
/// variable is renamed. A nested binder reads it instead of traversing all images again.
struct Scope<'a> {
    /// The bound variables `x1, .., xn`.
    bound: Vec<DataVariable>,
    /// What each bound variable is mapped to in the body. For a binder this is the variable that is
    /// bound in the result.
    images: Vec<DataExpression>,
    outer: &'a dyn RewriteSubstitution,
    range: Cow<'a, AHashSet<DataVariable>>,
}

impl<'a> Scope<'a> {
    /// Returns the scope in which `term` binds the variables `bound`, inside `outer`, where `range`
    /// must be `outer.range()`.
    fn new<'b, 'c, T: Term<'b, 'c>>(
        bound: Vec<DataVariable>,
        term: &'c T,
        outer: &'a dyn RewriteSubstitution,
        range: &'a AHashSet<DataVariable>,
    ) -> Self {
        let mut range = Cow::Borrowed(range);
        let mut renamed: Vec<DataVariable> = bound.clone();

        // The range contains every variable that is introduced, so the binder is only traversed when
        // it may capture one.
        if bound.iter().any(|variable| range.contains(variable)) {
            let mut introduced: AHashSet<DataVariable> = AHashSet::new();
            for variable in free_variables(term) {
                match outer.get(&variable.copy()) {
                    Some(image) => introduced.extend(free_variables(&image)),
                    None => {
                        introduced.insert(variable);
                    }
                }
            }

            for index in 0..renamed.len() {
                if introduced.contains(&bound[index]) {
                    let fresh = fresh_variable(&bound[index], |candidate| {
                        introduced.contains(candidate) || bound.contains(candidate) || renamed.contains(candidate)
                    });
                    range.to_mut().insert(fresh.clone());
                    renamed[index] = fresh;
                }
            }
        }

        Scope {
            bound,
            images: renamed.into_iter().map(DataExpression::from).collect(),
            outer,
            range,
        }
    }

    /// Returns the variables that the bound variables are renamed to, for a scope from
    /// [Scope::new].
    fn renamed(&self) -> Vec<DataVariable> {
        self.images
            .iter()
            .map(|image| DataVariable::from(image.clone()))
            .collect()
    }
}

impl RewriteSubstitution for Scope<'_> {
    fn get<'a>(&'a self, variable: &DataVariableRef<'_>) -> Option<DataExpressionRef<'a>> {
        match self.bound.iter().position(|bound| bound.copy() == *variable) {
            Some(index) => Some(self.images[index].copy()),
            None => self.outer.get(variable),
        }
    }

    fn for_each_binding(&self, f: &mut dyn FnMut(&DataVariableRef<'_>, &DataExpressionRef<'_>)) {
        for (variable, image) in self.bound.iter().zip(&self.images) {
            f(&variable.copy(), &image.copy());
        }
        self.outer.for_each_binding(f);
    }

    fn range(&self) -> Cow<'_, AHashSet<DataVariable>> {
        Cow::Borrowed(&self.range)
    }
}
