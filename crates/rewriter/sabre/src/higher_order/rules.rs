#![forbid(unsafe_code)]

use ahash::AHashMap;
use ahash::AHashSet;
use merc_aterm::Term;
use merc_data::BinderType;
use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::DataExpressionKind;
use merc_data::DataExpressionRef;
use merc_data::DataFunctionSymbol;
use merc_data::DataFunctionSymbolRef;
use merc_data::is_basic_sort;
use merc_data::is_data_function_symbol;

use crate::RewriteSpecification;
use crate::Rule;
use crate::utilities::Replacement;

/// What a rewriter has to know about the higher-order rules of a specification, whose
/// left-hand sides [HigherOrder::prepare] makes first order.
#[derive(Default)]
pub struct HigherOrder {
    /// The curried left-hand sides, by the operation id of their innermost head symbol.
    curried: AHashMap<usize, Vec<Curried>>,
    /// The operation ids of [Curried::symbol].
    uncurried: AHashSet<usize>,
    /// The operation ids of the symbols of a function sort with a rule for the symbol itself, such
    /// as `f = lambda x . x`.
    rewritten_heads: AHashSet<usize>,
}

/// The shape of a curried application such as `f(x, y)(z)`, which is matched as one application
/// of `symbol` to all arguments.
pub(crate) struct Curried {
    /// A symbol that occurs in no term, for the application `symbol(x, y, z)`.
    pub symbol: DataFunctionSymbol,
    head: DataFunctionSymbol,
    /// The number of arguments of every application, from the innermost one: 2 and 1.
    groups: Vec<usize>,
}

/// How a normal form is applied to arguments, see [HigherOrder::classify].
pub(crate) enum Application<'a> {
    /// The body of the lambda is rewritten with the arguments as the values of its variables.
    Lambda,
    /// The function symbol is applied as usual.
    Symbol,
    /// The innermost head is a function symbol, and the application has the shape of a curried
    /// left-hand side.
    Curried(&'a Curried),
    /// No rule applies, so the application is a normal form.
    NormalForm,
}

impl HigherOrder {
    /// Returns `spec` with every rule `f(p..)(q..) = r` replaced by `f'(p.., q..) = r`, for a new
    /// symbol `f'` that depends on `f` and on how many arguments every application has.
    ///
    /// # Postconditions
    ///
    /// An application that matches the left-hand side of a curried rule has the shape of one of
    /// `HigherOrder::curried`, and the symbol of that shape applied to all its arguments matches
    /// the rule that replaces it, with the same values for its variables.
    pub fn prepare(spec: &RewriteSpecification) -> (RewriteSpecification, HigherOrder) {
        let mut result = HigherOrder::default();
        let rules = spec.rewrite_rules().iter().map(|rule| result.uncurry(rule)).collect();
        (spec.with_rules(rules), result)
    }

    /// Returns `rule`, with its left-hand side uncurried if it is curried, and records it.
    fn uncurry(&mut self, rule: &Rule) -> Rule {
        if let DataExpressionKind::FunctionSymbol(symbol) = rule.lhs.kind()
            // A constant of a basic sort is never applied. Leaving it out keeps the set empty for
            // nearly every specification.
            && !is_basic_sort(&symbol.sort())
        {
            self.rewritten_heads.insert(symbol.operation_id());
        }

        let lhs = rule.lhs.copy();
        let (head, groups) = curried_groups(&lhs);
        if groups.len() < 2 || !is_data_function_symbol(&head) {
            return rule.clone();
        }

        let head = DataFunctionSymbol::from(head.protect());
        let shapes = self.curried.entry(head.operation_id()).or_default();
        let index = shapes
            .iter()
            .position(|curried| curried.groups == groups)
            .unwrap_or_else(|| {
                let shape: Vec<String> = groups.iter().map(usize::to_string).collect();
                // An identifier has no `@` after its first character.
                let name = format!("{}@{}", head.name().value(), shape.join("@"));
                shapes.push(Curried {
                    symbol: DataFunctionSymbol::with_sort(name.as_str(), head.sort()),
                    head,
                    groups,
                });
                shapes.len() - 1
            });

        let symbol = &shapes[index].symbol;
        self.uncurried.insert(symbol.operation_id());
        Rule::with_condition(
            rule.conditions.clone(),
            DataApplication::with_args(symbol, &curried_arguments(&lhs)).into(),
            rule.rhs.clone(),
        )
    }

    /// Returns how `head`, a normal form, is applied to `arity` arguments.
    pub(crate) fn classify(&self, head: &DataExpressionRef<'_>, arity: usize) -> Application<'_> {
        match head.kind() {
            // A lambda with another number of variables is not well typed, and is left as it is.
            DataExpressionKind::Abstraction(lambda)
                if lambda.binder_type() == BinderType::Lambda && lambda.variables().iter().count() == arity =>
            {
                Application::Lambda
            }
            DataExpressionKind::FunctionSymbol(_) => Application::Symbol,
            DataExpressionKind::Application(_) => self
                .curried(head, arity)
                .map_or(Application::NormalForm, Application::Curried),
            DataExpressionKind::Abstraction(_)
            | DataExpressionKind::Variable(_)
            | DataExpressionKind::MachineNumber(_)
            | DataExpressionKind::WhereClause(_) => Application::NormalForm,
        }
    }

    /// Returns true iff `term` is rewritten by [rewrite_value](super::rewrite_value): a binder, a
    /// where clause, or an application whose head has to be rewritten before it is matched. Any
    /// other term is a variable, a machine number, or a function symbol with its arguments.
    pub fn is_value(&self, term: &DataExpressionRef<'_>) -> bool {
        match term.kind() {
            DataExpressionKind::Abstraction(_) | DataExpressionKind::WhereClause(_) => true,
            DataExpressionKind::Application(application) => {
                !is_data_function_symbol(&application.arg(0)) || self.is_rewritten_head(term)
            }
            DataExpressionKind::Variable(_)
            | DataExpressionKind::MachineNumber(_)
            | DataExpressionKind::FunctionSymbol(_) => false,
        }
    }

    /// Returns true iff a rule rewrites `symbol` by itself, such as `f = lambda x . x`.
    pub fn is_rewritten_symbol(&self, symbol: &DataFunctionSymbolRef<'_>) -> bool {
        self.rewritten_heads.contains(&symbol.operation_id())
    }

    /// Returns the shape of the curried left-hand sides that `head` applied to `arity` more
    /// arguments has, if there are any.
    pub(crate) fn curried(&self, head: &DataExpressionRef<'_>, arity: usize) -> Option<&Curried> {
        if self.curried.is_empty() {
            return None;
        }

        let (symbol, groups) = curried_groups(head);
        let DataExpressionKind::FunctionSymbol(symbol) = symbol.kind() else {
            return None;
        };
        self.curried.get(&symbol.operation_id())?.iter().find(
            |curried| matches!(curried.groups.split_last(), Some((last, first)) if *last == arity && *first == groups),
        )
    }

    /// Returns true iff `term` applies a function symbol that a rule rewrites by itself, so that
    /// its head has to be rewritten before it is matched.
    pub(crate) fn is_rewritten_head(&self, term: &DataExpressionRef<'_>) -> bool {
        if self.rewritten_heads.is_empty() {
            return false;
        }

        let DataExpressionKind::Application(application) = term.kind() else {
            return false;
        };
        is_data_function_symbol(&application.arg(0)) && self.is_rewritten_symbol(&application.data_function_symbol())
    }

    /// Returns true iff the symbol with this operation id is only matched with arguments that are
    /// normal forms, because it is applied by [apply_value](super::apply_value).
    pub(crate) fn is_applied_as_value(&self, operation_id: usize) -> bool {
        self.uncurried.contains(&operation_id) || self.rewritten_heads.contains(&operation_id)
    }

    /// Returns what a right-hand side has in place of `term` if [HigherOrder::is_rewritten_head]:
    /// the arguments and the head, and the application of that head.
    pub(crate) fn replacement<H>(&self, term: &DataExpressionRef<'_>) -> Option<Vec<Replacement<H>>> {
        if !self.is_rewritten_head(term) {
            return None;
        }

        let arguments = term.data_arguments();
        let arity = arguments.len();
        let mut replacement: Vec<Replacement<H>> = arguments
            .map(|argument| Replacement::Term(argument.protect()))
            .collect();
        replacement.push(Replacement::Term(term.data_head().protect()));
        replacement.push(Replacement::ApplyValue { arity });
        Some(replacement)
    }
}

impl Curried {
    /// Returns the number of arguments of all applications together.
    pub fn arity(&self) -> usize {
        self.groups.iter().sum()
    }

    /// Returns the curried application to `arguments`, those of all its applications in order.
    pub fn apply<'a, I>(&self, mut arguments: I) -> DataExpression
    where
        I: Iterator<Item = DataExpressionRef<'a>>,
    {
        let mut result = DataExpression::from(self.head.clone());
        for arity in &self.groups {
            let group: Vec<DataExpressionRef<'a>> = arguments.by_ref().take(*arity).collect();
            result = DataApplication::with_args(&result, &group).into();
        }
        result
    }
}

/// Returns the innermost head of `term`, and the number of arguments of every application around
/// it, from the innermost one.
fn curried_groups<'a>(term: &DataExpressionRef<'a>) -> (DataExpressionRef<'a>, Vec<usize>) {
    let mut head = term.copy();
    let mut groups = Vec::new();
    while let DataExpressionKind::Application(application) = head.kind() {
        groups.push(application.data_arguments().len());
        head = head.arg(0).into();
    }
    groups.reverse();
    (head, groups)
}

/// Returns the arguments of all applications around the innermost head of `term`, from the
/// innermost one.
pub(crate) fn curried_arguments(term: &DataExpressionRef<'_>) -> Vec<DataExpression> {
    let mut applications = Vec::new();
    let mut head = term.copy();
    while let DataExpressionKind::Application(_) = head.kind() {
        applications.push(head.copy());
        head = head.arg(0).into();
    }

    let mut arguments = Vec::new();
    for application in applications.iter().rev() {
        arguments.extend(application.data_arguments().map(|argument| argument.protect()));
    }
    arguments
}

#[cfg(test)]
mod tests {
    use merc_data::DataApplication;
    use merc_data::DataExpression;
    use merc_data::DataFunctionSymbol;

    use super::HigherOrder;
    use super::curried_arguments;
    use crate::RewriteSpecification;
    use crate::Rule;

    /// `head(arguments..)`, for constants with the given names.
    fn apply(head: &DataExpression, arguments: &[&str]) -> DataExpression {
        let arguments: Vec<DataExpression> = arguments
            .iter()
            .map(|name| DataFunctionSymbol::new(*name).into())
            .collect();
        DataApplication::with_args(head, &arguments).into()
    }

    /// A shape is only found for the same grouping of the arguments as in the left-hand side, and
    /// applying it to all arguments gives the same term.
    #[test]
    fn test_curried_left_hand_sides_are_found_by_their_shape() {
        let f: DataExpression = DataFunctionSymbol::new("f").into();
        let head = apply(&f, &["a", "b"]);
        let lhs = apply(&head, &["c"]);

        let spec = RewriteSpecification::new(vec![Rule::new(lhs.clone(), f.clone())]);
        let (prepared, higher_order) = HigherOrder::prepare(&spec);

        let curried = higher_order.curried(&head.copy(), 1).expect("a rule has this shape");
        let expected = apply(&curried.symbol.clone().into(), &["a", "b", "c"]);
        assert_eq!(prepared.rewrite_rules()[0].lhs, expected);

        let arguments = curried_arguments(&lhs.copy());
        assert_eq!(curried.apply(arguments.iter().map(|argument| argument.copy())), lhs);

        assert!(higher_order.curried(&head.copy(), 2).is_none());
        assert!(higher_order.curried(&apply(&f, &["a"]).copy(), 2).is_none());
        assert!(higher_order.curried(&f.copy(), 3).is_none());
    }
}
