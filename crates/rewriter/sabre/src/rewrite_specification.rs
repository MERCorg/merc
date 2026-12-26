#![forbid(unsafe_code)]

use std::fmt;

use ahash::AHashSet;
use itertools::Itertools;
use merc_data::DataExpression;
use merc_data::DataFunctionSymbol;
use merc_data::Mcrl2DataSpecification;
use merc_data::NativeOperation;
use merc_utilities::MercError;

/// A rewrite specification is a set of rewrite rules, given by [Rule], plus
/// the operations that are evaluated natively.
#[derive(Debug, Default, Clone)]
pub struct RewriteSpecification {
    rewrite_rules: Vec<Rule>,
    native_symbols: Vec<(DataFunctionSymbol, NativeOperation)>,
}

impl RewriteSpecification {
    /// Create a new rewrite specification from the given rewrite rules, with
    /// no native operations available.
    pub fn new(rewrite_rules: Vec<Rule>) -> RewriteSpecification {
        RewriteSpecification {
            rewrite_rules,
            native_symbols: Vec::new(),
        }
    }

    /// Builds a rewrite specification from the equations of a fully typed
    /// mCRL2 data specification, e.g. the output of
    /// `merc_lowering::lower_data_specification`.
    ///
    /// A conditional equation `condition -> lhs = rhs` becomes a rule with a
    /// single condition that the (rewritten) condition equals the `Bool`
    /// literal `true`, matching how the mCRL2 rewriter treats equation
    /// conditions.
    ///
    /// The native operations among `spec.constructors()` (`@zero_word`,
    /// `@succ_word`) and `spec.mappings()` (the rest) are carried along as
    /// [`RewriteSpecification::native_symbols`] — they have no equations of
    /// their own (they are `defined_by_code`), so they would otherwise be
    /// invisible to a rewrite engine built from this specification.
    pub fn from_data_specification(spec: &Mcrl2DataSpecification) -> RewriteSpecification {
        let true_literal = DataExpression::bool_literal(true);

        let rewrite_rules = spec
            .equations()
            .iter()
            .map(|equation| {
                let conditions = match equation.condition() {
                    Some(condition) => vec![Condition::new(condition.protect(), true_literal.clone(), true)],
                    None => Vec::new(),
                };

                Rule::with_condition(conditions, equation.lhs().protect(), equation.rhs().protect())
            })
            .collect();

        // Resolving a name to a `NativeOperation` happens exactly once per native
        // symbol, here — every downstream consumer (the `SetAutomaton`, built
        // per state, per symbol) looks the operation up by the symbol's
        // identity instead of ever re-parsing its name.
        let native_symbols = spec
            .constructors()
            .iter()
            .chain(spec.mappings())
            .filter_map(|symbol| NativeOperation::from_name(symbol.name().value()).map(|op| (symbol.clone(), op)))
            .collect();

        RewriteSpecification {
            rewrite_rules,
            native_symbols,
        }
    }

    /// Returns a specification with the given rules, and the native operations of this one.
    pub(crate) fn with_rules(&self, rewrite_rules: Vec<Rule>) -> RewriteSpecification {
        RewriteSpecification {
            rewrite_rules,
            native_symbols: self.native_symbols.clone(),
        }
    }

    /// Returns the rewrite rules of this specification.
    pub fn rewrite_rules(&self) -> &[Rule] {
        &self.rewrite_rules
    }

    /// Returns the native operations available to this
    /// specification, paired with their correctly-sorted function symbols.
    pub fn native_symbols(&self) -> &[(DataFunctionSymbol, NativeOperation)] {
        &self.native_symbols
    }
}

/// A condition of a conditional rewrite rule.
///
/// Either `lhs == rhs` or `lhs != rhs` depending on equality being true.
#[derive(Clone, Debug, Eq, Hash, PartialEq, Ord, PartialOrd)]
pub struct Condition {
    pub lhs: DataExpression,
    pub rhs: DataExpression,
    pub equality: bool,
}

impl Condition {
    /// Create a new condition with the given left-hand side, right-hand side and equality.
    pub fn new(lhs: DataExpression, rhs: DataExpression, equality: bool) -> Condition {
        Condition { lhs, rhs, equality }
    }
}

/// A rewrite rule.
#[derive(Debug, Clone, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct Rule {
    /// A conjunction of clauses
    pub conditions: Vec<Condition>,
    pub lhs: DataExpression,
    pub rhs: DataExpression,
}

impl Rule {
    /// Create a rewrite rule with the given conditions, left-hand side and right-hand side.
    pub fn with_condition(conditions: Vec<Condition>, lhs: DataExpression, rhs: DataExpression) -> Rule {
        Rule { conditions, lhs, rhs }
    }

    /// Create a rewrite rule without conditions.
    pub fn new(lhs: DataExpression, rhs: DataExpression) -> Rule {
        Rule {
            conditions: Vec::new(),
            lhs,
            rhs,
        }
    }

    /// Parses the rewrite rule `lhs = rhs`, in which the names in `variables` are variables, see
    /// [DataExpression::from_string_untyped]. The terms of the rule are untyped.
    ///
    /// # Errors
    ///
    /// When `lhs` or `rhs` does not parse.
    pub fn from_string(lhs: &str, rhs: &str, variables: &[&str]) -> Result<Rule, MercError> {
        let variables = variables.iter().map(|variable| variable.to_string()).collect();
        Ok(Rule::new(
            DataExpression::from_string_untyped(lhs, &variables)?,
            DataExpression::from_string_untyped(rhs, &variables)?,
        ))
    }

    /// Parses the rewrite rule `lhs = rhs` that applies under `condition`, which consists of the
    /// arguments of [Condition::new]. Otherwise as [Rule::from_string].
    ///
    /// # Errors
    ///
    /// When one of the terms does not parse.
    pub fn from_string_with_condition(
        condition: (&str, &str, bool),
        lhs: &str,
        rhs: &str,
        variables: &[&str],
    ) -> Result<Rule, MercError> {
        let (left, right, equality) = condition;
        let names: AHashSet<String> = variables.iter().map(|variable| variable.to_string()).collect();
        let condition = Condition::new(
            DataExpression::from_string_untyped(left, &names)?,
            DataExpression::from_string_untyped(right, &names)?,
            equality,
        );
        Ok(Rule {
            conditions: vec![condition],
            ..Rule::from_string(lhs, rhs, variables)?
        })
    }
}

impl fmt::Display for RewriteSpecification {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for rule in &self.rewrite_rules {
            writeln!(f, "{rule}")?;
        }
        Ok(())
    }
}

impl fmt::Display for Rule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.conditions.is_empty() {
            write!(f, "{} = {}", self.lhs, self.rhs)
        } else {
            write!(
                f,
                "{} -> {} = {}",
                self.conditions.iter().format(", "),
                self.lhs,
                self.rhs
            )
        }
    }
}

impl fmt::Display for Condition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.equality {
            write!(f, "{} == {}", self.lhs, self.rhs)
        } else {
            write!(f, "{} <> {}", self.lhs, self.rhs)
        }
    }
}

#[cfg(test)]
mod tests {
    use merc_data::Mcrl2DataSpecification;
    use merc_lowering::lower_data_specification;
    use merc_syntax::UntypedDataSpecification;
    use merc_typecheck::DataSpecification;

    use crate::RewriteSpecification;
    use crate::Rule;

    /// Parses and type-checks the given mCRL2 data specification text.
    fn lower(source: &str) -> Mcrl2DataSpecification {
        let untyped = UntypedDataSpecification::parse(source).unwrap();
        let data_spec = DataSpecification::from_untyped(untyped).unwrap();
        lower_data_specification(&data_spec)
    }

    #[test]
    #[cfg_attr(miri, ignore)] // miri is too slow to run this test
    fn test_from_data_specification_unconditional_equation() {
        let spec = RewriteSpecification::from_data_specification(&lower(
            "map f: Nat -> Nat;
             var x: Nat;
             eqn f(x) = x;",
        ));

        let rules = rules_for_f(&spec);
        assert_eq!(rules.len(), 1);
        assert!(rules[0].conditions.is_empty());
        assert_eq!(rules[0].lhs.to_string(), "f(x)");
        assert_eq!(rules[0].rhs.to_string(), "x");
    }

    #[test]
    #[cfg_attr(miri, ignore)] // miri is too slow to run this test
    fn test_from_data_specification_conditional_equation() {
        let spec = RewriteSpecification::from_data_specification(&lower(
            "map f: Nat -> Nat;
             var x: Nat;
             eqn x == 0 -> f(x) = x;",
        ));

        let rules = rules_for_f(&spec);
        assert_eq!(rules.len(), 1);
        assert_eq!(rules[0].lhs.to_string(), "f(x)");
        assert_eq!(rules[0].rhs.to_string(), "x");
        assert_eq!(rules[0].conditions.len(), 1);
        assert!(rules[0].conditions[0].equality);
        assert_eq!(rules[0].conditions[0].lhs.to_string(), "==(x, @c0)");
        assert_eq!(rules[0].conditions[0].rhs.to_string(), "true");
    }

    /// Returns the rules of `spec` whose left-hand side has head symbol `f`.
    fn rules_for_f(spec: &RewriteSpecification) -> Vec<&Rule> {
        spec.rewrite_rules()
            .iter()
            .filter(|rule| rule.lhs.to_string().starts_with("f("))
            .collect()
    }
}
