use crate::Pbes;
use crate::PbesExpression;

/// The two kinds of counter-example equations in a PBES.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CounterExampleKind {
    /// The equations whose instantiations form a witness: the set 𝒵+ of Stramaglia et al.,
    /// Efficient Evidence Generation for Modal µ-Calculus Model Checking (TACAS 2025). Their
    /// solution is `true`.
    Positive,

    /// The equations whose instantiations form a counterexample: the set 𝒵- of the same paper.
    /// Their solution is `false`.
    Negative,
}

impl CounterExampleKind {
    /// Returns the kind of the counter-example variable named `name`, or `None` if `name` is not
    /// a counter-example name. The names are `Zpos_<index>_<suffix>` for
    /// [CounterExampleKind::Positive] and `Zneg_<index>_<suffix>` for
    /// [CounterExampleKind::Negative], where `<index>` is a summand index, see
    /// [counter_example_index].
    pub fn from_name(name: &str) -> Option<CounterExampleKind> {
        match counter_example_prefix(name)? {
            "Zpos_" => Some(CounterExampleKind::Positive),
            _ => Some(CounterExampleKind::Negative),
        }
    }

    /// The solution of the equations of this kind.
    pub fn solution(self) -> PbesExpression {
        match self {
            CounterExampleKind::Positive => PbesExpression::true_constant(),
            CounterExampleKind::Negative => PbesExpression::false_constant(),
        }
    }
}

/// Returns true iff `pbes` has counter-example information, i.e. an equation whose variable is
/// named as described in [CounterExampleKind::from_name].
pub fn has_counter_example_information(pbes: &Pbes) -> bool {
    pbes.equations
        .iter()
        .any(|equation| CounterExampleKind::from_name(equation.variable.name().value()).is_some())
}

/// Returns the LPS summand index `<n>` embedded in a counter-example name `Z{pos,neg}_<n>_...`.
pub fn counter_example_index(name: &str) -> Option<usize> {
    let prefix = counter_example_prefix(name)?;
    let rest = &name[prefix.len()..];
    rest[..rest.find('_')?].parse().ok()
}

/// Returns the PVI's counter example prefix if `name` matches the
/// counter-example naming convention `Z{pos,neg}_<index>_...`.
fn counter_example_prefix(name: &str) -> Option<&'static str> {
    for prefix in ["Zpos_", "Zneg_"] {
        if let Some(rest) = name.strip_prefix(prefix)
            && let Some(index_len) = rest.find('_')
            && index_len > 0
            && rest[..index_len].bytes().all(|byte| byte.is_ascii_digit())
        {
            return Some(prefix);
        }
    }
    None
}
