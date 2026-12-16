#![forbid(unsafe_code)]

use std::fmt::Write;

use merc_data::DataVariable;
use merc_data::SortExpressionRef;

/// Generates fresh variable names, all sharing one `prefix`, guaranteed not
/// to collide with a caller-supplied set of names already in scope.
///
/// Every name this generates has the form `<prefix><index>`, so avoiding the
/// caller-supplied names reduces to seeding an index one past the highest
/// suffix already in use for `prefix`: every later candidate is then larger
/// than anything seeded, so generation needs no per-candidate lookup.
#[derive(Clone)]
pub struct FreshVariableGenerator {
    /// The prefix shared by every generated name.
    prefix: String,
    /// The next index to try.
    next_index: u64,
    /// The value `next_index` had right after seeding in [`Self::new`],
    /// restored by [`Self::reset`].
    initial_index: u64,
    /// Reused across [`Self::generate`] calls to build the candidate name
    /// without a fresh heap allocation each time.
    scratch: String,
}

impl FreshVariableGenerator {
    /// Builds a generator of names `<prefix><index>` that avoids every name
    /// of that form already present in `used`.
    pub fn new<I>(prefix: &str, used: I) -> Self
    where
        I: IntoIterator<Item = String>,
    {
        let mut next_index = 0;
        for name in used {
            if let Some(index) = split_index(&name, prefix) {
                next_index = next_index.max(index + 1);
            }
        }

        FreshVariableGenerator {
            prefix: prefix.to_string(),
            initial_index: next_index,
            next_index,
            scratch: String::new(),
        }
    }

    /// Restores this generator to the state [`Self::new`] left it in,
    /// discarding every name generated since.
    ///
    /// Lets a generator seeded once (e.g. from every name that could ever be
    /// in scope across a whole LPS) be reused indefinitely — one call per
    /// state during exploration.
    pub fn reset(&mut self) {
        self.next_index = self.initial_index;
    }

    /// Generates a fresh variable of `sort`, named `prefix` suffixed with
    /// an index one larger than every index of that form in the used set
    /// and than every index generated since the last [`Self::reset`], so it
    /// never collides with either.
    pub fn generate(&mut self, sort: SortExpressionRef<'_>) -> DataVariable {
        let index = self.next_index;
        self.next_index += 1;

        self.scratch.clear();
        write!(self.scratch, "{}{index}", self.prefix).expect("writing to a String never fails");
        DataVariable::with_sort(self.scratch.as_str(), sort)
    }
}

/// Returns `index` when `name` is exactly `prefix` followed by the canonical
/// decimal digits of `index` — the form [`FreshVariableGenerator::generate`]
/// itself produces, e.g. `"v03"` does not match `prefix` `"v"` since
/// `generate` would write `"v3"`.
fn split_index(name: &str, prefix: &str) -> Option<u64> {
    let digits = name.strip_prefix(prefix)?;
    if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }

    let index: u64 = digits.parse().ok()?;
    (index.to_string() == digits).then_some(index)
}

#[cfg(test)]
mod tests {
    use merc_data::SortExpression;
    use merc_utilities::random_test;
    use rand::RngExt;

    use super::FreshVariableGenerator;
    use super::split_index;

    /// The names of the next `count` variables.
    fn names(generator: &mut FreshVariableGenerator, count: usize) -> Vec<String> {
        (0..count)
            .map(|_| generator.generate(SortExpression::nat().copy()).name().to_string())
            .collect()
    }

    #[test]
    fn test_generate_has_the_given_sort() {
        let mut generator = FreshVariableGenerator::new("v", std::iter::empty());
        let fresh = generator.generate(SortExpression::bool().copy());
        assert_eq!(fresh.name(), "v0");
        assert_eq!(fresh.sort().protect(), SortExpression::bool());
    }

    #[test]
    fn test_generate_continues_after_the_highest_seeded_index() {
        // Only names that `generate` could produce for the prefix count.
        let used = ["v5", "v2", "v", "v1a", "v-1", "v07", "w8", "va9"].map(String::from);
        let mut generator = FreshVariableGenerator::new("v", used);
        assert_eq!(names(&mut generator, 2), ["v6", "v7"]);

        // The seeded names are still avoided after a reset, the generated ones are forgotten.
        generator.reset();
        assert_eq!(names(&mut generator, 3), ["v6", "v7", "v8"]);
    }

    #[test]
    fn test_split_index_requires_a_canonical_suffix() {
        assert_eq!(split_index("v12", "v"), Some(12));
        assert_eq!(split_index("v0", "v"), Some(0));
        assert_eq!(split_index("v", "v"), None);
        assert_eq!(split_index("w12", "v"), None);
        // "v012" would not be produced by `generate`, which always writes the
        // canonical decimal form, so it must not shadow the candidate "v12".
        assert_eq!(split_index("v012", "v"), None);
    }

    /// A generated name is never in use, also when one prefix is the start of another.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_random_generate_is_fresh() {
        const PREFIXES: [&str; 4] = ["v", "v1", "va", "w"];

        random_test(100, |rng| {
            let mut used: Vec<String> = (0..rng.random_range(0..20))
                .map(|_| {
                    let prefix = PREFIXES[rng.random_range(0..PREFIXES.len())];
                    format!("{prefix}{}", rng.random_range(0..20))
                })
                .collect();

            let prefix = PREFIXES[rng.random_range(0..PREFIXES.len())];
            let mut generator = FreshVariableGenerator::new(prefix, used.clone());
            for name in names(&mut generator, 20) {
                assert!(name.starts_with(prefix));
                assert!(!used.contains(&name), "{name} is used in {used:?}");
                used.push(name);
            }
        });
    }
}
