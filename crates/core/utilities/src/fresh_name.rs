use std::collections::HashMap;
use std::collections::HashSet;

/// Generates names of the form `<base><index>` that are distinct from a set of names already in
/// use, and from every name it generated before, whatever their base.
pub struct FreshNameGenerator {
    used: HashSet<String>,
    /// The index to try first for each base: every smaller index is already used, so repeated
    /// requests for one base take amortised constant time instead of rescanning from zero.
    next: HashMap<String, usize>,
}

impl FreshNameGenerator {
    /// Creates a generator that avoids every name in `used`.
    pub fn new<I>(used: I) -> Self
    where
        I: IntoIterator<Item = String>,
    {
        FreshNameGenerator {
            used: used.into_iter().collect(),
            next: HashMap::new(),
        }
    }

    /// Returns `base` suffixed with the smallest natural number that makes it fresh, and marks
    /// the result as used.
    pub fn generate(&mut self, base: &str) -> String {
        let mut index = self.next.get(base).copied().unwrap_or(0);
        loop {
            let candidate = format!("{base}{index}");
            index += 1;
            if self.used.insert(candidate.clone()) {
                self.next.insert(base.to_string(), index);
                return candidate;
            }
        }
    }

    /// Returns `base` itself if it is fresh, and otherwise the name that [Self::generate] gives,
    /// and marks the result as used.
    pub fn generate_preferring_base(&mut self, base: &str) -> String {
        if self.used.insert(base.to_string()) {
            base.to_string()
        } else {
            self.generate(base)
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use rand::RngExt;

    use super::FreshNameGenerator;
    use crate::random_test;

    #[test]
    fn test_generate_preferring_base_returns_a_fresh_base() {
        let mut generator = FreshNameGenerator::new(["x".to_string()]);
        assert_eq!(generator.generate_preferring_base("y"), "y");
        assert_eq!(generator.generate_preferring_base("y"), "y0");
        assert_eq!(generator.generate_preferring_base("x"), "x0");
    }

    #[test]
    fn test_generate_avoids_used_and_generated_names() {
        let mut generator = FreshNameGenerator::new(["X0".to_string()]);
        assert_eq!(generator.generate("X"), "X1");
        assert_eq!(generator.generate("X"), "X2");
        assert_eq!(generator.generate("Y"), "Y0");
    }

    #[test]
    fn test_generate_avoids_names_generated_for_another_base() {
        let mut generator = FreshNameGenerator::new([]);
        assert_eq!(generator.generate("X1"), "X10");
        for _ in 0..10 {
            generator.generate("X");
        }
        assert_eq!(generator.generate("X"), "X11");
    }

    /// Every generated name is `<base><i>` for the smallest `i` that is neither in the initial set
    /// nor generated before, for bases that are prefixes of each other.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_random_generate_returns_smallest_fresh_name() {
        const BASES: [&str; 4] = ["X", "X1", "X11", "Y"];

        random_test(100, |rng| {
            let mut taken: HashSet<String> = (0..rng.random_range(0..10))
                .map(|_| format!("{}{}", BASES[rng.random_range(0..BASES.len())], rng.random_range(0..15)))
                .collect();
            let mut generator = FreshNameGenerator::new(taken.clone());

            for _ in 0..50 {
                let base = BASES[rng.random_range(0..BASES.len())];
                let expected = (0..)
                    .map(|index| format!("{base}{index}"))
                    .find(|name| !taken.contains(name))
                    .unwrap();

                assert_eq!(generator.generate(base), expected);
                taken.insert(expected);
            }
        });
    }
}
