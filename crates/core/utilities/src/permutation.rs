/// Returns true iff the given permutation is a bijective mapping within the 0..max range.
///
/// This check requires O(max) time and space, so it should only be used for testing purposes.
pub fn is_valid_permutation<P>(permutation: P, max: usize) -> bool
where
    P: Fn(usize) -> usize,
{
    let mut visited = vec![false; max];

    for i in 0..max {
        // Out of bounds
        if permutation(i) >= max {
            return false;
        }

        if visited[permutation(i)] {
            return false;
        }
        visited[permutation(i)] = true;
    }

    true
}

#[cfg(test)]
mod tests {
    use rand::RngExt;
    use rand::seq::SliceRandom;

    use crate::is_valid_permutation;
    use crate::random_test;

    /// A shuffled range is a permutation; overwriting one entry with another entry, or with a
    /// value out of range, makes it invalid.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_random_is_valid_permutation() {
        random_test(100, |rng| {
            let len = rng.random_range(2..100);
            let mut permutation: Vec<usize> = (0..len).collect();
            permutation.shuffle(rng);
            assert!(is_valid_permutation(|i| permutation[i], len));

            let mut duplicate = permutation.clone();
            let (target, source) = (rng.random_range(0..len), rng.random_range(0..len));
            if target != source {
                duplicate[target] = duplicate[source];
                assert!(!is_valid_permutation(|i| duplicate[i], len));
            }

            let mut out_of_range = permutation;
            out_of_range[rng.random_range(0..len)] = rng.random_range(len..2 * len);
            assert!(!is_valid_permutation(|i| out_of_range[i], len));
        });
    }

    #[test]
    fn test_is_valid_permutation() {
        assert!(is_valid_permutation(|i| i, 0));
        assert!(is_valid_permutation(|i| [2, 0, 1][i], 3));

        // Duplicate entries.
        assert!(!is_valid_permutation(|i| [0, 1, 2, 3, 4, 5, 6, 7, 8, 8][i], 10));
        // An entry out of range.
        assert!(!is_valid_permutation(|i| [0, 1, 3][i], 3));
    }
}
