use std::hash::BuildHasher;
use std::hash::Hash;

use equivalent::Equivalent;
use rustc_hash::FxBuildHasher;

/// A small, fixed-size, direct-mapped cache of `Copy` values, looked up by any key that is
/// [`Equivalent`] to the stored value.
///
/// Every key hashes to exactly one entry, and inserting overwrites whatever that entry held. A
/// lookup is a hash, one load, a comparison of hashes and one call to
/// [`Equivalent::equivalent`], with no probing or locking, which makes it suitable as a
/// thread-local front for a shared table.
///
/// The value itself is not hashed, so it can be a small handle (such as an index) whose
/// equivalence to a key is checked against data stored elsewhere.
#[derive(Debug, Clone)]
pub(crate) struct DirectMappedCache<T> {
    /// The `(hash, value)` entries. Unused entries have hash [`EMPTY_HASH`], which no lookup uses,
    /// so [`Equivalent::equivalent`] is never called with an unused value.
    entries: Vec<(u64, T)>,
    /// `64 - log2(entries.len())`, the shift that turns a mixed hash into an entry index.
    shift: u32,
}

/// The hash of an unused entry. Keys with this hash are stored as [`EMPTY_HASH_REPLACEMENT`].
const EMPTY_HASH: u64 = 0;

/// The hash that is stored instead of [`EMPTY_HASH`]. Sharing it with another hash is fine,
/// since every hit is checked with [`Equivalent::equivalent`].
const EMPTY_HASH_REPLACEMENT: u64 = 1;

impl<T> Default for DirectMappedCache<T> {
    /// Returns a cache without entries, in which every lookup misses and inserts are ignored. It
    /// does not allocate.
    fn default() -> DirectMappedCache<T> {
        DirectMappedCache {
            entries: Vec::new(),
            shift: u64::BITS,
        }
    }
}

impl<T: Copy + Default> DirectMappedCache<T> {
    /// Creates a cache with `1 << bits` entries, all empty.
    pub(crate) fn new(bits: u32) -> DirectMappedCache<T> {
        assert!(0 < bits && bits < u64::BITS, "cache size must be 2^1 to 2^63 entries");
        DirectMappedCache {
            entries: vec![(EMPTY_HASH, T::default()); 1 << bits],
            shift: u64::BITS - bits,
        }
    }
}

impl<T: Copy> DirectMappedCache<T> {
    /// Returns the value last inserted for a key equivalent to `key`, if it is still cached.
    #[inline]
    pub(crate) fn get<Q: Hash + Equivalent<T>>(&self, key: &Q) -> Option<T> {
        let hash = self.hash(key);
        let &(stored_hash, value) = self.entries.get(self.slot(hash)?)?;
        (stored_hash == hash && key.equivalent(&value)).then_some(value)
    }

    /// Stores `value` for `key`, evicting the entry that shares its slot. `value` must be
    /// [`Equivalent`] to `key`, otherwise later lookups miss it.
    #[inline]
    pub(crate) fn insert<Q: Hash>(&mut self, key: &Q, value: T) {
        let hash = self.hash(key);
        if let Some(slot) = self.slot(hash) {
            self.entries[slot] = (hash, value);
        }
    }

    /// Hashes `key`, moving it off [`EMPTY_HASH`] so that an unused entry never matches.
    #[inline]
    fn hash<Q: Hash>(&self, key: &Q) -> u64 {
        match FxBuildHasher.hash_one(key) {
            EMPTY_HASH => EMPTY_HASH_REPLACEMENT,
            hash => hash,
        }
    }

    /// Returns the entry for `hash`, or `None` for a cache without entries.
    #[inline]
    fn slot(&self, hash: u64) -> Option<usize> {
        // Fibonacci hashing: the high bits of the product depend on all bits of the hash, so
        // hashes that only differ in their low (or high) bits still spread over the entries.
        hash.wrapping_mul(0x9E37_79B9_7F4A_7C15)
            .checked_shr(self.shift)
            .map(|slot| slot as usize)
    }
}

#[cfg(test)]
mod tests {
    use equivalent::Equivalent;

    use super::DirectMappedCache;

    /// A key that is equivalent to every value whose half is the key.
    #[derive(Hash)]
    struct Half(usize);

    impl Equivalent<usize> for Half {
        fn equivalent(&self, value: &usize) -> bool {
            *value == self.0 * 2
        }
    }

    #[test]
    fn test_direct_mapped_cache() {
        let mut cache: DirectMappedCache<usize> = DirectMappedCache::new(4);
        assert_eq!(cache.get(&Half(21)), None);

        cache.insert(&Half(21), 42);
        assert_eq!(cache.get(&Half(21)), Some(42));

        // A value that is not equivalent to its key is never returned.
        cache.insert(&Half(5), 7);
        assert_eq!(cache.get(&Half(5)), None);

        // Inserting more keys than entries evicts some of them, but a hit is always the last
        // value inserted for that key.
        for key in 0..100 {
            cache.insert(&Half(key), key * 2);
        }
        for key in 0..100 {
            if let Some(value) = cache.get(&Half(key)) {
                assert_eq!(value, key * 2);
            }
        }

        let mut empty: DirectMappedCache<usize> = DirectMappedCache::default();
        empty.insert(&Half(21), 42);
        assert_eq!(empty.get(&Half(21)), None);
    }
}
