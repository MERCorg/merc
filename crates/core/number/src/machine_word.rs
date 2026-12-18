use bnum::Uint;
use bnum::cast::As;
use num::BigUint;
use num::integer::Roots;

/// Number of bits in a machine word; also the shift amount for one digit.
pub const MACHINEWORD_BITS: u32 = 64;

// Word constants

pub fn zero_word() -> u64 {
    0
}
pub fn one_word() -> u64 {
    1
}
pub fn two_word() -> u64 {
    2
}
pub fn three_word() -> u64 {
    3
}
pub fn four_word() -> u64 {
    4
}
pub fn max_word() -> u64 {
    u64::MAX
}

// Predicates

pub fn equals_zero_word(n: u64) -> bool {
    n == 0
}
pub fn not_equals_zero_word(n: u64) -> bool {
    n != 0
}
pub fn equals_one_word(n: u64) -> bool {
    n == 1
}
pub fn equals_max_word(n: u64) -> bool {
    n == u64::MAX
}
pub fn equal_word(n1: u64, n2: u64) -> bool {
    n1 == n2
}
pub fn not_equal_word(n1: u64, n2: u64) -> bool {
    n1 != n2
}
pub fn less_word(n1: u64, n2: u64) -> bool {
    n1 < n2
}
pub fn less_equal_word(n1: u64, n2: u64) -> bool {
    n1 <= n2
}
pub fn greater_word(n1: u64, n2: u64) -> bool {
    n1 > n2
}
pub fn greater_equal_word(n1: u64, n2: u64) -> bool {
    n1 >= n2
}

/// True when `n1 + n2` does not fit in a machine word.
pub fn add_overflow_word(n1: u64, n2: u64) -> bool {
    n1.checked_add(n2).is_none()
}

/// True when `n1 + n2 + 1` does not fit in a machine word.
pub fn add_with_carry_overflow_word(n1: u64, n2: u64) -> bool {
    n1.checked_add(n2).and_then(|s| s.checked_add(1)).is_none()
}

/// The least-significant bit of `n`.
pub fn rightmost_bit(n: u64) -> bool {
    (n & 1) == 1
}

// Word-valued arithmetic (wrapping modulo 2^64)

pub fn succ_word(n: u64) -> u64 {
    n.wrapping_add(1)
}
pub fn pred_word(n: u64) -> u64 {
    n.wrapping_sub(1)
}
pub fn add_word(n1: u64, n2: u64) -> u64 {
    n1.wrapping_add(n2)
}
pub fn add_with_carry_word(n1: u64, n2: u64) -> u64 {
    n1.wrapping_add(n2).wrapping_add(1)
}
pub fn times_word(n1: u64, n2: u64) -> u64 {
    n1.wrapping_mul(n2)
}

/// `n1 * n2 + n3` modulo `2^64`.
pub fn times_with_carry_word(n1: u64, n2: u64, n3: u64) -> u64 {
    n1.wrapping_mul(n2).wrapping_add(n3)
}

/// The high 64 bits of `n1 * n2`.
pub fn times_overflow_word(n1: u64, n2: u64) -> u64 {
    ((n1 as u128 * n2 as u128) >> MACHINEWORD_BITS) as u64
}

/// The high 64 bits of `n1 * n2 + n3`.
pub fn times_with_carry_overflow_word(n1: u64, n2: u64, n3: u64) -> u64 {
    ((n1 as u128 * n2 as u128 + n3 as u128) >> MACHINEWORD_BITS) as u64
}

/// `n1 - n2` modulo `2^64`.
pub fn minus_word(n1: u64, n2: u64) -> u64 {
    n1.wrapping_sub(n2)
}

/// `max(0, n1 - n2)`.
pub fn monus_word(n1: u64, n2: u64) -> u64 {
    n1.saturating_sub(n2)
}
pub fn div_word(n1: u64, n2: u64) -> u64 {
    n1 / n2
}
pub fn mod_word(n1: u64, n2: u64) -> u64 {
    n1 % n2
}

/// Square root of `n`, rounded down.
pub fn sqrt_word(n: u64) -> u64 {
    n.sqrt()
}

/// The word shifted one position right, with `bit` inserted as the new
/// most-significant bit.
pub fn shift_right(bit: bool, n: u64) -> u64 {
    let shifted = n >> 1;
    if bit {
        shifted | (1u64 << (MACHINEWORD_BITS - 1))
    } else {
        shifted
    }
}

// Double / triple / quadruple word operations (base = 2^64)

/// `(2^64 * n1 + n2) div n3`.
pub fn div_doubleword(n1: u64, n2: u64, n3: u64) -> u64 {
    (double_word(n1, n2) / n3 as u128) as u64
}

/// `(2^64 * n1 + n2) mod n3`.
pub fn mod_doubleword(n1: u64, n2: u64, n3: u64) -> u64 {
    (double_word(n1, n2) % n3 as u128) as u64
}

/// `(2^64 * n1 + n2) div (2^64 * n3 + n4)`.
pub fn div_double_doubleword(n1: u64, n2: u64, n3: u64, n4: u64) -> u64 {
    (double_word(n1, n2) / double_word(n3, n4)) as u64
}

/// `(2^64 * n1 + n2) mod (2^64 * n3 + n4)`.
pub fn mod_double_doubleword(n1: u64, n2: u64, n3: u64, n4: u64) -> u64 {
    (double_word(n1, n2) % double_word(n3, n4)) as u64
}

/// `(2^128 * n1 + 2^64 * n2 + n3) div (2^64 * n4 + n5)`.
pub fn div_triple_doubleword(n1: u64, n2: u64, n3: u64, n4: u64, n5: u64) -> u64 {
    let numerator = triple_word(n1, n2, n3);
    // Widen the two-word divisor to three words with a leading zero digit.
    let denominator = triple_word(0, n4, n5);
    (numerator / denominator).as_::<u64>()
}

/// Square root of `2^64 * n1 + n2`, rounded down.
pub fn sqrt_doubleword(n1: u64, n2: u64) -> u64 {
    double_word(n1, n2).sqrt() as u64
}

/// Least-significant word of the square root of `2^128 * n1 + 2^64 * n2 + n3`.
pub fn sqrt_tripleword(n1: u64, n2: u64, n3: u64) -> u64 {
    truncate_u64(&big_from_digits(&[n1, n2, n3]).sqrt())
}

/// Most-significant word of the square root of `2^128 * n1 + 2^64 * n2 + n3`.
pub fn sqrt_tripleword_overflow(n1: u64, n2: u64, n3: u64) -> u64 {
    truncate_u64(&(big_from_digits(&[n1, n2, n3]).sqrt() >> MACHINEWORD_BITS))
}

/// Least-significant word of the square root of
/// `2^192 * n1 + 2^128 * n2 + 2^64 * n3 + n4`.
pub fn sqrt_quadrupleword(n1: u64, n2: u64, n3: u64, n4: u64) -> u64 {
    truncate_u64(&big_from_digits(&[n1, n2, n3, n4]).sqrt())
}

/// Most-significant word of the square root of
/// `2^192 * n1 + 2^128 * n2 + 2^64 * n3 + n4`.
pub fn sqrt_quadrupleword_overflow(n1: u64, n2: u64, n3: u64, n4: u64) -> u64 {
    truncate_u64(&(big_from_digits(&[n1, n2, n3, n4]).sqrt() >> MACHINEWORD_BITS))
}

// Operations on digits of the bijective base 2^64, in which the digit word `w` stands for the
// value `w + 1`. All of them are total, and return mCRL2's values bit for bit, also on arguments
// where the specification never applies them.

/// `max((w + 1) * v + c - 1, 0)`, which is below 2^128.
fn times_bij_value(w: u64, v: u64, c: u64) -> u128 {
    // (2^64) * (2^64 - 1) + 2^64 - 1 = 2^128 - 1, so this cannot overflow.
    ((w as u128 + 1) * v as u128 + c as u128).saturating_sub(1)
}

/// The low word of `max((w + 1) * v + c - 1, 0)`: one step of a multiplication in bijective base
/// 2^64.
///
/// # Postconditions
///
/// For `v >= 1`, `(w + 1) * v + c = 2^64 * times_bij_overflow_word(w, v, c) + times_bij_word(w, v, c) + 1`.
/// For `v = 0` the value is that of the formula, which mCRL2's specification never uses.
pub fn times_bij_word(w: u64, v: u64, c: u64) -> u64 {
    times_bij_value(w, v, c) as u64
}

/// The high word of `max((w + 1) * v + c - 1, 0)`. See [`times_bij_word`].
///
/// # Postconditions
///
/// Meaningful for `v >= 1`, as for [`times_bij_word`].
pub fn times_bij_overflow_word(w: u64, v: u64, c: u64) -> u64 {
    (times_bij_value(w, v, c) >> MACHINEWORD_BITS) as u64
}

/// `a mod (d + 1)`, where `d + 1 = 2^64` when `d` is the maximal word.
///
/// # Postconditions
///
/// The result is `a mod (d + 1)` for every `a` and `d`.
pub fn mod_pos_word(a: u64, d: u64) -> u64 {
    if d == u64::MAX { a } else { a % (d + 1) }
}

/// `a div (d + 1)`, where `d + 1 = 2^64` when `d` is the maximal word.
///
/// # Postconditions
///
/// The result is `a div (d + 1)` for every `a` and `d`.
pub fn div_pos_word(a: u64, d: u64) -> u64 {
    if d == u64::MAX { 0 } else { a / (d + 1) }
}

/// The low word of `(a + 1) * (b + 1) - 1`, which is `a * b + a + b` modulo 2^64.
///
/// # Postconditions
///
/// `(a + 1) * (b + 1) - 1 = 2^64 * times_digits_overflow_word(a, b) + times_digits_word(a, b)`.
pub fn times_digits_word(a: u64, b: u64) -> u64 {
    a.wrapping_mul(b).wrapping_add(a).wrapping_add(b)
}

/// The high word of `(a + 1) * (b + 1) - 1`, which is below 2^128. See [`times_digits_word`].
pub fn times_digits_overflow_word(a: u64, b: u64) -> u64 {
    // (a + 1) * (b + 1) - 1 = a * b + a + b, and (2^64 - 1)^2 + 2 * (2^64 - 1) = 2^128 - 1.
    ((a as u128 * b as u128 + a as u128 + b as u128) >> MACHINEWORD_BITS) as u64
}

/// With `D = d + 1` and `v + 1 = q * D + r`: the number `r * 2^64 + w`, which is below `D * 2^64`.
/// Then `(v + 1) * 2^64 + w = q * D * 2^64 + (r * 2^64 + w)`, so dividing it by `D` gives the
/// quotient `q * 2^64 + (r * 2^64 + w) div D` and the remainder `(r * 2^64 + w) mod D`.
fn pos_doubleword_rest(v: u64, w: u64, d: u64) -> u128 {
    let r = (v as u128 + 1) % (d as u128 + 1);
    (r << MACHINEWORD_BITS) + w as u128
}

/// `((v + 1) * 2^64 + w) mod (d + 1)`.
///
/// # Postconditions
///
/// The result is `((v + 1) * 2^64 + w) mod (d + 1)` for every `v`, `w` and `d`.
pub fn mod_pos_doubleword(v: u64, w: u64, d: u64) -> u64 {
    (pos_doubleword_rest(v, w, d) % (d as u128 + 1)) as u64
}

/// The low word of `((v + 1) * 2^64 + w) div (d + 1)`.
///
/// # Postconditions
///
/// The result is `((v + 1) * 2^64 + w) div (d + 1)` modulo 2^64 for every `v`, `w` and `d`.
pub fn div_pos_doubleword(v: u64, w: u64, d: u64) -> u64 {
    // The rest is below (d + 1) * 2^64, so its quotient by d + 1 fits in a word.
    (pos_doubleword_rest(v, w, d) / (d as u128 + 1)) as u64
}

/// `(v + 1) div (d + 1) - 1` modulo 2^64; `w` is ignored.
///
/// # Postconditions
///
/// For `v >= d`, the high word of `((v + 1) * 2^64 + w) div (d + 1)` is
/// `div_pos_doubleword_overflow(v, w, d) + 1`. For `v < d` the result is the maximal word, a value
/// that mCRL2's specification never uses.
pub fn div_pos_doubleword_overflow(v: u64, _w: u64, d: u64) -> u64 {
    ((v as u128 + 1) / (d as u128 + 1)).wrapping_sub(1) as u64
}

/// The square root of `(v + 1) * 2^64 + w`, rounded down.
///
/// # Postconditions
///
/// For `v` below the maximal word, the result is `⌊√((v + 1) * 2^64 + w)⌋`. For `v` the maximal word
/// that root is 2^64, and its low word 0 is returned.
pub fn sqrt_pos_doubleword(v: u64, w: u64) -> u64 {
    if v == u64::MAX {
        return 0;
    }
    double_word(v + 1, w).sqrt() as u64
}

/// A stack-allocated 192-bit (three-word) unsigned integer
type TripleWord = Uint<24>;

/// Extracts the least-significant 64 bits of a [`BigUint`].
fn truncate_u64(value: &BigUint) -> u64 {
    value.iter_u64_digits().next().unwrap_or(0)
}

/// Interprets `(hi, lo)` as the 128-bit number `hi * 2^64 + lo`.
fn double_word(hi: u64, lo: u64) -> u128 {
    ((hi as u128) << MACHINEWORD_BITS) | lo as u128
}

/// Builds `d0 * 2^(64*(n-1)) + ... + d_{n-1}` from most-significant-first
/// digits as a [`BigUint`].
fn big_from_digits(digits: &[u64]) -> BigUint {
    let mut result = BigUint::ZERO;
    for &digit in digits {
        result = (result << MACHINEWORD_BITS) + digit;
    }
    result
}

/// Builds `d0 * 2^128 + d1 * 2^64 + d2` from most-significant-first digits as
/// a stack-allocated [`TripleWord`].
fn triple_word(d0: u64, d1: u64, d2: u64) -> TripleWord {
    let mut bytes = [0u8; 24];
    bytes[0..8].copy_from_slice(&d0.to_be_bytes());
    bytes[8..16].copy_from_slice(&d1.to_be_bytes());
    bytes[16..24].copy_from_slice(&d2.to_be_bytes());
    TripleWord::from_be_bytes(bytes)
}

#[cfg(test)]
mod tests {
    use merc_utilities::random_test;
    use num::BigUint;
    use rand::RngExt;

    use crate::machine_word::add_overflow_word;
    use crate::machine_word::add_with_carry_overflow_word;
    use crate::machine_word::add_with_carry_word;
    use crate::machine_word::add_word;
    use crate::machine_word::div_double_doubleword;
    use crate::machine_word::div_doubleword;
    use crate::machine_word::div_pos_doubleword;
    use crate::machine_word::div_pos_doubleword_overflow;
    use crate::machine_word::div_pos_word;
    use crate::machine_word::div_triple_doubleword;
    use crate::machine_word::div_word;
    use crate::machine_word::equal_word;
    use crate::machine_word::equals_max_word;
    use crate::machine_word::equals_one_word;
    use crate::machine_word::equals_zero_word;
    use crate::machine_word::four_word;
    use crate::machine_word::greater_equal_word;
    use crate::machine_word::greater_word;
    use crate::machine_word::less_equal_word;
    use crate::machine_word::less_word;
    use crate::machine_word::max_word;
    use crate::machine_word::minus_word;
    use crate::machine_word::mod_double_doubleword;
    use crate::machine_word::mod_doubleword;
    use crate::machine_word::mod_pos_doubleword;
    use crate::machine_word::mod_pos_word;
    use crate::machine_word::mod_word;
    use crate::machine_word::monus_word;
    use crate::machine_word::not_equal_word;
    use crate::machine_word::not_equals_zero_word;
    use crate::machine_word::one_word;
    use crate::machine_word::pred_word;
    use crate::machine_word::rightmost_bit;
    use crate::machine_word::shift_right;
    use crate::machine_word::sqrt_doubleword;
    use crate::machine_word::sqrt_pos_doubleword;
    use crate::machine_word::sqrt_quadrupleword;
    use crate::machine_word::sqrt_quadrupleword_overflow;
    use crate::machine_word::sqrt_tripleword;
    use crate::machine_word::sqrt_tripleword_overflow;
    use crate::machine_word::sqrt_word;
    use crate::machine_word::succ_word;
    use crate::machine_word::three_word;
    use crate::machine_word::times_bij_overflow_word;
    use crate::machine_word::times_bij_word;
    use crate::machine_word::times_digits_overflow_word;
    use crate::machine_word::times_digits_word;
    use crate::machine_word::times_overflow_word;
    use crate::machine_word::times_with_carry_overflow_word;
    use crate::machine_word::times_with_carry_word;
    use crate::machine_word::times_word;
    use crate::machine_word::two_word;
    use crate::machine_word::zero_word;

    const MAX: u64 = u64::MAX;

    #[test]
    fn test_constants_and_predicates() {
        assert_eq!(
            (zero_word(), one_word(), two_word(), three_word(), four_word()),
            (0, 1, 2, 3, 4)
        );
        assert_eq!(max_word(), MAX);
        assert!(equals_zero_word(0) && !equals_zero_word(1));
        assert!(not_equals_zero_word(1) && !not_equals_zero_word(0));
        assert!(equals_one_word(1) && !equals_one_word(2));
        assert!(equals_max_word(MAX) && !equals_max_word(0));
        assert!(rightmost_bit(3) && !rightmost_bit(4));
    }

    #[test]
    fn test_add_and_overflow_wraps() {
        assert_eq!(add_word(MAX, 1), 0);
        assert_eq!(add_with_carry_word(MAX, 0), 0);
        assert!(add_overflow_word(MAX, 1) && !add_overflow_word(1, 1));
        assert!(add_with_carry_overflow_word(MAX, 0) && !add_with_carry_overflow_word(MAX - 1, 0));
        assert_eq!(succ_word(MAX), 0);
        assert_eq!(pred_word(0), MAX);
        assert_eq!(minus_word(0, 1), MAX);
        assert_eq!(monus_word(0, 1), 0);
        assert_eq!(monus_word(5, 2), 3);
    }

    #[test]
    fn test_div_mod_and_shift() {
        assert_eq!(div_word(17, 5), 3);
        assert_eq!(mod_word(17, 5), 2);
        // (2^64 * 1 + 0) div 2 == 2^63.
        assert_eq!(div_doubleword(1, 0, 2), 1u64 << 63);
        assert_eq!(mod_doubleword(1, 1, 2), 1);
        assert_eq!(div_double_doubleword(1, 0, 0, 2), 1u64 << 63);
        assert_eq!(mod_double_doubleword(1, 0, 0, 2), 0);
        // 2^128 div 2^65 == 2^63 and 100 div 7 == 14.
        assert_eq!(div_triple_doubleword(1, 0, 0, 2, 0), 1u64 << 63);
        assert_eq!(div_triple_doubleword(0, 0, 100, 0, 7), 14);
        // (2^129 + 4) div 2 == 2^128 + 2, of which the low word 2 is returned.
        assert_eq!(div_triple_doubleword(2, 0, 4, 0, 2), 2);
        assert_eq!(shift_right(false, 0b100), 0b10);
        assert_eq!(shift_right(true, 0), 1u64 << 63);
    }

    #[test]
    fn test_triple_doubleword_div_matches_biguint() {
        let (n1, n2, n3, n4, n5) = (7u64, 11, 13, 17, 19);
        let numerator = big_from_digits(&[n1, n2, n3]);
        let denominator = big_from_digits(&[n4, n5]);
        let expected = truncate_u64(&(numerator / denominator));
        assert_eq!(div_triple_doubleword(n1, n2, n3, n4, n5), expected);
    }

    #[test]
    fn test_square_roots() {
        assert_eq!(sqrt_word(0), 0);
        assert_eq!(sqrt_word(15), 3);
        assert_eq!(sqrt_word(16), 4);
        assert_eq!(sqrt_word(MAX), (1 << 32) - 1);
        // sqrt(2^64) == 2^32 exactly, and sqrt(2^128 - 1) rounds down to 2^64 - 1.
        assert_eq!(sqrt_doubleword(1, 0), 1u64 << 32);
        assert_eq!(sqrt_doubleword(MAX, MAX), MAX);
        // sqrt(2^192 - 1) rounds down to 2^96 - 1.
        assert_eq!(sqrt_tripleword(MAX, MAX, MAX), MAX);
        assert_eq!(sqrt_tripleword_overflow(MAX, MAX, MAX), (1 << 32) - 1);
        // sqrt(2^256 - 1) rounds down to 2^128 - 1.
        assert_eq!(sqrt_quadrupleword(MAX, MAX, MAX, MAX), MAX);
        assert_eq!(sqrt_quadrupleword_overflow(MAX, MAX, MAX, MAX), MAX);
        // sqrt(2^128) == 2^64 exactly: low word 0, overflow word 1.
        assert_eq!(sqrt_tripleword(1, 0, 0), 0);
        assert_eq!(sqrt_tripleword_overflow(1, 0, 0), 1);
    }

    // Randomised cross-checks against `num::BigUint`, an arbitrary-precision binary integer.

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_random_arithmetic_matches_binary_encoding() {
        random_test(10_000, |rng| {
            let a: u64 = rng.random();
            let b: u64 = rng.random();
            let c: u64 = rng.random();
            let (ba, bb, bc) = (BigUint::from(a), BigUint::from(b), BigUint::from(c));
            let base = BigUint::from(1u32) << 64u32;

            // Addition: the low word plus the carry-out reconstruct the exact sum.
            let sum = &ba + &bb;
            assert_eq!(BigUint::from(add_word(a, b)), &sum % &base);
            assert_eq!(add_overflow_word(a, b), sum >= base);
            let sum_carry = &ba + &bb + 1u32;
            assert_eq!(BigUint::from(add_with_carry_word(a, b)), &sum_carry % &base);
            assert_eq!(add_with_carry_overflow_word(a, b), sum_carry >= base);

            // Subtraction wraps modulo 2^64; monus saturates at zero.
            let wrapped_diff = &ba + &base - &bb;
            assert_eq!(BigUint::from(minus_word(a, b)), &wrapped_diff % &base);
            assert_eq!(
                BigUint::from(monus_word(a, b)),
                if ba >= bb { &ba - &bb } else { BigUint::ZERO }
            );

            // Multiplication: the overflow word holds the high 64 bits, so together with the low word
            // they reconstruct the full 128-bit product.
            let product = &ba * &bb;
            assert_eq!(
                BigUint::from(times_overflow_word(a, b)) * &base + times_word(a, b),
                product
            );
            // times_with_carry adds a third word before splitting into hi/lo.
            let fused = &ba * &bb + &bc;
            assert_eq!(
                BigUint::from(times_with_carry_overflow_word(a, b, c)) * &base + times_with_carry_word(a, b, c),
                fused
            );

            // Successor / predecessor wrap.
            assert_eq!(BigUint::from(succ_word(a)), (&ba + 1u32) % &base);
            assert_eq!(BigUint::from(pred_word(a)), (&ba + &base - 1u32) % &base);

            // Comparisons agree with the arbitrary-precision ordering.
            assert_eq!(equal_word(a, b), ba == bb);
            assert_eq!(not_equal_word(a, b), ba != bb);
            assert_eq!(less_word(a, b), ba < bb);
            assert_eq!(less_equal_word(a, b), ba <= bb);
            assert_eq!(greater_word(a, b), ba > bb);
            assert_eq!(greater_equal_word(a, b), ba >= bb);

            // shift_right divides by two, inserting `bit` as the new top bit.
            let bit: bool = rng.random();
            let inserted = if bit { &base >> 1u32 } else { BigUint::ZERO };
            assert_eq!(BigUint::from(shift_right(bit, a)), (&ba >> 1u32) + inserted);
            assert_eq!(rightmost_bit(a), &ba % 2u32 == BigUint::from(1u32));
        });
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_random_div_mod_identities() {
        random_test(10_000, |rng| {
            let a: u64 = rng.random();
            let base = BigUint::from(1u32) << 64u32;

            // Single-word Euclidean division: a == q*divisor + r with 0 <= r < divisor.
            let divisor = rng.random::<u64>() | 1; // odd, hence non-zero
            let q = div_word(a, divisor);
            let r = mod_word(a, divisor);
            assert_eq!(BigUint::from(q) * divisor + r, BigUint::from(a));
            assert!(r < divisor);

            // Double-word numerator over a single-word divisor. Keep the high word below the divisor
            // so the quotient still fits in one word (the C++ contract for div_doubleword).
            let c = rng.random::<u64>() | 1;
            let hi = a % c;
            let lo: u64 = rng.random();
            let numerator = BigUint::from(hi) * &base + lo;
            let bc = BigUint::from(c);
            let dq = div_doubleword(hi, lo, c);
            let dr = mod_doubleword(hi, lo, c);
            assert_eq!(BigUint::from(dq), &numerator / &bc);
            assert_eq!(BigUint::from(dr), &numerator % &bc);

            // Wider divisions truncate their word-valued result to the low 64 bits, exactly like the
            // C++ static_cast; verify against the binary reference with the same truncation.
            let (n1, n2, n3): (u64, u64, u64) = (rng.random(), rng.random(), rng.random());
            let denom_hi: u64 = rng.random();
            let denom_lo = rng.random::<u64>() | 1; // makes the two-word divisor non-zero

            let num_dd = big_from_digits(&[n1, n2]);
            let den_dd = big_from_digits(&[n3, denom_hi.max(1)]);
            assert_eq!(
                div_double_doubleword(n1, n2, n3, denom_hi.max(1)),
                truncate_u64(&(&num_dd / &den_dd))
            );
            assert_eq!(
                mod_double_doubleword(n1, n2, n3, denom_hi.max(1)),
                truncate_u64(&(&num_dd % &den_dd))
            );

            let num_td = big_from_digits(&[n1, n2, n3]);
            let den_td = big_from_digits(&[denom_hi, denom_lo]);
            assert_eq!(
                div_triple_doubleword(n1, n2, n3, denom_hi, denom_lo),
                truncate_u64(&(&num_td / &den_td))
            );
        });
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_random_square_root_bounds() {
        // The integer square root `r` of `n` is defined by `r*r <= n < (r+1)*(r+1)`.
        let check_bounds = |root: &BigUint, n: &BigUint| {
            let next = root + 1u32;
            assert!(root * root <= *n, "root too large: {root}^2 > {n}");
            assert!(*n < &next * &next, "root too small: {n} >= {next}^2");
        };

        random_test(5_000, |rng| {
            let base = BigUint::from(1u32) << 64u32;
            let (n1, n2, n3, n4): (u64, u64, u64, u64) = (rng.random(), rng.random(), rng.random(), rng.random());

            // Single word.
            check_bounds(&BigUint::from(sqrt_word(n1)), &BigUint::from(n1));

            // Double word (< 2^128): the root still fits in a single word.
            check_bounds(&BigUint::from(sqrt_doubleword(n1, n2)), &big_from_digits(&[n1, n2]));

            // Triple word: the root can exceed a word, split into low and overflow.
            let root = BigUint::from(sqrt_tripleword_overflow(n1, n2, n3)) * &base + sqrt_tripleword(n1, n2, n3);
            check_bounds(&root, &big_from_digits(&[n1, n2, n3]));

            // Quadruple word.
            let root =
                BigUint::from(sqrt_quadrupleword_overflow(n1, n2, n3, n4)) * &base + sqrt_quadrupleword(n1, n2, n3, n4);
            check_bounds(&root, &big_from_digits(&[n1, n2, n3, n4]));
        });
    }

    #[test]
    fn test_times_and_overflow_edges() {
        // (2^64 - 1)^2 = 2^128 - 2^65 + 1, so the high word is 2^64 - 2 and the low word is 1.
        assert_eq!(times_word(MAX, MAX), 1);
        assert_eq!(times_overflow_word(MAX, MAX), MAX - 1);
        // Adding 2^64 - 1 to that gives 2^128 - 2^64: high word 2^64 - 1, low word 0.
        assert_eq!(times_with_carry_word(MAX, MAX, MAX), 0);
        assert_eq!(times_with_carry_overflow_word(MAX, MAX, MAX), MAX);
        assert_eq!(times_with_carry_word(3, 5, 7), 22);
        assert_eq!(times_with_carry_overflow_word(3, 5, 7), 0);
        assert_eq!(times_word(1 << 40, 1 << 40), 0);
        assert_eq!(times_overflow_word(1 << 40, 1 << 40), 1 << 16);
    }

    /// Boundary values of a word, mixed into the random inputs of the bijective-digit tests.
    const BOUNDARY: [u64; 5] = [0, 1, 2, MAX - 1, MAX];

    /// Checks every bijective-digit operation on `(a, b, c)` against its formula evaluated with
    /// `BigUint`, as stated in the rustdoc of each operation.
    fn check_bijective_digit_operations(a: u64, b: u64, c: u64) {
        let base = BigUint::from(1u32) << 64u32;
        let (ba, bb, bc) = (BigUint::from(a), BigUint::from(b), BigUint::from(c));
        let one = BigUint::from(1u32);
        let low = |x: &BigUint| truncate_u64(&(x % &base));
        let high = |x: &BigUint| truncate_u64(&(x >> 64u32));

        // times_bij: t = max((w + 1) * v + c - 1, 0).
        let x = (&ba + &one) * &bb + &bc;
        let t = if x == BigUint::ZERO { x } else { x - &one };
        assert_eq!(times_bij_word(a, b, c), low(&t), "times_bij_word({a}, {b}, {c})");
        assert_eq!(
            times_bij_overflow_word(a, b, c),
            high(&t),
            "times_bij_overflow_word({a}, {b}, {c})"
        );

        // Division by a digit: the divisor is d + 1, which is 2^64 for d = max.
        let divisor = &bb + &one;
        assert_eq!(
            BigUint::from(mod_pos_word(a, b)),
            &ba % &divisor,
            "mod_pos_word({a}, {b})"
        );
        assert_eq!(
            BigUint::from(div_pos_word(a, b)),
            &ba / &divisor,
            "div_pos_word({a}, {b})"
        );

        // times_digits: (a + 1) * (b + 1) - 1.
        let product = (&ba + &one) * (&bb + &one) - &one;
        assert_eq!(times_digits_word(a, b), low(&product), "times_digits_word({a}, {b})");
        assert_eq!(
            times_digits_overflow_word(a, b),
            high(&product),
            "times_digits_overflow_word({a}, {b})"
        );

        // Division of the two-digit number (v + 1) * 2^64 + w by the digit d + 1, with (v, w, d) = (a, b, c).
        let dividend = (&ba + &one) * &base + &bb;
        let divisor = &bc + &one;
        assert_eq!(
            BigUint::from(mod_pos_doubleword(a, b, c)),
            &dividend % &divisor,
            "mod_pos_doubleword({a}, {b}, {c})"
        );
        let quotient = &dividend / &divisor;
        assert_eq!(
            div_pos_doubleword(a, b, c),
            low(&quotient),
            "div_pos_doubleword({a}, {b}, {c})"
        );
        // (v + 1) div (d + 1) - 1 modulo 2^64; the high word of the quotient plus one when v >= d.
        let a_div = (&ba + &one) / &divisor;
        let expected = if a_div == BigUint::ZERO {
            MAX
        } else {
            truncate_u64(&(&a_div - &one))
        };
        assert_eq!(
            div_pos_doubleword_overflow(a, b, c),
            expected,
            "div_pos_doubleword_overflow({a}, {b}, {c})"
        );
        if a >= c {
            assert_eq!(
                BigUint::from(expected) + &one,
                &quotient >> 64u32,
                "high word of ((v + 1) * 2^64 + w) div (d + 1) for ({a}, {b}, {c})"
            );
        }

        // Square root of (v + 1) * 2^64 + w; for v = max the root 2^64 has low word 0.
        let root = ((&ba + &one) * &base + &bb).sqrt();
        assert_eq!(sqrt_pos_doubleword(a, b), low(&root), "sqrt_pos_doubleword({a}, {b})");
        if a < MAX {
            assert!(root < base, "the root fits in a word for v < max");
        }
    }

    #[test]
    fn test_bijective_digit_operations_on_boundary_values() {
        for a in BOUNDARY {
            for b in BOUNDARY {
                for c in BOUNDARY {
                    check_bijective_digit_operations(a, b, c);
                }
            }
        }
        // A few values written out by hand.
        assert_eq!(times_bij_word(0, 0, 0), 0);
        assert_eq!(times_bij_word(1, 3, 2), 7);
        assert_eq!(mod_pos_word(17, 4), 2);
        assert_eq!(div_pos_word(17, 4), 3);
        assert_eq!(div_pos_word(17, MAX), 0);
        assert_eq!(times_digits_word(2, 3), 11);
        assert_eq!(times_digits_overflow_word(MAX, MAX), MAX);
        assert_eq!(div_pos_doubleword_overflow(0, 5, 1), MAX);
        assert_eq!(sqrt_pos_doubleword(MAX, 7), 0);
        assert_eq!(sqrt_pos_doubleword(3, 0), 1u64 << 33);
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_random_bijective_digit_operations_match_biguint() {
        random_test(10_000, |rng| {
            let mut pick = || {
                if rng.random_bool(0.25) {
                    BOUNDARY[rng.random_range(0..BOUNDARY.len())]
                } else {
                    rng.random::<u64>()
                }
            };
            let (a, b, c) = (pick(), pick(), pick());
            check_bijective_digit_operations(a, b, c);
        });
    }

    /// Builds `d0 * 2^(64*(n-1)) + ... + d_{n-1}` from most-significant-first digits.
    fn big_from_digits(digits: &[u64]) -> BigUint {
        digits
            .iter()
            .fold(BigUint::ZERO, |result, &digit| (result << 64u32) + digit)
    }

    /// The least-significant 64 bits of `value`.
    fn truncate_u64(value: &BigUint) -> u64 {
        value.iter_u64_digits().next().unwrap_or(0)
    }
}
