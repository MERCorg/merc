//! The raising table: the user-level term of every internal symbol of the standard sorts, as
//! derived from the equations of the bundled specifications (`pos.mcrl2`, `pos64.mcrl2`,
//! `nat64.mcrl2` and the other files in `merc_syntax::spec`).
//!
//! Notation in the comments: `⟦a⟧` is the raised argument `a`, and `N` is 2^64.

use std::rc::Rc;

use merc_data::DataExpression;
use merc_data::DataExpressionKind;
use merc_data::DataExpressionRef;
use merc_data::MachineNumber;
use merc_data::MachineWordOp;
use merc_data::SortArrow;
use merc_data::SortExpression as DataSortExpression;
use merc_data::is_function_sort;
use merc_syntax::BagElement;
use merc_syntax::DataExpr;
use merc_syntax::DataExprBinaryOp;
use merc_syntax::DataExprKind;
use merc_syntax::DataExprUnaryOp;
use merc_syntax::DataExprUpdate;
use merc_syntax::IdDecl;
use merc_syntax::SortExpression;
use merc_utilities::Span;

use super::Literal;
use super::LiteralKind;
use super::Natural;
use super::Raised;
use super::Raiser;
use super::is_internal_sort;
use super::raise_sort;
use crate::system_symbols::C_DUB;
use crate::system_symbols::C_INT;
use crate::system_symbols::C_NAT;
use crate::system_symbols::C_NEG;
use crate::system_symbols::C_REAL;
use crate::system_symbols::C0;
use crate::system_symbols::C1;
use crate::system_symbols::CONCAT_DIGIT_NAT;
use crate::system_symbols::CONCAT_DIGIT_POS;
use crate::system_symbols::MOST_SIGNIFICANT_DIGIT_NAT;
use crate::system_symbols::MOST_SIGNIFICANT_DIGIT_POS;
use crate::system_symbols::POS2NAT;

/// The numeral of 2^64, the base of the machine-word encoding.
const BASE: &str = "18446744073709551616";

/// The numeral of 2^64 - 1, the maximal machine word.
const MAX_WORD: &str = "18446744073709551615";

/// The internal symbols that the table does not raise, with the reason. Raising a term that
/// contains one of them fails.
pub(super) const UNSUPPORTED: &[(&str, &str)] = &[
    (
        "@fset_union",
        "the finite part of a set union; its membership function is not derived yet",
    ),
    (
        "@fset_inter",
        "the finite part of a set intersection; its membership function is not derived yet",
    ),
    (
        "@fbag2fset",
        "the finite part of Bag2Set; its membership function is not derived yet",
    ),
    (
        "@fbag_join",
        "the finite part of a bag union; its multiplicity function is not derived yet",
    ),
    (
        "@fbag_inter",
        "the finite part of a bag intersection; its multiplicity function is not derived yet",
    ),
    (
        "@fbag_diff",
        "the finite part of a bag difference; its multiplicity function is not derived yet",
    ),
    (
        "@is_not_an_update",
        "a test on the shape of a function term, used only in the conditions of the function update equations",
    ),
];

/// Raises the application of the internal symbol `name` to `arguments`, whose values are
/// `values`, or the constant `name` when both are empty. `node` is the term itself.
///
/// Returns `None` when the table has no rule for `name`.
pub(super) fn raise_internal(
    raiser: &mut Raiser,
    node: &DataExpressionRef<'_>,
    name: &str,
    arguments: &[DataExpressionRef<'_>],
    values: &[Raised],
) -> Option<Result<Raised, String>> {
    if let Some(op) = MachineWordOp::from_name(name) {
        return Some(raise_word_operation(op, values));
    }
    if let Some((_, reason)) = UNSUPPORTED.iter().find(|(symbol, _)| *symbol == name) {
        return Some(Err(format!("{name} cannot be raised: {reason}")));
    }

    numbers(name, arguments, values)
        .transpose()
        .or_else(|| pairs(name, values).transpose())
        .or_else(|| functions(raiser, node, name, arguments, values).transpose())
}

/// The numeric constructors and mappings of `Pos`, `Nat`, `Int` and `Real`.
fn numbers(name: &str, arguments: &[DataExpressionRef<'_>], values: &[Raised]) -> Result<Option<Raised>, String> {
    let n = |index: usize| values[index].user();
    let w = |index: usize| values[index].word();

    let raised = match (name, values) {
        (C0, []) => Raised::Number(Natural::from(0)),
        (C1, []) => Raised::Number(Natural::from(1)),
        // 2 * p + b.
        (C_DUB, [_, Raised::Number(p)]) if as_bool(&arguments[0]).is_some() => {
            let mut value = p.clone();
            value.mul_add(2, u64::from(as_bool(&arguments[0]) == Some(true)));
            Raised::Number(value)
        }
        (C_DUB, [_, _]) => expr(add(mul(number("2"), n(1)?), bit_value(n(0)?))),
        // The embeddings of one sort into a wider one, which type checking inserts again.
        (C_NAT | C_INT | POS2NAT, [inner]) => match inner {
            Raised::Number(_) => inner.clone(),
            _ => expr(inner.user()?),
        },
        (C_NEG, [_]) => expr(unary(DataExprUnaryOp::Minus, n(0)?)),
        (C_REAL, [numerator, Raised::Number(denominator)]) if denominator.is_one() => match numerator {
            Raised::Number(_) => numerator.clone(),
            _ => expr(numerator.user()?),
        },
        (C_REAL, [_, _]) => expr(binary(DataExprBinaryOp::Div, n(0)?, n(1)?)),

        // The digits of the machine-word encoding: w + 1, N * p + w + 1, w and N * p + w.
        (MOST_SIGNIFICANT_DIGIT_POS, [_]) => match w(0)? {
            (_, Some(word)) => {
                let mut value = Natural::from(word);
                value.mul_add(1, 1);
                Raised::Number(value)
            }
            (word, None) => expr(add(word, number("1"))),
        },
        (MOST_SIGNIFICANT_DIGIT_NAT, [_]) => match w(0)? {
            (_, Some(word)) => Raised::Number(Natural::from(word)),
            (word, None) => expr(word),
        },
        (CONCAT_DIGIT_POS | CONCAT_DIGIT_NAT, [high, _]) => {
            let offset = u64::from(name == CONCAT_DIGIT_POS);
            match (high, w(1)?) {
                (Raised::Number(high), (_, Some(word))) => {
                    let mut value = high.clone();
                    // In two steps, since a factor of 2^64 does not fit the digit arithmetic.
                    value.mul_add(1 << 32, 0);
                    value.mul_add(1 << 32, word);
                    value.mul_add(1, offset);
                    Raised::Number(value)
                }
                (_, (word, _)) => {
                    let shifted = add(mul(number(BASE), n(0)?), word);
                    expr(if offset == 1 {
                        add(shifted, number("1"))
                    } else {
                        shifted
                    })
                }
            }
        }

        // Successor and predecessor.
        ("@succ_pos" | "@succ_nat", [Raised::Number(value)]) => {
            let mut value = value.clone();
            value.mul_add(1, 1);
            Raised::Number(value)
        }
        ("@succ_pos" | "@succ_nat", [_]) => expr(add(n(0)?, number("1"))),
        ("@pospred", [_]) => {
            let p = n(0)?;
            expr(ite(
                equal(p.clone(), number("1")),
                number("1"),
                apply("Int2Pos", vec![sub(p, number("1"))]),
            ))
        }
        // natpred(0) = 0.
        ("@natpred", [_]) => expr(monus(n(0)?, number("1"))),

        // Predicates.
        ("@equals_one", [_]) => expr(equal(n(0)?, number("1"))),
        ("@equals_zero", [_]) => expr(equal(n(0)?, number("0"))),
        ("@not_equals_zero", [_]) => expr(binary(DataExprBinaryOp::NotEqual, n(0)?, number("0"))),
        ("@even", [_]) => expr(equal(modulo(n(0)?, number("2")), number("0"))),
        ("@is_odd", [_]) => expr(equal(modulo(n(0)?, number("2")), number("1"))),

        // Addition and multiplication.
        ("@plus_pos" | "@plus_nat", [_, _]) => expr(add(n(0)?, n(1)?)),
        ("@add_with_carry", [_, _]) => expr(add(add(n(0)?, n(1)?), number("1"))),
        ("@addc", [_, _, _]) => expr(add(add(n(1)?, n(2)?), bit_value(n(0)?))),
        ("@times_ordered", [_, _]) => expr(mul(n(0)?, n(1)?)),
        // p * (w + 1), p * N and p * N + q (pos64.mcrl2).
        ("@times_digit", [_, _]) => expr(mul(n(0)?, add(w(1)?.0, number("1")))),
        ("@times_base", [_]) => expr(mul(n(0)?, number(BASE))),
        ("@plus_shift", [_, _]) => expr(add(mul(n(0)?, number(BASE)), n(1)?)),
        // p * v + c, only called with v >= 1, and o * N + w + 1 (pos64.mcrl2).
        ("@times_overflow", [_, _, _]) => expr(add(mul(n(0)?, w(1)?.0), w(2)?.0)),
        ("@times_whr_mult_overflow", [_, _]) => expr(add(add(mul(w(1)?.0, number(BASE)), w(0)?.0), number("1"))),
        ("@dub", [_, _]) => expr(add(mul(number("2"), n(1)?), bit_value(n(0)?))),
        ("@dubsucc", [_]) => expr(add(mul(number("2"), n(0)?), number("1"))),
        ("@div2", [_]) => expr(div(n(0)?, number("2"))),

        // Truncated subtraction. @monus_whr(p1, w1, p2, w2, m) is only called with
        // m = @monus_pos(p1, p2), from @monus_pos(@concat_digit_pos(p1, w1), @concat_digit_pos(p2, w2)).
        ("@monus" | "@monus_pos" | "@monuspos", [_, _]) => expr(monus(n(0)?, n(1)?)),
        ("@monus_whr", [_, _, _, _, _]) => {
            expr(monus(digit_pos_value(n(0)?, w(1)?.0), digit_pos_value(n(2)?, w(3)?.0)))
        }

        // The multiplicity arithmetic of bags (nat64.mcrl2).
        ("@swap_zero", [_, _]) => expr(swap_zero(n(0)?, n(1)?)),
        ("@swap_zero_add", [_, _, _, _]) => {
            let (n1, n2, m1, m2) = (n(0)?, n(1)?, n(2)?, n(3)?);
            expr(swap_zero(
                add(n1.clone(), n2.clone()),
                add(swap_zero(n1, m1), swap_zero(n2, m2)),
            ))
        }
        ("@swap_zero_min", [_, _, _, _]) => {
            let (n1, n2, m1, m2) = (n(0)?, n(1)?, n(2)?, n(3)?);
            expr(swap_zero(
                apply("min", vec![n1.clone(), n2.clone()]),
                apply("min", vec![swap_zero(n1, m1), swap_zero(n2, m2)]),
            ))
        }
        ("@swap_zero_monus", [_, _, _, _]) => {
            let (n1, n2, m1, m2) = (n(0)?, n(1)?, n(2)?, n(3)?);
            expr(swap_zero(
                monus(n1.clone(), n2.clone()),
                monus(swap_zero(n1, m1), swap_zero(n2, m2)),
            ))
        }

        // Division with a Nat divisor, which is never 0 where these are applied.
        ("@div_nat", [_, _]) => expr(div(n(0)?, nat2pos(n(1)?))),
        ("@mod_nat", [_, _]) => expr(modulo(n(0)?, nat2pos(n(1)?))),

        // Exponentiation, from exp(b, e) with e = n1 * N + w (nat64.mcrl2). The first argument of
        // @exp_aux3 and @exp_aux4 is the rightmost bit of w; @exp_auxtrue and @exp_auxfalse
        // compute exp(b, 2 * (n1 * N + w) + 1) and exp(b, 2 * (n1 * N + w)).
        ("@exp_aux3n" | "@exp_aux3p", [_, _, _]) => expr(apply("exp", vec![n(1)?, w(2)?.0])),
        ("@exp_aux4n" | "@exp_aux4p", [_, _, _, _]) => expr(apply("exp", vec![n(1)?, digit_nat_value(n(2)?, w(3)?.0)])),
        ("@exp_auxtruen" | "@exp_auxtruep", [_, _, _]) => expr(apply(
            "exp",
            vec![
                n(0)?,
                add(mul(number("2"), digit_nat_value(n(1)?, w(2)?.0)), number("1")),
            ],
        )),
        ("@exp_auxfalsen" | "@exp_auxfalsep", [_, _, _]) => expr(apply(
            "exp",
            vec![n(0)?, mul(number("2"), digit_nat_value(n(1)?, w(2)?.0))],
        )),

        // Square roots, from sqrt(n) (nat.mcrl2, nat64.mcrl2).
        ("@sqrt_nat", [_, _, _]) => {
            let in_pattern = is_symbol(&arguments[1], C0) && is_application_of(&arguments[2], "@powerlog2");
            if !in_pattern {
                return Err("@sqrt_nat is only raised in the pattern @sqrt_nat(n, @c0, @powerlog2(p))".to_string());
            }
            expr(apply("sqrt", vec![n(0)?]))
        }
        ("@powerlog2", [_]) => {
            return Err("@powerlog2 is only raised in the pattern @sqrt_nat(n, @c0, @powerlog2(p))".to_string());
        }
        // The first argument is the number whose root is computed, the others are its digits.
        ("@sqrt_whr1" | "@sqrt_whr2" | "@sqrt_whr3", [_, ..]) => expr(apply("sqrt", vec![n(0)?])),

        // Fractions (real.mcrl2, real64.mcrl2): @redfracwhr(p, x div p, x mod p) is x / p, and
        // @redfrachlp(p / q, y) is y + q / p.
        ("@redfrac", [_, _]) => expr(binary(DataExprBinaryOp::Div, n(0)?, n(1)?)),
        ("@redfracwhr", [_, _, _]) => expr(add(n(1)?, binary(DataExprBinaryOp::Div, n(2)?, n(0)?))),
        ("@redfrachlp", [_, _]) => expr(add(n(1)?, binary(DataExprBinaryOp::Div, number("1"), n(0)?))),

        // Words computed from numbers.
        ("@mod_nat_word", [_, _]) => word(modulo(n(0)?, nat2pos(w(1)?.0))),
        // The most significant word, only applied to a number below N.
        ("@msd", [_]) => word(n(0)?),
        // One word of x div m, for x < m * N (nat64.mcrl2).
        ("@div_bold" | "@div_bold_whr1", [_, _, ..]) => word(div(n(0)?, nat2pos(n(1)?))),
        // From @div_bold_whr1(p1 * N + w1, w2 * N + w3, w2), with n = p1.
        ("@div_bold_whr2", [_, _, _, _]) => word(div(
            digit_nat_value(n(0)?, w(1)?.0),
            nat2pos(digit_nat_value(w(2)?.0, w(3)?.0)),
        )),
        ("@div_bold_whr3", [_, _, _]) => {
            let overflow = w(2)?.0;
            word(ite(
                less(n(0)?, mul(overflow.clone(), n(1)?)),
                word_minus(overflow.clone(), number("1")),
                overflow,
            ))
        }
        _ => return Ok(None),
    };
    Ok(Some(raised))
}

/// The pairs of natural numbers, with the quotient and remainder or the root and remainder that
/// the helper computes.
fn pairs(name: &str, values: &[Raised]) -> Result<Option<Raised>, String> {
    let n = |index: usize| values[index].user();
    let w = |index: usize| values[index].word();
    let p = |index: usize| values[index].pair();

    let raised = match (name, values) {
        ("@first", [_]) => expr(p(0)?.0),
        ("@last", [_]) => expr(p(0)?.1),
        ("@cPair" | "@nnPair", [_, _]) => Raised::Pair(n(0)?, n(1)?),

        // Division with a Pos divisor, with a Nat divisor and with a word divisor; none is 0.
        ("@divmod", [_, _]) => divmod(n(0)?, n(1)?),
        ("@divmod_aux", [_, _]) => divmod(n(0)?, nat2pos(n(1)?)),
        ("@divmod_word", [_, _]) => divmod(n(0)?, nat2pos(w(1)?.0)),
        // From @divmod(@cDub(b, p), q) with pr = @divmod(p, q) (nat.mcrl2).
        ("@gdivmod", [_, _, _]) => {
            let (first, last) = p(0)?;
            let divisor = n(2)?;
            let dividend = add(
                mul(number("2"), add(mul(first, divisor.clone()), last)),
                bit_value(n(1)?),
            );
            divmod(dividend, divisor)
        }
        // (2 * m + [p <= n], n - p if p <= n, else n) (nat.mcrl2).
        ("@ggdivmod", [_, _, _]) => {
            let (remainder, quotient, divisor) = (n(0)?, n(1)?, n(2)?);
            let smaller = less(remainder.clone(), divisor.clone());
            Raised::Pair(
                add(
                    mul(number("2"), quotient),
                    ite(smaller.clone(), number("0"), number("1")),
                ),
                ite(smaller, remainder.clone(), monus(remainder, divisor)),
            )
        }
        // From @divmod_word(p * N + w1, w2), with pr = @divmod_word(p, w2) (nat64.mcrl2).
        ("@divmod_word_whr", [_, _, _]) => {
            let (first, last) = p(2)?;
            let divisor = w(1)?.0;
            let high = add(mul(first, divisor.clone()), last);
            divmod(digit_nat_value(high, w(0)?.0), nat2pos(divisor))
        }
        // From @divmod_aux(p1 * N + w1, m), with pr = @divmod_aux(p1, m) (nat64.mcrl2).
        ("@divmod_aux_whr1", [_, _, _]) => {
            let (first, last) = p(1)?;
            let divisor = n(0)?;
            let high = add(mul(first, divisor.clone()), last);
            divmod(digit_nat_value(high, w(2)?.0), nat2pos(divisor))
        }
        // (n * N + n1 div m, n1 mod m), with n1 < m * N.
        ("@divmod_aux_whr2", [_, _, _]) => {
            let (divisor, high, rest) = (nat2pos(n(0)?), n(1)?, n(2)?);
            Raised::Pair(
                add(mul(high, number(BASE)), div(rest.clone(), divisor.clone())),
                modulo(rest, divisor),
            )
        }
        ("@divmod_aux_whr3", [_, _, _, _]) => {
            let (divisor, high, rest, quotient) = (n(0)?, n(1)?, n(2)?, w(3)?.0);
            Raised::Pair(
                digit_nat_value(high, quotient.clone()),
                monus(rest, mul(divisor, quotient)),
            )
        }

        // (sqrt(n), n - sqrt(n)^2).
        ("@sqrt_pair" | "@sqrt_pair_whr1", [_, ..]) => sqrt_pair(n(0)?),
        ("@sqrt_pair_whr2", [_, _]) => {
            let (number, root) = (n(0)?, n(1)?);
            Raised::Pair(root.clone(), monus(number, mul(root.clone(), root)))
        }
        // From @sqrt_pair((P * N + w1) * N + w2), with pr = @sqrt_pair(P) = (r, P - r^2).
        ("@sqrt_pair_whr3", [_, _, _]) => {
            let (root, rest) = p(2)?;
            let high = add(mul(root.clone(), root), rest);
            sqrt_pair(digit_nat_value(digit_nat_value(high, w(0)?.0), w(1)?.0))
        }
        // The root a + m of a^2 + r, for a root estimate m (nat64.mcrl2).
        ("@sqrt_pair_whr4" | "@sqrt_pair_whr5", [_, _, ..]) => {
            let (estimate, rest) = (n(0)?, n(1)?);
            sqrt_pair(add(mul(estimate.clone(), estimate), rest))
        }
        ("@sqrt_pair_whr6", [_, _, _]) => {
            let (estimate, rest, digit) = (n(0)?, n(1)?, n(2)?);
            let doubled = add(add(estimate.clone(), estimate.clone()), digit.clone());
            Raised::Pair(add(estimate, digit.clone()), monus(rest, mul(doubled, digit)))
        }
        _ => return Ok(None),
    };
    Ok(Some(raised))
}

/// The containers and the functions of their characteristic and multiplicity functions.
fn functions(
    raiser: &mut Raiser,
    node: &DataExpressionRef<'_>,
    name: &str,
    arguments: &[DataExpressionRef<'_>],
    values: &[Raised],
) -> Result<Option<Raised>, String> {
    let n = |index: usize| values[index].user();

    // The constant functions, as a constant or applied to an argument.
    let constant = match name {
        "@false_" => Some(DataExprKind::Bool(false).into()),
        "@true_" => Some(DataExprKind::Bool(true).into()),
        "@zero_" => Some(number("0")),
        "@one_" => Some(number("1")),
        _ => None,
    };
    if let Some(value) = constant {
        return Ok(Some(match values {
            [] => {
                let element = element_sort(&node.protect())?;
                expr(lambda(raiser, element, value))
            }
            [_] => expr(value),
            _ => return Ok(None),
        }));
    }

    let raised = match (name, values) {
        // Finite sets and bags.
        ("@fset_insert" | "@fset_cons", [_, _]) => insert_into_set(n(0)?, &values[1])?,
        ("@fset_cinsert", [_, _, _]) => {
            let inserted = insert_into_set(n(0)?, &values[2])?.user()?;
            expr(ite(n(1)?, inserted, n(2)?))
        }
        ("@fbag_insert" | "@fbag_cons", [_, _, _]) => insert_into_bag(n(0)?, n(1)?, &values[2])?,
        ("@fbag_cinsert", [_, Raised::Number(count), bag]) => {
            if count.is_zero() {
                bag.clone()
            } else {
                insert_into_bag(n(0)?, n(1)?, bag)?
            }
        }
        ("@fbag_cinsert", [_, _, _]) => {
            let (element, count, bag) = (n(0)?, n(1)?, n(2)?);
            expr(ite(
                equal(count.clone(), number("0")),
                bag,
                insert_into_bag(element, count, &values[2])?.user()?,
            ))
        }
        ("@fset2fbag", [_]) => expr(apply("Set2Bag", vec![n(0)?])),
        ("@setfset" | "@bagfbag", [_]) => expr(n(0)?),

        // Comprehensions: { x: S | f(x) } for a set and a bag.
        ("@setcomp" | "@bagcomp", [_]) => {
            let element = element_sort(&arguments[0].protect())?;
            let variable = raiser.bound_variable();
            let body = apply_to(n(0)?, &variable);
            expr(comprehension(variable, element, body))
        }
        // The set of the x with f(x) != (x in s), and the bag of the x with multiplicity
        // @swap_zero(f(x), count(x, b)) (set64.mcrl2, bag64.mcrl2).
        ("@set", [_, _]) => {
            if is_symbol(&arguments[0], "@false_") {
                expr(n(1)?)
            } else {
                let element = element_sort(&arguments[0].protect())?;
                let variable = raiser.bound_variable();
                let member = apply_to(n(0)?, &variable);
                let finite = n(1)?;
                let body = if finite.node == DataExprKind::EmptySet {
                    member
                } else {
                    binary(
                        DataExprBinaryOp::NotEqual,
                        member,
                        binary(DataExprBinaryOp::In, id(&variable), finite),
                    )
                };
                expr(comprehension(variable, element, body))
            }
        }
        ("@bag", [_, _]) => {
            if is_symbol(&arguments[0], "@zero_") {
                expr(n(1)?)
            } else {
                let element = element_sort(&arguments[0].protect())?;
                let variable = raiser.bound_variable();
                let count = apply("count", vec![id(&variable), n(1)?]);
                let body = swap_zero(apply_to(n(0)?, &variable), count);
                expr(comprehension(variable, element, body))
            }
        }

        // Pointwise operations on functions, as a lambda over the element sort.
        ("@not_", [_]) => pointwise(raiser, node, |x| {
            Ok(unary(DataExprUnaryOp::Negation, apply_to(n(0)?, x)))
        })?,
        ("@and_", [_, _]) => pointwise(raiser, node, |x| {
            Ok(binary(DataExprBinaryOp::Conj, apply_to(n(0)?, x), apply_to(n(1)?, x)))
        })?,
        ("@or_", [_, _]) => pointwise(raiser, node, |x| {
            Ok(binary(DataExprBinaryOp::Disj, apply_to(n(0)?, x), apply_to(n(1)?, x)))
        })?,
        ("@add_", [_, _]) => pointwise(raiser, node, |x| Ok(add(apply_to(n(0)?, x), apply_to(n(1)?, x))))?,
        ("@min_", [_, _]) => pointwise(raiser, node, |x| {
            Ok(apply("min", vec![apply_to(n(0)?, x), apply_to(n(1)?, x)]))
        })?,
        ("@monus_", [_, _]) => pointwise(raiser, node, |x| Ok(monus(apply_to(n(0)?, x), apply_to(n(1)?, x))))?,
        ("@Nat2Bool_", [_]) => pointwise(raiser, node, |x| {
            Ok(binary(DataExprBinaryOp::GreaterThan, apply_to(n(0)?, x), number("0")))
        })?,
        ("@Bool2Nat_", [_]) => pointwise(raiser, node, |x| Ok(ite(apply_to(n(0)?, x), number("1"), number("0"))))?,

        // f[x -> v]; the stable update has the same value, and only steers the rewriting.
        ("@func_update" | "@func_update_stable", [_, _, _]) => expr(
            DataExprKind::FunctionUpdate {
                expr: Box::new(n(0)?),
                update: Box::new(DataExprUpdate {
                    expr: n(1)?,
                    update: n(2)?,
                }),
            }
            .into(),
        ),
        // The update of a function with more than one argument, which has no update syntax:
        // lambda y1: S1, ..., yk: Sk. if(y1 == x1 && ... && yk == xk, v, f(y1, ..., yk)).
        ("@func_update" | "@func_update_stable", [_, updated @ .., _]) if updated.len() >= 2 => {
            let sorts = domain_sorts(&arguments[0].protect())?;
            let mut variables = Vec::new();
            let mut condition: Option<DataExpr> = None;
            for (sort, value) in sorts.into_iter().zip(updated) {
                let variable = raiser.fresh("y");
                let test = equal(id(&variable), value.user()?);
                condition = Some(match condition {
                    Some(condition) => binary(DataExprBinaryOp::Conj, condition, test),
                    None => test,
                });
                variables.push(IdDecl::new(variable, sort, Span::default()));
            }
            let applied = DataExprKind::Application {
                function: Box::new(n(0)?),
                arguments: variables.iter().map(|variable| id(&variable.identifier.node)).collect(),
            };
            let body = ite(
                condition.expect("an update has arguments"),
                n(values.len() - 1)?,
                applied.into(),
            );
            expr(
                DataExprKind::Lambda {
                    variables,
                    body: Box::new(body),
                }
                .into(),
            )
        }
        ("@if_always_else", [_, _, _]) => expr(ite(n(0)?, n(1)?, n(2)?)),
        _ => return Ok(None),
    };
    Ok(Some(raised))
}

/// Raises a machine-word operation: natively evaluated when all its arguments are constants, and
/// otherwise as the expression of its value on the `Nat` values of the words.
fn raise_word_operation(op: MachineWordOp, values: &[Raised]) -> Result<Raised, String> {
    // @shift_right is the only operation with a Bool argument.
    let first_word = usize::from(op == MachineWordOp::ShiftRight);
    let mut words = Vec::with_capacity(values.len());
    for value in &values[first_word.min(values.len())..] {
        words.push(value.word()?);
    }
    let bit = if op == MachineWordOp::ShiftRight {
        Some(values.first().ok_or("@shift_right has two arguments")?.user()?)
    } else {
        None
    };

    // Constant arguments: evaluate the operation natively.
    let constant_bit = match &bit {
        Some(bit) => match bit.node {
            DataExprKind::Bool(value) => Some(Some(value)),
            _ => None,
        },
        None => Some(None),
    };
    if let Some(constant_bit) = constant_bit
        && let Some(constants) = words
            .iter()
            .map(|(_, constant)| *constant)
            .collect::<Option<Vec<u64>>>()
    {
        let mut arguments: Vec<DataExpression> = Vec::new();
        if let Some(bit) = constant_bit {
            arguments.push(DataExpression::bool_literal(bit));
        }
        arguments.extend(
            constants
                .iter()
                .map(|value| DataExpression::from(MachineNumber::new(*value))),
        );
        if let Some(result) = op.evaluate(arguments.iter().map(|argument| argument.copy())) {
            return Ok(match result.kind() {
                DataExpressionKind::MachineNumber(value) => {
                    Raised::Word(number(&value.value().to_string()), Some(value.value()))
                }
                DataExpressionKind::FunctionSymbol(symbol) => {
                    Raised::Expr(DataExprKind::Bool(symbol.name().value() == "true").into())
                }
                _ => unreachable!("a machine-word operation yields a word or a Boolean"),
            });
        }
    }

    let a = |index: usize| -> Result<DataExpr, String> {
        words
            .get(index)
            .map(|(word, _)| word.clone())
            .ok_or_else(|| format!("{} has too few arguments", op.name()))
    };
    let n = number(BASE);
    let low = |value: DataExpr| modulo(value, number(BASE));
    let high = |value: DataExpr| div(value, number(BASE));

    use MachineWordOp as Op;
    let word_value = match op {
        Op::ZeroWord | Op::OneWord | Op::TwoWord | Op::ThreeWord | Op::FourWord | Op::MaxWord => {
            unreachable!("a constant is evaluated natively")
        }
        Op::SuccWord => low(add(a(0)?, number("1"))),
        Op::PredWord => word_minus(a(0)?, number("1")),
        Op::SqrtWord => apply("sqrt", vec![a(0)?]),
        Op::AddWord => low(add(a(0)?, a(1)?)),
        Op::AddWithCarryWord => low(add(add(a(0)?, a(1)?), number("1"))),
        Op::TimesWord => low(mul(a(0)?, a(1)?)),
        Op::TimesOverflowWord => high(mul(a(0)?, a(1)?)),
        Op::MinusWord => word_minus(a(0)?, a(1)?),
        Op::MonusWord => monus(a(0)?, a(1)?),
        Op::DivWord => div(a(0)?, nat2pos(a(1)?)),
        Op::ModWord => modulo(a(0)?, nat2pos(a(1)?)),
        Op::TimesWithCarryWord => low(add(mul(a(0)?, a(1)?), a(2)?)),
        Op::TimesWithCarryOverflowWord => high(add(mul(a(0)?, a(1)?), a(2)?)),
        Op::DivDoubleword => low(div(digit_nat_value(a(0)?, a(1)?), nat2pos(a(2)?))),
        Op::ModDoubleword => modulo(digit_nat_value(a(0)?, a(1)?), nat2pos(a(2)?)),
        Op::SqrtDoubleword => apply("sqrt", vec![digit_nat_value(a(0)?, a(1)?)]),
        Op::SqrtTripleword => low(apply("sqrt", vec![words_value(&[a(0)?, a(1)?, a(2)?])])),
        Op::SqrtTriplewordOverflow => high(apply("sqrt", vec![words_value(&[a(0)?, a(1)?, a(2)?])])),
        Op::DivDoubleDoubleword => low(div(
            digit_nat_value(a(0)?, a(1)?),
            nat2pos(digit_nat_value(a(2)?, a(3)?)),
        )),
        Op::SqrtQuadrupleword => low(apply("sqrt", vec![words_value(&[a(0)?, a(1)?, a(2)?, a(3)?])])),
        Op::SqrtQuadruplewordOverflow => high(apply("sqrt", vec![words_value(&[a(0)?, a(1)?, a(2)?, a(3)?])])),
        Op::DivTripleDoubleword => low(div(
            words_value(&[a(0)?, a(1)?, a(2)?]),
            nat2pos(digit_nat_value(a(3)?, a(4)?)),
        )),
        // (if(b, N, 0) + a) div 2.
        Op::ShiftRight => div(
            add(ite(bit.expect("@shift_right has a bit"), n.clone(), number("0")), a(0)?),
            number("2"),
        ),
        // The digits w + 1: one step of a multiplication, max((w + 1) * v + c - 1, 0).
        Op::TimesBijWord => low(monus(add(mul(add(a(0)?, number("1")), a(1)?), a(2)?), number("1"))),
        Op::TimesBijOverflowWord => high(monus(add(mul(add(a(0)?, number("1")), a(1)?), a(2)?), number("1"))),
        Op::ModPosWord => modulo(a(0)?, add(a(1)?, number("1"))),
        Op::DivPosWord => div(a(0)?, add(a(1)?, number("1"))),
        // (a + 1) * (b + 1) - 1 = a * b + a + b.
        Op::TimesDigitsWord => low(add(add(mul(a(0)?, a(1)?), a(0)?), a(1)?)),
        Op::TimesDigitsOverflowWord => high(add(add(mul(a(0)?, a(1)?), a(0)?), a(1)?)),
        Op::ModPosDoubleword => modulo(digit_pos_value(a(0)?, a(1)?), add(a(2)?, number("1"))),
        Op::DivPosDoubleword => low(div(digit_pos_value(a(0)?, a(1)?), add(a(2)?, number("1")))),
        // (v + 1) div (d + 1) - 1, modulo N.
        Op::DivPosDoublewordOverflow => word_minus(div(add(a(0)?, number("1")), add(a(2)?, number("1"))), number("1")),
        Op::SqrtPosDoubleword => low(apply("sqrt", vec![digit_pos_value(a(0)?, a(1)?)])),

        // Predicates on words.
        Op::EqualsZeroWord => return Ok(expr(equal(a(0)?, number("0")))),
        Op::NotEqualsZeroWord => return Ok(expr(binary(DataExprBinaryOp::NotEqual, a(0)?, number("0")))),
        Op::EqualsOneWord => return Ok(expr(equal(a(0)?, number("1")))),
        Op::EqualsMaxWord => return Ok(expr(equal(a(0)?, number(MAX_WORD)))),
        Op::RightmostBit => return Ok(expr(equal(modulo(a(0)?, number("2")), number("1")))),
        Op::AddOverflowWord => {
            return Ok(expr(binary(DataExprBinaryOp::GreaterEqual, add(a(0)?, a(1)?), n)));
        }
        Op::AddWithCarryOverflowWord => {
            return Ok(expr(binary(
                DataExprBinaryOp::GreaterEqual,
                add(add(a(0)?, a(1)?), number("1")),
                n,
            )));
        }
        Op::Equal => return Ok(expr(equal(a(0)?, a(1)?))),
        Op::NotEqual => return Ok(expr(binary(DataExprBinaryOp::NotEqual, a(0)?, a(1)?))),
        Op::Less => return Ok(expr(less(a(0)?, a(1)?))),
        Op::LessEqual => return Ok(expr(binary(DataExprBinaryOp::LessEqual, a(0)?, a(1)?))),
        Op::Greater => return Ok(expr(binary(DataExprBinaryOp::GreaterThan, a(0)?, a(1)?))),
        Op::GreaterEqual => return Ok(expr(binary(DataExprBinaryOp::GreaterEqual, a(0)?, a(1)?))),
    };
    Ok(word(word_value))
}

/// The pair of the quotient and remainder of `dividend` by `divisor`.
fn divmod(dividend: DataExpr, divisor: DataExpr) -> Raised {
    Raised::Pair(div(dividend.clone(), divisor.clone()), modulo(dividend, divisor))
}

/// The pair of the root of `value` and the rest `value - root^2`.
fn sqrt_pair(value: DataExpr) -> Raised {
    let root = apply("sqrt", vec![value.clone()]);
    Raised::Pair(root.clone(), monus(value, mul(root.clone(), root)))
}

/// The literal of the given `kind` with `element` in front of `rest`, or `None` when `rest` is not
/// a literal of that kind.
pub(super) fn prepend(
    kind: LiteralKind,
    element: DataExpr,
    multiplicity: Option<DataExpr>,
    rest: &Raised,
) -> Option<Raised> {
    let rest = match rest {
        Raised::Literal(literal) if literal.kind == kind => Some(literal.clone()),
        Raised::Expr(empty)
            if matches!(
                (kind, &empty.node),
                (LiteralKind::List, DataExprKind::EmptyList)
                    | (LiteralKind::Set, DataExprKind::EmptySet)
                    | (LiteralKind::Bag, DataExprKind::EmptyBag)
            ) =>
        {
            None
        }
        _ => return None,
    };
    Some(Raised::Literal(Rc::new(Literal {
        kind,
        element,
        multiplicity,
        rest,
    })))
}

/// `{e} + s`, or the set literal with `e` added when `s` is one.
fn insert_into_set(element: DataExpr, set: &Raised) -> Result<Raised, String> {
    if let Some(literal) = prepend(LiteralKind::Set, element.clone(), None, set) {
        return Ok(literal);
    }
    Ok(expr(add(DataExprKind::Set(vec![element]).into(), set.user()?)))
}

/// `{e: n} + b`, or the bag literal with `e: n` added when `b` is one.
fn insert_into_bag(element: DataExpr, multiplicity: DataExpr, bag: &Raised) -> Result<Raised, String> {
    if let Some(literal) = prepend(LiteralKind::Bag, element.clone(), Some(multiplicity.clone()), bag) {
        return Ok(literal);
    }
    let entry = BagElement {
        expr: element,
        multiplicity,
    };
    Ok(expr(add(DataExprKind::Bag(vec![entry]).into(), bag.user()?)))
}

/// The lambda `lambda x: S. body(x)` over the element sort of the function `node`, for a
/// pointwise operation on functions.
fn pointwise<F>(raiser: &mut Raiser, node: &DataExpressionRef<'_>, body: F) -> Result<Raised, String>
where
    F: FnOnce(&str) -> Result<DataExpr, String>,
{
    let element = element_sort(&node.protect())?;
    let variable = raiser.bound_variable();
    let body = body(&variable)?;
    Ok(expr(lambda_over(variable, element, body)))
}

/// `lambda x: S. value`, for the variable that raising binds.
fn lambda(raiser: &mut Raiser, element: SortExpression, value: DataExpr) -> DataExpr {
    let variable = raiser.bound_variable();
    lambda_over(variable, element, value)
}

fn lambda_over(variable: String, element: SortExpression, body: DataExpr) -> DataExpr {
    DataExprKind::Lambda {
        variables: vec![IdDecl::new(variable, element, Span::default())],
        body: Box::new(body),
    }
    .into()
}

/// `{ x: S | body }`.
fn comprehension(variable: String, element: SortExpression, body: DataExpr) -> DataExpr {
    DataExprKind::SetBagComp {
        variable: IdDecl::new(variable, element, Span::default()),
        predicate: Box::new(body),
    }
    .into()
}

/// `function(x)` for the variable `x` that raising binds: the body of `function` when it is a
/// lambda over `x` itself, so that the lambdas of nested pointwise operations are merged.
fn apply_to(function: DataExpr, variable: &str) -> DataExpr {
    if let DataExprKind::Lambda { variables, body } = &function.node
        && let [bound] = variables.as_slice()
        && bound.identifier.node == variable
    {
        return (**body).clone();
    }
    DataExprKind::Application {
        function: Box::new(function),
        arguments: vec![id(variable)],
    }
    .into()
}

/// The raised domain of the function sort of `function`, the element sort of a set or bag.
fn element_sort(function: &DataExpression) -> Result<SortExpression, String> {
    let sort = function
        .try_data_sort()
        .ok_or_else(|| format!("the sort of {function} is unknown"))?;
    domain_of(&sort)
}

fn domain_of(sort: &DataSortExpression) -> Result<SortExpression, String> {
    if !is_function_sort(sort) {
        return Err(format!("{sort} is not a function sort"));
    }
    let arrow = SortArrow::from(merc_aterm::ATerm::from(sort.clone()));
    let domain = arrow
        .domain()
        .iter()
        .next()
        .ok_or_else(|| format!("{sort} has no domain"))?;
    if is_internal_sort(&domain) {
        return Err(format!("the internal sort {domain} cannot be raised"));
    }
    Ok(raise_sort(&domain))
}

/// The raised domain sorts of the function `function`.
fn domain_sorts(function: &DataExpression) -> Result<Vec<SortExpression>, String> {
    let sort = function
        .try_data_sort()
        .ok_or_else(|| format!("the sort of {function} is unknown"))?;
    if !is_function_sort(&sort) {
        return Err(format!("{sort} is not a function sort"));
    }
    let arrow = SortArrow::from(merc_aterm::ATerm::from(sort.clone()));
    arrow
        .domain()
        .iter()
        .map(|domain| {
            if is_internal_sort(&domain) {
                Err(format!("the internal sort {domain} cannot be raised"))
            } else {
                Ok(raise_sort(&domain))
            }
        })
        .collect()
}

/// The Boolean literal `arg`, if it is one.
fn as_bool(arg: &DataExpressionRef<'_>) -> Option<bool> {
    match arg.kind() {
        DataExpressionKind::FunctionSymbol(symbol) => match symbol.name().value() {
            "true" => Some(true),
            "false" => Some(false),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `arg` is the constant `name`.
fn is_symbol(arg: &DataExpressionRef<'_>, name: &str) -> bool {
    matches!(arg.kind(), DataExpressionKind::FunctionSymbol(symbol) if symbol.name().value() == name)
}

/// Whether `arg` is an application of the function symbol `name`.
fn is_application_of(arg: &DataExpressionRef<'_>, name: &str) -> bool {
    matches!(arg.kind(), DataExpressionKind::Application(_))
        && matches!(arg.data_head().kind(), DataExpressionKind::FunctionSymbol(symbol) if symbol.name().value() == name)
}

fn expr(value: DataExpr) -> Raised {
    Raised::Expr(value)
}

fn word(value: DataExpr) -> Raised {
    Raised::Word(value, None)
}

fn number(value: &str) -> DataExpr {
    DataExprKind::Number(value.to_string()).into()
}

fn id(name: &str) -> DataExpr {
    DataExprKind::Id(name.to_string()).into()
}

fn apply(name: &str, arguments: Vec<DataExpr>) -> DataExpr {
    DataExprKind::Application {
        function: Box::new(id(name)),
        arguments,
    }
    .into()
}

pub(super) fn unary(op: DataExprUnaryOp, operand: DataExpr) -> DataExpr {
    DataExprKind::Unary {
        op,
        expr: Box::new(operand),
    }
    .into()
}

pub(super) fn binary(op: DataExprBinaryOp, lhs: DataExpr, rhs: DataExpr) -> DataExpr {
    DataExprKind::Binary {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
    .into()
}

/// `if(condition, then, otherwise)`.
pub(super) fn ite(condition: DataExpr, then: DataExpr, otherwise: DataExpr) -> DataExpr {
    apply("if", vec![condition, then, otherwise])
}

fn add(lhs: DataExpr, rhs: DataExpr) -> DataExpr {
    binary(DataExprBinaryOp::Add, lhs, rhs)
}

fn sub(lhs: DataExpr, rhs: DataExpr) -> DataExpr {
    binary(DataExprBinaryOp::Subtract, lhs, rhs)
}

fn mul(lhs: DataExpr, rhs: DataExpr) -> DataExpr {
    binary(DataExprBinaryOp::Multiply, lhs, rhs)
}

fn div(lhs: DataExpr, rhs: DataExpr) -> DataExpr {
    binary(DataExprBinaryOp::IntDiv, lhs, rhs)
}

fn modulo(lhs: DataExpr, rhs: DataExpr) -> DataExpr {
    binary(DataExprBinaryOp::Mod, lhs, rhs)
}

fn equal(lhs: DataExpr, rhs: DataExpr) -> DataExpr {
    binary(DataExprBinaryOp::Equal, lhs, rhs)
}

fn less(lhs: DataExpr, rhs: DataExpr) -> DataExpr {
    binary(DataExprBinaryOp::LessThan, lhs, rhs)
}

fn nat2pos(value: DataExpr) -> DataExpr {
    apply("Nat2Pos", vec![value])
}

/// `if(b, 1, 0)`.
fn bit_value(bit: DataExpr) -> DataExpr {
    ite(bit, number("1"), number("0"))
}

/// `max(0, a - b)` as a `Nat`.
fn monus(lhs: DataExpr, rhs: DataExpr) -> DataExpr {
    apply("Int2Nat", vec![apply("max", vec![number("0"), sub(lhs, rhs)])])
}

/// `(a + N - b) mod N`, the word `a - b` modulo 2^64.
fn word_minus(lhs: DataExpr, rhs: DataExpr) -> DataExpr {
    modulo(sub(add(lhs, number(BASE)), rhs), number(BASE))
}

/// `N * high + low`.
fn digit_nat_value(high: DataExpr, low: DataExpr) -> DataExpr {
    add(mul(high, number(BASE)), low)
}

/// `N * high + low + 1`.
fn digit_pos_value(high: DataExpr, low: DataExpr) -> DataExpr {
    add(digit_nat_value(high, low), number("1"))
}

/// The number with the given words, most significant first.
fn words_value(words: &[DataExpr]) -> DataExpr {
    let (first, rest) = words.split_first().expect("at least one word");
    rest.iter()
        .fold(first.clone(), |value, word| digit_nat_value(value, word.clone()))
}

/// `if(n == 0, m, if(n == m, 0, n))`, the @swap_zero(m, n) of the bag multiplicities
/// (nat64.mcrl2).
fn swap_zero(m: DataExpr, n: DataExpr) -> DataExpr {
    ite(
        equal(n.clone(), number("0")),
        m.clone(),
        ite(equal(n.clone(), m), number("0"), n),
    )
}

#[cfg(test)]
mod tests {
    use merc_data::DataApplication;
    use merc_data::DataExpression;
    use merc_data::DataExpressionRef;
    use merc_data::DataFunctionSymbol;
    use merc_data::DataVariable;
    use merc_data::SortArrow;
    use merc_data::is_function_sort;
    use merc_syntax::SourceMap;
    use merc_syntax::UntypedDataSpecification;
    use merc_typecheck::DataSpecification;
    use merc_typecheck::NumberEncoding;

    use super::super::RaiseContext;
    use super::super::Raised;
    use super::super::Raiser;
    use super::UNSUPPORTED;
    use super::functions;
    use super::numbers;
    use super::pairs;
    use super::raise_internal;
    use crate::lower_data_specification;

    /// A specification that uses every standard sort, so that lowering declares all their
    /// internal symbols, the function update of a function sort included.
    const SPEC: &str = "sort S = struct s1 | s2;
        map f1: List(Nat) -> FSet(Nat);
            f2: FBag(Int) -> Bag(Real);
            f3: Set(Pos) -> Bool;
            f4: Nat -> Nat;
            f5: Bag(S) # Set(Bool) -> FSet(Bool);";

    /// The function symbols whose name starts with `@` that lowering [SPEC] declares.
    fn internal_symbols(encoding: NumberEncoding) -> Vec<DataFunctionSymbol> {
        let untyped = UntypedDataSpecification::parse(SPEC).expect("the specification should parse");
        let spec = DataSpecification::from_untyped_with(untyped, encoding, &mut SourceMap::new())
            .expect("the specification should type check");
        let lowered = lower_data_specification(&spec);
        lowered
            .constructors()
            .iter()
            .chain(lowered.mappings())
            .filter(|symbol| symbol.name().value().starts_with('@'))
            .cloned()
            .collect()
    }

    /// `symbol` applied to fresh variables of its domain sorts, or `symbol` itself for a constant.
    fn applied_to_variables(symbol: &DataFunctionSymbol) -> DataExpression {
        let sort = symbol.sort().protect();
        if !is_function_sort(&sort) {
            return symbol.clone().into();
        }
        let domain = SortArrow::from(merc_aterm::ATerm::from(sort)).domain();
        let variables: Vec<DataVariable> = domain
            .iter()
            .enumerate()
            .map(|(index, sort)| DataVariable::with_sort(format!("v{index}").as_str(), sort.copy()))
            .collect();
        DataApplication::with_args(symbol, &variables).into()
    }

    /// Whether the raising table has a rule for the head symbol of `term`: the table answers
    /// `None` exactly when no rule matches the name and the number of arguments. The arguments are
    /// given as unraisable values, so that every rule that needs their value fails instead.
    fn has_rule(term: &DataExpression, name: &str) -> bool {
        let mut raiser = Raiser::new(term, &RaiseContext::default());
        let node = term.copy();
        let arguments: Vec<DataExpressionRef> = node.data_arguments().collect();
        let values = vec![Raised::Unraisable("an argument".to_string()); arguments.len()];
        raise_internal(&mut raiser, &node, name, &arguments, &values).is_some()
    }

    /// Every internal symbol of the standard sorts has a rule in the raising table, or is listed in
    /// [UNSUPPORTED].
    #[test]
    #[cfg_attr(miri, ignore)] // Lowering the standard sorts is too slow under miri.
    fn test_every_internal_symbol_has_a_raising_rule() {
        for encoding in [NumberEncoding::Binary, NumberEncoding::MachineWord] {
            let missing: Vec<String> = internal_symbols(encoding)
                .iter()
                .filter(|symbol| !has_rule(&applied_to_variables(symbol), symbol.name().value()))
                .map(|symbol| format!("{}: {}", symbol.name(), symbol.sort()))
                .collect();
            assert!(
                missing.is_empty(),
                "{encoding:?}: no raising rule for\n{}",
                missing.join("\n")
            );
        }
    }

    /// Every symbol in [UNSUPPORTED] is declared by the standard sorts and has no rule in the
    /// table, so a rule added for it is noticed and the entry removed.
    #[test]
    #[cfg_attr(miri, ignore)] // Lowering the standard sorts is too slow under miri.
    fn test_unsupported_symbols_are_declared_and_have_no_rule() {
        let symbols = internal_symbols(NumberEncoding::MachineWord);
        for (name, _) in UNSUPPORTED {
            let symbol = symbols
                .iter()
                .find(|symbol| symbol.name().value() == *name)
                .unwrap_or_else(|| panic!("{name} is not declared"));
            let term = applied_to_variables(symbol);
            let mut raiser = Raiser::new(&term, &RaiseContext::default());
            let node = term.copy();
            let arguments: Vec<DataExpressionRef> = node.data_arguments().collect();
            let values = vec![Raised::Unraisable("an argument".to_string()); arguments.len()];
            assert!(matches!(numbers(name, &arguments, &values), Ok(None)), "{name}");
            assert!(matches!(pairs(name, &values), Ok(None)), "{name}");
            assert!(
                matches!(functions(&mut raiser, &node, name, &arguments, &values), Ok(None)),
                "{name}"
            );
        }
    }
}
