use rand::Rng;
use rand::RngExt;
use rand::seq::IndexedRandom;

use merc_utilities::Span;

use crate::BagElement;
use crate::ComplexSort;
use crate::DataExpr;
use crate::DataExprBinaryOp;
use crate::DataExprKind;
use crate::DataExprUnaryOp;
use crate::IdDecl;
use crate::Sort;
use crate::SortExpression;
use crate::SortExpressionKind;
use crate::function_names::ABS;
use crate::function_names::BAG_TO_SET;
use crate::function_names::COUNT;
use crate::function_names::EXP;
use crate::function_names::FLOOR;
use crate::function_names::MAX;
use crate::function_names::MIN;
use crate::function_names::PRED;
use crate::function_names::ROUND;
use crate::function_names::SET_TO_BAG;
use crate::function_names::SQRT;
use crate::function_names::SUCC;

/// The shape of the expressions that [random_standard_expression] generates.
#[derive(Clone, Copy, Debug)]
pub struct StandardExpressionConfig {
    /// The number of levels of operators that an expression nests at most.
    pub depth: usize,
    /// Whether numerals may be large, near `2^64` or `2^128`, and `sqrt` is applied. The binary
    /// number encoding does arithmetic one bit at a time, so rewriting these takes long in it.
    pub large_numbers: bool,
}

/// A random expression of the given sort over the operators and functions of the standard sorts,
/// whose free variables are in `variables`. The sort is `Bool`, `Pos`, `Nat`, `Int` or `Real`, or
/// one of the sets and bags of natural numbers `FSet(Nat)`, `FBag(Nat)`, `Set(Nat)` and `Bag(Nat)`.
///
/// # Postconditions
///
/// - The expression type checks at `sort` in the scope of `variables`, for a specification that
///   does not declare a function with the name of a standard one.
/// - A divisor is positive.
/// - Finite sets and bags have constant elements, and at most two of them.
///
/// # Panics
///
/// If `sort` is not one of the sorts above.
pub fn random_standard_expression<R: Rng>(
    rng: &mut R,
    sort: &SortExpression,
    variables: &[IdDecl],
    config: &StandardExpressionConfig,
) -> DataExpr {
    let is_nat = |element: &SortExpression| element.node == SortExpressionKind::Simple(Sort::Nat);
    let kind = match &sort.node {
        SortExpressionKind::Simple(simple) => Kind::Simple(*simple),
        SortExpressionKind::Complex(container, element) if *container != ComplexSort::List && is_nat(element) => {
            Kind::Container(*container)
        }
        _ => panic!("no expressions of sort {sort} are generated"),
    };
    let generator = Generator {
        config,
        variables: variables.to_vec(),
    };
    generator.expression(rng, kind, config.depth)
}

/// The sort of a generated expression.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Simple(Sort),
    /// A set or bag of natural numbers.
    Container(ComplexSort),
}

const BOOL: Kind = Kind::Simple(Sort::Bool);
const POS: Kind = Kind::Simple(Sort::Pos);
const NAT: Kind = Kind::Simple(Sort::Nat);
const INT: Kind = Kind::Simple(Sort::Int);
const REAL: Kind = Kind::Simple(Sort::Real);
const FSET: Kind = Kind::Container(ComplexSort::FSet);
const SET: Kind = Kind::Container(ComplexSort::Set);
const BAG: Kind = Kind::Container(ComplexSort::Bag);

struct Generator<'a> {
    config: &'a StandardExpressionConfig,
    /// The variables in scope.
    variables: Vec<IdDecl>,
}

impl Generator<'_> {
    /// A random expression of sort `kind`, of at most `depth` levels of operators.
    fn expression<R: Rng>(&self, rng: &mut R, kind: Kind, depth: usize) -> DataExpr {
        if depth == 0 {
            return self.leaf(rng, kind);
        }
        let choice = rng.random_range(0..12u32);
        match kind {
            Kind::Simple(Sort::Bool) => match choice {
                0 => self.unary(rng, DataExprUnaryOp::Negation, kind, kind, depth),
                1 => self.binary(rng, DataExprBinaryOp::Conj, kind, [BOOL, BOOL], depth),
                2 => self.binary(rng, DataExprBinaryOp::Disj, kind, [BOOL, BOOL], depth),
                3 => self.binary(rng, DataExprBinaryOp::LessThan, kind, [NAT, NAT], depth),
                4 => self.binary(rng, DataExprBinaryOp::LessEqual, kind, [INT, INT], depth),
                5 => self.binary(rng, DataExprBinaryOp::LessThan, kind, [REAL, REAL], depth),
                6 => self.binary(rng, DataExprBinaryOp::Equal, kind, [POS, POS], depth),
                7 => self.binary(rng, DataExprBinaryOp::In, kind, [NAT, SET], depth),
                8 => self.binary(rng, DataExprBinaryOp::In, kind, [NAT, FSET], depth),
                9 => self.binary(rng, DataExprBinaryOp::In, kind, [NAT, BAG], depth),
                _ => self.leaf(rng, kind),
            },
            Kind::Simple(Sort::Pos) => match choice {
                0 => self.binary(rng, DataExprBinaryOp::Add, kind, [POS, POS], depth),
                1 => self.binary(rng, DataExprBinaryOp::Multiply, kind, [POS, POS], depth),
                2 => self.call(rng, MAX, kind, &[POS, POS], depth),
                3 => self.call(rng, MIN, kind, &[POS, POS], depth),
                4 => self.call(rng, SUCC, kind, &[NAT], depth),
                5 => DataExpr::if_then_else(
                    self.operand(rng, kind, BOOL, depth),
                    self.operand(rng, kind, POS, depth),
                    self.operand(rng, kind, POS, depth),
                ),
                6 => self.binary(rng, DataExprBinaryOp::Add, kind, [POS, NAT], depth),
                _ => self.leaf(rng, kind),
            },
            Kind::Simple(Sort::Nat) => match choice {
                0 => self.binary(rng, DataExprBinaryOp::Add, kind, [NAT, NAT], depth),
                1 => self.binary(rng, DataExprBinaryOp::Multiply, kind, [NAT, NAT], depth),
                2 => self.binary(rng, DataExprBinaryOp::IntDiv, kind, [NAT, POS], depth),
                3 => self.binary(rng, DataExprBinaryOp::Mod, kind, [NAT, POS], depth),
                4 => self.call(rng, MAX, kind, &[NAT, NAT], depth),
                5 => self.call(rng, PRED, kind, &[POS], depth),
                6 => self.power(rng, kind, depth),
                7 => self.call(rng, ABS, kind, &[INT], depth),
                8 if self.config.large_numbers => self.call(rng, SQRT, kind, &[NAT], depth),
                8 => self.call(rng, MIN, kind, &[NAT, NAT], depth),
                9 => self.call(rng, COUNT, kind, &[NAT, BAG], depth),
                10 => self.unary(rng, DataExprUnaryOp::Size, kind, FSET, depth),
                _ => self.leaf(rng, kind),
            },
            Kind::Simple(Sort::Int) => match choice {
                0 => self.binary(rng, DataExprBinaryOp::Add, kind, [INT, INT], depth),
                1 => self.binary(rng, DataExprBinaryOp::Subtract, kind, [INT, INT], depth),
                2 => self.binary(rng, DataExprBinaryOp::Multiply, kind, [INT, INT], depth),
                3 => self.binary(rng, DataExprBinaryOp::IntDiv, kind, [INT, POS], depth),
                4 => self.binary(rng, DataExprBinaryOp::Mod, kind, [INT, POS], depth),
                5 => self.unary(rng, DataExprUnaryOp::Minus, kind, NAT, depth),
                6 => self.binary(rng, DataExprBinaryOp::Subtract, kind, [NAT, NAT], depth),
                7 => self.call(rng, PRED, kind, &[INT], depth),
                8 => self.call(rng, FLOOR, kind, &[REAL], depth),
                9 => self.call(rng, ROUND, kind, &[REAL], depth),
                10 => self.power(rng, kind, depth),
                _ => self.leaf(rng, kind),
            },
            Kind::Simple(Sort::Real) => match choice {
                0 => self.binary(rng, DataExprBinaryOp::Add, kind, [REAL, REAL], depth),
                1 => self.binary(rng, DataExprBinaryOp::Subtract, kind, [REAL, REAL], depth),
                2 => self.binary(rng, DataExprBinaryOp::Multiply, kind, [REAL, REAL], depth),
                3 => self.binary(rng, DataExprBinaryOp::Div, kind, [REAL, POS], depth),
                4 => self.unary(rng, DataExprUnaryOp::Minus, kind, REAL, depth),
                5 => self.call(rng, ABS, kind, &[REAL], depth),
                6 => self.call(rng, MAX, kind, &[REAL, REAL], depth),
                7 => self.binary(rng, DataExprBinaryOp::Div, kind, [INT, POS], depth),
                _ => self.leaf(rng, kind),
            },
            Kind::Container(ComplexSort::FSet | ComplexSort::FBag) => {
                let op = match choice {
                    0..=2 => DataExprBinaryOp::Add,
                    3..=4 => DataExprBinaryOp::Multiply,
                    5..=6 if kind == FSET => DataExprBinaryOp::Subtract,
                    _ => return self.leaf(rng, kind),
                };
                DataExpr::binary(op, self.leaf(rng, kind), self.leaf(rng, kind))
            }
            Kind::Container(ComplexSort::Set) => match choice {
                0 => self.comprehension(rng, BOOL, depth),
                1 => self.unary(rng, DataExprUnaryOp::Negation, kind, SET, depth),
                2 => self.binary(rng, DataExprBinaryOp::Add, kind, [SET, SET], depth),
                3 => self.binary(rng, DataExprBinaryOp::Multiply, kind, [SET, SET], depth),
                4 => self.binary(rng, DataExprBinaryOp::Subtract, kind, [SET, SET], depth),
                5 => self.call(rng, BAG_TO_SET, kind, &[BAG], depth),
                _ => self.leaf(rng, kind),
            },
            Kind::Container(ComplexSort::Bag) => match choice {
                0 => self.comprehension(rng, NAT, depth),
                1 => self.binary(rng, DataExprBinaryOp::Add, kind, [BAG, BAG], depth),
                2 => self.binary(rng, DataExprBinaryOp::Multiply, kind, [BAG, BAG], depth),
                3 => self.binary(rng, DataExprBinaryOp::Subtract, kind, [BAG, BAG], depth),
                4 => self.call(rng, SET_TO_BAG, kind, &[SET], depth),
                _ => self.leaf(rng, kind),
            },
            Kind::Container(ComplexSort::List) => unreachable!("lists are not generated"),
        }
    }

    /// An operand of sort `kind` for an operation with a result of sort `result`, which is at
    /// `depth`.
    ///
    /// The time to type check an operation on containers is exponential in the number of elements
    /// of its operands and of overloaded names around it, so its operands are literals, and it only
    /// occurs directly below the root.
    fn operand<R: Rng>(&self, rng: &mut R, result: Kind, kind: Kind, depth: usize) -> DataExpr {
        let is_container = |kind: Kind| kind == SET || kind == BAG;
        let depth = match (is_container(result), is_container(kind)) {
            (true, true) => 0,
            (true, false) => (depth - 1).min(1),
            (false, true) if depth < self.config.depth => 0,
            (false, true) => (depth - 1).min(1),
            (false, false) => depth - 1,
        };
        self.expression(rng, kind, depth)
    }

    /// `op e` with a result of sort `result`, for a random operand of sort `kind`.
    fn unary<R: Rng>(&self, rng: &mut R, op: DataExprUnaryOp, result: Kind, kind: Kind, depth: usize) -> DataExpr {
        DataExpr::unary(op, self.operand(rng, result, kind, depth))
    }

    /// `lhs op rhs` with a result of sort `result`, for random operands of the given sorts.
    fn binary<R: Rng>(
        &self,
        rng: &mut R,
        op: DataExprBinaryOp,
        result: Kind,
        [lhs, rhs]: [Kind; 2],
        depth: usize,
    ) -> DataExpr {
        let lhs = self.operand(rng, result, lhs, depth);
        DataExpr::binary(op, lhs, self.operand(rng, result, rhs, depth))
    }

    /// `name(e1, ..., ek)` with a result of sort `result`, for random arguments of the given sorts.
    fn call<R: Rng>(&self, rng: &mut R, name: &str, result: Kind, arguments: &[Kind], depth: usize) -> DataExpr {
        let arguments = arguments
            .iter()
            .map(|argument| self.operand(rng, result, *argument, depth))
            .collect();
        DataExpr::call(name, arguments)
    }

    /// `exp(e, c)` of sort `kind`, for a small constant `c`.
    fn power<R: Rng>(&self, rng: &mut R, kind: Kind, depth: usize) -> DataExpr {
        let base = self.operand(rng, kind, kind, depth);
        DataExpr::call(EXP, vec![base, DataExpr::number(rng.random_range(0..=3u32))])
    }

    /// `{ y: Nat | body }` for a random body of sort `kind`: a set for `Bool` and a bag for `Nat`.
    /// The bound variable is the only variable of sort `Nat` in the body, so that the body often
    /// depends on the element.
    fn comprehension<R: Rng>(&self, rng: &mut R, kind: Kind, depth: usize) -> DataExpr {
        let name = (0..)
            .map(|index| format!("y{index}"))
            .find(|name| self.variables.iter().all(|variable| variable.identifier.node != *name))
            .expect("the names are infinitely many");
        let variable = IdDecl::new(name, SortExpressionKind::Simple(Sort::Nat).into(), Span::default());

        let mut variables = self.variables.clone();
        variables.retain(|other| other.sort != variable.sort);
        variables.push(variable.clone());
        let body = Generator {
            config: self.config,
            variables,
        };
        DataExprKind::SetBagComp {
            variable: Box::new(variable),
            predicate: Box::new(body.expression(rng, kind, (depth - 1).min(1))),
        }
        .into()
    }

    /// A variable or a constant of sort `kind`.
    fn leaf<R: Rng>(&self, rng: &mut R, kind: Kind) -> DataExpr {
        let sort = match kind {
            Kind::Simple(sort) => sort,
            Kind::Container(container) => return container_literal(rng, container),
        };

        let variables: Vec<&IdDecl> = self
            .variables
            .iter()
            .filter(|variable| variable.sort.node == SortExpressionKind::Simple(sort))
            .collect();
        if let Some(variable) = variables.choose(rng)
            && rng.random_bool(0.35)
        {
            return DataExpr::id(&variable.identifier.node);
        }

        match sort {
            Sort::Bool => DataExprKind::Bool(rng.random_bool(0.5)).into(),
            Sort::Nat if rng.random_bool(0.5) => DataExpr::number(0),
            Sort::Int if rng.random_bool(0.5) => DataExpr::unary(DataExprUnaryOp::Minus, self.positive(rng)),
            Sort::Real if rng.random_bool(0.5) => DataExpr::binary(
                DataExprBinaryOp::Div,
                self.positive(rng),
                DataExpr::number(rng.random_range(1..=7u32)),
            ),
            Sort::Pos | Sort::Nat | Sort::Int | Sort::Real => self.positive(rng),
        }
    }

    /// A positive numeral: small, or near `2^64` or `2^128` when large numbers are allowed.
    fn positive<R: Rng>(&self, rng: &mut R) -> DataExpr {
        if !self.config.large_numbers || rng.random_bool(0.6) {
            return DataExpr::number(rng.random_range(1..=20u32));
        }
        // 2^128 itself does not fit in a u128, so the numerals around it are written out.
        if rng.random_bool(0.5) {
            DataExpr::number((1u128 << 64) - 2 + rng.random_range(0..=4u128))
        } else {
            DataExpr::number(
                [
                    "340282366920938463463374607431768211454",
                    "340282366920938463463374607431768211455",
                    "340282366920938463463374607431768211456",
                    "340282366920938463463374607431768211457",
                    "340282366920938463463374607431768211458",
                ]
                .choose(rng)
                .expect("not empty"),
            )
        }
    }
}

/// A set or bag literal of at most two small constants. A bag has at least one element.
fn container_literal<R: Rng>(rng: &mut R, container: ComplexSort) -> DataExpr {
    let is_bag = matches!(container, ComplexSort::Bag | ComplexSort::FBag);
    let elements: Vec<DataExpr> = (0..rng.random_range(usize::from(is_bag)..=2))
        .map(|_| DataExpr::number(rng.random_range(0..=6u32)))
        .collect();
    if is_bag {
        let elements = elements
            .into_iter()
            .map(|expr| BagElement {
                expr,
                multiplicity: DataExpr::number(rng.random_range(1..=3u32)),
            })
            .collect();
        DataExprKind::Bag(elements).into()
    } else if elements.is_empty() {
        DataExprKind::EmptySet.into()
    } else {
        DataExprKind::Set(elements).into()
    }
}
