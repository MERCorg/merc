use std::sync::LazyLock;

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
use crate::StandardFunction;
use crate::UntypedDataSpecification;
use crate::spec;

use super::random_data_expression::push_factors;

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
/// The operations and their overloads are those that the bundled specifications in [spec](crate::spec)
/// declare, except for those on lists and the partial functions, such as `Int2Nat`.
///
/// # Postconditions
///
/// - The expression type checks at `sort` in the scope of `variables`, for a specification that
///   does not declare a function with the name of a standard one.
/// - A divisor is positive, and an exponent is a constant of at most three.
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
const SET: Kind = Kind::Container(ComplexSort::Set);
const BAG: Kind = Kind::Container(ComplexSort::Bag);

/// The basic sorts, over which the operations of every sort are instantiated.
const BASIC_KINDS: [Kind; 5] = [BOOL, POS, NAT, Kind::Simple(Sort::Int), Kind::Simple(Sort::Real)];

/// The functions that are not defined for all of their arguments.
const PARTIAL: [StandardFunction; 7] = [
    StandardFunction::IntToNat,
    StandardFunction::IntToPos,
    StandardFunction::NatToPos,
    StandardFunction::Pick,
    StandardFunction::RealToInt,
    StandardFunction::RealToNat,
    StandardFunction::RealToPos,
];

/// The operator or function that an [Operation] applies.
#[derive(Clone)]
enum Symbol {
    Unary(DataExprUnaryOp),
    Binary(DataExprBinaryOp),
    Function(StandardFunction),
}

/// The sort of an argument or of the result of an [Operation].
#[derive(Clone, Copy, PartialEq)]
enum OperandSort {
    Kind(Kind),
    /// The type variable of an operation that every sort has, such as `==`.
    Variable,
}

impl OperandSort {
    /// The sort for the given instance of the type variable.
    fn instantiate(self, variable: Kind) -> Kind {
        match self {
            OperandSort::Kind(kind) => kind,
            OperandSort::Variable => variable,
        }
    }
}

/// An overload of an operator or function.
struct Operation {
    symbol: Symbol,
    arguments: Vec<OperandSort>,
    result: OperandSort,
}

/// The operations that the bundled specifications declare over the sorts of [Kind], without the
/// [PARTIAL] functions.
static OPERATIONS: LazyLock<Vec<Operation>> = LazyLock::new(|| {
    let element = OperandSort::Kind(NAT);
    [
        (spec::BOOL, OperandSort::Variable),
        (spec::POS, OperandSort::Variable),
        (spec::NAT, OperandSort::Variable),
        (spec::INT, OperandSort::Variable),
        (spec::REAL, OperandSort::Variable),
        (spec::COMPARISON, OperandSort::Variable),
        (spec::FSET, element),
        (spec::FBAG, element),
        (spec::SET, element),
        (spec::BAG, element),
    ]
    .into_iter()
    .flat_map(|(text, variable)| declared_operations(text, variable))
    .collect()
});

/// The operations that the specification `text` declares, in which `variable` replaces the type
/// variable.
fn declared_operations(text: &str, variable: OperandSort) -> Vec<Operation> {
    let spec = UntypedDataSpecification::parse(text).expect("the bundled specifications parse");
    let operand_sort = |sort: &SortExpression| match &sort.node {
        SortExpressionKind::Simple(simple) => Some(OperandSort::Kind(Kind::Simple(*simple))),
        SortExpressionKind::Complex(container, _) => Some(OperandSort::Kind(Kind::Container(*container))),
        SortExpressionKind::Reference(name) => spec
            .type_var_declarations
            .iter()
            .any(|declaration| declaration.identifier == *name)
            .then_some(variable),
        _ => None,
    };

    let mut operations = Vec::new();
    for declaration in &spec.map_declarations {
        let SortExpressionKind::Function { domain, range } = &declaration.sort.node else {
            continue;
        };
        let mut factors = Vec::new();
        push_factors(domain, &mut factors);
        // The internal functions, whose names start with `@`, have no symbol.
        if let Some(symbol) = symbol(&declaration.identifier.node, factors.len())
            && let Some(arguments) = factors.into_iter().map(operand_sort).collect()
            && let Some(result) = operand_sort(range)
        {
            operations.push(Operation {
                symbol,
                arguments,
                result,
            });
        }
    }
    operations
}

/// The operator or total function called `name` with the given number of arguments, if there is one.
fn symbol(name: &str, arity: usize) -> Option<Symbol> {
    let unary = DataExprUnaryOp::ALL.iter().find(|op| op.to_string() == name);
    let binary = DataExprBinaryOp::ALL.iter().find(|op| op.to_string() == name);
    match (arity, unary, binary) {
        (1, Some(op), _) => Some(Symbol::Unary(op.clone())),
        (2, _, Some(op)) => Some(Symbol::Binary(op.clone())),
        _ => StandardFunction::ALL
            .iter()
            .find(|function| function.name() == name && !PARTIAL.contains(function))
            .map(|function| Symbol::Function(*function)),
    }
}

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
        let is_infinite_container = kind == SET || kind == BAG;
        if is_infinite_container && rng.random_bool(0.2) {
            return self.comprehension(rng, if kind == SET { BOOL } else { NAT }, depth);
        }
        if rng.random_bool(0.25) {
            return self.leaf(rng, kind);
        }

        let operations: Vec<&Operation> = OPERATIONS
            .iter()
            .filter(|operation| self.is_applicable(operation, kind))
            .collect();
        let operation = operations.choose(rng).expect("every sort has an operation");
        self.apply(rng, operation, kind, depth)
    }

    /// Whether `operation` can be the head of an expression of sort `kind`.
    fn is_applicable(&self, operation: &Operation, kind: Kind) -> bool {
        if matches!(operation.symbol, Symbol::Function(StandardFunction::Sqrt)) && !self.config.large_numbers {
            return false;
        }
        match operation.result {
            OperandSort::Kind(result) => result == kind,
            OperandSort::Variable => BASIC_KINDS.contains(&kind),
        }
    }

    /// An application of `operation` with a result of sort `kind` to random operands.
    fn apply<R: Rng>(&self, rng: &mut R, operation: &Operation, kind: Kind, depth: usize) -> DataExpr {
        let variable = match operation.result {
            OperandSort::Variable => kind,
            OperandSort::Kind(_) => *BASIC_KINDS.choose(rng).expect("not empty"),
        };
        let mut arguments: Vec<DataExpr> = Vec::with_capacity(operation.arguments.len());
        for (index, sort) in operation.arguments.iter().enumerate() {
            arguments.push(match &operation.symbol {
                Symbol::Function(StandardFunction::Exp) if index == 1 => DataExpr::number(rng.random_range(0..=3u32)),
                // A positive number can be used wherever a divisor is expected.
                Symbol::Binary(DataExprBinaryOp::Div | DataExprBinaryOp::IntDiv | DataExprBinaryOp::Mod)
                    if index == 1 =>
                {
                    self.operand(rng, kind, POS, depth)
                }
                _ => self.operand(rng, kind, sort.instantiate(variable), depth),
            });
        }

        let mut pop = || {
            arguments
                .pop()
                .expect("the arity of the operation determines its symbol")
        };
        match &operation.symbol {
            Symbol::Unary(op) => DataExpr::unary(op.clone(), pop()),
            Symbol::Binary(op) => {
                let rhs = pop();
                DataExpr::binary(op.clone(), pop(), rhs)
            }
            Symbol::Function(function) => DataExpr::standard(*function, arguments),
        }
    }

    /// An operand of sort `kind` for an operation with a result of sort `result`, which is at
    /// `depth`.
    ///
    /// The time to type check an operation on containers is exponential in the number of elements
    /// of its operands and of overloaded names around it, so its operands are literals, and it only
    /// occurs directly below the root. The operands of an operation on finite sets and bags are
    /// literals as well.
    fn operand<R: Rng>(&self, rng: &mut R, result: Kind, kind: Kind, depth: usize) -> DataExpr {
        let is_container = |kind: Kind| kind == SET || kind == BAG;
        let depth = match (is_container(result), is_container(kind)) {
            _ if matches!(result, Kind::Container(ComplexSort::FSet | ComplexSort::FBag)) => 0,
            (true, true) => 0,
            (true, false) => (depth - 1).min(1),
            (false, true) if depth < self.config.depth => 0,
            (false, true) => (depth - 1).min(1),
            (false, false) => depth - 1,
        };
        self.expression(rng, kind, depth)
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
