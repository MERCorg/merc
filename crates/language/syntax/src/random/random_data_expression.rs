use rand::Rng;
use rand::RngExt;
use rand::seq::IndexedRandom;

use merc_utilities::Span;

use crate::BagElement;
use crate::ComplexSort;
use crate::ConstructorDecl;
use crate::DataExpr;
use crate::DataExprBinaryOp;
use crate::DataExprKind;
use crate::DataExprUnaryOp;
use crate::DataExprUpdate;
use crate::IdDecl;
use crate::Sort;
use crate::SortExpression;
use crate::SortExpressionKind;
use crate::StandardFunction;
use crate::UntypedDataSpecification;

/// A random expression of the given `sort` over `variables`, with the operators of the standard
/// sorts and the constructors, projections, recognisers and mappings of `data`. It nests at most
/// `depth` operators, not counting the constructors that a value of the sort needs.
///
/// # Preconditions
///
/// `data` is a specification of [random_data_specification](crate::random_data_specification), or
/// one in which every sort is a structured sort or an alias, no sort contains itself, and every
/// mapping is total.
///
/// # Postconditions
///
/// - The expression type checks at `sort` in the scope of `variables`.
/// - It is total: a function that is undefined for some arguments, such as a projection or
///   `Int2Nat`, is only applied below a condition that excludes these. Hence a closed expression
///   without functions, sets or bags in it has a value.
///
/// # Panics
///
/// When `sort` contains a sort without a definition in `data`.
pub fn random_value_expression<R: Rng>(
    rng: &mut R,
    data: &UntypedDataSpecification,
    sort: &SortExpression,
    variables: &[IdDecl],
    depth: usize,
) -> DataExpr {
    let generator = Generator { data, variables };
    generator.value(rng, &expand(data, sort), depth)
}

/// The declaration `name: sort`.
pub(super) fn declare<N: Into<String>>(name: N, sort: SortExpression) -> IdDecl {
    IdDecl::new(name.into(), sort, Span::default())
}

/// The sort `sort` with every alias replaced by what it stands for. A structured sort keeps its name,
/// and so does the domain of a function sort: a `lambda` declares a variable with that sort, and outside
/// of a data specification it cannot be one with a structured sort without a name.
pub(super) fn expand(data: &UntypedDataSpecification, sort: &SortExpression) -> SortExpression {
    match &sort.node {
        SortExpressionKind::Reference(name) => match definition(data, name) {
            Some(definition) if !matches!(definition.node, SortExpressionKind::Struct { .. }) => {
                expand(data, definition)
            }
            _ => sort.clone(),
        },
        SortExpressionKind::Complex(container, element) => {
            SortExpressionKind::Complex(*container, Box::new(expand(data, element))).into()
        }
        SortExpressionKind::Function { domain, range } => SortExpressionKind::Function {
            domain: domain.clone(),
            range: Box::new(expand(data, range)),
        }
        .into(),
        _ => sort.clone(),
    }
}

/// The constructors of the [expanded](expand) `sort`, if it is a structured sort.
pub(super) fn constructors<'a>(
    data: &'a UntypedDataSpecification,
    sort: &'a SortExpression,
) -> Option<&'a [ConstructorDecl]> {
    match &sort.node {
        SortExpressionKind::Struct { inner } => Some(inner),
        SortExpressionKind::Reference(name) => constructors(data, definition(data, name)?),
        _ => None,
    }
}

/// Whether `sort` has finitely many elements that can be enumerated: `Bool`, and structured sorts
/// over such sorts.
pub(super) fn is_finite(data: &UntypedDataSpecification, sort: &SortExpression) -> bool {
    let sort = expand(data, sort);
    sort.node == SortExpressionKind::Simple(Sort::Bool)
        || constructors(data, &sort).is_some_and(|inner| {
            inner
                .iter()
                .all(|c| c.args.iter().all(|(_, sort)| is_finite(data, sort)))
        })
}

/// Whether the elements of `sort` can be compared by rewriting, so whether it contains no function
/// sort, and no `Set` or `Bag`, which are represented by functions.
pub(super) fn is_comparable(data: &UntypedDataSpecification, sort: &SortExpression) -> bool {
    let sort = expand(data, sort);
    match &sort.node {
        SortExpressionKind::Simple(_) => true,
        SortExpressionKind::Complex(ComplexSort::Set | ComplexSort::Bag, _) => false,
        SortExpressionKind::Complex(_, element) => is_comparable(data, element),
        _ => constructors(data, &sort).is_some_and(|inner| {
            inner
                .iter()
                .all(|c| c.args.iter().all(|(_, sort)| is_comparable(data, sort)))
        }),
    }
}

/// The definition of the sort `name`, if it has one.
fn definition<'a>(data: &'a UntypedDataSpecification, name: &str) -> Option<&'a SortExpression> {
    data.sort_declarations
        .iter()
        .find(|declaration| declaration.identifier == name)?
        .expr
        .as_ref()
}

/// A way to generate an expression.
type Candidate<'a, R> = Box<dyn Fn(&mut R) -> DataExpr + 'a>;

struct Generator<'a> {
    data: &'a UntypedDataSpecification,
    /// The variables in scope.
    variables: &'a [IdDecl],
}

impl Generator<'_> {
    /// A random expression of the [expanded](expand) `sort`.
    fn value<R: Rng>(&self, rng: &mut R, sort: &SortExpression, depth: usize) -> DataExpr {
        let depth = depth.min(maximal_depth(self.data, sort));
        let variables: Vec<&IdDecl> = self.variables_of(|candidate| candidate == sort).collect();
        if let Some(variable) = variables.choose(rng)
            && rng.random_bool(0.4)
        {
            return DataExpr::id(variable.identifier.as_str());
        }
        if depth > 0 && rng.random_bool(0.6) {
            let candidates = self.operations::<R>(sort, depth);
            return candidates.choose(rng).expect("there is always a conditional")(rng);
        }
        if sort.node == SortExpressionKind::Simple(Sort::Bool) && rng.random_bool(0.8) {
            // Prefer a condition on a variable over a literal.
            let constants = Generator {
                data: self.data,
                variables: &[],
            };
            let predicates = self.predicates::<R>(&constants, 0);
            if let Some(predicate) = predicates.choose(rng) {
                return predicate(rng);
            }
        }
        self.constructed(rng, sort, depth)
    }

    /// The variables whose expanded sort satisfies `accepts`.
    fn variables_of<F: Fn(&SortExpression) -> bool>(&self, accepts: F) -> impl Iterator<Item = &IdDecl> {
        self.variables
            .iter()
            .filter(move |variable| accepts(&expand(self.data, &variable.sort)))
    }

    /// The applications of an operator or function that have the given `sort`.
    fn operations<'b, R: Rng>(&'b self, sort: &'b SortExpression, depth: usize) -> Vec<Candidate<'b, R>> {
        let operand = move |rng: &mut R, sort: &SortExpression| self.value(rng, sort, depth - 1);
        let binary = move |op: DataExprBinaryOp, lhs: SortExpression, rhs: SortExpression| -> Candidate<'b, R> {
            Box::new(move |rng| DataExpr::binary(op.clone(), operand(rng, &lhs), operand(rng, &rhs)))
        };
        let call = move |function: StandardFunction, arguments: Vec<SortExpression>| -> Candidate<'b, R> {
            Box::new(move |rng| DataExpr::standard(function, arguments.iter().map(|sort| operand(rng, sort)).collect()))
        };
        let simple = |sort: Sort| SortExpression::from(SortExpressionKind::Simple(sort));

        let mut result: Vec<Candidate<'b, R>> = vec![Box::new(move |rng| {
            let condition = operand(rng, &SortExpressionKind::Simple(Sort::Bool).into());
            DataExpr::if_then_else(condition, operand(rng, sort), operand(rng, sort))
        })];
        self.push_mappings(sort, depth, &mut result);
        self.push_projections(sort, &mut result);

        match &sort.node {
            SortExpressionKind::Simple(Sort::Bool) => {
                result.push(Box::new(move |rng| {
                    DataExpr::unary(DataExprUnaryOp::Negation, operand(rng, sort))
                }));
                for op in [
                    DataExprBinaryOp::Conj,
                    DataExprBinaryOp::Disj,
                    DataExprBinaryOp::Implies,
                ] {
                    result.push(binary(op, sort.clone(), sort.clone()));
                }
                result.extend(self.predicates(self, depth - 1));
            }
            SortExpressionKind::Simple(Sort::Pos) => {
                result.push(binary(DataExprBinaryOp::Add, sort.clone(), sort.clone()));
                result.push(call(StandardFunction::Max, vec![sort.clone(), sort.clone()]));
            }
            SortExpressionKind::Simple(Sort::Nat) => {
                result.push(binary(DataExprBinaryOp::Add, sort.clone(), sort.clone()));
                result.push(binary(DataExprBinaryOp::Mod, sort.clone(), simple(Sort::Pos)));
                result.push(call(StandardFunction::Max, vec![sort.clone(), sort.clone()]));
                result.push(call(StandardFunction::Abs, vec![simple(Sort::Int)]));
                for variable in self.variables_of(|candidate| candidate == sort) {
                    let name = variable.identifier.as_str();
                    // The predecessor of a natural number.
                    result.push(Box::new(move |_| {
                        let positive =
                            DataExpr::binary(DataExprBinaryOp::GreaterThan, DataExpr::id(name), DataExpr::number(0));
                        let difference =
                            DataExpr::binary(DataExprBinaryOp::Subtract, DataExpr::id(name), DataExpr::number(1));
                        DataExpr::if_then_else(
                            positive,
                            DataExpr::standard(StandardFunction::IntToNat, vec![difference]),
                            DataExpr::number(0),
                        )
                    }));
                }
                for variable in self.variables_of(|candidate| is_container(candidate, ComplexSort::List)) {
                    let name = variable.identifier.as_str();
                    result.push(Box::new(move |_| {
                        DataExpr::unary(DataExprUnaryOp::Size, DataExpr::id(name))
                    }));
                }
            }
            SortExpressionKind::Simple(Sort::Int) => {
                result.push(binary(DataExprBinaryOp::Add, sort.clone(), sort.clone()));
                result.push(binary(DataExprBinaryOp::Subtract, sort.clone(), sort.clone()));
            }
            SortExpressionKind::Simple(Sort::Real) => {
                result.push(binary(DataExprBinaryOp::Add, sort.clone(), sort.clone()));
                result.push(binary(DataExprBinaryOp::Subtract, sort.clone(), sort.clone()));
                result.push(call(StandardFunction::IntToReal, vec![simple(Sort::Int)]));
            }
            SortExpressionKind::Complex(ComplexSort::List, element) => {
                result.push(binary(DataExprBinaryOp::Cons, (**element).clone(), sort.clone()));
                result.push(binary(DataExprBinaryOp::Snoc, sort.clone(), (**element).clone()));
                result.push(binary(DataExprBinaryOp::Concat, sort.clone(), sort.clone()));
            }
            SortExpressionKind::Complex(_, element) if is_comparable(self.data, element) => {
                result.push(binary(DataExprBinaryOp::Add, sort.clone(), sort.clone()));
            }
            SortExpressionKind::Function { domain, range } if is_comparable(self.data, domain) => {
                for variable in self.variables_of(|candidate| candidate == sort) {
                    let name = variable.identifier.as_str();
                    result.push(Box::new(move |rng| {
                        DataExprKind::FunctionUpdate {
                            expr: Box::new(DataExpr::id(name)),
                            update: Box::new(DataExprUpdate {
                                expr: operand(rng, &expand(self.data, domain)),
                                update: operand(rng, range),
                            }),
                        }
                        .into()
                    }));
                }
            }
            _ => {}
        }
        result
    }

    /// The applications of the mappings with the range `sort`.
    fn push_mappings<'b, R: Rng>(&'b self, sort: &SortExpression, depth: usize, result: &mut Vec<Candidate<'b, R>>) {
        for mapping in &self.data.map_declarations {
            let mut domain = Vec::new();
            let mut range = &mapping.sort;
            if let SortExpressionKind::Function {
                domain: product,
                range: r,
            } = &mapping.sort.node
            {
                push_factors(product, &mut domain);
                range = r;
            }
            if expand(self.data, range) != *sort {
                continue;
            }
            result.push(Box::new(move |rng| {
                let arguments: Vec<DataExpr> = domain
                    .iter()
                    .map(|sort| self.value(rng, &expand(self.data, sort), depth - 1))
                    .collect();
                application(mapping.identifier.as_str(), arguments)
            }));
        }
    }

    /// The projections of a variable to a field of sort `sort`.
    fn push_projections<'b, R: Rng>(&'b self, sort: &'b SortExpression, result: &mut Vec<Candidate<'b, R>>) {
        for variable in self.variables {
            let name = variable.identifier.as_str();
            let structured = expand(self.data, &variable.sort);
            let Some(inner) = constructors(self.data, &structured) else {
                continue;
            };
            for constructor in inner {
                for (projection, field) in &constructor.args {
                    let Some(projection) = projection else { continue };
                    if expand(self.data, field) != *sort {
                        continue;
                    }
                    let projected = DataExpr::call(projection, vec![DataExpr::id(name)]);
                    if inner.len() == 1 {
                        result.push(Box::new(move |_| projected.clone()));
                    } else if let Some(recogniser) = &constructor.recogniser {
                        let is_constructor = DataExpr::call(recogniser, vec![DataExpr::id(name)]);
                        result.push(Box::new(move |rng| {
                            DataExpr::if_then_else(
                                is_constructor.clone(),
                                projected.clone(),
                                self.constructed(rng, sort, 0),
                            )
                        }));
                    }
                }
            }
        }
    }

    /// The Boolean expressions that inspect a variable, or compare it to a value of `operands` that
    /// nests at most `depth` operators.
    fn predicates<'b, R: Rng>(&'b self, operands: &'b Generator<'b>, depth: usize) -> Vec<Candidate<'b, R>> {
        let mut result: Vec<Candidate<'b, R>> = Vec::new();
        for variable in self.variables {
            let name = variable.identifier.as_str();
            let sort = expand(self.data, &variable.sort);

            for constructor in constructors(self.data, &sort).unwrap_or_default() {
                if let Some(recogniser) = &constructor.recogniser {
                    let recognised = DataExpr::call(recogniser, vec![DataExpr::id(name)]);
                    result.push(Box::new(move |_| recognised.clone()));
                }
            }
            if let SortExpressionKind::Complex(_, element) = &sort.node
                && is_comparable(self.data, element)
            {
                let element = (**element).clone();
                result.push(Box::new(move |rng| {
                    DataExpr::binary(
                        DataExprBinaryOp::In,
                        operands.value(rng, &element, depth),
                        DataExpr::id(name),
                    )
                }));
            }
            if is_comparable(self.data, &sort) {
                let mut operators = vec![DataExprBinaryOp::Equal, DataExprBinaryOp::NotEqual];
                if matches!(&sort.node, SortExpressionKind::Simple(sort) if *sort != Sort::Bool) {
                    operators.extend([
                        DataExprBinaryOp::LessThan,
                        DataExprBinaryOp::LessEqual,
                        DataExprBinaryOp::GreaterThan,
                    ]);
                }
                result.push(Box::new(move |rng| {
                    let op = operators.choose(rng).expect("there are operators").clone();
                    DataExpr::binary(op, DataExpr::id(name), operands.value(rng, &sort, depth))
                }));
            }
        }
        result
    }

    /// An expression with a constructor of `sort` as its head: a numeral, a list, a `lambda`, or a
    /// constructor of a structured sort. It terminates since no sort contains itself.
    fn constructed<R: Rng>(&self, rng: &mut R, sort: &SortExpression, depth: usize) -> DataExpr {
        let depth = depth.saturating_sub(1);
        match &sort.node {
            SortExpressionKind::Simple(Sort::Bool) => DataExprKind::Bool(rng.random_bool(0.5)).into(),
            SortExpressionKind::Simple(Sort::Pos) => DataExpr::number(rng.random_range(1..=3)),
            SortExpressionKind::Simple(Sort::Int | Sort::Real) if rng.random_bool(0.3) => {
                DataExpr::unary(DataExprUnaryOp::Minus, DataExpr::number(rng.random_range(1..=3)))
            }
            SortExpressionKind::Simple(_) => DataExpr::number(rng.random_range(0..=3)),
            SortExpressionKind::Complex(container, element) => {
                let size = if can_be_widened(self.data, element) { 1 } else { 2 };
                let elements = (0..rng.random_range(0..=size))
                    .map(|_| self.value(rng, element, depth))
                    .collect();
                literal(*container, elements)
            }
            SortExpressionKind::Function { domain, range } => {
                let name = (0..)
                    .map(|index| format!("lv{index}"))
                    .find(|name| !self.variables.iter().any(|variable| variable.identifier.node == *name))
                    .expect("there are infinitely many names");
                let variable = declare(name, (**domain).clone());
                let variables = [self.variables, std::slice::from_ref(&variable)].concat();
                let body = Generator {
                    data: self.data,
                    variables: &variables,
                }
                .value(rng, range, depth);
                DataExprKind::Lambda {
                    variables: vec![variable],
                    body: Box::new(body),
                }
                .into()
            }
            _ => {
                let constructor = constructors(self.data, sort)
                    .unwrap_or_else(|| panic!("the sort {sort} is defined"))
                    .choose(rng)
                    .expect("a structured sort has a constructor");
                let arguments = constructor
                    .args
                    .iter()
                    .map(|(_, field)| self.value(rng, &expand(self.data, field), depth))
                    .collect();
                application(&constructor.name, arguments)
            }
        }
    }
}

/// `name(arguments)`, or `name` when there are no arguments.
pub(super) fn application(name: &str, arguments: Vec<DataExpr>) -> DataExpr {
    if arguments.is_empty() {
        DataExpr::id(name)
    } else {
        DataExpr::call(name, arguments)
    }
}

/// Appends the sorts `D₁, …, Dₙ` of the product `D₁ # … # Dₙ` to `factors`.
pub(super) fn push_factors<'a>(product: &'a SortExpression, factors: &mut Vec<&'a SortExpression>) {
    match &product.node {
        SortExpressionKind::Product { lhs, rhs } => {
            push_factors(lhs, factors);
            push_factors(rhs, factors);
        }
        _ => factors.push(product),
    }
}

/// The number of operators that may nest in an expression of the [expanded](expand) `sort`. The time to
/// infer the sorts of an expression is exponential in the number of elements of its container literals
/// whose sort can be widened, so there are few of these.
fn maximal_depth(data: &UntypedDataSpecification, sort: &SortExpression) -> usize {
    match &sort.node {
        SortExpressionKind::Complex(_, element) if can_be_widened(data, element) => {
            usize::from(matches!(element.node, SortExpressionKind::Simple(_)))
        }
        _ => usize::MAX,
    }
}

/// Whether an expression of `sort` can contain a numeral, or a set or bag literal: `1` also has the sort
/// `Nat`, and the finite set `{}` is also a `Set`.
fn can_be_widened(data: &UntypedDataSpecification, sort: &SortExpression) -> bool {
    let sort = expand(data, sort);
    match &sort.node {
        SortExpressionKind::Simple(sort) => *sort != Sort::Bool,
        SortExpressionKind::Complex(ComplexSort::List, element) => can_be_widened(data, element),
        SortExpressionKind::Complex(..) => true,
        SortExpressionKind::Function { range, .. } => can_be_widened(data, range),
        _ => constructors(data, &sort).is_some_and(|inner| {
            inner
                .iter()
                .any(|c| c.args.iter().any(|(_, sort)| can_be_widened(data, sort)))
        }),
    }
}

fn is_container(sort: &SortExpression, container: ComplexSort) -> bool {
    matches!(&sort.node, SortExpressionKind::Complex(candidate, _) if *candidate == container)
}

/// The list, set or bag that enumerates `elements`.
fn literal(container: ComplexSort, elements: Vec<DataExpr>) -> DataExpr {
    match (container, elements.is_empty()) {
        (ComplexSort::List, true) => DataExprKind::EmptyList,
        (ComplexSort::List, false) => DataExprKind::List(elements),
        (ComplexSort::Set | ComplexSort::FSet, true) => DataExprKind::EmptySet,
        (ComplexSort::Set | ComplexSort::FSet, false) => DataExprKind::Set(elements),
        (ComplexSort::Bag | ComplexSort::FBag, true) => DataExprKind::EmptyBag,
        (ComplexSort::Bag | ComplexSort::FBag, false) => DataExprKind::Bag(
            elements
                .into_iter()
                .map(|expr| BagElement {
                    expr,
                    multiplicity: DataExpr::number(1),
                })
                .collect(),
        ),
    }
    .into()
}
