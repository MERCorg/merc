use rand::Rng;
use rand::RngExt;
use rand::seq::IndexedRandom;

use merc_utilities::Span;

use super::random_data_expression::application;
use super::random_data_expression::constructors;
use super::random_data_expression::declare;
use super::random_data_expression::expand;
use super::random_scope::random_finite_sort;
use crate::ComplexSort;
use crate::DataExpr;
use crate::DataExprBinaryOp;
use crate::DataExprKind;
use crate::DataExprUnaryOp;
use crate::EqnDecl;
use crate::EqnSpec;
use crate::EqnSpecData;
use crate::IdDecl;
use crate::SortDecl;
use crate::SortExpression;
use crate::SortExpressionKind;
use crate::UntypedDataSpecification;
use crate::random_value_expression;
use crate::syntax_tree::ConstructorDecl;
use crate::syntax_tree::Sort;

const BASIC_SORTS: &[Sort] = &[Sort::Bool, Sort::Pos, Sort::Nat, Sort::Int, Sort::Real];
const CONTAINERS: &[ComplexSort] = &[
    ComplexSort::List,
    ComplexSort::Set,
    ComplexSort::FSet,
    ComplexSort::FBag,
    ComplexSort::Bag,
];

/// A random data specification with `sort_count` sorts, and mappings over these with their defining
/// equations. It is empty if `sort_count` is zero.
///
/// # Postconditions
///
/// - It type checks.
/// - Every sort is a structured sort, among which enumerations, or an alias, and refers only to
///   sorts declared earlier. The nesting of a definition is at most `max_depth`.
/// - Every mapping is total and terminating: its equations cover all arguments, by distinguishing
///   the constructors of an argument or the value of a condition. They apply only mappings that are
///   declared earlier, or the mapping itself on the tail of a list.
pub fn random_data_specification<R: Rng>(rng: &mut R, sort_count: usize, max_depth: usize) -> UntypedDataSpecification {
    let mut data = UntypedDataSpecification::default();
    let mut constructor_id = 0usize;

    let mut sort_names: Vec<String> = Vec::with_capacity(sort_count);
    for i in 0..sort_count {
        let name = format!("Sort{i}");
        let expr = random_sort_expr(rng, &sort_names, max_depth, &mut constructor_id);
        data.sort_declarations
            .push(SortDecl::new(name.clone(), Some(expr), Span::default()));
        sort_names.push(name);
    }

    if sort_count > 0 {
        for i in 0..rng.random_range(1..=sort_count + 1) {
            add_random_mapping(rng, &mut data, &format!("f{i}"), &sort_names);
        }
    }
    data
}

/// A random data specification with an enumeration, sometimes a structured sort whose fields have
/// that sort or `Bool`, and a mapping. Besides the postconditions of [random_data_specification], every
/// sort has between two and nine elements.
pub fn random_finite_data_specification<R: Rng>(rng: &mut R) -> UntypedDataSpecification {
    let mut data = UntypedDataSpecification::default();
    let mut sort_names = Vec::new();
    let mut constructor_id = 0;
    for (name, fields) in [("Enum", 0), ("Structured", 1)] {
        if fields > 0 && rng.random_bool(0.5) {
            break;
        }
        let inner = (0..rng.random_range(2..=3))
            .map(|_| {
                let mut constructor = random_constructor(rng, &[], 0, fields, &mut constructor_id);
                for (_, sort) in &mut constructor.args {
                    *sort = random_finite_sort(rng, &data);
                }
                constructor
            })
            .collect();
        let sort = SortExpressionKind::Struct { inner }.into();
        data.sort_declarations
            .push(SortDecl::new(name.to_string(), Some(sort), Span::default()));
        sort_names.push(name.to_string());
    }
    add_random_mapping(rng, &mut data, "f0", &sort_names);
    data
}

/// Adds the mapping `name` and its equations to `data`.
fn add_random_mapping<R: Rng>(rng: &mut R, data: &mut UntypedDataSpecification, name: &str, sort_names: &[String]) {
    let parameters: Vec<IdDecl> = (0..rng.random_range(0..=2))
        .map(|index| {
            let mut sort = random_leaf_sort(rng, sort_names);
            if rng.random_bool(0.3) {
                sort = SortExpressionKind::Complex(ComplexSort::List, Box::new(sort)).into();
            }
            declare(format!("x{index}"), sort)
        })
        .collect();
    let mut range = random_leaf_sort(rng, sort_names);
    if matches!(expand(data, &range).node, SortExpressionKind::Function { .. }) {
        // `D -> E` would read as part of the sort of the mapping.
        range = SortExpressionKind::Simple(Sort::Bool).into();
    }

    let equations = random_equations(rng, data, name, &parameters, &range);
    data.declare_mapping(name, &parameters, range);
    data.equation_declarations.extend(equations);
}

/// Equations that define `name(parameters)` of sort `range`, each in a block with its own variables.
fn random_equations<R: Rng>(
    rng: &mut R,
    data: &UntypedDataSpecification,
    name: &str,
    parameters: &[IdDecl],
    range: &SortExpression,
) -> Vec<EqnSpec> {
    // The left-hand side in which `pattern` replaces the parameter at `position`.
    let applied = |position: usize, pattern: DataExpr| {
        let mut arguments: Vec<DataExpr> = parameters.iter().map(variable).collect();
        arguments[position] = pattern;
        DataExpr::call(name, arguments)
    };
    // The variables of the equation in which the variables `fields` replace the parameter at `position`.
    let scope = |position: usize, fields: Vec<IdDecl>| {
        let mut variables = parameters.to_vec();
        variables.splice(position..=position, fields);
        variables
    };

    if !parameters.is_empty() {
        let position = rng.random_range(0..parameters.len());
        let sort = expand(data, &parameters[position].sort);
        if let Some(inner) = constructors(data, &sort) {
            return inner
                .iter()
                .map(|constructor| {
                    let fields: Vec<IdDecl> = constructor
                        .args
                        .iter()
                        .enumerate()
                        .map(|(index, (_, sort))| declare(format!("y{index}"), sort.clone()))
                        .collect();
                    let pattern = application(&constructor.name, fields.iter().map(variable).collect());
                    let variables = scope(position, fields);
                    let rhs = random_value_expression(rng, data, range, &variables, 2);
                    equation(variables, None, applied(position, pattern), rhs)
                })
                .collect();
        }
        if let SortExpressionKind::Complex(ComplexSort::List, element) = &sort.node {
            let variables = scope(position, Vec::new());
            let rhs = random_value_expression(rng, data, range, &variables, 1);
            let empty = equation(variables, None, applied(position, DataExprKind::EmptyList.into()), rhs);

            // `head` and `tail` are functions, which mCRL2 does not allow as names of variables.
            let head = declare("first", (**element).clone());
            let tail = declare("rest", sort.clone());
            let pattern = DataExpr::binary(DataExprBinaryOp::Cons, variable(&head), variable(&tail));
            let recursion = applied(position, variable(&tail));
            let variables = scope(position, vec![head, tail]);
            let condition =
                random_value_expression(rng, data, &SortExpressionKind::Simple(Sort::Bool).into(), &variables, 1);
            let value = random_value_expression(rng, data, range, &variables, 1);
            let rhs = DataExpr::if_then_else(condition, value, recursion);
            return vec![empty, equation(variables, None, applied(position, pattern), rhs)];
        }
    }

    let lhs = application(name, parameters.iter().map(variable).collect());
    let value = |rng: &mut R| random_value_expression(rng, data, range, parameters, 2);
    if parameters.is_empty() || rng.random_bool(0.5) {
        return vec![equation(parameters.to_vec(), None, lhs, value(rng))];
    }
    let condition = random_value_expression(rng, data, &SortExpressionKind::Simple(Sort::Bool).into(), parameters, 2);
    let otherwise = DataExpr::unary(DataExprUnaryOp::Negation, condition.clone());
    vec![
        equation(parameters.to_vec(), Some(condition), lhs.clone(), value(rng)),
        equation(parameters.to_vec(), Some(otherwise), lhs, value(rng)),
    ]
}

fn variable(declaration: &IdDecl) -> DataExpr {
    DataExpr::id(declaration.identifier.as_str())
}

fn equation(variables: Vec<IdDecl>, condition: Option<DataExpr>, lhs: DataExpr, rhs: DataExpr) -> EqnSpec {
    EqnSpecData {
        variables,
        equations: vec![EqnDecl {
            condition,
            lhs,
            rhs,
            span: Span::default(),
            id: None,
        }],
        id: None,
    }
    .into()
}

/// Picks a leaf sort: a basic sort, or (once at least one exists) an earlier declared sort.
fn random_leaf_sort<R: Rng>(rng: &mut R, earlier: &[String]) -> SortExpression {
    match earlier.choose(rng) {
        Some(name) if rng.random_bool(0.5) => SortExpressionKind::Reference(name.clone()).into(),
        _ => SortExpressionKind::Simple(*BASIC_SORTS.choose(rng).expect("There is at least one basic sort")).into(),
    }
}

/// Generates one sort's defining expression. `depth` bounds how many further constructor
/// levels (struct field / container element / function domain-range) may nest before falling
/// back to a leaf sort.
fn random_sort_expr<R: Rng>(
    rng: &mut R,
    earlier: &[String],
    depth: usize,
    constructor_id: &mut usize,
) -> SortExpression {
    if depth == 0 {
        return random_leaf_sort(rng, earlier);
    }

    match rng.random_range(0..6u8) {
        0 => random_leaf_sort(rng, earlier),
        1 => {
            // An enumeration.
            let inner = (0..rng.random_range(2..=4))
                .map(|_| random_constructor(rng, earlier, 0, 0, constructor_id))
                .collect();
            SortExpressionKind::Struct { inner }.into()
        }
        2 | 3 => {
            let inner = (0..rng.random_range(1..=3))
                .map(|_| {
                    let fields = rng.random_range(0..=2);
                    random_constructor(rng, earlier, depth - 1, fields, constructor_id)
                })
                .collect();
            SortExpressionKind::Struct { inner }.into()
        }
        4 => {
            let container = *CONTAINERS.choose(rng).expect("There is at least one container");
            let element = random_sort_expr(rng, earlier, depth - 1, constructor_id);
            SortExpressionKind::Complex(container, Box::new(element)).into()
        }
        _ => {
            let domain = random_leaf_sort(rng, earlier);
            let range = random_sort_expr(rng, earlier, depth - 1, constructor_id);
            SortExpressionKind::Function {
                domain: Box::new(domain),
                range: Box::new(range),
            }
            .into()
        }
    }
}

/// A constructor with `fields` fields, each with a projection, and usually a recogniser.
fn random_constructor<R: Rng>(
    rng: &mut R,
    earlier: &[String],
    depth: usize,
    fields: usize,
    constructor_id: &mut usize,
) -> ConstructorDecl {
    let name = format!("c{constructor_id}");
    *constructor_id += 1;

    let args = (0..fields)
        .map(|index| {
            let projection = format!("{name}_f{index}");
            (
                Some(projection.into()),
                random_sort_expr(rng, earlier, depth, constructor_id),
            )
        })
        .collect();

    ConstructorDecl {
        recogniser: rng.random_bool(0.7).then(|| format!("is_{name}").into()),
        name: name.into(),
        args,
    }
}
