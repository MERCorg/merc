use std::collections::HashMap;
use std::collections::HashSet;
use std::convert::Infallible;
use std::fmt;
use std::ops::ControlFlow;
use std::rc::Rc;

use merc_aterm::ATerm;
use merc_aterm::ATermList;
use merc_aterm::Symb;
use merc_aterm::Term;
use merc_data::BinderType;
use merc_data::ContainerSortKind;
use merc_data::DataExpression;
use merc_data::DataExpressionKind;
use merc_data::DataExpressionRef;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_data::SortArrow;
use merc_data::SortCons;
use merc_data::SortExpression as DataSortExpression;
use merc_data::fold_data_expr;
use merc_data::is_basic_sort;
use merc_data::is_bool_literal;
use merc_data::is_container_sort;
use merc_data::is_function_sort;
use merc_data::is_no_value;
use merc_data::is_structured_sort;
use merc_syntax::Assignment;
use merc_syntax::BagElement;
use merc_syntax::ComplexSort;
use merc_syntax::ConstructorDecl;
use merc_syntax::DataExpr;
use merc_syntax::DataExprBinaryOp;
use merc_syntax::DataExprKind;
use merc_syntax::DataExprUnaryOp;
use merc_syntax::IdDecl;
use merc_syntax::Quantifier;
use merc_syntax::Sort;
use merc_syntax::SortExpression;
use merc_syntax::SortExpressionKind;
use merc_syntax::Spanned;
use merc_syntax::StandardFunction;
use merc_utilities::MercError;
use merc_utilities::Span;
use merc_utilities::TermTraverse;

use crate::system_symbols::EMPTY_FBAG;
use crate::system_symbols::EMPTY_FSET;
use crate::system_symbols::EMPTY_LIST;
use crate::system_symbols::POS2NAT;

mod internal;

/// Displays a data expression as specification text: numbers are decoded, the internal symbols of
/// the standard sorts are replaced by user-level terms, the system defined operators are printed
/// infix or prefix, and only the parentheses that their precedence requires are written. See
/// [raise_data_expression] and [DataExpr::pretty].
///
/// An expression that cannot be raised is displayed as its term structure, which is also what the
/// [Display](fmt::Display) of [DataExpression] itself prints. That is not specification text, but a
/// label or an error message can still show it.
pub struct Pretty<'a>(pub DataExpressionRef<'a>);

impl<'a> From<&'a DataExpression> for Pretty<'a> {
    fn from(expr: &'a DataExpression) -> Self {
        Pretty(expr.copy())
    }
}

impl fmt::Display for Pretty<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", pretty_or_term(&self.0.protect(), &RaiseContext::default()))
    }
}

/// The specification text of `expr`, or its term structure when it cannot be raised.
fn pretty_or_term(expr: &DataExpression, context: &RaiseContext) -> String {
    match try_raise_data_expression(expr, context) {
        Ok(raised) => raised.pretty().to_string(),
        Err(_) => expr.to_string(),
    }
}

/// Displays the user defined part of a lowered data specification as specification text, with its sorts, expressions and
/// equations raised as by [raise_sort] and [Pretty]. Every equation is preceded by the `var`
/// section that declares its variables, shared by consecutive equations over the same variables.
///
/// The user defined part never declares a sort, constructor or mapping whose name starts with
/// `@`: those belong to the standard sorts. Such declarations are left out, so that the printed
/// specification only declares user-level identifiers.
///
/// The [Debug](fmt::Debug) of [Mcrl2DataSpecification] itself prints the lowered terms instead.
pub struct PrettyDataSpecification<'a>(pub &'a Mcrl2DataSpecification);

impl fmt::Display for PrettyDataSpecification<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let data = self.0.user_defined();
        let context = RaiseContext::from_data_specification(self.0);
        let pretty = |expr: DataExpressionRef<'_>| pretty_or_term(&expr.protect(), &context);

        let sorts: Vec<_> = data
            .sorts()
            .iter()
            .filter(|sort| !is_internal_name(sort.name()))
            .collect();
        if !sorts.is_empty() || !data.aliases().is_empty() {
            writeln!(f, "sort")?;
            for sort in sorts {
                writeln!(f, "    {};", raise_sort(&sort.clone().into()))?;
            }
            for alias in data.aliases() {
                writeln!(
                    f,
                    "    {} = {};",
                    raise_sort(&alias.name().protect().into()),
                    raise_sort(&alias.reference().protect())
                )?;
            }
            writeln!(f)?;
        }

        for (keyword, symbols) in [("cons", data.constructors()), ("map", data.mappings())] {
            let symbols: Vec<_> = symbols
                .iter()
                .filter(|symbol| !is_internal_name(symbol.name().value()))
                .collect();
            if !symbols.is_empty() {
                writeln!(f, "{keyword}")?;
                for symbol in symbols {
                    writeln!(f, "    {}: {};", symbol.name(), raise_sort(&symbol.sort().protect()))?;
                }
                writeln!(f)?;
            }
        }

        let mut declared: Option<Vec<DataVariable>> = None;
        for equation in data.equations() {
            let variables: Vec<DataVariable> = equation.variables().iter().collect();
            if declared.as_ref() != Some(&variables) {
                if !variables.is_empty() {
                    writeln!(f, "var")?;
                    for variable in &variables {
                        writeln!(
                            f,
                            "    {}: {};",
                            variable.name(),
                            raise_sort(&variable.sort().protect())
                        )?;
                    }
                }
                writeln!(f, "eqn")?;
                declared = Some(variables);
            }

            write!(f, "    ")?;
            if let Some(condition) = equation.condition() {
                write!(f, "{} -> ", pretty(condition))?;
            }
            writeln!(f, "{} = {};", pretty(equation.lhs()), pretty(equation.rhs()))?;
        }
        if declared.is_some() {
            writeln!(f)?;
        }

        Ok(())
    }
}

/// The identifiers that a raised term must not capture: the names of the sorts, constructors,
/// mappings and global variables of the user specification. A variable or bound variable that
/// raising names is given a name outside this set.
#[derive(Clone, Debug, Default)]
pub struct RaiseContext {
    identifiers: HashSet<String>,
}

impl RaiseContext {
    /// The context with the given identifiers.
    pub fn new<I, S>(identifiers: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        RaiseContext {
            identifiers: identifiers.into_iter().map(Into::into).collect(),
        }
    }

    /// The context with the sort, constructor and mapping names of the user defined part of `spec`,
    /// including those that its structured sorts declare.
    pub fn from_data_specification(spec: &Mcrl2DataSpecification) -> Self {
        let data = spec.user_defined();
        let sorts = data.sorts().iter().map(|sort| sort.name().to_string());
        let aliases = data.aliases().iter().map(|alias| alias.name().name().to_string());
        let symbols = data
            .constructors()
            .iter()
            .chain(data.mappings().iter())
            .map(|symbol| symbol.name().value().to_string());
        let structured = data
            .aliases()
            .iter()
            .filter(|alias| is_structured_sort(&alias.reference()))
            .flat_map(|alias| structured_sort_identifiers(&alias.reference().protect()));
        RaiseContext::new(sorts.chain(aliases).chain(symbols).chain(structured))
    }

    /// Adds the identifiers in `identifiers`, such as the global variables of a process.
    pub fn extend<I, S>(&mut self, identifiers: I)
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.identifiers.extend(identifiers.into_iter().map(Into::into));
    }
}

/// Raises a data expression to a user-level term of the syntax tree that denotes it, so that it
/// can be printed as specification text. This undoes what lowering encodes: numbers become
/// literals, the internal symbols of the standard sorts (those whose name starts with `@`) become
/// user-level terms with the same value, applications of the system defined operators become
/// operator nodes, and lists of constructors become list, set and bag literals. The result has no
/// spans.
///
/// # Preconditions
///
/// - (P1) `expr` is well typed, and was produced by type checking, lowering and rewriting a user
///   specification, in either number encoding.
/// - (P2) No variable, binder or `where` declaration in `expr` has an internal sort, such as the
///   sort of machine words or of pairs of naturals. Variables with an `@` name but a user-level
///   sort are allowed.
/// - (P3) Every application of an internal helper whose meaning holds only for a call pattern
///   occurs in that pattern. The raising table names these helpers. Rewriting a term without such
///   helpers keeps this.
/// - (P4) Every internal symbol in `expr` has a rule in the raising table.
///
/// # Postconditions
///
/// For the result `t`:
///
/// - (Q1) No identifier in `t`, raised sorts included, starts with `@`.
/// - (Q2) `t` type checks under the user specification extended with declarations of the free
///   variables of `expr`, and its sort is the sort of `expr` or a subsort of it: the embeddings
///   of one numeric sort into a wider one around a number are left out, since type checking
///   inserts them again.
/// - (Q3) `t` has the value of `expr`: for every closed substitution `σ` of the free variables,
///   rewriting the lowered `t` under `σ` gives the normal form of `expr` under `σ`, in the
///   encoding of `expr`.
/// - (Q4) A closed expression whose normal form is a number becomes a decimal numeral, possibly
///   negated, or a fraction `a / b`. So raising a normal form gives the same text in both
///   encodings.
/// - (Q5) A term without internal symbols is raised as by its structure, apart from its variables
///   whose names start with `@`, which are renamed.
/// - (Q6) The work is linear in the number of distinct subterms of `expr` times the size of the
///   result.
///
/// A variable whose name starts with `@` becomes that name without the `@`, followed by the
/// shortest suffix `_k` that makes it differ from every identifier in `context`, in `expr`, and
/// from the names chosen before it. Within one call the renaming is consistent.
///
/// # Panics
///
/// When `expr` violates P2, P3 or P4. The message names the symbol, variable or sort that cannot
/// be raised. See [try_raise_data_expression] for expressions that may do so.
pub fn raise_data_expression(expr: &DataExpression, context: &RaiseContext) -> DataExpr {
    match try_raise_data_expression(expr, context) {
        Ok(result) => result,
        Err(error) => panic!("{error}"),
    }
}

/// See [raise_data_expression], for an expression that may violate P2, P3 or P4. Rewriting an
/// expression with set or bag comprehensions can give such an expression.
///
/// # Errors
///
/// When `expr` violates P2, P3 or P4. The message names the symbol, variable or sort that cannot
/// be raised.
pub fn try_raise_data_expression(expr: &DataExpression, context: &RaiseContext) -> Result<DataExpr, MercError> {
    let mut raiser = Raiser::new(expr, context);
    let mut cache = HashMap::new();
    let raised = fold_data_expr(&expr.copy(), &mut cache, |node, children| raiser.raise(node, children));
    raised
        .user()
        .map_err(|reason| format!("cannot raise {expr}: {reason}").into())
}

/// Whether `name` is the name of an internal symbol, sort or variable of the standard sorts.
fn is_internal_name(name: &str) -> bool {
    name.starts_with('@')
}

/// The value of a raised subterm, by the sort of the subterm.
#[derive(Clone, Debug)]
enum Raised {
    /// A constant natural number, of sort `Pos` or `Nat`.
    Number(Natural),
    /// A user-level expression.
    Expr(DataExpr),
    /// A non-empty list, set or bag literal.
    Literal(Rc<Literal>),
    /// A machine word: an expression of sort `Nat` whose value is the word, below
    /// 2^64, and the word itself when it is a constant.
    Word(DataExpr, Option<u64>),
    /// A pair of natural numbers, of an internal pair sort: the expressions of its
    /// first and last component.
    Pair(DataExpr, DataExpr),
    /// A subterm that cannot be raised on its own, with the reason. Raising a term that needs its
    /// value fails with this reason; a rule that recognises the call pattern of the subterm
    /// inspects its term instead.
    Unraisable(String),
}

impl Raised {
    /// The user-level expression of this value.
    fn user(&self) -> Result<DataExpr, String> {
        match self {
            Raised::Number(number) => Ok(DataExpr::number(number)),
            Raised::Expr(expr) => Ok(expr.clone()),
            Raised::Literal(literal) => Ok(literal.to_expr()),
            Raised::Word(expr, _) => Err(format!(
                "the machine word {} is used as a user-level value",
                expr.pretty()
            )),
            Raised::Pair(first, last) => Err(format!(
                "the pair ({}, {}) is used as a user-level value",
                first.pretty(),
                last.pretty()
            )),
            Raised::Unraisable(reason) => Err(reason.clone()),
        }
    }

    /// The `Nat` expression of a machine word, and the word when it is a constant.
    fn word(&self) -> Result<(DataExpr, Option<u64>), String> {
        match self {
            Raised::Word(expr, constant) => Ok((expr.clone(), *constant)),
            Raised::Unraisable(reason) => Err(reason.clone()),
            other => Err(format!("{} is used as a machine word", other.describe())),
        }
    }

    /// The expressions of the components of a pair.
    fn pair(&self) -> Result<(DataExpr, DataExpr), String> {
        match self {
            Raised::Pair(first, last) => Ok((first.clone(), last.clone())),
            Raised::Unraisable(reason) => Err(reason.clone()),
            other => Err(format!("{} is used as a pair", other.describe())),
        }
    }

    /// A short description for a message.
    fn describe(&self) -> String {
        match self {
            Raised::Number(number) => format!("the number {number}"),
            Raised::Expr(expr) => format!("the expression {}", expr.pretty()),
            Raised::Literal(literal) => format!("the expression {}", literal.to_expr().pretty()),
            Raised::Word(expr, _) => format!("the machine word {}", expr.pretty()),
            Raised::Pair(first, last) => format!("the pair ({}, {})", first.pretty(), last.pretty()),
            Raised::Unraisable(reason) => reason.clone(),
        }
    }
}

/// The kind of a [Literal].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LiteralKind {
    List,
    Set,
    Bag,
}

/// A non-empty list, set or bag literal: its first element and the literal of the others. Every
/// suffix of a literal is a subterm with a value of its own, so the suffixes are shared; a vector
/// of elements for each of them would be quadratic in the length of the literal.
#[derive(Debug)]
struct Literal {
    kind: LiteralKind,
    element: DataExpr,
    /// The multiplicity of the element, for a bag.
    multiplicity: Option<DataExpr>,
    rest: Option<Rc<Literal>>,
}

impl Literal {
    /// The syntax tree of this literal.
    fn to_expr(&self) -> DataExpr {
        let elements = std::iter::successors(Some(self), |literal| literal.rest.as_deref());
        match self.kind {
            LiteralKind::List => DataExprKind::List(elements.map(|literal| literal.element.clone()).collect()),
            LiteralKind::Set => DataExprKind::Set(elements.map(|literal| literal.element.clone()).collect()),
            LiteralKind::Bag => DataExprKind::Bag(
                elements
                    .map(|literal| BagElement {
                        expr: literal.element.clone(),
                        multiplicity: literal
                            .multiplicity
                            .clone()
                            .expect("an element of a bag has a multiplicity"),
                    })
                    .collect(),
            ),
        }
        .into()
    }
}

impl Drop for Literal {
    /// Drops the elements in a loop, since a literal can be too long to drop recursively.
    fn drop(&mut self) {
        let mut rest = self.rest.take();
        while let Some(mut literal) = rest.and_then(Rc::into_inner) {
            rest = literal.rest.take();
        }
    }
}

/// The state of one call of [raise_data_expression]: the names in use and the names chosen.
struct Raiser {
    /// Every identifier that a new name must differ from.
    taken: HashSet<String>,
    /// The new name of every variable whose name starts with `@`.
    renamed: HashMap<String, String>,
    /// The name of the variable bound by the lambdas and comprehensions that raising introduces.
    bound: Option<String>,
}

impl Raiser {
    fn new(expr: &DataExpression, context: &RaiseContext) -> Self {
        let mut taken = context.identifiers.clone();
        let _: Option<Infallible> = expr.copy().visit(|node, kind| {
            match kind {
                DataExpressionKind::Variable(variable) => {
                    taken.insert(variable.name().to_string());
                }
                DataExpressionKind::FunctionSymbol(symbol) => {
                    taken.insert(symbol.name().value().to_string());
                }
                DataExpressionKind::Application(_) => {
                    if let DataExpressionKind::FunctionSymbol(symbol) = node.data_head().kind() {
                        taken.insert(symbol.name().value().to_string());
                    }
                }
                DataExpressionKind::Abstraction(abstraction) => {
                    taken.extend(
                        abstraction
                            .variables()
                            .iter()
                            .map(|variable| variable.name().to_string()),
                    );
                }
                DataExpressionKind::WhereClause(clause) => {
                    taken.extend(
                        clause
                            .declarations()
                            .iter()
                            .map(|declaration| declaration.variable().name().to_string()),
                    );
                }
                DataExpressionKind::MachineNumber(_) => {}
            }
            ControlFlow::Continue(())
        });
        Raiser {
            taken,
            renamed: HashMap::new(),
            bound: None,
        }
    }

    /// A name with the given base that is not taken yet, which is then taken.
    fn fresh(&mut self, base: &str) -> String {
        let mut base: String = base
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || c == '_' || c == '\'' {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        if !base.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') {
            base.insert(0, 'x');
        }

        let mut name = base.clone();
        let mut suffix = 0;
        while self.taken.contains(&name) {
            suffix += 1;
            name = format!("{base}_{suffix}");
        }
        self.taken.insert(name.clone());
        name
    }

    /// The name that the variable `name` gets in the raised term.
    fn variable_name(&mut self, name: &str) -> String {
        if !is_internal_name(name) {
            return name.to_string();
        }
        if let Some(renamed) = self.renamed.get(name) {
            return renamed.clone();
        }
        let renamed = self.fresh(name.trim_start_matches('@'));
        self.renamed.insert(name.to_string(), renamed.clone());
        renamed
    }

    /// The name of the variable bound by the lambdas and comprehensions that raising introduces.
    /// It differs from every identifier in the term, so it captures nothing.
    fn bound_variable(&mut self) -> String {
        if let Some(bound) = &self.bound {
            return bound.clone();
        }
        let bound = self.fresh("x");
        self.bound = Some(bound.clone());
        bound
    }

    /// Raises `node`, given the values of its children in the order of [fold_data_expr].
    fn raise(&mut self, node: &DataExpressionRef<'_>, children: &[Raised]) -> Raised {
        match self.try_raise(node, children) {
            Ok(raised) => raised,
            Err(reason) => Raised::Unraisable(reason),
        }
    }

    fn try_raise(&mut self, node: &DataExpressionRef<'_>, children: &[Raised]) -> Result<Raised, String> {
        match node.kind() {
            DataExpressionKind::Variable(variable) => {
                let sort = variable.sort().protect();
                if is_internal_sort(&sort) {
                    return Err(format!("the variable {} has the internal sort {sort}", variable.name()));
                }
                Ok(Raised::Expr(DataExpr::id(self.variable_name(variable.name()))))
            }
            DataExpressionKind::MachineNumber(number) => {
                Ok(Raised::Word(DataExpr::number(number.value()), Some(number.value())))
            }
            DataExpressionKind::FunctionSymbol(symbol) => {
                let name = symbol.name();
                let name = name.value();
                match name {
                    _ if is_bool_literal(node, true) => Ok(Raised::Expr(DataExprKind::Bool(true).into())),
                    _ if is_bool_literal(node, false) => Ok(Raised::Expr(DataExprKind::Bool(false).into())),
                    EMPTY_LIST => Ok(Raised::Expr(DataExprKind::EmptyList.into())),
                    EMPTY_FSET => Ok(Raised::Expr(DataExprKind::EmptySet.into())),
                    EMPTY_FBAG => Ok(Raised::Expr(DataExprKind::EmptyBag.into())),
                    name if is_internal_name(name) => internal::raise_internal(self, node, name, &[], &[])
                        .unwrap_or_else(|| Err(format!("there is no rule to raise {name}: {}", symbol.sort()))),
                    name => Ok(Raised::Expr(DataExpr::id(name))),
                }
            }
            DataExpressionKind::Application(_) => self.raise_application(node, children),
            DataExpressionKind::Abstraction(abstraction) => {
                let mut variables: Vec<IdDecl> = Vec::new();
                for variable in abstraction.variables().iter() {
                    let sort = variable.sort().protect();
                    if is_internal_sort(&sort) {
                        return Err(format!(
                            "the bound variable {} has the internal sort {sort}",
                            variable.name()
                        ));
                    }
                    let name = self.variable_name(variable.name());
                    variables.push(IdDecl::new(name, raise_sort(&sort), Span::default()));
                }
                let body = Box::new(children[0].user()?);

                let kind = match abstraction.binder_type() {
                    BinderType::Lambda => DataExprKind::Lambda { variables, body },
                    BinderType::Forall => {
                        let op = Quantifier::Forall;
                        DataExprKind::Quantifier { op, variables, body }
                    }
                    BinderType::Exists => {
                        let op = Quantifier::Exists;
                        DataExprKind::Quantifier { op, variables, body }
                    }
                    BinderType::SetComp | BinderType::BagComp => {
                        let [variable] =
                            <[IdDecl; 1]>::try_from(variables).expect("a comprehension binds one variable");
                        DataExprKind::SetBagComp {
                            variable: Box::new(variable),
                            predicate: body,
                        }
                    }
                };
                Ok(Raised::Expr(kind.into()))
            }
            DataExpressionKind::WhereClause(clause) => {
                let mut assignments = Vec::new();
                for (declaration, value) in clause.declarations().iter().zip(children) {
                    let variable = declaration.variable();
                    let sort = variable.sort().protect();
                    if is_internal_sort(&sort) {
                        return Err(format!(
                            "the where variable {} has the internal sort {sort}",
                            variable.name()
                        ));
                    }
                    assignments.push(Assignment::new(self.variable_name(variable.name()), value.user()?));
                }
                let body = children.last().expect("a where clause has a body").user()?;
                Ok(Raised::Expr(
                    DataExprKind::Whr {
                        expr: Box::new(body),
                        assignments,
                    }
                    .into(),
                ))
            }
        }
    }

    /// Raises an application, recognising the internal symbols by the table of
    /// [internal::raise_internal] and the system defined operators by the name and arity of their
    /// function symbol.
    fn raise_application(&mut self, node: &DataExpressionRef<'_>, children: &[Raised]) -> Result<Raised, String> {
        let head = node.data_head();
        let arguments: Vec<DataExpressionRef> = node.data_arguments().collect();

        let DataExpressionKind::FunctionSymbol(symbol) = head.kind() else {
            // The head is a child of its own, folded before the arguments.
            let (head, values) = children.split_first().expect("an application has a head");
            let arguments = values.iter().map(Raised::user).collect::<Result<Vec<_>, _>>()?;
            return Ok(Raised::Expr(DataExpr::apply(head.user()?, arguments)));
        };
        let name = symbol.name();
        let name = name.value();

        if is_internal_name(name) || name == POS2NAT {
            return internal::raise_internal(self, node, name, &arguments, children)
                .unwrap_or_else(|| Err(format!("there is no rule to raise {name}: {}", symbol.sort())));
        }

        const IF: &str = StandardFunction::If.name();
        match (name, children) {
            // A conditional of machine words or pairs is one of words or pairs again.
            (IF, [condition, Raised::Word(..), _] | [condition, _, Raised::Word(..)]) => {
                let condition = condition.user()?;
                let (then, _) = children[1].word()?;
                let (otherwise, _) = children[2].word()?;
                return Ok(Raised::Word(DataExpr::if_then_else(condition, then, otherwise), None));
            }
            (IF, [condition, Raised::Pair(..), _] | [condition, _, Raised::Pair(..)]) => {
                let condition = condition.user()?;
                let (then_first, then_last) = children[1].pair()?;
                let (else_first, else_last) = children[2].pair()?;
                return Ok(Raised::Pair(
                    DataExpr::if_then_else(condition.clone(), then_first, else_first),
                    DataExpr::if_then_else(condition, then_last, else_last),
                ));
            }
            // A list literal: a chain of |> ending in [].
            ("|>", [element, rest]) => {
                if let Some(literal) = internal::prepend(LiteralKind::List, element.user()?, None, rest) {
                    return Ok(literal);
                }
            }
            _ => {}
        }

        let values = children.iter().map(Raised::user).collect::<Result<Vec<_>, _>>()?;
        match values.as_slice() {
            [operand] => {
                if let Some(op) = DataExprUnaryOp::ALL.iter().find(|op| op.to_string() == *name) {
                    return Ok(Raised::Expr(DataExpr::unary(op.clone(), operand.clone())));
                }
            }
            [lhs, rhs] => {
                if let Some(op) = DataExprBinaryOp::ALL.iter().find(|op| op.to_string() == *name) {
                    return Ok(Raised::Expr(DataExpr::binary(op.clone(), lhs.clone(), rhs.clone())));
                }
            }
            _ => {}
        }
        Ok(Raised::Expr(DataExpr::call(name, values)))
    }
}

/// Whether `sort` is, or contains, a sort of the standard sorts whose name starts with `@`. A
/// sort name is a constant of the term, so every constant is checked.
pub(crate) fn is_internal_sort(sort: &DataSortExpression) -> bool {
    let mut stack = vec![ATerm::from(sort.clone())];
    while let Some(term) = stack.pop() {
        if is_basic_sort(&term) {
            if is_internal_name(term.arg(0).get_head_symbol().name()) {
                return true;
            }
        } else {
            stack.extend(term.arguments().map(|argument| argument.protect()));
        }
    }
    false
}

/// Raises a sort of the term representation to the syntax that denotes it, including a structured
/// sort `struct c(p: D)?r | …`. The result has no spans.
///
/// # Panics
///
/// When `sort` contains an internal sort of the standard sorts, whose name starts with `@`.
pub fn raise_sort(sort: &DataSortExpression) -> SortExpression {
    assert!(!is_internal_sort(sort), "the internal sort {sort} cannot be raised");
    if is_structured_sort(sort) {
        raise_structured_sort(sort)
    } else if is_function_sort(sort) {
        let arrow = SortArrow::from(ATerm::from(sort.clone()));
        SortExpressionKind::FlattenedFunction {
            domain: arrow.domain().iter().map(|domain| raise_sort(&domain)).collect(),
            range: Box::new(raise_sort(&arrow.codomain().protect())),
        }
        .into()
    } else if is_container_sort(sort) {
        let container = SortCons::from(ATerm::from(sort.clone()));
        let kind = match container.kind() {
            ContainerSortKind::List => ComplexSort::List,
            ContainerSortKind::Set => ComplexSort::Set,
            ContainerSortKind::Bag => ComplexSort::Bag,
            ContainerSortKind::FSet => ComplexSort::FSet,
            ContainerSortKind::FBag => ComplexSort::FBag,
        };
        SortExpressionKind::Complex(kind, Box::new(raise_sort(&container.element_sort().protect()))).into()
    } else {
        let name = sort.name();
        match [Sort::Bool, Sort::Pos, Sort::Nat, Sort::Int, Sort::Real]
            .into_iter()
            .find(|simple| simple.name() == name)
        {
            Some(simple) => SortExpressionKind::Simple(simple).into(),
            None => SortExpressionKind::Reference(name.to_string()).into(),
        }
    }
}

/// The name that an identifier `term` of a structured sort stores, or `None` for the marker of an
/// absent name.
fn structured_identifier(term: &ATerm) -> Option<String> {
    let symbol = term.get_head_symbol();
    (!symbol.name().is_empty() && !is_no_value(term)).then(|| symbol.name().to_string())
}

/// The names of the constructors, recognisers and projections of a structured sort.
fn structured_sort_identifiers(sort: &DataSortExpression) -> Vec<String> {
    let mut names = Vec::new();
    for constructor in ATermList::<ATerm>::from(sort.arg(0).protect()).iter() {
        names.extend(structured_identifier(&constructor.arg(0).protect()));
        names.extend(structured_identifier(&constructor.arg(2).protect()));
        for projection in ATermList::<ATerm>::from(constructor.arg(1).protect()).iter() {
            names.extend(structured_identifier(&projection.arg(0).protect()));
        }
    }
    names
}

/// Raises a `SortStruct([StructCons(name, [StructProj(projection, sort), …], recogniser), …])`.
fn raise_structured_sort(sort: &DataSortExpression) -> SortExpression {
    let identifier = |term: ATerm| structured_identifier(&term).map(Spanned::from);

    let mut constructors = Vec::new();
    for constructor in ATermList::<ATerm>::from(sort.arg(0).protect()).iter() {
        let mut args = Vec::new();
        for projection in ATermList::<ATerm>::from(constructor.arg(1).protect()).iter() {
            let projection_sort = raise_sort(&DataSortExpression::from(projection.arg(1).protect()));
            args.push((identifier(projection.arg(0).protect()), projection_sort));
        }

        constructors.push(ConstructorDecl {
            name: identifier(constructor.arg(0).protect()).expect("a constructor has a name"),
            args,
            recogniser: identifier(constructor.arg(2).protect()),
        });
    }

    SortExpressionKind::Struct { inner: constructors }.into()
}

/// An arbitrarily large natural number, as little-endian digits in base `10⁹`, so that each digit
/// prints as nine decimal digits.
#[derive(Clone, Debug)]
struct Natural {
    digits: Vec<u32>,
}

/// The base of the digits of a [Natural].
const DIGIT_BASE: u128 = 1_000_000_000;

impl From<u64> for Natural {
    fn from(value: u64) -> Self {
        let mut result = Natural { digits: vec![0] };
        result.mul_add(1, value);
        result
    }
}

impl Natural {
    /// Whether `self` is 0.
    fn is_zero(&self) -> bool {
        self.digits == [0]
    }

    /// Whether `self` is 1.
    fn is_one(&self) -> bool {
        self.digits == [1]
    }

    /// Sets `self` to `self * factor + addend`.
    fn mul_add(&mut self, factor: u64, addend: u64) {
        let mut carry = addend as u128;
        for digit in &mut self.digits {
            let value = *digit as u128 * factor as u128 + carry;
            *digit = (value % DIGIT_BASE) as u32;
            carry = value / DIGIT_BASE;
        }

        while carry > 0 {
            self.digits.push((carry % DIGIT_BASE) as u32);
            carry /= DIGIT_BASE;
        }

        while self.digits.len() > 1 && self.digits.last() == Some(&0) {
            self.digits.pop();
        }
    }
}

impl fmt::Display for Natural {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut digits = self.digits.iter().rev();
        write!(f, "{}", digits.next().expect("a natural has at least one digit"))?;
        for digit in digits {
            write!(f, "{digit:09}")?;
        }
        Ok(())
    }
}
