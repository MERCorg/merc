use std::fmt;
use std::num::NonZeroU32;

use merc_pest_consume::Error;
use merc_pest_consume::match_nodes;
use merc_utilities::IdAllocator;
use merc_utilities::Span;
use merc_utilities::TagIndex;
use pest::pratt_parser::Op;
use pest::pratt_parser::PrattParser;

use crate::Mcrl2Parser;
use crate::Rule;
use crate::TakeRecursiveChildren;
use crate::respan;
use crate::spanned::Spanned;

mod actfrm;
mod dataexpr;
mod keyword;
mod pbesexpr;
mod presexpr;
mod procexpr;
mod regfrm;
mod sortexpr;
mod specs;
mod statefrm;

pub use actfrm::*;
pub use dataexpr::*;
pub use keyword::*;
pub use pbesexpr::*;
pub use presexpr::*;
pub use procexpr::*;
pub use regfrm::*;
pub use sortexpr::*;
pub use specs::*;
pub use statefrm::*;

/// A unique type for sort declarations.
pub struct SortTag;

/// The index type for a sort declaration, assigned during name resolution.
pub type SortId = TagIndex<usize, SortTag>;

/// A unique type for constructor declarations.
pub struct ConstructorTag;

/// The index type for a constructor declaration, local to
/// `UntypedDataSpecification::constructor_declarations`.
pub type ConstructorId = TagIndex<usize, ConstructorTag>;

/// A unique type for map declarations.
pub struct MapTag;

/// The index type for a map declaration, local to
/// `UntypedDataSpecification::map_declarations`.
pub type MapId = TagIndex<usize, MapTag>;

/// A unique type for equation specification blocks (`var ... eqn ...`).
pub struct EqnSpecTag;

/// The index type for an equation specification block, local to
/// `UntypedDataSpecification::equation_declarations`.
pub type EqnSpecId = TagIndex<usize, EqnSpecTag>;

/// A unique type for equation declarations.
pub struct EquationTag;

/// The index type for a single equation, local to its enclosing `EqnSpec`.
pub type EquationId = TagIndex<usize, EquationTag>;

/// A unique type for variable-binder occurrences.
pub struct VarTag;

/// The index type assigned to every variable binder during variable resolution, spec-wide.
pub type VarId = TagIndex<usize, VarTag>;

impl crate::TakeRecursiveChildren for VarId {}

/// Hands out fresh, spec-wide [VarId]s during variable resolution.
pub type VarIdAllocator = IdAllocator<VarTag>;

/// A unique type for the nodes of a syntax tree.
pub struct NodeTag;

/// The index type that identifies a node of a checked specification, spec-wide. The results of type
/// checking a node are found by it, see [Spanned::node_id]. Every node of every syntax tree has room
/// for one, so it is kept small.
pub type NodeId = TagIndex<NonZeroU32, NodeTag>;

/// Hands out fresh, spec-wide [NodeId]s during variable resolution.
#[derive(Default)]
pub struct NodeIdAllocator {
    /// The number of ids handed out.
    allocated: u32,
}

impl NodeIdAllocator {
    /// Returns an id that this allocator has not returned before.
    ///
    /// # Panics
    ///
    /// When more than [u32::MAX] ids are allocated.
    pub fn alloc(&mut self) -> NodeId {
        let id = NonZeroU32::MIN
            .checked_add(self.allocated)
            .expect("a specification has fewer than 2^32 nodes");
        self.allocated += 1;
        NodeId::new(id)
    }
}

/// A unique type for a state-formula fixpoint-variable (`mu X`/`nu X`) binder.
pub struct StateVarTag;

/// The index type assigned to every fixpoint-variable binder during variable resolution,
/// spec-wide, mirroring [VarId] for the propositional namespace.
pub type StateVarId = TagIndex<usize, StateVarTag>;

/// Hands out fresh, spec-wide [StateVarId]s during variable resolution.
pub type StateVarIdAllocator = IdAllocator<StateVarTag>;

/// A unique type for a bound sort (type) variable.
pub struct TypeVarTag;

/// The index type for a bound sort variable.
pub type TypeVarId = TagIndex<usize, TypeVarTag>;

/// An identifier occurrence naming an action or process, paired with the [merc_utilities::Span] it
/// was parsed from, so a later pass can point at the individual name rather than the whole
/// enclosing expression. Used both for a name inside a `hide`/`block`/`allow`/`comm`/`rename` set
/// and for `ProcessExprKind::Action`/`Id`'s own name. Equality, ordering and hashing ignore the
/// span (see [Spanned]).
pub type ActionName = Spanned<String>;

/// A process-declaration identifier occurrence.
pub type ProcessName = Spanned<String>;

/// A propositional-variable identifier occurrence.
pub type PropVarName = Spanned<String>;

/// A state-formula fixpoint-variable identifier occurrence.
pub type StateVarName = Spanned<String>;

/// A declaration of an identifier with its sort.
///
/// Reused for every "name: sort" binding in the grammar. It defaults to [SortId]
/// for the binder-like uses that never assign one, and is instantiated with
/// [ConstructorId] or [MapId] where appropriate.
#[derive(Clone, Debug, Eq, PartialEq, PartialOrd, Ord, Hash)]
pub struct IdDecl<Id = SortId> {
    /// Identifier being declared.
    pub identifier: Spanned<String>,
    /// Sort expression for this identifier
    pub sort: SortExpression,
    /// Unique ID assigned to this declaration during name/id resolution.
    pub id: Option<Id>,
    /// Assigned during variable resolution when this declaration is a variable binder (every
    /// site except a constructor/map declaration, which isn't a variable); `None` otherwise. See
    /// [VarId].
    pub var_id: Option<VarId>,
}

impl<Id> IdDecl<Id> {
    /// Creates a new identifier declaration with the given identifier, sort, and the identifier's
    /// own span.
    pub fn new(identifier: String, sort: SortExpression, span: merc_utilities::Span) -> Self {
        IdDecl {
            identifier: respan(span, identifier),
            sort,
            id: None,
            var_id: None,
        }
    }

    /// Reinterprets this declaration under a different id type.
    pub fn retag<NewId>(self) -> IdDecl<NewId> {
        IdDecl {
            identifier: self.identifier,
            sort: self.sort,
            id: None,
            var_id: self.var_id,
        }
    }
}

impl<Id> fmt::Display for IdDecl<Id> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}: {}", self.identifier.node, self.sort)
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub enum Quantifier {
    Exists,
    Forall,
}

impl Quantifier {
    /// This quantifier's mCRL2 keyword; also [`Quantifier`]'s own [`Display`](fmt::Display) text.
    pub const fn name(self) -> &'static str {
        match self {
            Quantifier::Exists => "exists",
            Quantifier::Forall => "forall",
        }
    }
}

impl fmt::Display for Quantifier {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.name())
    }
}

// TODO: What should this be called?
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Bound {
    Inf,
    Sup,
    Sum,
}

impl Bound {
    /// This bound's mCRL2 keyword; also [`Bound`]'s own [`Display`](fmt::Display) text.
    pub const fn name(self) -> &'static str {
        match self {
            Bound::Inf => "inf",
            Bound::Sum => "sum",
            Bound::Sup => "sup",
        }
    }
}

impl fmt::Display for Bound {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.name())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Eq {
    EqInf,
    EqnInf,
}

impl Eq {
    /// This operator's mCRL2 keyword; also [`enum@Eq`]'s own [`Display`](fmt::Display) text.
    pub const fn name(self) -> &'static str {
        match self {
            Eq::EqInf => "eqinf",
            Eq::EqnInf => "eqninf",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Condition {
    Condsm,
    Condeq,
}

impl Condition {
    /// This operator's mCRL2 keyword; also [`Condition`]'s own [`Display`](fmt::Display) text.
    pub const fn name(self) -> &'static str {
        match self {
            Condition::Condsm => "condsm",
            Condition::Condeq => "condeq",
        }
    }
}

/// An operator's associativity, independent of `pest`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Assoc {
    Left,
    Right,
}

impl From<Assoc> for pest::pratt_parser::Assoc {
    fn from(assoc: Assoc) -> Self {
        match assoc {
            Assoc::Left => pest::pratt_parser::Assoc::Left,
            Assoc::Right => pest::pratt_parser::Assoc::Right,
        }
    }
}

/// How an AST node's own operator participates in precedence: a prefix, infix or postfix
/// operator at the given level. Higher levels bind tighter.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Fixity {
    Prefix(u8),
    Infix(u8, Assoc),
    Postfix(u8),
    Primary,
}

impl Fixity {
    /// The precedence level, where a primary expression binds tighter than every operator.
    pub fn level(self) -> u8 {
        match self {
            Fixity::Prefix(level) | Fixity::Postfix(level) | Fixity::Infix(level, _) => level,
            Fixity::Primary => u8::MAX,
        }
    }
}

/// Implemented by every `*Kind` enum whose values are Pratt-parsed.
pub trait Operator: Sized + TakeRecursiveChildren {
    /// Returns the fixity and precedence level of this operator.
    fn fixity(&self) -> Fixity;

    /// Returns the operand of this operator if it has one (prefix or postfix), or `None` otherwise.
    fn operand(&self) -> Option<&Spanned<Self>>;
}

/// Writes the expressions of an [Operator] kind, either with only the parentheses that their
/// grouping requires (with `precedence`) or with parentheses around every operator.
pub(crate) trait PrintExpr: Operator {
    /// Writes `expr`, using precedence to leave out parentheses when `precedence` holds.
    fn write(expr: &Spanned<Self>, f: &mut fmt::Formatter, precedence: bool) -> fmt::Result;

    /// Returns the right operand of an infix operator, or `None` for any other node.
    fn right_operand(&self) -> Option<&Spanned<Self>>;
}

/// An expression that is written with or without `precedence`, see [PrintExpr].
pub(crate) struct Show<'a, K: TakeRecursiveChildren> {
    pub expr: &'a Spanned<K>,
    pub precedence: bool,
}

impl<'a, K: TakeRecursiveChildren> Show<'a, K> {
    pub fn new(expr: &'a Spanned<K>, precedence: bool) -> Self {
        Self { expr, precedence }
    }
}

impl<K: PrintExpr> fmt::Display for Show<'_, K> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        K::write(self.expr, f, self.precedence)
    }
}

/// Returns whether `operand` of an operator at `level` must be written between parentheses for
/// parsing to group it the same way:
///  - when it binds weaker than the operator, except for a prefix operator that nothing follows,
///    since the grammar allows a prefix operator in any operand position;
///  - when it is an infix operator of the same level and `tie` holds, which is the case for the
///    operand of a prefix or postfix operator and for the side that the associativity of an infix
///    operator does not group;
///  - when the operator continues after it (`followed`) and a prefix operator on its right spine
///    does not bind tighter than the operator, since that prefix operator would then extend over
///    the continuation, as `forall` does in `(a && forall x: Nat. b) || c`.
pub(crate) fn needs_parentheses<K: PrintExpr>(operand: &Spanned<K>, level: u8, tie: bool, followed: bool) -> bool {
    let fixity = operand.fixity();
    let weaker = match fixity {
        Fixity::Prefix(_) => false,
        Fixity::Infix(infix, _) if infix == level => tie,
        _ => fixity.level() < level,
    };
    if weaker || !followed {
        return weaker;
    }

    let mut current = operand;
    loop {
        current = match current.fixity() {
            Fixity::Prefix(prefix) if prefix <= level => return true,
            Fixity::Prefix(_) => current.operand().expect("a prefix operator has an operand"),
            Fixity::Infix(_, _) => current.right_operand().expect("an infix operator has a right operand"),
            Fixity::Postfix(_) | Fixity::Primary => return false,
        };
    }
}

/// Writes `operand` of an operator at `level`, see [needs_parentheses]. Without `precedence` it is
/// written as is, since every operator then carries its own parentheses.
pub(crate) fn write_operand<K: PrintExpr>(
    f: &mut fmt::Formatter,
    operand: &Spanned<K>,
    level: u8,
    tie: bool,
    followed: bool,
    precedence: bool,
) -> fmt::Result {
    let show = Show::new(operand, precedence);
    if precedence && needs_parentheses(operand, level, tie, followed) {
        write!(f, "({show})")
    } else {
        write!(f, "{show}")
    }
}

/// Writes an infix operator with the operands that its associativity requires.
pub(crate) fn write_infix<K: PrintExpr>(
    f: &mut fmt::Formatter,
    expr: &Spanned<K>,
    lhs: &Spanned<K>,
    op: impl fmt::Display,
    rhs: &Spanned<K>,
    precedence: bool,
) -> fmt::Result {
    if !precedence {
        return write!(
            f,
            "({} {op} {})",
            Show::new(lhs, precedence),
            Show::new(rhs, precedence)
        );
    }

    let Fixity::Infix(level, assoc) = expr.fixity() else {
        unreachable!("a binary operator is infix")
    };
    write_operand(f, lhs, level, assoc == Assoc::Right, true, precedence)?;
    write!(f, " {op} ")?;
    write_operand(f, rhs, level, assoc == Assoc::Left, false, precedence)
}

/// One entry in a `*_OPERATORS` table: which grammar rule an operator parses from, alongside its
/// [Fixity].
#[derive(Clone, Copy)]
struct RuleFixity {
    rule: Rule,
    fixity: Fixity,
}

/// Builds a [PrattParser] whose precedence levels are exactly `table`'s own [Fixity] levels:
/// entries sharing a level become one Pratt-parser precedence step (combined with `|`, exactly as
/// a hand-written `.op(Op::infix(...) | Op::prefix(...))` would), lowest level first.
///
/// # Panics
///
/// Panics if `table` contains a `Fixity::Primary` entry — a primary rule is handled by
/// `map_primary` alone and never belongs in this table, or a level with both a prefix and an infix
/// operator.
fn build_pratt_parser(table: &[RuleFixity]) -> PrattParser<Rule> {
    let max_level = table.iter().map(|entry| entry.fixity.level()).max().unwrap_or(0);

    let mut parser = PrattParser::new();
    for level in 0..=max_level {
        let level_ops = table
            .iter()
            .filter(|entry| entry.fixity.level() == level)
            .map(|entry| match entry.fixity {
                Fixity::Prefix(_) => Op::prefix(entry.rule),
                Fixity::Postfix(_) => Op::postfix(entry.rule),
                Fixity::Infix(_, assoc) => Op::infix(entry.rule, assoc.into()),
                Fixity::Primary => unreachable!("a primary rule never belongs in a *_OPERATORS table"),
            })
            .reduce(|a, b| a | b);
        // pest parses the operand of a prefix operator up to the infix operators of a lower level,
        // so it would contain an infix operator of the prefix operator's own level.
        let has_fixity = |matches: fn(&Fixity) -> bool| {
            table
                .iter()
                .any(|entry| matches(&entry.fixity) && entry.fixity.level() == level)
        };
        assert!(
            !(has_fixity(|f| matches!(f, Fixity::Prefix(_))) && has_fixity(|f| matches!(f, Fixity::Infix(_, _)))),
            "level {level} has both a prefix and an infix operator"
        );

        if let Some(level_ops) = level_ops {
            parser = parser.op(level_ops);
        }
    }
    parser
}

/// The error type produced while consuming the parse tree.
pub(crate) type ParseResult<T> = std::result::Result<T, Error<Rule>>;
pub(crate) type ParseNode<'i> = merc_pest_consume::Node<'i, Rule, ()>;

merc_pest_consume::declare_parser!(parser = Mcrl2Parser, rule = Rule);

/// Consumes the pest parse tree into syntax tree nodes, split by grammar area into
/// `sortexpr`/`dataexpr`/`procexpr`/`actfrm`/`regfrm`/`statefrm`/`pbesexpr`/`presexpr`/`specs`,
/// each its own `#[merc_pest_consume::parser_methods]` impl block for `Mcrl2Parser`.
///
/// Private consume methods are only called from `match_nodes!` arms within their own file.
/// `pub(crate)` methods are called across files in this module.
#[merc_pest_consume::parser_methods]
impl Mcrl2Parser {
    pub(crate) fn Id(identifier: ParseNode) -> ParseResult<Spanned<String>> {
        Ok(respan(identifier.as_span().into(), identifier.as_str().to_string()))
    }

    pub(crate) fn IdAt(identifier: ParseNode) -> ParseResult<Spanned<String>> {
        Ok(respan(identifier.as_span().into(), identifier.as_str().to_string()))
    }

    pub(crate) fn IdList(identifiers: ParseNode) -> ParseResult<Vec<(String, Span)>> {
        Ok(identifiers
            .into_children()
            .map(|node| (node.as_str().to_string(), node.as_span().into()))
            .collect())
    }

    pub(crate) fn VarsDeclList(vars: ParseNode) -> ParseResult<Vec<IdDecl>> {
        match_nodes!(vars.into_children();
            [VarsDecl(decl)..] => {
                Ok(decl.flatten().collect())
            },
        )
    }

    fn VarsDecl(decl: ParseNode) -> ParseResult<Vec<IdDecl>> {
        let mut vars = Vec::new();

        match_nodes!(decl.into_children();
            [IdList(identifiers), SortExpr(sort)] => {
                for (id, span) in identifiers {
                    vars.push(IdDecl::new(id, sort.clone(), span));
                }
            },
        );

        Ok(vars)
    }

    pub(crate) fn DataExprList(expr: ParseNode) -> ParseResult<Vec<DataExpr>> {
        match_nodes!(expr.into_children();
            [DataExpr(expr)] => {
                Ok(vec![expr])
            },
            [DataExpr(expr)..] => {
                Ok(expr.collect())
            },
        )
    }
}
