use std::fmt;
use std::ops::Deref;

use delegate::delegate;

use merc_aterm::ATerm;
use merc_aterm::ATermArgs;
use merc_aterm::ATermIndex;
use merc_aterm::ATermList;
use merc_aterm::ATermRef;
use merc_aterm::ATermString;
use merc_aterm::Markable;
use merc_aterm::Symb;
use merc_aterm::Symbol;
use merc_aterm::SymbolRef;
use merc_aterm::Term;
use merc_aterm::TermIterator;
use merc_aterm::Transmutable;
use merc_aterm::storage::Marker;
use merc_macros::merc_derive_terms;
use merc_macros::merc_ignore;
use merc_macros::merc_term;

use crate::DATA_SYMBOLS;
use crate::is_basic_sort;
use crate::is_container_sort;
use crate::is_function_sort;
use crate::is_no_value;
use crate::is_sort_alias;
use crate::is_sort_expression;
use crate::is_structured_sort;

/// A constructor `name(p: S, ...)?recogniser` of a [StructuredSort].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructuredConstructor {
    pub name: String,
    /// The arguments: the name of the projection, if any, and the sort.
    pub arguments: Vec<(Option<String>, SortExpression)>,
    pub recogniser: Option<String>,
}

/// This module is only used internally to run the proc macro.
#[merc_derive_terms]
mod inner {
    use super::*;

    #[merc_term(is_sort_expression)]
    pub struct SortExpression {
        term: ATerm,
    }

    impl SortExpression {
        /// Returns the name of the sort.
        pub fn name(&self) -> &str {
            self.term.arg(0).get_head_symbol().name()
        }

        /// Creates a basic sort with the unknown value.
        pub fn unknown_sort() -> SortExpression {
            DATA_SYMBOLS.with_borrow(|ds| SortExpression {
                term: ATerm::with_args(ds.basic_sort_symbol.deref(), &[ATermString::new("@no_value@")]).protect(),
            })
        }
    }

    impl fmt::Display for SortExpression {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            // `name()` only makes sense for a basic sort: it reads `arg(0)` as
            // an identifier, which for a `SortArrow`/`SortCons` term is really
            // the domain list/container-kind tag, not a name.
            if is_basic_sort(&self.term) {
                write!(f, "{}", self.name())
            } else if is_function_sort(&self.term) {
                write!(f, "{}", SortArrowRef::from(self.term.copy()))
            } else if is_container_sort(&self.term) {
                write!(f, "{}", SortConsRef::from(self.term.copy()))
            } else {
                write!(f, "{}", self.term)
            }
        }
    }

    #[merc_term(is_basic_sort)]
    pub struct BasicSort {
        term: ATerm,
    }

    impl BasicSort {
        /// Creates a basic sort with the given name (`Bool`, `Pos`, `Nat`, `Int`,
        /// `Real`, or a declared sort's name).
        #[merc_ignore]
        pub fn new<N: Into<ATermString>>(name: N) -> BasicSort {
            DATA_SYMBOLS.with_borrow(|ds| BasicSort {
                term: ATerm::with_args(ds.basic_sort_symbol.deref(), &[name.into()]).protect(),
            })
        }

        /// Returns the name of the sort.
        pub fn name(&self) -> &str {
            self.term.arg(0).get_head_symbol().name()
        }
    }

    impl fmt::Display for BasicSort {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "{}", self.name())
        }
    }

    /// A function sort `domain_0 # ... # domain_n -> codomain` (mCRL2's `SortArrow`).
    #[merc_term(is_function_sort)]
    pub struct SortArrow {
        term: ATerm,
    }

    impl SortArrow {
        /// Builds the function sort `domain -> codomain`, `domain` a proper
        /// aterm list).
        #[merc_ignore]
        pub fn new(domain: &[SortExpression], codomain: &SortExpression) -> SortArrow {
            DATA_SYMBOLS.with_borrow(|ds| {
                let domain_list: ATermList<SortExpression> = ATermList::from_double_iter(domain.iter().cloned());
                let args: [ATerm; 2] = [domain_list.into(), codomain.clone().into()];
                SortArrow {
                    term: ATerm::with_args(ds.function_sort_symbol.deref(), &args).protect(),
                }
            })
        }

        /// Builds the function sort `domain -> codomain` from an iterator over the domain sorts.
        #[merc_ignore]
        pub fn with_iter<I>(domain: I, codomain: &SortExpression) -> SortArrow
        where
            I: IntoIterator<Item = SortExpression>,
        {
            // A list is built from its last element, so a forward iterator is buffered first.
            let domain: Vec<SortExpression> = domain.into_iter().collect();
            SortArrow::new(&domain, codomain)
        }

        /// Returns the domain sorts, in declaration order.
        pub fn domain(&self) -> ATermList<SortExpression> {
            self.term.arg(0).into()
        }

        /// Returns the codomain (result) sort.
        pub fn codomain(&self) -> SortExpressionRef<'_> {
            self.term.arg(1).into()
        }
    }

    impl fmt::Display for SortArrow {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "{} -> {}", self.domain(), self.codomain())
        }
    }

    /// The kind of a container sort, the first argument of a `SortCons` rather
    /// than encoded in its symbol name.
    #[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
    pub enum ContainerSortKind {
        List,
        Set,
        Bag,
        FSet,
        FBag,
    }

    #[merc_ignore]
    impl fmt::Display for ContainerSortKind {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str(match self {
                ContainerSortKind::List => "List",
                ContainerSortKind::Set => "Set",
                ContainerSortKind::Bag => "Bag",
                ContainerSortKind::FSet => "FSet",
                ContainerSortKind::FBag => "FBag",
            })
        }
    }

    #[merc_ignore]
    impl ContainerSortKind {
        fn to_term(self) -> ATerm {
            DATA_SYMBOLS.with_borrow(|ds| {
                let symbol = match self {
                    ContainerSortKind::List => ds.list_container_symbol.deref(),
                    ContainerSortKind::Set => ds.set_container_symbol.deref(),
                    ContainerSortKind::Bag => ds.bag_container_symbol.deref(),
                    ContainerSortKind::FSet => ds.fset_container_symbol.deref(),
                    ContainerSortKind::FBag => ds.fbag_container_symbol.deref(),
                };
                ATerm::constant(symbol)
            })
        }

        /// The inverse of [`Self::to_term`]: reads the kind back from the
        /// leaf term stored as a `SortCons`'s first argument.
        fn from_term<'a, 'b, T: Term<'a, 'b>>(term: &'b T) -> ContainerSortKind {
            DATA_SYMBOLS.with_borrow(|ds| {
                let symbol = term.get_head_symbol();
                if symbol == ds.list_container_symbol.copy() {
                    ContainerSortKind::List
                } else if symbol == ds.set_container_symbol.copy() {
                    ContainerSortKind::Set
                } else if symbol == ds.bag_container_symbol.copy() {
                    ContainerSortKind::Bag
                } else if symbol == ds.fset_container_symbol.copy() {
                    ContainerSortKind::FSet
                } else if symbol == ds.fbag_container_symbol.copy() {
                    ContainerSortKind::FBag
                } else {
                    unreachable!("not a container-kind term")
                }
            })
        }
    }

    /// A container sort `kind(element)`, e.g. `List(Nat)`.
    #[merc_term(is_container_sort)]
    pub struct SortCons {
        term: ATerm,
    }

    impl SortCons {
        #[merc_ignore]
        pub fn new(kind: ContainerSortKind, element: SortExpression) -> SortCons {
            DATA_SYMBOLS.with_borrow(|ds| {
                let args: [ATerm; 2] = [kind.to_term(), element.into()];
                SortCons {
                    term: ATerm::with_args(ds.container_sort_symbol.deref(), &args).protect(),
                }
            })
        }

        /// Returns the sort of the container's elements.
        pub fn element_sort(&self) -> SortExpressionRef<'_> {
            self.term.arg(1).into()
        }

        /// Returns the kind of container (`List`, `Set`, `Bag`, `FSet`, `FBag`).
        pub fn kind(&self) -> ContainerSortKind {
            ContainerSortKind::from_term(&self.term.arg(0))
        }
    }

    impl fmt::Display for SortCons {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "{}({})", self.kind(), self.element_sort())
        }
    }

    /// A structured sort `struct c1(p: S)?r | c2`, which is only used as the reference of a
    /// [SortAlias]. Everywhere else the sort is its name.
    #[merc_term(is_structured_sort)]
    pub struct StructuredSort {
        term: ATerm,
    }

    impl StructuredSort {
        /// Builds the structured sort with the given constructors, in the form in which mCRL2 stores
        /// one that it has parsed: `SortStruct([StructCons(c, [StructProj(p, S), ...], r), ...])`,
        /// with the empty identifier for a projection or recogniser that has no name.
        #[merc_ignore]
        pub fn new(constructors: &[StructuredConstructor]) -> StructuredSort {
            let name = |name: Option<&str>| -> ATerm { ATermString::new(name.unwrap_or_default()).into() };
            let list = |terms: Vec<ATerm>| -> ATerm { ATermList::from_double_iter(terms.into_iter()).into() };

            let constructors = constructors
                .iter()
                .map(|constructor| {
                    let arguments = constructor
                        .arguments
                        .iter()
                        .map(|(projection, sort)| {
                            let args = [name(projection.as_deref()), sort.clone().into()];
                            ATerm::with_args(&Symbol::new("StructProj", 2), &args).protect()
                        })
                        .collect();
                    let args = [
                        name(Some(&constructor.name)),
                        list(arguments),
                        name(constructor.recogniser.as_deref()),
                    ];
                    ATerm::with_args(&Symbol::new("StructCons", 3), &args).protect()
                })
                .collect();
            DATA_SYMBOLS.with_borrow(|ds| StructuredSort {
                term: ATerm::with_args(ds.structured_sort_symbol.deref(), &[list(constructors)]).protect(),
            })
        }

        /// Returns the constructors, in declaration order. It is the inverse of [StructuredSort::new], and also
        /// reads a sort in which `@no_value@` marks a projection or recogniser that has no name.
        pub fn constructors(&self) -> Vec<StructuredConstructor> {
            let name = |term: ATermRef<'_>| -> Option<String> {
                let symbol = term.get_head_symbol();
                (!symbol.name().is_empty() && !is_no_value(&term)).then(|| symbol.name().to_string())
            };

            ATermList::<ATerm>::from(self.term.arg(0).protect())
                .iter()
                .map(|constructor| StructuredConstructor {
                    name: name(constructor.arg(0)).expect("a constructor has a name"),
                    arguments: ATermList::<ATerm>::from(constructor.arg(1).protect())
                        .iter()
                        .map(|projection| (name(projection.arg(0)), projection.arg(1).protect().into()))
                        .collect(),
                    recogniser: name(constructor.arg(2)),
                })
                .collect()
        }

        /// Returns the names that the sort declares: its constructors, projections and recognisers.
        pub fn identifiers(&self) -> Vec<String> {
            self.constructors()
                .into_iter()
                .flat_map(|constructor| {
                    let projections = constructor.arguments.into_iter().filter_map(|(name, _)| name);
                    std::iter::once(constructor.name)
                        .chain(projections)
                        .chain(constructor.recogniser)
                })
                .collect()
        }
    }

    /// A sort alias `name = reference` (mCRL2's `SortRef`), e.g. `sort D = List(Nat);`.
    #[merc_term(is_sort_alias)]
    pub struct SortAlias {
        term: ATerm,
    }

    impl SortAlias {
        /// Builds the alias `name = reference`.
        #[merc_ignore]
        pub fn new(name: BasicSort, reference: SortExpression) -> SortAlias {
            DATA_SYMBOLS.with_borrow(|ds| {
                let args: [ATerm; 2] = [name.into(), reference.into()];
                SortAlias {
                    term: ATerm::with_args(ds.sort_alias_symbol.deref(), &args).protect(),
                }
            })
        }

        /// Returns the name being aliased.
        pub fn name(&self) -> BasicSortRef<'_> {
            self.term.arg(0).into()
        }

        /// Returns the sort the name refers to.
        pub fn reference(&self) -> SortExpressionRef<'_> {
            self.term.arg(1).into()
        }

        /// Returns the structured sort the name refers to, or `None` when it refers to another sort.
        pub fn structured_sort(&self) -> Option<StructuredSort> {
            let reference = self.term.arg(1);
            is_structured_sort(&reference).then(|| reference.protect().into())
        }
    }

    impl fmt::Display for SortAlias {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "{} = {}", self.name(), self.reference())
        }
    }

    #[merc_ignore]
    impl From<BasicSort> for SortExpression {
        fn from(value: BasicSort) -> Self {
            value.term.into()
        }
    }

    #[merc_ignore]
    impl From<SortArrow> for SortExpression {
        fn from(value: SortArrow) -> Self {
            value.term.into()
        }
    }

    #[merc_ignore]
    impl From<StructuredSort> for SortExpression {
        fn from(value: StructuredSort) -> Self {
            value.term.into()
        }
    }

    #[merc_ignore]
    impl From<SortCons> for SortExpression {
        fn from(value: SortCons) -> Self {
            value.term.into()
        }
    }

    /// The `value` must satisfy [is_function_sort].
    #[merc_ignore]
    impl From<SortExpression> for SortArrow {
        fn from(value: SortExpression) -> Self {
            value.term.into()
        }
    }

    /// The `value` must satisfy [is_structured_sort].
    #[merc_ignore]
    impl From<SortExpression> for StructuredSort {
        fn from(value: SortExpression) -> Self {
            value.term.into()
        }
    }

    /// The `value` must satisfy [is_container_sort].
    #[merc_ignore]
    impl From<SortExpression> for SortCons {
        fn from(value: SortExpression) -> Self {
            value.term.into()
        }
    }
}

pub use inner::BasicSort;
pub use inner::BasicSortRef;
pub use inner::ContainerSortKind;
pub use inner::SortAlias;
pub use inner::SortArrow;
pub use inner::SortArrowRef;
pub use inner::SortCons;
pub use inner::SortConsRef;
pub use inner::SortExpression;
pub use inner::SortExpressionRef;
pub use inner::StructuredSort;
pub use inner::StructuredSortRef;

#[cfg(test)]
mod tests {
    use super::BasicSort;
    use super::ContainerSortKind;
    use super::SortAlias;
    use super::SortArrow;
    use super::SortCons;
    use super::SortExpression;
    use super::StructuredConstructor;
    use super::StructuredSort;
    use super::is_container_sort;
    use super::is_function_sort;
    use super::is_sort_expression;
    use crate::is_basic_sort;
    use crate::is_sort_alias;

    fn basic(name: &str) -> SortExpression {
        BasicSort::new(name).into()
    }

    #[test]
    fn test_unknown_sort() {
        let sort = SortExpression::unknown_sort();
        assert_eq!(sort.name(), "@no_value@");
        assert_eq!(format!("{sort}"), "@no_value@");
        assert!(is_sort_expression(&sort));
    }

    #[test]
    fn test_sort_arrow() {
        let domain = [basic("Nat"), basic("Bool")];
        let arrow = SortArrow::new(&domain, &basic("Bool"));

        assert!(is_function_sort(&arrow));
        assert!(!is_basic_sort(&arrow));
        assert_eq!(arrow.domain().to_vec(), domain);
        assert_eq!(arrow.codomain().protect(), basic("Bool"));

        let sort: SortExpression = arrow.into();
        assert!(is_sort_expression(&sort));
    }

    #[test]
    fn test_sort_cons() {
        let list_nat = SortCons::new(ContainerSortKind::List, basic("Nat"));

        assert!(is_container_sort(&list_nat));
        assert_eq!(list_nat.element_sort().protect(), basic("Nat"));
        assert_eq!(list_nat.kind(), ContainerSortKind::List);
        assert_eq!(format!("{list_nat}"), "List(Nat)");

        let sort: SortExpression = list_nat.into();
        assert!(is_sort_expression(&sort));
    }

    #[test]
    fn test_sort_cons_kind_round_trips_for_every_variant() {
        for (kind, keyword) in [
            (ContainerSortKind::List, "List"),
            (ContainerSortKind::Set, "Set"),
            (ContainerSortKind::Bag, "Bag"),
            (ContainerSortKind::FSet, "FSet"),
            (ContainerSortKind::FBag, "FBag"),
        ] {
            let cons = SortCons::new(kind, basic("Nat"));
            assert_eq!(cons.kind(), kind);
            assert_eq!(format!("{cons}"), format!("{keyword}(Nat)"));
        }
    }

    #[test]
    fn test_sort_alias() {
        let alias = SortAlias::new(BasicSort::new("D"), basic("Nat"));

        assert!(is_sort_alias(&alias));
        assert_eq!(alias.name().protect(), BasicSort::new("D"));
        assert_eq!(alias.reference().protect(), basic("Nat"));
        assert_eq!(format!("{alias}"), "D = Nat");
        assert_eq!(alias.structured_sort(), None);
    }

    /// `struct c(p: Nat, Bool)?is_c | d`, in which some of the names are absent.
    #[test]
    fn test_structured_sort_has_the_constructors_it_was_built_from() {
        let constructors = [
            StructuredConstructor {
                name: "c".to_string(),
                arguments: vec![(Some("p".to_string()), basic("Nat")), (None, basic("Bool"))],
                recogniser: Some("is_c".to_string()),
            },
            StructuredConstructor {
                name: "d".to_string(),
                arguments: Vec::new(),
                recogniser: None,
            },
        ];
        let sort = StructuredSort::new(&constructors);

        assert_eq!(sort.constructors(), constructors);
        assert_eq!(sort.identifiers(), ["c", "p", "is_c", "d"]);
        let alias = SortAlias::new(BasicSort::new("D"), sort.clone().into());
        assert_eq!(alias.structured_sort(), Some(sort));
    }
}
