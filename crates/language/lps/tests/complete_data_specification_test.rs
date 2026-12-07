//! Properties of [complete_data_specification], applied after [normalise_sorts] as
//! [TransformedLps::new] does: the user defined part of the file is kept unchanged and never type
//! checked, the system defined part covers every sort that occurs in the LPS, and every function
//! symbol that occurs in the LPS is declared with exactly the term that occurs.
//!
//! The oracle property runs on every `.lps` in `MERC_LPS_ORACLE_DIR`, and is skipped when it is not
//! set. It leaves out the standard operators `==`, `!=`, `if`, `<`, `<=`, `>` and `>=`: merc
//! generates their equations for every sort but, unlike mCRL2, no declaration, since the rewriter
//! needs only the equations.

use std::collections::HashSet;
use std::fs::File;

use merc_aterm::ATerm;
use merc_aterm::ATermList;
use merc_aterm::ATermString;
use merc_aterm::Symb;
use merc_aterm::Symbol;
use merc_aterm::Term;
use merc_data::BasicSort;
use merc_data::ContainerSortKind;
use merc_data::DataFunctionSymbol;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_data::SortAlias;
use merc_data::SortArrow;
use merc_data::SortCons;
use merc_data::SortExpression;
use merc_data::is_data_function_symbol;
use merc_data::no_value;
use merc_lps::LinearProcessSpecification;
use merc_lps::read_lps;
use merc_lps::transformations::complete_data_specification;
use merc_lps::transformations::normalise_sorts;

/// The operators that mCRL2 declares for every sort, and merc does not.
const STANDARD_OPERATORS: [&str; 7] = ["==", "!=", "if", "<", "<=", ">", ">="];

/// An LPS without summands, with the given data specification and process parameters.
fn lps(data_specification: Mcrl2DataSpecification, parameters: Vec<DataVariable>) -> LinearProcessSpecification {
    LinearProcessSpecification {
        data_specification,
        action_labels: Vec::new(),
        global_variables: Vec::new(),
        process_parameters: parameters,
        action_summands: Vec::new(),
        deadlock_summands: Vec::new(),
        initial_state: Vec::new(),
    }
}

fn basic(name: &str) -> SortExpression {
    BasicSort::new(name).into()
}

fn list(element: SortExpression) -> SortExpression {
    SortCons::new(ContainerSortKind::List, element).into()
}

fn arrow(domain: &[SortExpression], codomain: SortExpression) -> SortExpression {
    SortArrow::new(domain, &codomain).into()
}

/// The structured sort `struct c(p: s, ...)?r | ...` in the form in which mCRL2 stores it:
/// `SortStruct([StructCons(c, [StructProj(p, s), ...], r), ...])`.
/// A constructor of a structured sort: its name, its projections with their sorts, and its
/// recogniser.
type StructConstructor<'a> = (&'a str, &'a [(&'a str, SortExpression)], Option<&'a str>);

fn structured(constructors: &[StructConstructor]) -> SortExpression {
    let name = |name: Option<&str>| -> ATerm { name.map_or_else(no_value, ATermString::new).into() };
    let list = |terms: Vec<ATerm>| -> ATerm {
        terms
            .into_iter()
            .rev()
            .fold(ATermList::<ATerm>::empty(), |list, term| list.cons(term))
            .into()
    };

    let constructors = constructors
        .iter()
        .map(|(constructor, projections, recogniser)| {
            let projections = projections
                .iter()
                .map(|(projection, sort)| {
                    ATerm::with_args(
                        &Symbol::new("StructProj", 2),
                        &[name(Some(projection)), sort.clone().into()],
                    )
                    .protect()
                })
                .collect();
            ATerm::with_args(
                &Symbol::new("StructCons", 3),
                &[name(Some(constructor)), list(projections), name(*recogniser)],
            )
            .protect()
        })
        .collect();
    SortExpression::from(ATerm::with_args(&Symbol::new("SortStruct", 1), &[list(constructors)]).protect())
}

/// Every function symbol that occurs in `terms`.
fn function_symbols(terms: impl IntoIterator<Item = ATerm>) -> HashSet<ATerm> {
    let mut visited = HashSet::new();
    let mut symbols = HashSet::new();
    let mut stack: Vec<ATerm> = terms.into_iter().collect();
    while let Some(term) = stack.pop() {
        if !visited.insert(term.clone()) {
            continue;
        }
        if is_data_function_symbol(&term) {
            symbols.insert(term);
        } else {
            stack.extend(term.arguments().map(|argument| argument.protect()));
        }
    }
    symbols
}

/// The top level terms of the process part of `lps` and of its user defined equations.
fn terms(lps: &LinearProcessSpecification) -> Vec<ATerm> {
    let mut terms: Vec<ATerm> = lps
        .data_specification
        .equations()
        .iter()
        .cloned()
        .map(ATerm::from)
        .collect();
    terms.extend(lps.initial_state.iter().cloned().map(ATerm::from));
    for summand in &lps.action_summands {
        terms.push(summand.condition.clone().into());
        terms.extend(summand.next_state.iter().flatten().cloned().map(ATerm::from));
        terms.extend(summand.action.time.iter().cloned().map(ATerm::from));
        for action in &summand.action.actions {
            terms.extend(action.arguments.iter().cloned().map(ATerm::from));
        }
    }
    for summand in &lps.deadlock_summands {
        terms.push(summand.condition.clone().into());
        terms.extend(summand.time.iter().cloned().map(ATerm::from));
    }
    terms
}

/// The names of the declared constructors and mappings of `data`, with their sorts.
fn declarations(data: &Mcrl2DataSpecification) -> HashSet<ATerm> {
    data.constructors()
        .iter()
        .chain(data.mappings())
        .cloned()
        .map(ATerm::from)
        .collect()
}

fn declares(data: &Mcrl2DataSpecification, name: &str, sort: SortExpression) -> bool {
    declarations(data).contains(&DataFunctionSymbol::with_sort(name, sort.copy()).into())
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_container_alias_and_alias_chain_are_completed_for_their_normal_form() {
    // sort A = B; B = Nat; C = List(A); map f: C -> Bool; proc P(x: C)
    let f = DataFunctionSymbol::with_sort("f", arrow(&[basic("C")], basic("Bool")).copy());
    let data = Mcrl2DataSpecification::new(
        Vec::new(),
        vec![
            SortAlias::new(BasicSort::new("A"), basic("B")),
            SortAlias::new(BasicSort::new("B"), basic("Nat")),
            SortAlias::new(BasicSort::new("C"), list(basic("A"))),
        ],
        Vec::new(),
        vec![f],
        Vec::new(),
    );
    let lps = normalise_sorts(&lps(data, vec![DataVariable::with_sort("x", basic("C").copy())]));
    let completed = complete_data_specification(&lps).expect("an alias of a container sort can be completed");

    let list_nat = list(basic("Nat"));
    assert!(declares(
        &completed,
        "f",
        arrow(std::slice::from_ref(&list_nat), basic("Bool"))
    ));
    assert!(declares(
        &completed,
        "|>",
        arrow(&[basic("Nat"), list_nat.clone()], list_nat.clone())
    ));
    assert!(
        !declarations(&completed)
            .iter()
            .any(|symbol| symbol.to_string().contains("SortId(\"C\")")),
        "no system defined symbol mentions the alias name"
    );
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_structured_aliases_get_their_constructors_recognisers_and_projections() {
    // sort S = struct s1 | s2?is_s2; Tree = struct leaf?is_leaf | node(left: Tree, right: Tree);
    // proc P(x: Tree, y: S)
    let tree = basic("Tree");
    let data = Mcrl2DataSpecification::new(
        Vec::new(),
        vec![
            SortAlias::new(
                BasicSort::new("S"),
                structured(&[("s1", &[], None), ("s2", &[], Some("is_s2"))]),
            ),
            SortAlias::new(
                BasicSort::new("Tree"),
                structured(&[
                    ("leaf", &[], Some("is_leaf")),
                    ("node", &[("left", tree.clone()), ("right", tree.clone())], None),
                ]),
            ),
        ],
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let lps = normalise_sorts(&lps(
        data,
        vec![
            DataVariable::with_sort("x", tree.copy()),
            DataVariable::with_sort("y", basic("S").copy()),
        ],
    ));
    let completed = complete_data_specification(&lps).expect("structured aliases can be completed");

    assert!(declares(&completed, "s1", basic("S")));
    assert!(declares(&completed, "is_s2", arrow(&[basic("S")], basic("Bool"))));
    assert!(declares(&completed, "leaf", tree.clone()));
    assert!(declares(
        &completed,
        "node",
        arrow(&[tree.clone(), tree.clone()], tree.clone())
    ));
    assert!(declares(
        &completed,
        "is_leaf",
        arrow(std::slice::from_ref(&tree), basic("Bool"))
    ));
    assert!(declares(
        &completed,
        "left",
        arrow(std::slice::from_ref(&tree), tree.clone())
    ));
    assert!(
        !completed.equations().is_empty(),
        "the equations of the structured sorts are generated"
    );
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_user_defined_part_is_kept_and_not_type_checked() {
    // A user mapping of the system sort `@word`, which the type checker would reject as a user
    // declaration, and a constructor that is also system defined.
    let word = DataFunctionSymbol::with_sort("@one_word", basic("@word").copy());
    let truth = DataFunctionSymbol::with_sort("true", basic("Bool").copy());
    let data = Mcrl2DataSpecification::new(
        Vec::new(),
        Vec::new(),
        vec![truth.clone()],
        vec![word.clone()],
        Vec::new(),
    );
    let lps = normalise_sorts(&lps(data, vec![DataVariable::with_sort("x", basic("Bool").copy())]));
    let completed = complete_data_specification(&lps).expect("the user defined part is never rejected");

    assert_eq!(completed.mappings()[0], word, "the user defined mappings come first");
    assert_eq!(
        completed
            .constructors()
            .iter()
            .filter(|symbol| **symbol == truth)
            .count(),
        1,
        "a constructor that is user and system defined occurs once"
    );
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_undeclared_sort_cannot_be_completed() {
    let lps = normalise_sorts(&lps(
        Mcrl2DataSpecification::default(),
        vec![DataVariable::with_sort("x", basic("Undeclared").copy())],
    ));
    assert!(complete_data_specification(&lps).is_err());
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_mcrl2_every_occurring_function_symbol_is_declared() {
    let Some(directory) = std::env::var_os("MERC_LPS_ORACLE_DIR") else {
        println!("Skipping test: MERC_LPS_ORACLE_DIR not set");
        return;
    };

    let mut paths: Vec<_> = std::fs::read_dir(directory)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "lps"))
        .collect();
    paths.sort();

    let mut failures = Vec::new();
    for path in paths {
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        let lps = match read_lps(File::open(&path).unwrap()) {
            Ok(lps) => normalise_sorts(&lps),
            Err(error) => {
                println!("{name}: skipped, cannot be read: {error}");
                continue;
            }
        };
        let completed = match complete_data_specification(&lps) {
            Ok(completed) => completed,
            Err(error) => {
                failures.push(format!("{name}: cannot be completed: {error}"));
                continue;
            }
        };

        let declared = declarations(&completed);
        let mut missing: Vec<String> = function_symbols(terms(&lps))
            .into_iter()
            .filter(|symbol| !declared.contains(symbol))
            .filter(|symbol| !STANDARD_OPERATORS.contains(&symbol.arg(0).get_head_symbol().name()))
            .map(|symbol| DataFunctionSymbol::from(symbol).to_string())
            .collect();
        missing.sort();
        println!("{name}: {} undeclared", missing.len());
        if !missing.is_empty() {
            failures.push(format!("{name}: {}", missing.join(", ")));
        }
    }

    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
