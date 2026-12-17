use std::fmt;

use merc_aterm::ATerm;
use merc_aterm::ATermRead;
use merc_aterm::ATermStreamable;
use merc_aterm::ATermWrite;
use merc_utilities::MercError;

use crate::BasicSort;
use crate::DataEquation;
use crate::DataFunctionSymbol;
use crate::SortAlias;

/// The five sections of an mCRL2 data specification, holding the fully typed,
/// lowered terms. This is the binary serialization format also used by the
/// mCRL2 toolset.
///
/// A data specification can also contain the system defined constructors, mappings and equations of
/// the sorts that are used, see [Mcrl2DataSpecification::with_system_defined]. Writing a data
/// specification only stores its user defined part, since a reader generates the rest from it.
///
/// # Invariant
///
/// The user defined constructors, mappings and equations come before the system defined ones.
#[derive(Clone, Default)]
pub struct Mcrl2DataSpecification {
    pub(crate) sorts: Vec<BasicSort>,
    pub(crate) aliases: Vec<SortAlias>,
    pub(crate) constructors: Vec<DataFunctionSymbol>,
    pub(crate) mappings: Vec<DataFunctionSymbol>,
    pub(crate) equations: Vec<DataEquation>,
    pub(crate) user_defined: UserDefinedCounts,
}

/// How many elements of each list of a [Mcrl2DataSpecification] are user defined. Every sort and
/// alias is.
#[derive(Clone, Copy, Default)]
pub(crate) struct UserDefinedCounts {
    constructors: usize,
    mappings: usize,
    equations: usize,
}

impl Mcrl2DataSpecification {
    /// Builds a data specification from its type checking results. Every element counts as user
    /// defined.
    pub fn new(
        sorts: Vec<BasicSort>,
        aliases: Vec<SortAlias>,
        constructors: Vec<DataFunctionSymbol>,
        mappings: Vec<DataFunctionSymbol>,
        equations: Vec<DataEquation>,
    ) -> Self {
        let user_defined = UserDefinedCounts {
            constructors: constructors.len(),
            mappings: mappings.len(),
            equations: equations.len(),
        };
        Mcrl2DataSpecification {
            sorts,
            aliases,
            constructors,
            mappings,
            equations,
            user_defined,
        }
    }

    /// Adds system defined constructors, mappings and equations.
    ///
    /// # Postconditions
    ///
    /// [Mcrl2DataSpecification::user_defined] is unchanged.
    pub fn with_system_defined(
        mut self,
        constructors: Vec<DataFunctionSymbol>,
        mappings: Vec<DataFunctionSymbol>,
        equations: Vec<DataEquation>,
    ) -> Self {
        self.constructors.extend(constructors);
        self.mappings.extend(mappings);
        self.equations.extend(equations);
        self
    }

    /// Returns the user defined part, which is what a file stores.
    pub fn user_defined(&self) -> Self {
        Mcrl2DataSpecification {
            sorts: self.sorts.clone(),
            aliases: self.aliases.clone(),
            constructors: self.constructors[..self.user_defined.constructors].to_vec(),
            mappings: self.mappings[..self.user_defined.mappings].to_vec(),
            equations: self.equations[..self.user_defined.equations].to_vec(),
            user_defined: self.user_defined,
        }
    }

    /// Returns the user-declared sorts.
    pub fn sorts(&self) -> &[BasicSort] {
        &self.sorts
    }

    /// Returns the sort aliases.
    pub fn aliases(&self) -> &[SortAlias] {
        &self.aliases
    }

    /// Returns the constructor functions, with the user defined ones first.
    pub fn constructors(&self) -> &[DataFunctionSymbol] {
        &self.constructors
    }

    /// Returns the (non-constructor) mapping functions, with the user defined ones first.
    pub fn mappings(&self) -> &[DataFunctionSymbol] {
        &self.mappings
    }

    /// Returns the equations, with the user defined ones first.
    pub fn equations(&self) -> &[DataEquation] {
        &self.equations
    }
}

/// Only the user defined part is written, so everything that is read is user defined.
impl ATermStreamable for Mcrl2DataSpecification {
    fn write<W: ATermWrite>(&self, writer: &mut W) -> Result<(), MercError> {
        let user_defined = self.user_defined();
        writer.write_aterm_iter(user_defined.sorts.iter().cloned().map(ATerm::from))?;
        writer.write_aterm_iter(user_defined.aliases.iter().cloned().map(ATerm::from))?;
        writer.write_aterm_iter(user_defined.constructors.iter().cloned().map(ATerm::from))?;
        writer.write_aterm_iter(user_defined.mappings.iter().cloned().map(ATerm::from))?;
        writer.write_aterm_iter(user_defined.equations.iter().cloned().map(ATerm::from))?;
        Ok(())
    }

    fn read<R: ATermRead>(reader: &mut R) -> Result<Self, MercError>
    where
        Self: Sized,
    {
        let sorts = reader
            .read_aterm_iter()?
            .map(|t| t.map(BasicSort::from))
            .collect::<Result<Vec<_>, _>>()?;
        let aliases = reader
            .read_aterm_iter()?
            .map(|t| t.map(SortAlias::from))
            .collect::<Result<Vec<_>, _>>()?;
        let constructors = reader
            .read_aterm_iter()?
            .map(|t| t.map(DataFunctionSymbol::from))
            .collect::<Result<Vec<_>, _>>()?;
        let mappings = reader
            .read_aterm_iter()?
            .map(|t| t.map(DataFunctionSymbol::from))
            .collect::<Result<Vec<_>, _>>()?;
        let equations = reader
            .read_aterm_iter()?
            .map(|t| t.map(DataEquation::from))
            .collect::<Result<Vec<_>, _>>()?;

        Ok(Mcrl2DataSpecification::new(
            sorts,
            aliases,
            constructors,
            mappings,
            equations,
        ))
    }
}

/// Prints the lowered terms of every section, including the system defined part. The `merc_lowering` crate displays a data
/// specification as specification text instead.
impl fmt::Debug for Mcrl2DataSpecification {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.sorts().is_empty() {
            writeln!(f, "sort")?;
            for sort in self.sorts() {
                writeln!(f, "    {sort};")?;
            }
            writeln!(f)?;
        }

        if !self.aliases().is_empty() {
            writeln!(f, "sort")?;
            for alias in self.aliases() {
                writeln!(f, "    {alias};")?;
            }
            writeln!(f)?;
        }

        if !self.constructors().is_empty() {
            writeln!(f, "cons")?;
            for cons in self.constructors() {
                writeln!(f, "    {}: {};", cons.name(), cons.sort())?;
            }
            writeln!(f)?;
        }

        if !self.mappings().is_empty() {
            writeln!(f, "map")?;
            for map in self.mappings() {
                writeln!(f, "    {}: {};", map.name(), map.sort())?;
            }

            writeln!(f)?;
        }

        if !self.equations().is_empty() {
            writeln!(f, "eqn")?;
            for eqn in self.equations() {
                let variables = eqn.variables();
                if !variables.is_empty() {
                    let vars = variables
                        .iter()
                        .map(|v| format!("{}: {}", v.name(), v.sort()))
                        .collect::<Vec<_>>()
                        .join(", ");
                    writeln!(f, "    % var {vars}")?;
                }

                writeln!(f, "    {eqn};")?;
            }
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use merc_aterm::ATermStreamable;
    use merc_aterm::ATermWrite;
    use merc_aterm::BinaryATermReader;
    use merc_aterm::BinaryATermWriter;

    use super::Mcrl2DataSpecification;
    use crate::BasicSort;
    use crate::DataEquation;
    use crate::DataFunctionSymbol;
    use crate::DataVariable;
    use crate::SortAlias;
    use crate::SortExpression;

    #[test]
    fn test_mcrl2_data_specification_roundtrip() {
        let nat = SortExpression::nat();
        let x = DataVariable::with_sort("x", nat.copy());

        // Populate every section, including an empty one, to exercise the length-prefixed framing.
        let spec = Mcrl2DataSpecification::new(
            vec![BasicSort::new("D")],
            Vec::new(),
            vec![
                DataFunctionSymbol::with_sort("c", nat.copy()),
                DataFunctionSymbol::with_sort("d", nat.copy()),
            ],
            vec![DataFunctionSymbol::with_sort("f", nat.copy())],
            vec![DataEquation::new(
                std::slice::from_ref(&x),
                None,
                x.clone().into(),
                x.clone().into(),
            )],
        );

        assert_round_trips(&spec);
    }

    #[test]
    fn test_mcrl2_data_specification_alias_roundtrip() {
        let spec = Mcrl2DataSpecification::new(
            Vec::new(),
            vec![SortAlias::new(BasicSort::new("D"), SortExpression::nat())],
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );

        assert_round_trips(&spec);
    }

    #[test]
    fn test_mcrl2_data_specification_empty_roundtrip() {
        assert_round_trips(&Mcrl2DataSpecification::default());
    }

    #[test]
    fn test_mcrl2_data_specification_stores_the_user_defined_part() {
        let nat = SortExpression::nat();
        let symbol = |name: &str| DataFunctionSymbol::with_sort(name, nat.copy());
        let equation = |name: &str| DataEquation::new(&[], None, symbol(name).into(), symbol("c").into());
        let user = Mcrl2DataSpecification::new(
            vec![BasicSort::new("D")],
            vec![SortAlias::new(BasicSort::new("E"), nat.clone())],
            vec![symbol("c")],
            vec![symbol("f")],
            vec![equation("f")],
        );
        let complete = user.clone().with_system_defined(
            vec![symbol("@c")],
            vec![symbol("@f"), symbol("@g")],
            vec![equation("@f")],
        );

        assert_eq!(complete.constructors, [symbol("c"), symbol("@c")]);
        assert_eq!(complete.mappings, [symbol("f"), symbol("@f"), symbol("@g")]);
        assert_eq!(complete.equations, [equation("f"), equation("@f")]);
        assert_equal(&complete.user_defined(), &user);
        assert_equal(&write_and_read(&complete), &user);
    }

    /// Asserts that `spec` is the same after writing it to a binary aterm stream and reading it back.
    fn assert_round_trips(spec: &Mcrl2DataSpecification) {
        assert_equal(&write_and_read(spec), spec);
    }

    fn write_and_read(spec: &Mcrl2DataSpecification) -> Mcrl2DataSpecification {
        let mut stream: Vec<u8> = Vec::new();
        let mut writer = BinaryATermWriter::new(&mut stream).unwrap();
        spec.write(&mut writer).unwrap();
        ATermWrite::flush(&mut writer).unwrap();
        drop(writer); // Release the mutable borrow on the stream.

        let mut reader = BinaryATermReader::new(&stream[..]).unwrap();
        Mcrl2DataSpecification::read(&mut reader).unwrap()
    }

    fn assert_equal(left: &Mcrl2DataSpecification, right: &Mcrl2DataSpecification) {
        assert_eq!(left.sorts, right.sorts);
        assert_eq!(left.aliases, right.aliases);
        assert_eq!(left.constructors, right.constructors);
        assert_eq!(left.mappings, right.mappings);
        assert_eq!(left.equations, right.equations);
    }
}
