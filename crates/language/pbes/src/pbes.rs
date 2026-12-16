use std::collections::HashSet;
use std::fmt;
use std::ops::ControlFlow;

use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_utilities::MercError;
use merc_utilities::TermTraverse;

use crate::FixpointSymbol;
use crate::PbesExpression;
use crate::PbesKind;
use crate::PropositionalVariable;
use crate::PropositionalVariableInstantiation;
use crate::fmt_variables;

/// An equation `σ X(d: D) = φ`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PbesEquation {
    pub symbol: FixpointSymbol,
    pub variable: PropositionalVariable,
    pub formula: PbesExpression,
}

/// A parameterised boolean equation system, whose data is typed and lowered into the terms that a
/// rewriter is built from.
#[derive(Clone)]
pub struct Pbes {
    pub data_specification: Mcrl2DataSpecification,
    /// Variables that may occur free in the equations, standing for arbitrary values.
    pub global_variables: Vec<DataVariable>,
    pub equations: Vec<PbesEquation>,
    pub initial_state: PropositionalVariableInstantiation,
}

impl PbesEquation {
    pub fn new(symbol: FixpointSymbol, variable: PropositionalVariable, formula: PbesExpression) -> Self {
        PbesEquation {
            symbol,
            variable,
            formula,
        }
    }
}

impl Pbes {
    /// Returns the data specification of this PBES extended with the system defined part, from
    /// which a rewriter can be built. This is [merc_lowering::complete_data_specification] with the
    /// data expressions of the equations, the global variables and the initial state as its
    /// context. A `.pbes` file of the toolset stores only the user defined part.
    ///
    /// # Preconditions
    ///
    /// - The sorts of this PBES are normalised; otherwise the user defined part and the generated
    ///   part use different symbols for the same operation.
    ///
    /// # Errors
    ///
    /// See [merc_lowering::complete_data_specification].
    pub fn complete_data_specification(&self) -> Result<Mcrl2DataSpecification, MercError> {
        let mut expressions: Vec<DataExpression> = self
            .global_variables
            .iter()
            .cloned()
            .map(DataExpression::from)
            .collect();
        expressions.extend(self.initial_state.arguments().iter());

        // Every distinct subexpression is inspected once, however often it is shared.
        let mut visited = HashSet::new();
        for equation in &self.equations {
            expressions.extend(equation.variable.parameters().iter().map(DataExpression::from));
            let _: Option<()> = equation.formula.copy().visit_distinct(&mut visited, |_, kind| {
                match kind {
                    PbesKind::Data(data) => expressions.push(data.protect()),
                    PbesKind::Instantiation(instantiation) => expressions.extend(instantiation.arguments().iter()),
                    PbesKind::Forall(variables, _) | PbesKind::Exists(variables, _) => {
                        expressions.extend(variables.iter().map(DataExpression::from))
                    }
                    _ => {}
                }
                ControlFlow::Continue(())
            });
        }

        merc_lowering::complete_data_specification(&self.data_specification, expressions, std::iter::empty())
    }

    /// Returns this PBES with `f` applied to the right-hand side of every equation, in order.
    pub(crate) fn map_formulas(&self, mut f: impl FnMut(&PbesExpression) -> PbesExpression) -> Pbes {
        let equations = self
            .equations
            .iter()
            .map(|equation| PbesEquation::new(equation.symbol, equation.variable.clone(), f(&equation.formula)))
            .collect();
        Pbes::new(
            self.data_specification.clone(),
            self.global_variables.clone(),
            equations,
            self.initial_state.clone(),
        )
    }

    pub fn new(
        data_specification: Mcrl2DataSpecification,
        global_variables: Vec<DataVariable>,
        equations: Vec<PbesEquation>,
        initial_state: PropositionalVariableInstantiation,
    ) -> Self {
        Pbes {
            data_specification,
            global_variables,
            equations,
            initial_state,
        }
    }
}

impl fmt::Display for PbesEquation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {} = {};", self.symbol, self.variable, self.formula)
    }
}

impl fmt::Display for Pbes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.data_specification)?;
        if !self.global_variables.is_empty() {
            write!(f, "glob ")?;
            fmt_variables(f, &self.global_variables)?;
            writeln!(f, ";")?;
        }
        writeln!(f, "pbes")?;
        for equation in &self.equations {
            writeln!(f, "  {equation}")?;
        }
        writeln!(f, "init {};", self.initial_state)
    }
}
