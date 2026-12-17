use std::fmt;

use ahash::AHashSet;
use itertools::Itertools;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::SortExpression;
use merc_data::free_variables;

use crate::LinearProcessSpecification;

/// Where in an LPS an [LpsWellTypedError] was found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LpsLocation {
    GlobalVariables,
    ProcessParameters,
    /// The action summand with this index.
    ActionSummand(usize),
    /// The deadlock summand with this index.
    DeadlockSummand(usize),
    InitialState,
}

impl fmt::Display for LpsLocation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LpsLocation::GlobalVariables => write!(f, "the global variables"),
            LpsLocation::ProcessParameters => write!(f, "the process parameters"),
            LpsLocation::ActionSummand(index) => write!(f, "action summand {index}"),
            LpsLocation::DeadlockSummand(index) => write!(f, "deadlock summand {index}"),
            LpsLocation::InitialState => write!(f, "the initial state"),
        }
    }
}

/// A violation of one of the conditions of [LinearProcessSpecification::check_well_typed].
#[non_exhaustive]
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum LpsWellTypedError {
    #[error("the variable '{variable}' is declared more than once in {location}")]
    DuplicateVariable { location: LpsLocation, variable: String },
    #[error("the variable '{variable}' in {location} is not declared")]
    UndeclaredVariable { location: LpsLocation, variable: String },
    #[error("the action '{action}' in {location} is not declared")]
    UndeclaredAction { location: LpsLocation, action: String },
    #[error("{location} has {actual} values where {expected} are expected")]
    WrongNumberOfValues {
        location: LpsLocation,
        expected: usize,
        actual: usize,
    },
    #[error("'{expression}' in {location} has sort {actual} where {expected} is expected")]
    SortMismatch {
        location: LpsLocation,
        expression: String,
        expected: String,
        actual: String,
    },
}

impl LinearProcessSpecification {
    /// Checks the well-typedness conditions.
    ///
    /// - The names of the global variables are unique, and so are the names of the process
    ///   parameters and of the summation variables of each summand. A summation variable may have
    ///   the name of a process parameter or global variable, which it then shadows.
    /// - Every free variable of a summand is a summation variable, process parameter or global
    ///   variable, and every free variable of the initial state is a global variable. So an LPS
    ///   without global variables is closed.
    /// - The initial state and every next state have one value for every process parameter.
    /// - Every action has a declared label, with as many arguments as that label has sorts.
    /// - The sorts of the conditions, times, arguments and values are the expected ones.
    ///
    /// Sorts are compared as terms, so they must be normalised, see
    /// [normalise_sorts](crate::transformations::normalise_sorts()). The sort of an expression is
    /// only checked when it can be determined without the data specification, see
    /// [DataExpression::try_data_sort].
    pub fn check_well_typed(&self) -> Result<(), LpsWellTypedError> {
        check_distinct(&LpsLocation::GlobalVariables, &self.global_variables)?;
        check_distinct(&LpsLocation::ProcessParameters, &self.process_parameters)?;

        let boolean = SortExpression::bool();
        let real = SortExpression::real();
        let parameter_sorts: Vec<SortExpression> = self
            .process_parameters
            .iter()
            .map(|parameter| parameter.sort().protect())
            .collect();
        let global: AHashSet<&DataVariable> = self.global_variables.iter().collect();
        let process: AHashSet<&DataVariable> = global.iter().copied().chain(&self.process_parameters).collect();
        let labels: AHashSet<_> = self.action_labels.iter().collect();

        for (index, summand) in self.action_summands.iter().enumerate() {
            let location = LpsLocation::ActionSummand(index);
            check_distinct(&location, &summand.summation_variables)?;
            let scope = Scope {
                location: &location,
                outer: &process,
                variables: &summand.summation_variables,
            };

            scope.check(&summand.condition, &boolean)?;
            if let Some(time) = &summand.action.time {
                scope.check(time, &real)?;
            }
            for action in &summand.action.actions {
                if !labels.contains(&action.label) {
                    return Err(LpsWellTypedError::UndeclaredAction {
                        location,
                        action: action.label.to_string(),
                    });
                }
                check_length(&location, action.label.sorts.len(), action.arguments.len())?;
                for (argument, sort) in action.arguments.iter().zip(&action.label.sorts) {
                    scope.check(argument, sort)?;
                }
            }
            check_length(&location, parameter_sorts.len(), summand.next_state.len())?;
            for (value, sort) in summand.next_state.iter().zip(&parameter_sorts) {
                if let Some(value) = value {
                    scope.check(value, sort)?;
                }
            }
        }

        for (index, summand) in self.deadlock_summands.iter().enumerate() {
            let location = LpsLocation::DeadlockSummand(index);
            check_distinct(&location, &summand.summation_variables)?;
            let scope = Scope {
                location: &location,
                outer: &process,
                variables: &summand.summation_variables,
            };
            scope.check(&summand.condition, &boolean)?;
            if let Some(time) = &summand.time {
                scope.check(time, &real)?;
            }
        }

        let location = LpsLocation::InitialState;
        check_length(&location, parameter_sorts.len(), self.initial_state.len())?;
        let scope = Scope {
            location: &location,
            outer: &global,
            variables: &[],
        };
        for (value, sort) in self.initial_state.iter().zip(&parameter_sorts) {
            scope.check(value, sort)?;
        }
        Ok(())
    }

    /// Asserts [LinearProcessSpecification::check_well_typed] in debug builds.
    pub(crate) fn debug_assert_well_typed(&self) {
        if cfg!(debug_assertions)
            && let Err(error) = self.check_well_typed()
        {
            panic!("The LPS is not well typed: {error}");
        }
    }
}

/// The variables that are in scope at `location`.
struct Scope<'a> {
    location: &'a LpsLocation,
    outer: &'a AHashSet<&'a DataVariable>,
    variables: &'a [DataVariable],
}

impl Scope<'_> {
    /// Checks that the free variables of `expression` are in scope, and that it has the sort
    /// `expected`.
    fn check(&self, expression: &DataExpression, expected: &SortExpression) -> Result<(), LpsWellTypedError> {
        for variable in free_variables(expression) {
            if !self.variables.contains(&variable) && !self.outer.contains(&variable) {
                return Err(LpsWellTypedError::UndeclaredVariable {
                    location: self.location.clone(),
                    variable: variable.to_string(),
                });
            }
        }
        match expression.try_data_sort() {
            Some(actual) if actual != *expected => Err(LpsWellTypedError::SortMismatch {
                location: self.location.clone(),
                expression: expression.to_string(),
                expected: expected.to_string(),
                actual: actual.to_string(),
            }),
            _ => Ok(()),
        }
    }
}

/// Checks that `variables` have distinct names.
fn check_distinct(location: &LpsLocation, variables: &[DataVariable]) -> Result<(), LpsWellTypedError> {
    match variables.iter().map(|variable| variable.name()).duplicates().next() {
        Some(name) => Err(LpsWellTypedError::DuplicateVariable {
            location: location.clone(),
            variable: name.to_string(),
        }),
        None => Ok(()),
    }
}

/// Checks the number of values at `location`.
fn check_length(location: &LpsLocation, expected: usize, actual: usize) -> Result<(), LpsWellTypedError> {
    if expected == actual {
        Ok(())
    } else {
        Err(LpsWellTypedError::WrongNumberOfValues {
            location: location.clone(),
            expected,
            actual,
        })
    }
}
