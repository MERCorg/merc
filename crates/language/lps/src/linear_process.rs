use std::fmt;

use ahash::AHashSet;
use itertools::Itertools;
use merc_aterm::ATermString;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_data::SortExpression;
use merc_data::collect_variables;
use merc_data::is_bool_literal;
use merc_lowering::Pretty;
use merc_lowering::PrettyDataSpecification;
use merc_lowering::RaiseContext;
use merc_lowering::raise_sort;
use merc_lowering::try_raise_data_expression;
use merc_syntax::DataExprKind;
use merc_syntax::Fixity;
use merc_syntax::Operator;

/// An action label declaration `a: D₁ # … # Dₙ`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ActionLabel {
    pub name: ATermString,
    pub sorts: Vec<SortExpression>,
}

/// An action `a(e₁, …, eₙ)`, where the arguments match the sorts of the label.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Action {
    pub label: ActionLabel,
    pub arguments: Vec<DataExpression>,
}

/// A multi-action `a₁(…) | … | aₙ(…)`, optionally at time `t`. The empty multi-action is `tau`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MultiAction {
    pub actions: Vec<Action>,
    pub time: Option<DataExpression>,
}

/// An action summand `Σ d: D . c → α . P(next)` of a linear process.
///
/// In every state `s` that satisfies the condition for some values of the summation variables,
/// the multi-action can occur, after which the process continues in the state given by the
/// next-state expressions.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ActionSummand {
    pub summation_variables: Vec<DataVariable>,
    pub condition: DataExpression,
    pub action: MultiAction,
    /// The assignments of the summand, parallel to
    /// [`LinearProcessSpecification::process_parameters`]: the new value of every assigned
    /// parameter, and `None` for a parameter that the summand leaves unchanged.
    ///
    /// The values are in the scope of the summation variables, so `Some(d)` for a parameter `d`
    /// that a summation variable `d` shadows assigns that summation variable, which is why
    /// unchanged is not represented by the parameter itself.
    pub next_state: Vec<Option<DataExpression>>,
}

impl ActionLabel {
    /// The label `name: sorts₁ # … # sortsₙ`.
    pub fn new(name: ATermString, sorts: Vec<SortExpression>) -> Self {
        Self { name, sorts }
    }
}

impl Action {
    /// The action `label(arguments)`, whose arguments must match the sorts of `label`.
    pub fn new(label: ActionLabel, arguments: Vec<DataExpression>) -> Self {
        debug_assert_eq!(
            label.sorts.len(),
            arguments.len(),
            "the action {} has the wrong number of arguments",
            label.name
        );
        Self { label, arguments }
    }
}

impl MultiAction {
    /// The multi-action `actions₁ | … | actionsₙ`, at `time` when it is given.
    pub fn new(actions: Vec<Action>, time: Option<DataExpression>) -> Self {
        Self { actions, time }
    }

    /// The untimed multi-action `actions₁ | … | actionsₙ`.
    pub fn untimed(actions: Vec<Action>) -> Self {
        Self::new(actions, None)
    }
}

impl ActionSummand {
    /// The summand `Σ summation_variables . condition → action . P(next_state)`.
    pub fn new(
        summation_variables: Vec<DataVariable>,
        condition: DataExpression,
        action: MultiAction,
        next_state: Vec<Option<DataExpression>>,
    ) -> Self {
        Self {
            summation_variables,
            condition,
            action,
            next_state,
        }
    }
}

/// A deadlock summand `Σ d: D . c → δ`, optionally at time `t`. It only restricts the passing of
/// time, and has no effect on the state space.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DeadlockSummand {
    pub summation_variables: Vec<DataVariable>,
    pub condition: DataExpression,
    pub time: Option<DataExpression>,
}

/// A linear process specification (LPS): a single process whose body is a choice between summands,
/// each of which performs at most one multi-action before continuing as the process itself.
///
/// # Invariant
///
/// The sorts are normalised, see [normalise_sorts](crate::transformations::normalise_sorts()), and the
/// data specification is complete, see
/// [complete_data_specification](crate::transformations::complete_data_specification()), so a rewriter
/// can be built from it. This holds for every LPS that is read. It is assumed, and not checked, for an
/// LPS that is built in memory.
#[derive(Clone)]
pub struct LinearProcessSpecification {
    pub data_specification: Mcrl2DataSpecification,
    pub action_labels: Vec<ActionLabel>,

    /// Variables that may occur free in the process, standing for arbitrary values.
    pub global_variables: Vec<DataVariable>,
    pub process_parameters: Vec<DataVariable>,
    pub action_summands: Vec<ActionSummand>,
    pub deadlock_summands: Vec<DeadlockSummand>,

    /// The initial value of every process parameter, parallel to [`Self::process_parameters`].
    pub initial_state: Vec<DataExpression>,
}

impl LinearProcessSpecification {
    /// Returns true iff a summation variable has the name of a process parameter, and therefore
    /// shadows that parameter in its summand. See
    /// [resolve_name_clashes](crate::transformations::resolve_name_clashes).
    pub fn has_name_clashes(&self) -> bool {
        let parameters: AHashSet<&str> = self
            .process_parameters
            .iter()
            .map(|parameter| parameter.name())
            .collect();
        self.summation_variables()
            .any(|variable| parameters.contains(variable.name()))
    }

    /// The names of all variables that occur in this LPS, including free ones such as those
    /// introduced by [merc_equations::replace_constants_by_variables].
    pub(crate) fn variable_names(&self) -> AHashSet<String> {
        let mut variables: AHashSet<DataVariable> = self
            .global_variables
            .iter()
            .chain(&self.process_parameters)
            .chain(self.summation_variables())
            .cloned()
            .collect();

        let action_terms = self.action_summands.iter().flat_map(|summand| {
            std::iter::once(&summand.condition)
                .chain(summand.next_state.iter().flatten())
                .chain(&summand.action.time)
                .chain(summand.action.actions.iter().flat_map(|action| &action.arguments))
        });
        let deadlock_terms = self
            .deadlock_summands
            .iter()
            .flat_map(|summand| std::iter::once(&summand.condition).chain(&summand.time));
        for term in self.initial_state.iter().chain(action_terms).chain(deadlock_terms) {
            collect_variables(term, &mut variables);
        }

        variables.iter().map(|variable| variable.name().to_string()).collect()
    }

    /// The summation variables of all action and deadlock summands.
    fn summation_variables(&self) -> impl Iterator<Item = &DataVariable> {
        self.action_summands
            .iter()
            .flat_map(|summand| &summand.summation_variables)
            .chain(
                self.deadlock_summands
                    .iter()
                    .flat_map(|summand| &summand.summation_variables),
            )
    }
}

impl fmt::Display for ActionLabel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.name.value())?;

        if !self.sorts.is_empty() {
            write!(f, ": {}", self.sorts.iter().map(raise_sort).format(" # "))?;
        }

        Ok(())
    }
}

impl fmt::Display for Action {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.label.name.value())?;

        if !self.arguments.is_empty() {
            write!(f, "({})", self.arguments.iter().map(Pretty::from).format(", "))?;
        }

        Ok(())
    }
}

impl fmt::Display for MultiAction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.actions.is_empty() {
            write!(f, "tau")?;
        } else {
            write!(f, "{}", self.actions.iter().format(" | "))?;
        }

        write!(f, "{}", Time(self.time.as_ref()))
    }
}

impl fmt::Display for DeadlockSummand {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}delta{}",
            Guard {
                summation_variables: &self.summation_variables,
                condition: &self.condition,
            },
            Time(self.time.as_ref())
        )
    }
}

impl fmt::Display for LinearProcessSpecification {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", PrettyDataSpecification(&self.data_specification))?;
        if !self.action_labels.is_empty() {
            writeln!(f, "act {};", self.action_labels.iter().format("; "))?;
        }
        if !self.global_variables.is_empty() {
            writeln!(f, "glob {};", Variables(&self.global_variables))?;
        }

        // A declaration without parameters has no parentheses.
        if self.process_parameters.is_empty() {
            writeln!(f, "proc P =")?;
        } else {
            writeln!(f, "proc P({}) =", Variables(&self.process_parameters))?;
        }
        let summands = self
            .action_summands
            .iter()
            .map(|summand| {
                SummandWithParameters {
                    summand,
                    parameters: &self.process_parameters,
                }
                .to_string()
            })
            .chain(self.deadlock_summands.iter().map(DeadlockSummand::to_string))
            .collect::<Vec<_>>();

        if summands.is_empty() {
            writeln!(f, "    delta;")?;
        } else {
            writeln!(f, "    {};", summands.iter().format("\n  + "))?;
        }

        writeln!(
            f,
            "init P({});",
            self.initial_state.iter().map(Pretty::from).format(", ")
        )
    }
}

/// An action summand `sum d: D. c -> a . P(x = e)`, which shows only the assigned parameters.
struct SummandWithParameters<'a> {
    summand: &'a ActionSummand,
    parameters: &'a [DataVariable],
}

impl fmt::Display for SummandWithParameters<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let assignments = self
            .parameters
            .iter()
            .zip(&self.summand.next_state)
            .filter_map(|(parameter, value)| Some((parameter, value.as_ref()?)))
            .format_with(", ", |(parameter, value), f| {
                f(&format_args!("{} = {}", parameter.name(), Pretty::from(value)))
            });
        write!(
            f,
            "{}{} . P({assignments})",
            Guard {
                summation_variables: &self.summand.summation_variables,
                condition: &self.summand.condition,
            },
            self.summand.action
        )
    }
}

/// The `sum d: D. c ->` in front of a summand, where the sum is left out when there are no
/// summation variables and the condition when it is `true`.
struct Guard<'a> {
    summation_variables: &'a [DataVariable],
    condition: &'a DataExpression,
}

impl fmt::Display for Guard<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.summation_variables.is_empty() {
            write!(f, "sum {}. ", Variables(self.summation_variables))?;
        }
        if !is_bool_literal(self.condition, true) {
            write!(f, "{} -> ", Unit(self.condition))?;
        }
        Ok(())
    }
}

/// The time stamp ` @ t` of a multi-action or deadlock, if any.
struct Time<'a>(Option<&'a DataExpression>);

impl fmt::Display for Time<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Some(time) => write!(f, " @ {}", Unit(time)),
            None => Ok(()),
        }
    }
}

/// A data expression as a `DataExprUnit`, as the condition of a summand and a time stamp have to
/// be: between parentheses unless it is a primary expression, an application or a function update.
struct Unit<'a>(&'a DataExpression);

impl fmt::Display for Unit<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Ok(expr) = try_raise_data_expression(self.0, &RaiseContext::default()) else {
            return write!(f, "({})", Pretty::from(self.0));
        };
        let unit = matches!(expr.node.fixity(), Fixity::Primary | Fixity::Postfix(_))
            && !matches!(expr.node, DataExprKind::Whr { .. });
        if unit {
            write!(f, "{}", expr.pretty())
        } else {
            write!(f, "({})", expr.pretty())
        }
    }
}

/// A list of variable declarations `x: S, y: T`.
struct Variables<'a>(&'a [DataVariable]);

impl fmt::Display for Variables<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}",
            self.0.iter().format_with(", ", |variable, f| f(&format_args!(
                "{}: {}",
                variable.name(),
                raise_sort(&variable.sort().protect())
            )))
        )
    }
}
