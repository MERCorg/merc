use std::collections::HashMap;
use std::collections::HashSet;
use std::convert::Infallible;
use std::ops::ControlFlow;
use std::rc::Rc;

use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_equations::EquationIndex;
use merc_equations::ParameterIndex;
use merc_equations::ParameterisedSystem;
use merc_equations::Visitor;
use merc_utilities::MercError;
use merc_utilities::Step;
use merc_utilities::TermTraverse;

use crate::Pbes;
use crate::PbesExpression;
use crate::PbesExpressionRef;
use crate::PbesFold;
use crate::PbesKind;
use crate::PropositionalVariable;
use crate::PropositionalVariableInstantiation;
use crate::PropositionalVariableInstantiationRef;
use crate::fold_pbes_expr_in_context;

/// A [Pbes] as a [ParameterisedSystem], with its equations indexed by the name of their
/// propositional variable.
///
/// A data expression of a formula is observed, and the guard of an instantiation is every data
/// operand next to a subformula that contains it: `c` for `φ` in `c && φ` and `c => φ`, and `!c`
/// for `φ` in `c || φ` and `φ => c`. When the guard is `false`, the instantiation does not
/// influence the solution, whatever the polarity of the subformula.
pub struct IndexedPbes {
    pbes: Pbes,
    /// The index of the equation of every propositional variable.
    index: HashMap<String, usize>,
    /// The parameters of every equation, which [ParameterisedSystem::parameters] lends.
    parameters: Vec<Vec<DataVariable>>,
    /// The arguments of the initial instantiation.
    initial: Vec<DataExpression>,
}

impl IndexedPbes {
    /// Indexes the equations of `pbes`.
    ///
    /// # Errors
    ///
    /// Fails when two equations define the same propositional variable, or when the initial
    /// instantiation or an instantiation in a formula has no equation or a number of arguments
    /// that differs from the number of parameters of its equation.
    pub fn new(pbes: Pbes) -> Result<Self, MercError> {
        let mut index = HashMap::new();
        for (position, equation) in pbes.equations.iter().enumerate() {
            let name = equation.variable.name().value().to_string();
            if index.insert(name.clone(), position).is_some() {
                return Err(format!("The propositional variable {name} has two equations").into());
            }
        }
        let parameters: Vec<Vec<DataVariable>> = pbes
            .equations
            .iter()
            .map(|equation| equation.variable.parameters().iter().collect())
            .collect();

        let check = |name: &str, arguments: usize| -> Result<(), MercError> {
            let equation = index
                .get(name)
                .ok_or_else(|| MercError::from(format!("The propositional variable {name} has no equation")))?;
            if parameters[*equation].len() != arguments {
                return Err(format!(
                    "The propositional variable {name} has {} parameters, but is instantiated with {arguments} arguments",
                    parameters[*equation].len()
                )
                .into());
            }
            Ok(())
        };
        check(
            pbes.initial_state.name().value(),
            pbes.initial_state.arguments().iter().count(),
        )?;
        let mut visited = HashSet::new();
        for equation in &pbes.equations {
            let _: Option<Infallible> = equation.formula.copy().try_visit_with((), |expr, kind, ()| {
                if !visited.insert(expr.protect()) {
                    return Ok(ControlFlow::Continue(Step::Prune));
                }
                if let PbesKind::Instantiation(instantiation) = kind {
                    check(instantiation.name().value(), instantiation.arguments().iter().count())?;
                }
                Ok::<_, MercError>(ControlFlow::Continue(Step::Into(())))
            })?;
        }

        let initial = pbes.initial_state.arguments().iter().collect();
        Ok(IndexedPbes {
            pbes,
            index,
            parameters,
            initial,
        })
    }

    /// Consumes `self`, returning the PBES.
    pub fn into_pbes(self) -> Pbes {
        self.pbes
    }

    /// The index of the equation of the propositional variable `name`.
    fn equation(&self, name: &str) -> EquationIndex {
        EquationIndex::new(
            *self
                .index
                .get(name)
                .expect("IndexedPbes::new checks that every instantiated variable has an equation"),
        )
    }
}

/// A node on the path from the root of a formula, see [Walk].
#[derive(Clone, PartialEq, Eq, Hash)]
struct Frame {
    parent: Option<usize>,
    guard: Option<DataExpression>,
    bound: Vec<DataVariable>,
}

/// Presents a formula to a [Visitor]. The context of the traversal is the index of a [Frame],
/// whose chain of parents gives the guards and bound variables on the path. A node passes one
/// context to both of its operands; that is enough for the guards, since the guard of `c && φ` is
/// the data operand `c`, which is a leaf without instantiations.
///
/// The frames are shared: equal guards and bound variables below the same frame give the same
/// frame. A subformula is then visited once per frame in which it occurs, so a shared subformula
/// under the same guards and binders is presented once, which the visitors do not distinguish
/// from presenting it repeatedly.
struct Walk<'a, V> {
    system: &'a IndexedPbes,
    visitor: &'a mut V,
    frames: Vec<Frame>,
    /// The index of every frame in `frames`.
    frame_index: HashMap<Frame, usize>,
    /// The subformulas visited, with their frame.
    visited: HashSet<(PbesExpression, usize)>,
}

impl<V> Walk<'_, V> {
    /// The frame below `parent` with `guard` and `bound`, or `parent` itself when both are empty.
    fn push(&mut self, parent: usize, guard: Option<DataExpression>, bound: Vec<DataVariable>) -> usize {
        if guard.is_none() && bound.is_empty() {
            return parent;
        }
        let frame = Frame {
            parent: Some(parent),
            guard,
            bound,
        };
        if let Some(index) = self.frame_index.get(&frame) {
            return *index;
        }
        self.frames.push(frame.clone());
        self.frame_index.insert(frame, self.frames.len() - 1);
        self.frames.len() - 1
    }

    /// Continues into the operands with the frame `push` gives.
    fn into(
        &mut self,
        parent: usize,
        guard: Option<DataExpression>,
        bound: Vec<DataVariable>,
    ) -> ControlFlow<Infallible, Step<Infallible, usize>> {
        ControlFlow::Continue(Step::Into(self.push(parent, guard, bound)))
    }
}

impl<V: Visitor> Walk<'_, V> {
    /// Presents `instantiation` with the guards and bound variables of the frames from `context`
    /// to the root.
    fn instantiation(&mut self, instantiation: &PropositionalVariableInstantiationRef<'_>, context: usize) {
        let mut guards = Vec::new();
        let mut bound = Vec::new();
        let mut frame = Some(context);
        while let Some(index) = frame {
            let Frame {
                parent,
                guard,
                bound: variables,
            } = &self.frames[index];
            guards.extend(guard.iter().cloned());
            bound.extend(variables.iter().cloned());
            frame = *parent;
        }
        let arguments: Vec<Option<DataExpression>> = instantiation.arguments().iter().map(Some).collect();
        self.visitor.instantiation(
            &guards,
            &bound,
            self.system.equation(instantiation.name().value()),
            &arguments,
        );
    }

    /// Presents the node `expr`, which is reached in the frame `context`, and gives the frame of
    /// its operands.
    fn step(
        &mut self,
        expr: &PbesExpressionRef<'_>,
        kind: &PbesKind<'_>,
        context: usize,
    ) -> ControlFlow<Infallible, Step<Infallible, usize>> {
        if !self.visited.insert((expr.protect(), context)) {
            return ControlFlow::Continue(Step::Prune);
        }
        match kind {
            PbesKind::Data(expr) => {
                self.visitor.observe(&expr.protect());
                ControlFlow::Continue(Step::Into(context))
            }
            PbesKind::Instantiation(instantiation) => {
                self.instantiation(instantiation, context);
                ControlFlow::Continue(Step::Into(context))
            }
            PbesKind::And(lhs, rhs) => {
                let guard = lhs.as_data().or_else(|| rhs.as_data());
                self.into(context, guard, Vec::new())
            }
            PbesKind::Or(lhs, rhs) => {
                let guard = lhs
                    .as_data()
                    .or_else(|| rhs.as_data())
                    .map(|data| DataExpression::negation(&data));
                self.into(context, guard, Vec::new())
            }
            PbesKind::Imp(lhs, rhs) => {
                // `lhs => rhs` is `!lhs || rhs`.
                let guard = lhs
                    .as_data()
                    .or_else(|| rhs.as_data().map(|data| DataExpression::negation(&data)));
                self.into(context, guard, Vec::new())
            }
            PbesKind::Forall(variables, _) | PbesKind::Exists(variables, _) => {
                self.into(context, None, variables.iter().collect())
            }
            PbesKind::True | PbesKind::False | PbesKind::Not(_) => ControlFlow::Continue(Step::Into(context)),
        }
    }
}

impl ParameterisedSystem for IndexedPbes {
    fn num_equations(&self) -> usize {
        self.pbes.equations.len()
    }

    fn parameters(&self, equation: EquationIndex) -> &[DataVariable] {
        &self.parameters[equation.value()]
    }

    fn initial(&self) -> (EquationIndex, &[DataExpression]) {
        (self.equation(self.pbes.initial_state.name().value()), &self.initial)
    }

    fn global_variables(&self) -> &[DataVariable] {
        &self.pbes.global_variables
    }

    fn retain_global_variables<F: FnMut(&DataVariable) -> bool>(&mut self, keep: F) {
        self.pbes.global_variables.retain(keep);
    }

    fn map_initial<F: FnMut(&DataExpression) -> DataExpression>(&mut self, f: &mut F) {
        self.initial = self.initial.iter().map(&mut *f).collect();
        self.pbes.initial_state =
            PropositionalVariableInstantiation::new(self.pbes.initial_state.name().value(), &self.initial);
    }

    fn visit<V: Visitor>(&self, equation: EquationIndex, visitor: &mut V) {
        let mut walk = Walk {
            system: self,
            visitor,
            frames: vec![Frame {
                parent: None,
                guard: None,
                bound: Vec::new(),
            }],
            frame_index: HashMap::new(),
            visited: HashSet::new(),
        };
        let formula = &self.pbes.equations[equation.value()].formula;
        let _: Option<Infallible> = formula
            .copy()
            .visit_with(0, |expr, kind, context| walk.step(expr, kind, context));
    }

    fn map_data<F>(&mut self, equation: EquationIndex, f: &mut F)
    where
        F: FnMut(&[DataVariable], &DataExpression) -> DataExpression,
    {
        let formula = &mut self.pbes.equations[equation.value()].formula;
        *formula = rebuild(formula, f, &self.index, None);
    }

    fn retain_parameters<F: FnMut(ParameterIndex, &DataVariable) -> bool>(&mut self, mut keep: F) {
        let kept: Vec<Vec<bool>> = self
            .parameters
            .iter()
            .enumerate()
            .map(|(equation, parameters)| {
                let equation = EquationIndex::new(equation);
                parameters
                    .iter()
                    .enumerate()
                    .map(|(position, variable)| keep(ParameterIndex { equation, position }, variable))
                    .collect()
            })
            .collect();
        if kept.iter().flatten().all(|keep| *keep) {
            // Avoids rebuilding every formula.
            return;
        }

        for equation in &mut self.pbes.equations {
            equation.formula = rebuild(
                &equation.formula,
                &mut |_, expression: &DataExpression| expression.clone(),
                &self.index,
                Some(&kept),
            );
        }

        for ((equation, parameters), kept) in self.pbes.equations.iter_mut().zip(&mut self.parameters).zip(&kept) {
            retain_positions(parameters, kept);
            let name = equation.variable.name().value().to_string();
            equation.variable = PropositionalVariable::new(&name, parameters);
        }

        let name = self.pbes.initial_state.name().value().to_string();
        retain_positions(&mut self.initial, &kept[self.index[&name]]);
        self.pbes.initial_state = PropositionalVariableInstantiation::new(&name, &self.initial);
    }
}

/// Removes the elements of `values` whose position is not set in `kept`.
fn retain_positions<T>(values: &mut Vec<T>, kept: &[bool]) {
    debug_assert_eq!(values.len(), kept.len(), "one value per parameter");
    let mut kept = kept.iter();
    values.retain(|_| *kept.next().expect("one value per parameter"));
}

/// `formula` with every data expression `e`, also every argument of an instantiation, replaced by
/// `f(bound, e)`, where `bound` holds the variables of the quantifiers around `e`. With `keep`,
/// the arguments of an instantiation of the equation with index `i` in `index` are restricted to
/// the positions set in `keep[i]`.
///
/// `f` is called once per distinct subformula and `bound`, so it must be a function of its
/// arguments, as [ParameterisedSystem::map_data] requires.
fn rebuild<F>(
    formula: &PbesExpression,
    f: &mut F,
    index: &HashMap<String, usize>,
    keep: Option<&[Vec<bool>]>,
) -> PbesExpression
where
    F: FnMut(&[DataVariable], &DataExpression) -> DataExpression,
{
    // The context is the variables bound by the enclosing quantifiers, outermost first.
    let enter = |kind: &PbesKind<'_>, bound: Rc<[DataVariable]>| match kind {
        PbesKind::Forall(variables, _) | PbesKind::Exists(variables, _) => {
            bound.iter().cloned().chain(variables.iter()).collect()
        }
        _ => bound,
    };

    let mut cache = HashMap::new();
    fold_pbes_expr_in_context(
        &formula.copy(),
        Rc::from([]),
        &mut cache,
        enter,
        |expr, node, bound| match node {
            PbesFold::True | PbesFold::False => expr.protect(),
            PbesFold::Data(value) => PbesExpression::from(f(&bound, &value.protect())),
            PbesFold::Instantiation(value) => {
                let name = value.name().value().to_string();
                let mut arguments: Vec<DataExpression> =
                    value.arguments().iter().map(|argument| f(&bound, &argument)).collect();
                if let Some(keep) = keep {
                    let equation = index
                        .get(&name)
                        .expect("IndexedPbes::new checks that every instantiated variable has an equation");
                    retain_positions(&mut arguments, &keep[*equation]);
                }
                PropositionalVariableInstantiation::new(&name, &arguments).into()
            }
            PbesFold::Not(body) => PbesExpression::not(&body),
            PbesFold::And(lhs, rhs) => PbesExpression::and(&lhs, &rhs),
            PbesFold::Or(lhs, rhs) => PbesExpression::or(&lhs, &rhs),
            PbesFold::Imp(lhs, rhs) => PbesExpression::imp(&lhs, &rhs),
            PbesFold::Forall(variables, body) => PbesExpression::forall(&variables.iter().collect::<Vec<_>>(), &body),
            PbesFold::Exists(variables, body) => PbesExpression::exists(&variables.iter().collect::<Vec<_>>(), &body),
        },
    )
}
