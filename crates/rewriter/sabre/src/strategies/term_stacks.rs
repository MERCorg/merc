use crate::Rule;
use crate::matching::conditions::EMACondition;
use crate::matching::conditions::extend_conditions;
use crate::matching::nonlinear::EquivalenceClass;
use crate::matching::nonlinear::derive_equivalence_classes;
use crate::utilities::TermStack;

/// The term stacks of a rewriting machine, which [TermStackId]s refer to: the right-hand sides of
/// the rules, and whatever else its scheduler compiles.
pub struct TermStacks<H> {
    stacks: Vec<TermStack<H>>,
}

impl<H> Default for TermStacks<H> {
    fn default() -> Self {
        TermStacks { stacks: Vec::new() }
    }
}

/// The index of a term stack in [TermStacks]. Only [TermStacks] makes one, so it refers to a term
/// stack of the machine that holds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TermStackId(u32);

impl<H> TermStacks<H> {
    /// Adds `term_stack`, the right-hand side of `rule`, and returns the annotation of the rule.
    pub(crate) fn annotate(&mut self, rule: &Rule, term_stack: TermStack<H>) -> Annotation {
        let right_hand_side = self.reserve();
        self.set(right_hand_side, term_stack);
        Annotation {
            equivalence_classes: derive_equivalence_classes(rule),
            conditions: extend_conditions(rule),
            right_hand_side,
        }
    }

    /// Returns the id of a new term stack, which [TermStacks::set] fills in, so that a term stack
    /// can refer to one that is compiled after it.
    pub(crate) fn reserve(&mut self) -> TermStackId {
        self.stacks.push(TermStack::default());
        TermStackId(u32::try_from(self.stacks.len() - 1).expect("fewer than 2^32 term stacks"))
    }

    /// Sets the term stack of a reserved `id`.
    pub(crate) fn set(&mut self, id: TermStackId, term_stack: TermStack<H>) {
        self.stacks[id.0 as usize] = term_stack;
    }

    /// Returns the term stack that `id` refers to.
    pub fn get(&self, id: TermStackId) -> &TermStack<H> {
        &self.stacks[id.0 as usize]
    }
}

/// What is needed to apply a rule.
pub struct Annotation {
    /// Positions in the pattern with the same variable, for non-linear patterns
    pub equivalence_classes: Vec<EquivalenceClass>,
    pub conditions: Vec<EMACondition>,
    /// The right-hand side.
    pub right_hand_side: TermStackId,
}
