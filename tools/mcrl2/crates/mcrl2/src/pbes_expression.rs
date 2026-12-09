use mcrl2_macros::mcrl2_derive_terms;
use mcrl2_sys::pbes::ffi::mcrl2_pbes_is_not;
use mcrl2_sys::pbes::ffi::mcrl2_pbes_is_pbes_expression;
use mcrl2_sys::pbes::ffi::mcrl2_pbes_is_propositional_variable_instantiation;

use crate::ATermRef;
use crate::DataExpression;
use crate::DataExpressionRef;
use crate::is_data_expression;

/// Returns true iff the given term is a PBES expression.
pub(crate) fn is_pbes_expression(term: &ATermRef<'_>) -> bool {
    mcrl2_pbes_is_pbes_expression(term.get())
}

pub fn is_pbes_propositional_variable_instantiation(term: &ATermRef<'_>) -> bool {
    mcrl2_pbes_is_propositional_variable_instantiation(term.get())
}

pub fn is_pbes_not(term: &ATermRef<'_>) -> bool {
    mcrl2_pbes_is_not(term.get())
}

pub fn is_pbes_and(term: &ATermRef<'_>) -> bool {
    mcrl2_sys::pbes::ffi::mcrl2_pbes_is_and(term.get())
}

pub fn is_pbes_or(term: &ATermRef<'_>) -> bool {
    mcrl2_sys::pbes::ffi::mcrl2_pbes_is_or(term.get())
}

pub fn is_pbes_imp(term: &ATermRef<'_>) -> bool {
    mcrl2_sys::pbes::ffi::mcrl2_pbes_is_imp(term.get())
}

pub fn is_pbes_forall(term: &ATermRef<'_>) -> bool {
    mcrl2_sys::pbes::ffi::mcrl2_pbes_is_forall(term.get())
}

pub fn is_pbes_exists(term: &ATermRef<'_>) -> bool {
    mcrl2_sys::pbes::ffi::mcrl2_pbes_is_exists(term.get())
}

pub fn is_pbes_true(term: &ATermRef<'_>) -> bool {
    mcrl2_sys::pbes::ffi::mcrl2_pbes_is_true(term.get())
}

pub fn is_pbes_false(term: &ATermRef<'_>) -> bool {
    mcrl2_sys::pbes::ffi::mcrl2_pbes_is_false(term.get())
}

// This module is only used internally to run the proc macro.
#[mcrl2_derive_terms]
mod inner {

    use std::fmt;

    use mcrl2_macros::mcrl2_term;
    use mcrl2_sys::pbes::ffi::mcrl2_pbes_expression_to_string;

    use crate::ATerm;
    use crate::ATermListRef;
    use crate::ATermRef;
    use crate::ATermStringRef;
    use crate::DataExpression;
    use crate::DataVariable;
    use crate::Markable;
    use crate::Todo;
    use crate::is_pbes_and;
    use crate::is_pbes_exists;
    use crate::is_pbes_expression;
    use crate::is_pbes_forall;
    use crate::is_pbes_imp;
    use crate::is_pbes_not;
    use crate::is_pbes_or;
    use crate::is_pbes_propositional_variable_instantiation;

    /// mcrl2::pbes_system::pbes_expression
    #[mcrl2_term(is_pbes_expression)]
    pub struct PbesExpression {
        term: ATerm,
    }

    impl fmt::Display for PbesExpression {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "{}", mcrl2_pbes_expression_to_string(self.term.get()))
        }
    }

    /// Represents a mcrl2::pbes_system::propositional_variable_instantiation
    #[mcrl2_term(is_pbes_propositional_variable_instantiation)]
    pub struct PbesPropositionalVariableInstantiation {
        term: ATerm,
    }

    impl PbesPropositionalVariableInstantiation {
        /// Returns the name of the PVI.
        pub fn name(&self) -> ATermStringRef<'_> {
            self.arg(0).into()
        }

        /// Returns the arguments of the PVI.
        pub fn arguments(&self) -> ATermListRef<'_, DataExpression> {
            self.arg(1).into()
        }
    }

    /// Represents a mcrl2::pbes_system::not
    #[mcrl2_term(is_pbes_not)]
    pub struct PbesNot {
        term: ATerm,
    }

    impl PbesNot {
        /// Returns the body of the not expression.
        pub fn body(&self) -> PbesExpressionRef<'_> {
            self.arg(0).into()
        }
    }

    /// Represents a mcrl2::pbes_system::and_
    #[mcrl2_term(is_pbes_and)]
    pub struct PbesAnd {
        term: ATerm,
    }

    impl PbesAnd {
        /// Returns the lhs of the and expression.
        pub fn lhs(&self) -> PbesExpressionRef<'_> {
            self.arg(0).into()
        }

        /// Returns the rhs of the and expression.
        pub fn rhs(&self) -> PbesExpressionRef<'_> {
            self.arg(1).into()
        }
    }

    /// Represents a mcrl2::pbes_system::or_
    #[mcrl2_term(is_pbes_or)]
    pub struct PbesOr {
        term: ATerm,
    }

    impl PbesOr {
        /// Returns the lhs of the or expression.
        pub fn lhs(&self) -> PbesExpressionRef<'_> {
            self.arg(0).into()
        }

        /// Returns the rhs of the or expression.
        pub fn rhs(&self) -> PbesExpressionRef<'_> {
            self.arg(1).into()
        }
    }

    /// Represents a mcrl2::pbes_system::imp
    #[mcrl2_term(is_pbes_imp)]
    pub struct PbesImp {
        term: ATerm,
    }

    impl PbesImp {
        /// Returns the lhs of the imp expression.
        pub fn lhs(&self) -> PbesExpressionRef<'_> {
            self.arg(0).into()
        }

        /// Returns the rhs of the imp expression.
        pub fn rhs(&self) -> PbesExpressionRef<'_> {
            self.arg(1).into()
        }
    }

    /// Represents a mcrl2::pbes_system::forall
    #[mcrl2_term(is_pbes_forall)]
    pub struct PbesForall {
        term: ATerm,
    }

    impl PbesForall {
        /// Returns the bound variables of the forall expression.
        pub fn variables(&self) -> ATermListRef<'_, DataVariable> {
            self.arg(0).into()
        }

        /// Returns the body of the forall expression.
        pub fn body(&self) -> PbesExpressionRef<'_> {
            self.arg(1).into()
        }
    }

    /// Represents a mcrl2::pbes_system::exists
    #[mcrl2_term(is_pbes_exists)]
    pub struct PbesExists {
        term: ATerm,
    }

    impl PbesExists {
        /// Returns the bound variables of the exists expression.
        pub fn variables(&self) -> ATermListRef<'_, DataVariable> {
            self.arg(0).into()
        }

        /// Returns the body of the exists expression.
        pub fn body(&self) -> PbesExpressionRef<'_> {
            self.arg(1).into()
        }
    }
}

pub use inner::PbesAnd;
pub use inner::PbesAndRef;
pub use inner::PbesExists;
pub use inner::PbesExistsRef;
pub use inner::PbesExpression;
pub use inner::PbesExpressionRef;
pub use inner::PbesForall;
pub use inner::PbesForallRef;
pub use inner::PbesImp;
pub use inner::PbesImpRef;
pub use inner::PbesNot;
pub use inner::PbesNotRef;
pub use inner::PbesOr;
pub use inner::PbesOrRef;
pub use inner::PbesPropositionalVariableInstantiation;
pub use inner::PbesPropositionalVariableInstantiationRef;

/// The top-level shape of a [PbesExpression], borrowing its operands.
pub enum PbesExpressionKind<'a> {
    Instantiation(PbesPropositionalVariableInstantiationRef<'a>),
    /// A data expression of sort `Bool`, including `true` and `false`.
    Data(DataExpressionRef<'a>),
    Not(PbesNotRef<'a>),
    And(PbesAndRef<'a>),
    Or(PbesOrRef<'a>),
    Imp(PbesImpRef<'a>),
    Forall(PbesForallRef<'a>),
    Exists(PbesExistsRef<'a>),
}

impl<'a> PbesExpressionRef<'a> {
    /// The top-level shape of this expression. The operands live as long as this reference, so
    /// that a traversal can keep them on an explicit stack.
    ///
    /// # Panics
    ///
    /// Panics if the term is not a PBES expression, which the conversion into one only checks
    /// in debug builds.
    pub fn kind(&self) -> PbesExpressionKind<'a> {
        let term: ATermRef<'a> = **self;
        if is_pbes_propositional_variable_instantiation(&term) {
            PbesExpressionKind::Instantiation(term.into())
        } else if is_data_expression(&term) {
            PbesExpressionKind::Data(term.into())
        } else if is_pbes_not(&term) {
            PbesExpressionKind::Not(term.into())
        } else if is_pbes_and(&term) {
            PbesExpressionKind::And(term.into())
        } else if is_pbes_or(&term) {
            PbesExpressionKind::Or(term.into())
        } else if is_pbes_imp(&term) {
            PbesExpressionKind::Imp(term.into())
        } else if is_pbes_forall(&term) {
            PbesExpressionKind::Forall(term.into())
        } else if is_pbes_exists(&term) {
            PbesExpressionKind::Exists(term.into())
        } else {
            panic!("not a PBES expression: {term}")
        }
    }
}

impl From<PbesPropositionalVariableInstantiation> for PbesExpression {
    fn from(inst: PbesPropositionalVariableInstantiation) -> Self {
        Self::new(inst.into())
    }
}

impl From<PbesNot> for PbesExpression {
    fn from(inst: PbesNot) -> Self {
        Self::new(inst.into())
    }
}

impl From<PbesAnd> for PbesExpression {
    fn from(inst: PbesAnd) -> Self {
        Self::new(inst.into())
    }
}

impl From<PbesOr> for PbesExpression {
    fn from(inst: PbesOr) -> Self {
        Self::new(inst.into())
    }
}

impl From<PbesImp> for PbesExpression {
    fn from(inst: PbesImp) -> Self {
        Self::new(inst.into())
    }
}

impl From<PbesForall> for PbesExpression {
    fn from(inst: PbesForall) -> Self {
        Self::new(inst.into())
    }
}

impl From<PbesExists> for PbesExpression {
    fn from(inst: PbesExists) -> Self {
        Self::new(inst.into())
    }
}

impl<'a> From<PbesPropositionalVariableInstantiationRef<'a>> for PbesExpressionRef<'a> {
    fn from(inst: PbesPropositionalVariableInstantiationRef<'a>) -> Self {
        Self::new(inst.into())
    }
}

impl<'a> From<PbesNotRef<'a>> for PbesExpressionRef<'a> {
    fn from(inst: PbesNotRef<'a>) -> Self {
        Self::new(inst.into())
    }
}

impl<'a> From<PbesAndRef<'a>> for PbesExpressionRef<'a> {
    fn from(inst: PbesAndRef<'a>) -> Self {
        Self::new(inst.into())
    }
}

impl<'a> From<PbesOrRef<'a>> for PbesExpressionRef<'a> {
    fn from(inst: PbesOrRef<'a>) -> Self {
        Self::new(inst.into())
    }
}

impl<'a> From<PbesImpRef<'a>> for PbesExpressionRef<'a> {
    fn from(inst: PbesImpRef<'a>) -> Self {
        Self::new(inst.into())
    }
}

impl<'a> From<PbesForallRef<'a>> for PbesExpressionRef<'a> {
    fn from(inst: PbesForallRef<'a>) -> Self {
        Self::new(inst.into())
    }
}

impl<'a> From<PbesExistsRef<'a>> for PbesExpressionRef<'a> {
    fn from(inst: PbesExistsRef<'a>) -> Self {
        Self::new(inst.into())
    }
}

impl From<PbesExpression> for PbesPropositionalVariableInstantiation {
    fn from(inst: PbesExpression) -> Self {
        Self::new(inst.into())
    }
}

impl From<PbesExpression> for PbesNot {
    fn from(inst: PbesExpression) -> Self {
        Self::new(inst.into())
    }
}

impl From<PbesExpression> for PbesAnd {
    fn from(inst: PbesExpression) -> Self {
        Self::new(inst.into())
    }
}

impl From<PbesExpression> for PbesOr {
    fn from(inst: PbesExpression) -> Self {
        Self::new(inst.into())
    }
}

impl From<PbesExpression> for PbesImp {
    fn from(inst: PbesExpression) -> Self {
        Self::new(inst.into())
    }
}

impl From<PbesExpression> for PbesForall {
    fn from(inst: PbesExpression) -> Self {
        Self::new(inst.into())
    }
}

impl From<PbesExpression> for PbesExists {
    fn from(inst: PbesExpression) -> Self {
        Self::new(inst.into())
    }
}

impl<'a> From<PbesExpressionRef<'a>> for PbesPropositionalVariableInstantiationRef<'a> {
    fn from(inst: PbesExpressionRef<'a>) -> Self {
        Self::new(inst.into())
    }
}

impl<'a> From<PbesExpressionRef<'a>> for PbesNotRef<'a> {
    fn from(inst: PbesExpressionRef<'a>) -> Self {
        Self::new(inst.into())
    }
}

impl<'a> From<PbesExpressionRef<'a>> for PbesAndRef<'a> {
    fn from(inst: PbesExpressionRef<'a>) -> Self {
        Self::new(inst.into())
    }
}

impl<'a> From<PbesExpressionRef<'a>> for PbesOrRef<'a> {
    fn from(inst: PbesExpressionRef<'a>) -> Self {
        Self::new(inst.into())
    }
}

impl<'a> From<PbesExpressionRef<'a>> for PbesImpRef<'a> {
    fn from(inst: PbesExpressionRef<'a>) -> Self {
        Self::new(inst.into())
    }
}

impl<'a> From<PbesExpressionRef<'a>> for PbesForallRef<'a> {
    fn from(inst: PbesExpressionRef<'a>) -> Self {
        Self::new(inst.into())
    }
}

impl<'a> From<PbesExpressionRef<'a>> for PbesExistsRef<'a> {
    fn from(inst: PbesExpressionRef<'a>) -> Self {
        Self::new(inst.into())
    }
}

impl From<PbesExpression> for DataExpression {
    fn from(expr: PbesExpression) -> DataExpression {
        DataExpression::new(expr.into())
    }
}

impl<'a> From<PbesExpressionRef<'a>> for DataExpressionRef<'a> {
    fn from(expr: PbesExpressionRef<'a>) -> DataExpressionRef<'a> {
        DataExpressionRef::new(expr.term)
    }
}

// The underlying raw pointer is maximally shared and never modified; copying
// the reference is always safe. Liveness is the caller's responsibility.
impl Clone for PbesExpressionRef<'_> {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for PbesExpressionRef<'_> {}

impl From<DataExpression> for PbesExpression {
    fn from(expr: DataExpression) -> Self {
        Self::new(expr.into())
    }
}

impl<'a> From<DataExpressionRef<'a>> for PbesExpressionRef<'a> {
    fn from(expr: DataExpressionRef<'a>) -> Self {
        Self::new(expr.into())
    }
}

impl PbesExpressionRef<'static> {
    /// Creates an unprotected `'static` reference to the term at `ptr`.
    ///
    /// # Safety
    /// `ptr` must point to a live PBES expression term that will remain alive
    /// for the duration of use — typically because it is held by a
    /// garbage-collection container such as [`crate::Protected`].
    pub unsafe fn from_address(ptr: *const crate::_aterm) -> Self {
        Self::new(unsafe { ATermRef::new(ptr) })
    }
}
