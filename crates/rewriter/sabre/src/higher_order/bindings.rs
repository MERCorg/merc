#![forbid(unsafe_code)]

/// What the free variables of a term that still has to be rewritten stand for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Bindings {
    /// The images of the substitution that the input term is rewritten under.
    Input,
    /// The variables of the lambda that is being applied in this frame stand for its arguments,
    /// and every other variable for itself.
    Lambda(LambdaFrame),
    /// Every variable stands for itself, and the term is already a normal form.
    NormalForm,
}

/// A lambda that is being applied: the index of the configuration that holds it and says where its
/// arguments are.
///
/// The configurations that rewrite its body are above that one on the stack, so the frame exists
/// for as long as there is a term that refers to it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LambdaFrame(u32);

impl LambdaFrame {
    /// The frame whose lambda is in the configuration at `index`.
    pub fn new(index: usize) -> LambdaFrame {
        LambdaFrame(u32::try_from(index).expect("fewer than 2^32 configurations"))
    }

    /// Returns the index of the configuration.
    pub fn index(self) -> usize {
        self.0 as usize
    }
}
