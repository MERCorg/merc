use std::fmt;

use itertools::Itertools;
use oxidd::VarNo;
use oxidd::util::OptBool;

use crate::BddOps;
use crate::CubeIter;
use crate::OxiddBddBackend;

/// A helper structure to format configuration sets for output.
pub struct FormatConfigSet<'a, O: BddOps = OxiddBddBackend> {
    ops: O,
    bdd: &'a O::Bdd,
    variables: &'a [VarNo],
}

impl<'a, O: BddOps> FormatConfigSet<'a, O> {
    /// Formats the cubes of `bdd` over `variables`, which must contain its support, separated by `+`.
    pub fn new(ops: O, bdd: &'a O::Bdd, variables: &'a [VarNo]) -> Self {
        Self { ops, bdd, variables }
    }
}

impl<O: BddOps> fmt::Display for FormatConfigSet<'_, O> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}",
            CubeIter::new(&self.ops, self.bdd, self.variables).format_with("+", |cube, fmt| {
                fmt(&format_args!("{}", FormatConfig(&cube.map_err(|_| fmt::Error)?.0)))
            })
        )
    }
}

/// A helper structure to format a configuration for output.
pub struct FormatConfig<'a>(pub &'a [OptBool]);

impl fmt::Display for FormatConfig<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for value in self.0 {
            match value {
                OptBool::True => write!(f, "1")?,
                OptBool::False => write!(f, "0")?,
                OptBool::None => write!(f, "-")?,
            }
        }

        Ok(())
    }
}
