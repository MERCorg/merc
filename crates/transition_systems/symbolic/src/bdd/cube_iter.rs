use oxidd::VarNo;
use oxidd::util::OptBool;

use merc_utilities::MercError;

use crate::BddOps;
use crate::OxiddBddBackend;

/// Iterator over all cubes (satisfying assignments) in a BDD.
///
/// The returned cubes contain don't care values (OptBool::None) for variables
/// that can be either true or false without affecting the satisfaction of the
/// BDD. They are indexed like `variables`, which must contain the support of the
/// BDD: a variable outside of it is assigned by the cube, but not returned, so
/// cubes that differ only there are returned as equal bits.
///
/// The iterator owns its operations `ops`; pass a reference to borrow them.
pub struct CubeIter<O: BddOps = OxiddBddBackend> {
    ops: O,

    /// The part of the BDD that has not been returned yet.
    bdd: O::Bdd,

    /// The variables that the returned bits assign.
    variables: Vec<VarNo>,

    /// All variables of the backend, which [`BddOps::pick_cube`] assigns.
    all_variables: Vec<VarNo>,
}

impl<O: BddOps> CubeIter<O> {
    /// Creates a new cube iterator for the given BDD, over `variables`.
    pub fn new(ops: O, bdd: &O::Bdd, variables: &[VarNo]) -> Self {
        Self {
            all_variables: (0..ops.num_vars()).collect(),
            variables: variables.to_vec(),
            bdd: bdd.clone(),
            ops,
        }
    }
}

impl<O: BddOps> Iterator for CubeIter<O> {
    type Item = Result<(Vec<OptBool>, O::Bdd), MercError>;

    fn next(&mut self) -> Option<Self::Item> {
        let bits = self.ops.pick_cube(&self.bdd)?;
        let result = (|| {
            let cube = self.ops.cube(&self.all_variables, &bits)?;
            self.bdd = self.ops.diff(&self.bdd, &cube)?;
            Ok((project_bits(&bits, &self.variables), cube))
        })();
        Some(result)
    }
}

/// Iterates over all satisfying assignments without considering don't care
/// values.
///
/// # Details
///
/// For the universe BDD, the `CubeIter` yields only one cube with all don't
/// cares, while this iterator yields all possible cubes. The assignments are
/// indexed like `variables`.
///
/// Note that there can be multiple (identical) assignments returned if the BDD
/// depends on variables outside of `variables`. This can be avoided by first
/// quantifying the other variables.
pub struct CubeIterAll<O: BddOps = OxiddBddBackend> {
    /// Iterator over the cubes with don't cares.
    iter: CubeIter<O>,

    /// The current cube returned from CubeIter.
    cube: Option<Vec<OptBool>>,

    /// The cube that is currently being iterated over.
    current_cube: Vec<OptBool>,
}

impl<O: BddOps> CubeIterAll<O> {
    /// Creates a new cube iterator over `variables`, that defers initialization to the first `next` call.
    pub fn new(ops: O, bdd: &O::Bdd, variables: &[VarNo]) -> Self {
        Self {
            iter: CubeIter::new(ops, bdd, variables),
            cube: None,
            current_cube: Vec::new(),
        }
    }

    /// Initialize the `current` cube: replace the don't cares with false to form the first assignment.
    fn initialize_cube(&mut self) {
        if let Some(cube) = &self.cube {
            self.current_cube = cube
                .iter()
                .map(|element| {
                    if *element == OptBool::None {
                        OptBool::False
                    } else {
                        *element
                    }
                })
                .collect();
        }
    }
}

impl<O: BddOps> Iterator for CubeIterAll<O> {
    type Item = Result<Vec<OptBool>, MercError>;

    fn next(&mut self) -> Option<Self::Item> {
        // Lazy initialization on first call.
        if self.cube.is_none() {
            self.cube = match self.iter.next() {
                Some(Ok((bits, _))) => Some(bits),
                Some(Err(e)) => return Some(Err(e)),
                None => return None,
            };

            self.initialize_cube();
        }

        let cube = self
            .cube
            .as_ref()
            .expect("The cube is Some, otherwise the iterator would have returned None above");
        let result = self.current_cube.clone();

        // Advance to the next assignment for this cube. If overflow,
        // move to the next cube and initialize its current assignment.
        if !increment(&mut self.current_cube, cube) {
            self.cube = match self.iter.next() {
                Some(Ok((bits, _))) => Some(bits), // We cannot use the cube since we are going to fill in the don't cares.
                Some(Err(e)) => return Some(Err(e)),
                None => None,
            };

            self.initialize_cube();
        }

        Some(Ok(result))
    }
}

/// Constructs a BDD representing the given vector of (optional) bits, where `variables[i]` is the function of
/// the variable that `cube[i]` assigns.
pub fn bits_to_bdd<O: BddOps + ?Sized>(ops: &O, variables: &[O::Bdd], cube: &[OptBool]) -> Result<O::Bdd, MercError> {
    let mut result = ops.t();

    for (var, value) in variables.iter().zip(cube.iter()) {
        match value {
            OptBool::True => {
                result = ops.and(&result, var)?;
            }
            OptBool::False => {
                let not_var = ops.not(var)?;
                result = ops.and(&result, &not_var)?;
            }
            OptBool::None => {
                // Don't care, skip
            }
        }
    }

    Ok(result)
}

/// Perform the binary increment, returns false if overflow occurs.
///
/// Only considers bits for which the `cube` has don't care values, since these
/// are the only ones that can be changed.
fn increment(current_cube: &mut [OptBool], cube: &[OptBool]) -> bool {
    // Propagate carry across don't-care positions, resetting carried bits to false.
    let mut carry = true;
    for i in 0..current_cube.len() {
        if cube[i] != OptBool::None {
            continue;
        }
        match current_cube[i] {
            // Treat None as False for robustness.
            OptBool::None | OptBool::False => {
                // Found a bit to flip; set it to True and stop carrying.
                current_cube[i] = OptBool::True;
                carry = false;
                break;
            }
            OptBool::True => {
                // Reset this don't-care bit and continue carrying to the next.
                current_cube[i] = OptBool::False;
            }
        }
    }

    // All relevant variables were true (or there were none), overflow.
    !carry
}

/// Project bits onto the given variable indices.
fn project_bits(bits: &[OptBool], variable_indices: &[VarNo]) -> Vec<OptBool> {
    variable_indices
        .iter()
        .map(|&i| bits.get(i as usize).copied().expect("Projecting out of bounds"))
        .collect()
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use itertools::Itertools;

    use merc_utilities::random_test;
    use oxidd::VarNo;
    use oxidd::util::OptBool;

    use crate::BddBackend;
    use crate::CubeIter;
    use crate::CubeIterAll;
    use crate::FormatConfig;
    use crate::LddBackend;
    use crate::bdd_from_iter;
    use crate::ldd_bdd_backend_tests;
    use crate::random_bitvectors;

    ldd_bdd_backend_tests!(
        test_random_cube_iter_all => check_random_cube_iter_all,
        test_random_cube_iter => check_random_cube_iter,
    );

    /// Returns a backend with five variables, their numbers and their functions.
    fn with_vars<B: BddBackend>(new_bdd_backend: fn() -> B) -> (B, Vec<VarNo>, Vec<B::Bdd>) {
        let backend = new_bdd_backend();
        let numbers: Vec<VarNo> = backend
            .add_vars((0..5).map(|i| format!("x{i}")).collect())
            .unwrap()
            .collect();
        let variables = numbers.iter().map(|&var| backend.var(var).unwrap()).collect();
        (backend, numbers, variables)
    }

    fn check_random_cube_iter_all<L: LddBackend, B: BddBackend>(_ldd: &L, new_bdd_backend: fn() -> B) {
        random_test(100, |rng| {
            let (backend, numbers, variables) = with_vars(new_bdd_backend);
            let set = random_bitvectors(rng, 5, 20);
            println!("Set: {:?}", set.iter().format_with(", ", |v, f| f(&FormatConfig(v))));

            let bdd = bdd_from_iter(&backend, &variables, set.iter()).unwrap();

            // Check that the cube iterator yields all the expected cubes
            let mut seen = HashSet::new();
            for bits in CubeIterAll::new(&backend, &bdd, &numbers) {
                let bits = bits.expect("Failed to iterate cubes");

                println!("Cube: {}", FormatConfig(&bits));
                assert!(!bits.contains(&OptBool::None), "Cube has no don't cares:");
                assert!(set.contains(&bits), "Cube {} not in expected set", FormatConfig(&bits));
                assert!(
                    seen.insert(bits.clone()),
                    "Duplicate cube found: {}",
                    FormatConfig(&bits)
                );
            }

            let cubes: Vec<Vec<OptBool>> = CubeIterAll::new(&backend, &bdd, &numbers)
                .collect::<Result<Vec<_>, _>>()
                .expect("Failed to iterate cubes");
            for cube in &set {
                let found = cubes.iter().find(|bits| *bits == cube);
                assert!(found.is_some(), "Expected cube {} not found", FormatConfig(cube));
            }
        })
    }

    fn check_random_cube_iter<L: LddBackend, B: BddBackend>(_ldd: &L, new_bdd_backend: fn() -> B) {
        random_test(100, |rng| {
            let (backend, numbers, variables) = with_vars(new_bdd_backend);
            let set = random_bitvectors(rng, 5, 20);
            println!("Set: {:?}", set.iter().format_with(", ", |v, f| f(&FormatConfig(v))));

            let bdd = bdd_from_iter(&backend, &variables, set.iter()).unwrap();

            // Check that it does not yield duplicates, and that the cubes cover the function.
            let mut seen = HashSet::new();
            let mut covered = backend.f();
            for cube in CubeIter::new(&backend, &bdd, &numbers) {
                let (bits, cube) = cube.expect("Failed to iterate cubes");
                println!("Cube: {}", FormatConfig(&bits));

                assert!(
                    seen.insert(bits.clone()),
                    "Duplicate cube found: {}",
                    FormatConfig(&bits)
                );
                covered = backend.or(&covered, &cube).unwrap();
            }
            assert!(covered == bdd, "The cubes do not cover the function");
        })
    }
}
