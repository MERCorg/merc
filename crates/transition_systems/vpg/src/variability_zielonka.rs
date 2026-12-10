//! To keep with the theory, we use capitalized variable names for sets of vertices.
//! Authors: Maurice Laveaux, Sjef van Loo, Erik de Vink and Tim A.C. Willemse
#![allow(nonstandard_style)]

use bitvec::bitvec;
use bitvec::order::Lsb0;
use bitvec::vec::BitVec;
use log::debug;
use log::info;
use log::trace;
use oxidd::util::OptBool;

use merc_symbolic::BddBackend;
use merc_symbolic::BddOps;
use merc_symbolic::FormatConfig;
use merc_symbolic::FormatConfigSet;
use merc_utilities::MercError;
use merc_utilities::Timing;

use crate::PG;
use crate::Player;
use crate::Priority;
use crate::Projected;
use crate::Repeat;
use crate::Set;
use crate::Solver;
use crate::Submap;
use crate::VariabilityParityGame;
use crate::VariabilityPredecessors;
use crate::VertexIndex;
use crate::VpgSolver;
use crate::combine;
use crate::compute_reachable;
use crate::project_variability_parity_games_iter;
use crate::solve_priority_promotion;
use crate::solve_zielonka;
use crate::x_and_not_x;

/// Solves the given variability parity game using the specified Zielonka algorithm variant.
pub fn solve_variability_zielonka<B: BddBackend>(
    game: &VariabilityParityGame<B>,
    variant: VpgSolver,
    alternative_solving: bool,
) -> Result<[Submap<B>; 2], MercError> {
    debug_assert!(game.is_vpg_total()?, "Zielonka solver requires a total parity game");

    let mut zielonka = VariabilityZielonkaSolver::new(game, alternative_solving);

    // Determine the initial set of vertices V
    let V = Submap::new(
        game.backend(),
        if alternative_solving {
            game.backend().t()
        } else {
            game.configuration().clone()
        },
        game.num_of_vertices(),
    );

    let full_V = V.clone();
    let (W0, W1) = match variant {
        VpgSolver::Family => zielonka.solve_recursive(V, 0)?,
        VpgSolver::FamilyOptimisedLeft => zielonka.zielonka_family_optimised(V, 0)?,
        VpgSolver::Product => {
            panic!("Product-based Zielonka is implemented in solve_product_zielonka");
        }
    };

    debug!("recursive calls" = zielonka.recursive_calls; "Performed {} recursive calls", zielonka.recursive_calls);
    if cfg!(debug_assertions) {
        zielonka.check_partition(&W0, &W1, &full_V)?;
    }

    let (W0, W1) = if alternative_solving {
        // Intersect the results with the game's configuration
        let config = game.configuration();
        (W0.and_function(config)?, W1.and_function(config)?)
    } else {
        (W0, W1)
    };

    Ok([W0, W1])
}

/// The solution of one configuration: its cube, as bits and as BDD, and the winning sets of both players.
pub type ProjectedSolution<B> = (Vec<OptBool>, <B as BddOps>::Bdd, [Set; 2]);

/// Solves the given variability parity game using the product-based Zielonka algorithm.
pub fn solve_variability_product_zielonka<'a, B: BddBackend>(
    vpg: &'a VariabilityParityGame<B>,
    solver: Solver,
    timing: &'a Timing,
) -> impl Iterator<Item = Result<ProjectedSolution<B>, MercError>> + 'a {
    project_variability_parity_games_iter(vpg, timing).map(move |result| {
        match result {
            Ok((Projected { bits, bdd, game }, timing)) => {
                let (reachable_pg, projection) = timing.measure("reachable", || compute_reachable(&game));

                debug!("Solving projection on {}...", FormatConfig(&bits));

                // We cannot yet construct a strategy for the VPG solver.
                let (pg_solution, _) = match solver {
                    Solver::Zielonka => solve_zielonka(&reachable_pg, false),
                    Solver::PriorityPromotion => solve_priority_promotion(&reachable_pg, false),
                };
                let mut new_solution = [
                    bitvec![usize, Lsb0; 0; vpg.num_of_vertices()],
                    bitvec![usize, Lsb0; 0; vpg.num_of_vertices()],
                ];
                for v in game.iter_vertices() {
                    if let Some(proj_v) = projection[*v] {
                        // Vertex is reachable in the projection, set its solution
                        if pg_solution[0][proj_v] {
                            new_solution[0].set(*v, true);
                        }
                        if pg_solution[1][proj_v] {
                            new_solution[1].set(*v, true);
                        }
                    }
                }

                Ok((bits, bdd, new_solution))
            }
            Err(result) => Err(result),
        }
    })
}

/// Verifies that the solution obtained from the variability product-based Zielonka solver
/// is consistent with the solution of the variability parity game.
pub fn verify_variability_product_zielonka_solution<B: BddBackend>(
    vpg: &VariabilityParityGame<B>,
    solution: &[Submap<B>; 2],
    timing: &Timing,
) -> Result<(), MercError> {
    info!("Verifying variability product-based Zielonka solution...");
    let backend = vpg.backend();
    solve_variability_product_zielonka(vpg, Solver::Zielonka, timing).try_for_each(|res| {
        match res {
            Ok((bits, cube, pg_solution)) => {
                for v in vpg.iter_vertices() {
                    if pg_solution[0][*v] {
                        // Won by Even
                        assert!(
                            !backend.is_false(&backend.and(&solution[0][v], &cube)?),
                            "Projection {}, vertex {v} is won by even in the product, but not in the vpg",
                            FormatConfig(&bits)
                        );
                    }

                    if pg_solution[1][*v] {
                        // Won by Odd
                        assert!(
                            !backend.is_false(&backend.and(&solution[1][v], &cube)?),
                            "Projection {}, vertex {v} is won by odd in the product, but not in the vpg",
                            FormatConfig(&bits)
                        );
                    }
                }

                Ok(())
            }
            Err(res) => Err(res),
        }
    })?;

    Ok(())
}

struct VariabilityZielonkaSolver<'a, B: BddBackend> {
    game: &'a VariabilityParityGame<B>,

    /// Instead of solving the game only for the valid configurations, solve for
    /// all configurations and then restrict the result at the end.
    alternative_solving: bool,

    /// Reused temporary queue for attractor computation.
    temp_queue: Vec<VertexIndex>,

    /// Keep track of the vertices in the temp_queue above in the attractor computation.
    temp_vertices: BitVec<usize, Lsb0>,

    /// Stores the predecessors of the game.
    predecessors: VariabilityPredecessors<B>,

    /// Temporary storage for vertices per priority.
    priority_vertices: Vec<Vec<VertexIndex>>,

    /// The BDD function representing the universe configuration.
    true_bdd: B::Bdd,

    /// The BDD function representing the empty configuration.
    false_bdd: B::Bdd,

    /// Keeps track of the total number of recursive calls.
    recursive_calls: usize,
}

impl<'a, B: BddBackend> VariabilityZielonkaSolver<'a, B> {
    /// Creates a new VariabilityZielonkaSolver for the given game.
    pub(crate) fn new(game: &'a VariabilityParityGame<B>, alternative_solving: bool) -> Self {
        // Keep track of the vertices for each priority
        let mut priority_vertices = Vec::new();

        for v in game.iter_vertices() {
            let prio = game.priority(v);

            while prio >= priority_vertices.len() {
                priority_vertices.push(Vec::new());
            }

            priority_vertices[prio].push(v);
        }

        Self {
            game,
            temp_queue: Vec::new(),
            temp_vertices: BitVec::repeat(false, game.num_of_vertices()),
            predecessors: VariabilityPredecessors::new(game),
            priority_vertices,
            recursive_calls: 0,
            alternative_solving,
            true_bdd: game.backend().t(),
            false_bdd: game.backend().f(),
        }
    }

    /// Returns the configurations that the game is solved for, see [`Self::alternative_solving`].
    fn universe(&self) -> &B::Bdd {
        if self.alternative_solving {
            &self.true_bdd
        } else {
            self.game.configuration()
        }
    }

    /// Solves the variability parity game for the given set of vertices V.
    fn solve_recursive(&mut self, gamma: Submap<B>, depth: usize) -> Result<(Submap<B>, Submap<B>), MercError> {
        self.recursive_calls += 1;

        // For debugging mostly
        let indent = Repeat::new(" ", depth);

        #[cfg(debug_assertions)]
        let gamma_copy = gamma.clone();

        // 1. if \gamma == \epsilon then
        if gamma.is_all_empty_set() {
            return Ok((gamma.clone(), gamma));
        }

        // 5. m := max { p(v) | v in V && \gamma(v) \neq \emptyset }
        let highest_prio = self.get_highest_prio(&gamma);

        // 6. x := m mod 2
        let x = Player::from_priority(highest_prio);
        let not_x = x.opponent();

        // 7. \mu := lambda v in V. bigcup { \gamma(v) | p(v) = m }
        let mut mu = Submap::new(self.game.backend(), self.false_bdd.clone(), self.game.num_of_vertices());

        self.game.backend().with_bdd_ops(|ops| {
            for v in &self.priority_vertices[*highest_prio] {
                mu.set(ops, *v, gamma[*v].clone());
            }
        });

        debug!(
            "|gamma| = {}, m = {}, l = {}, x = {}, |mu| = {}",
            gamma.number_of_non_empty(),
            highest_prio,
            self.get_lowest_prio(&gamma),
            x,
            mu.number_of_non_empty()
        );

        trace!("{indent}Vertices in gamma: {:?}", gamma);
        trace!("{indent}Vertices in mu: {:?}", mu);
        let alpha = self.attractor(x, &gamma, mu)?;
        trace!("{indent}Vertices in alpha: {:?}", alpha);

        // 9. (omega'_0, omega'_1) := solve(\gamma \ \alpha)
        debug!(
            "{indent}zielonka_family(gamma \\ alpha), |alpha| = {}",
            alpha.number_of_non_empty()
        );
        let (omega1_0, omega1_1) = self.solve_recursive(gamma.clone().minus(&alpha)?, depth + 1)?;

        let (mut omega1_x, omega1_not_x) = x_and_not_x(omega1_0, omega1_1, x);
        if omega1_not_x.is_all_empty_set() {
            // 11. omega_x := omega'_x \cup alpha
            omega1_x = omega1_x.or(&alpha)?;
            // 20. return (omega_0, omega_1)
            Ok(combine(omega1_x, omega1_not_x, x))
        } else {
            // 14. \beta := attr_notalpha(\omega'_notx)
            let beta = self.attractor(not_x, &gamma, omega1_not_x)?;
            // 15. (omega''_0, omega''_1) := solve(gamma \ beta)
            debug!(
                "{indent}solve_rec(gamma \\ beta), |beta| = {}",
                beta.number_of_non_empty()
            );
            trace!("{indent}Vertices in beta: {:?}", beta);

            let (omega2_0, omega2_1) = self.solve_recursive(gamma.minus(&beta)?, depth + 1)?;

            // 17. omega''_notx := omega''_notx \cup \beta
            let (omega2_x, mut omega2_not_x) = x_and_not_x(omega2_0, omega2_1, x);
            omega2_not_x = omega2_not_x.or(&beta)?;

            // 20. return (omega_0, omega_1)
            #[cfg(debug_assertions)]
            self.check_partition(&omega2_x, &omega2_not_x, &gamma_copy)?;
            Ok(combine(omega2_x, omega2_not_x, x))
        }
    }

    /// Left-optimised Zielonka solver that has improved theoretical complexity, but might be slower in practice.
    fn zielonka_family_optimised(
        &mut self,
        gamma: Submap<B>,
        depth: usize,
    ) -> Result<(Submap<B>, Submap<B>), MercError> {
        self.recursive_calls += 1;
        let indent = Repeat::new(" ", depth);
        #[cfg(debug_assertions)]
        let gamma_copy = gamma.clone();

        // 1. if \gamma == \epsilon then
        if gamma.is_all_empty_set() {
            // 2. return (\epsilon, \epsilon)
            return Ok((gamma.clone(), gamma));
        }

        // 5. m := max { p(v) | v in V && \gamma(v) \neq \emptyset }
        let highest_prio = self.get_highest_prio(&gamma);

        // 6. x := m mod 2
        let x = Player::from_priority(highest_prio);
        let not_x = x.opponent();

        // 7. C := { c in \bigC | exists v in V : p(v) = m && c in \gamma(v) }
        // 8. \mu := lambda v in V. bigcup { \gamma(v) | p(v) = m }
        let mut mu = Submap::new(self.game.backend(), self.false_bdd.clone(), self.game.num_of_vertices());

        let mut C = self.false_bdd.clone();

        self.game.backend().with_bdd_ops(|ops| -> Result<(), MercError> {
            for v in &self.priority_vertices[*highest_prio] {
                mu.set(ops, *v, gamma[*v].clone());
                C = ops.or(&C, &gamma[*v])?;
            }

            Ok(())
        })?;

        debug!(
            "{indent}|gamma| = {}, m = {}, l = {}, x = {}, |mu| = {}",
            gamma.number_of_non_empty(),
            highest_prio,
            self.get_lowest_prio(&gamma),
            x,
            mu.number_of_non_empty()
        );

        // 9. alpha := attr_x(\mu).
        trace!("{indent}gamma: {:?}", gamma);
        trace!(
            "{indent}C: {}",
            FormatConfigSet::new(self.game.backend(), &C, self.game.variables())
        );
        let alpha = self.attractor(x, &gamma, mu)?;
        trace!("{indent}alpha: {:?}", alpha);

        // 10. (omega'_0, omega'_1) := solve(gamma \ alpha)
        debug!(
            "{indent}zielonka_family_opt(gamma \\ alpha) |alpha| = {}",
            alpha.number_of_non_empty()
        );
        let (omega1_0, omega1_1) = self.zielonka_family_optimised(gamma.clone().minus(&alpha)?, depth + 1)?;

        // omega_prime[not_x] restricted to (gamma \ C)
        let C_restricted = self.game.backend().diff(self.universe(), &C)?;

        let (mut omega1_x, omega1_not_x) = x_and_not_x(omega1_0, omega1_1, x);
        let omega1_not_x_restricted = omega1_not_x.clone().minus_function(&C_restricted)?;

        // 10.
        if omega1_not_x_restricted.is_all_empty_set() {
            // 11. omega'_x := omega'_x \cup A
            omega1_x = omega1_x.or(&alpha)?;
            #[cfg(debug_assertions)]
            self.check_partition(&omega1_x, &omega1_not_x, &gamma_copy)?;

            // 22. return (omega_0, omega_1)
            Ok(combine(omega1_x, omega1_not_x, x))
        } else {
            // C' := { c in C | exists v: c in omega'_not_x(v) }
            let C1 = self.game.backend().with_bdd_ops(|ops| -> Result<_, MercError> {
                let mut C1 = self.false_bdd.clone();
                for (_v, func) in omega1_not_x.iter() {
                    C1 = ops.or(&C1, func)?;
                }
                ops.and(&C1, &C)
            })?;

            // beta := attr_not_x(omega'_not_x | C')
            let C1_restricted = self.game.backend().diff(self.universe(), &C1)?;

            let omega1_not_x_restricted1 = omega1_not_x.clone().minus_function(&C1_restricted)?;
            trace!("{indent}omega'_notx_restricted: {:?}", omega1_not_x_restricted1);
            let alpha1 = self.attractor(not_x, &gamma, omega1_not_x_restricted1)?;
            trace!("{indent}alpha': {:?}", alpha1);

            // Solve on (gamma | C') \ alpha'
            let gamma_restricted = gamma.minus_function(&C1_restricted)?;

            debug!("{indent}zielonka_family_opt((gamma | C') \\ alpha')");
            let (omega2_0, omega2_1) = self.zielonka_family_optimised(gamma_restricted.minus(&alpha1)?, depth + 1)?;

            // 18. omega'_x := omega'_x\C' cup alpha\C' cup omega''_x
            // 19. omega_not_x := omega'_not_x\C' cup omega''_x cup beta
            let (omega2_x, omega2_not_x) = x_and_not_x(omega2_0, omega2_1, x);
            let omega1_x_restricted = omega1_x.minus_function(&C1)?;
            let omega1_not_x_restricted = omega1_not_x.minus_function(&C1)?;

            let alpha_restricted = alpha.minus_function(&C1)?;
            let omega2_x_result = omega2_x.or(&omega1_x_restricted.or(&alpha_restricted)?)?;
            let omega2_not_x_result = omega2_not_x.or(&omega1_not_x_restricted)?.or(&alpha1)?;

            debug!("{indent}return (omega''_0, omega''_1)");
            Ok(combine(omega2_x_result, omega2_not_x_result, x))
        }
    }

    /// Computes the attractor for `player` to the set `A` within the set of vertices `gamma`.
    ///
    /// # Details
    ///
    /// The definition of the attractor is as follows:
    ///     Attrx,γ (β) = intersection { α ⊆ γ | ∀v ∈ V, c ∈ C: (c ∈ β(v) ⇒ c ∈ α(v)) ∧
    ///          (v ∈ Vx ∧ (∃w ∈ V : v c −→ γ w ∧ c ∈ α(w)) ⇒ c ∈ α(v)) ∧
    ///          (v ∈ V¯x ∧ (∀w ∈ V : v c −→ γ w ⇒ c ∈ α(w)) ⇒ c ∈ α(v)) }
    ///
    /// The relation to the implementation is not entirely straightforward. The player `x` is called alpha here, and A is the beta set.
    fn attractor(&mut self, alpha: Player, gamma: &Submap<B>, mut A: Submap<B>) -> Result<Submap<B>, MercError> {
        // 2. Queue Q := {v \in V | A(v) != \emptyset }
        debug_assert!(
            self.temp_queue.is_empty(),
            "temp_queue should be empty at the start of attractor computation"
        );

        let game = self.game;
        let universe = if self.alternative_solving {
            &self.true_bdd
        } else {
            game.configuration()
        };
        let temp_queue = &mut self.temp_queue;
        let temp_vertices = &mut self.temp_vertices;
        let predecessors = &self.predecessors;

        game.backend().with_bdd_ops(|ops| -> Result<(), MercError> {
            for v in A.iter_vertices(ops) {
                temp_queue.push(v);

                // temp_vertices keeps track of which vertices are in the queue.
                temp_vertices.set(*v, true);
            }

            // 4. While Q not empty do
            // 5. w := Q.pop()
            while let Some(w) = temp_queue.pop() {
                temp_vertices.set(*w, false);

                // For every v \in Ew do
                for (v, edge_configuration) in predecessors.predecessors(w) {
                    let mut a = ops.and3(&gamma[v], &A[w], edge_configuration)?;

                    if !ops.is_false(&a) {
                        // 7. if v in V_\alpha
                        if game.owner(v) == alpha {
                            // 8. a := gamma(v) \intersect \theta(v, w) \intersect A(w)
                            // This assignment has already been computed above.
                        } else {
                            // 10. a := gamma(v)
                            a = gamma[v].clone();
                            debug_assert!(
                                ops.is_subset(&a, universe)?,
                                "gamma(v) should only contain configurations of the universe"
                            );

                            // 11. for w' \in vE such that gamma(v) && theta(v, w') && \gamma(w') != \emptyset do
                            for edge_w1 in game.outgoing_edges(v) {
                                let enabled = ops.and(edge_w1.label(), &gamma[edge_w1.to()])?;

                                if ops.intersects(&gamma[v], &enabled)? {
                                    // 12. a := a && ((C \ (theta(v, w') && \gamma(w'))) \cup A(w')), which is
                                    // a && (theta(v, w') && gamma(w') => A(w')) since a is contained in C.
                                    a = ops.and_imp(&a, &enabled, &A[edge_w1.to()])?;
                                }
                            }
                        }

                        // 15. a \ A(v) != \emptyset
                        if !ops.is_subset(&a, &A[v])? {
                            // 16. A(v) := A(v) \cup a
                            let update = ops.or(&A[v], &a)?;
                            A.set(ops, v, update);

                            // 17. if v not in Q then Q.push(v)
                            if !temp_vertices[*v] {
                                temp_queue.push(v);
                                temp_vertices.set(*v, true);
                            }
                        }
                    }
                }
            }

            Ok(())
        })?;

        debug_assert!(
            !self.temp_vertices.any(),
            "temp_vertices should be empty after attractor computation"
        );

        Ok(A)
    }

    /// Returns the highest priority occurring in the given set of vertices V.
    fn get_highest_prio(&self, V: &Submap<B>) -> Priority {
        let highest = self.game.backend().with_bdd_ops(|ops| {
            V.iter_vertices(ops)
                .map(|v| *self.game.priority(v))
                .max()
                .unwrap_or(usize::MIN)
        });
        Priority::new(highest)
    }

    /// Returns the lowest priority occurring in the given set of vertices V.
    ///
    /// Only used for debug logging, so it is kept out of the hot path.
    fn get_lowest_prio(&self, V: &Submap<B>) -> Priority {
        let lowest = self.game.backend().with_bdd_ops(|ops| {
            V.iter_vertices(ops)
                .map(|v| *self.game.priority(v))
                .min()
                .unwrap_or(usize::MAX)
        });
        Priority::new(lowest)
    }

    /// Checks that the sets W0 and W1 form a  partition w.r.t the submap V, i.e., their union is V and their intersection is empty.
    fn check_partition(&self, W0: &Submap<B>, W1: &Submap<B>, V: &Submap<B>) -> Result<(), MercError> {
        self.game.backend().with_bdd_ops(|ops| -> Result<(), MercError> {
            for v in V.iter_vertices(ops) {
                // The union of both solutions should be the entire set of vertices.
                assert!(
                    ops.or(&W0[v], &W1[v])? == V[v],
                    "The union of both solutions should be the entire set of vertices, but vertex {v} is missing."
                );

                assert!(
                    ops.is_false(&ops.and(&W0[v], &W1[v])?),
                    "The intersection of both solutions should be empty, but vertex {v} has non-empty intersection."
                );
            }

            Ok(())
        })
    }
}

#[cfg(test)]
mod tests {
    use merc_io::DumpFiles;
    use merc_symbolic::BddBackend;
    use merc_utilities::Timing;
    use merc_utilities::random_test;

    use crate::VpgSolver;
    use crate::random_variability_parity_game;
    use crate::solve_variability_zielonka;
    use crate::verify_variability_product_zielonka_solution;
    use crate::write_vpg;
    use merc_symbolic::bdd_backend_tests;

    bdd_backend_tests!(
        test_random_variability_parity_game_solve => check_random_variability_parity_game_solve,
        test_random_variability_parity_game_solve_optimised_left
            => check_random_variability_parity_game_solve_optimised_left,
        test_random_variability_parity_game_solve_optimised_left_alternative_solving_agrees_with_family
            => check_random_variability_parity_game_solve_optimised_left_alternative_solving_agrees_with_family,
    );

    fn check_random_variability_parity_game_solve<B: BddBackend>(new_bdd_backend: fn() -> B) {
        random_test(100, |rng| {
            let files = DumpFiles::new("test_random_variability_parity_game_solve");

            let vpg = random_variability_parity_game(&new_bdd_backend(), rng, true, 20, 3, 3, 3).unwrap();

            files.dump("input.vpg", |w| write_vpg(w, &vpg)).unwrap();

            let solution = solve_variability_zielonka(&vpg, VpgSolver::Family, false).unwrap();
            verify_variability_product_zielonka_solution(&vpg, &solution, &Timing::new()).unwrap();
        })
    }

    fn check_random_variability_parity_game_solve_optimised_left<B: BddBackend>(new_bdd_backend: fn() -> B) {
        random_test(100, |rng| {
            let files = DumpFiles::new("test_random_variability_parity_game_solve_optimised_left");

            let vpg = random_variability_parity_game(&new_bdd_backend(), rng, true, 20, 3, 3, 3).unwrap();

            files.dump("input.vpg", |w| write_vpg(w, &vpg)).unwrap();

            let solution = solve_variability_zielonka(&vpg, VpgSolver::FamilyOptimisedLeft, false).unwrap();
            let solution_expected = solve_variability_zielonka(&vpg, VpgSolver::Family, false).unwrap();

            assert_eq!(solution[0], solution_expected[0]);
            assert_eq!(solution[1], solution_expected[1]);
        })
    }

    fn check_random_variability_parity_game_solve_optimised_left_alternative_solving_agrees_with_family<
        B: BddBackend,
    >(
        new_bdd_backend: fn() -> B,
    ) {
        random_test(50, |rng| {
            let files = DumpFiles::new("test_random_variability_parity_game_solve_optimised_left_alternative_solving");

            let vpg = random_variability_parity_game(&new_bdd_backend(), rng, true, 20, 3, 3, 3).unwrap();

            files.dump("input.vpg", |w| write_vpg(w, &vpg)).unwrap();

            let solution = solve_variability_zielonka(&vpg, VpgSolver::FamilyOptimisedLeft, true).unwrap();
            let solution_expected = solve_variability_zielonka(&vpg, VpgSolver::Family, true).unwrap();

            assert_eq!(
                solution[0], solution_expected[0],
                "FamilyOptimisedLeft (alternative_solving=true) disagrees with Family on the Even winning region"
            );
            assert_eq!(
                solution[1], solution_expected[1],
                "FamilyOptimisedLeft (alternative_solving=true) disagrees with Family on the Odd winning region"
            );
        })
    }
}
