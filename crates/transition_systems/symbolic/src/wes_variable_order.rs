//! The weighted event span metric WES(1) of Siminiceanu and Ciardo, *New Metrics for Static Variable
//! Ordering in Decision Diagrams*, TACAS 2006 (`docs/papers/`), and a variable order that minimises it.

use log::info;
use rand::RngExt;
use rand::SeedableRng;
use rand::rngs::StdRng;

use crate::ReadWritePattern;

/// The number of annealing steps per pair of positions, see [`wes_order`].
const STEPS_PER_PAIR: usize = 50;

/// The ratio between the final and the initial temperature of the annealing.
const FINAL_TEMPERATURE_RATIO: f64 = 1e-4;

/// The events of the metric and the order they are evaluated in.
///
/// An event is a distinct set of positions that a summand reads or writes. A level is a position in
/// the decision diagram, where level 0 is the root; the paper numbers the levels the other way around,
/// from `K` at the root to `1` at the bottom.
struct Events {
    /// The positions of every event.
    positions: Vec<Vec<usize>>,

    /// The events that contain a position, for every position.
    of_position: Vec<Vec<usize>>,

    /// The number of positions `K`.
    num_positions: usize,
}

impl Events {
    /// Returns the distinct, non-empty sets of positions that `patterns` read or write.
    fn new(patterns: &[ReadWritePattern], num_positions: usize) -> Self {
        let mut positions: Vec<Vec<usize>> = patterns
            .iter()
            .map(|pattern| {
                let mut used: Vec<usize> = pattern.read_positions().chain(pattern.write_positions()).collect();
                used.sort_unstable();
                used.dedup();
                used
            })
            .filter(|used| !used.is_empty())
            .collect();
        positions.sort_unstable();
        positions.dedup();

        let mut of_position = vec![Vec::new(); num_positions];
        for (event, used) in positions.iter().enumerate() {
            for &position in used {
                of_position[position].push(event);
            }
        }

        Self {
            positions,
            of_position,
            num_positions,
        }
    }

    /// Returns the term of `event` in WES(1) when position `p` is stored at level `level[p]`:
    /// `(Top(e) / (K/2)) · (Top(e) − Bot(e) + 1) / (K · |E|)`, with the levels of the paper.
    fn term(&self, event: usize, level: &[usize]) -> f64 {
        let mut highest = usize::MAX; // closest to the root
        let mut lowest = 0;
        for &position in &self.positions[event] {
            highest = highest.min(level[position]);
            lowest = lowest.max(level[position]);
        }

        let k = self.num_positions as f64;
        let top = k - highest as f64; // the level of the paper
        let span = (lowest - highest + 1) as f64;
        (top / (k / 2.0)) * span / (k * self.positions.len() as f64)
    }
}

/// Returns WES(1) of the order `order`, where `order[level]` is the position stored at `level`, for
/// the events of `patterns`. Lower is better: the events span few levels, and lie low in the diagram.
#[cfg(test)]
pub fn wes(patterns: &[ReadWritePattern], order: &[usize]) -> f64 {
    let events = Events::new(patterns, order.len());
    let level = levels(order);
    (0..events.positions.len())
        .map(|event| events.term(event, &level))
        .sum()
}

/// Returns an order of `num_positions` positions that minimises WES(1) for the events of `patterns`,
/// by simulated annealing from the identity order, as suggested by the paper.
///
/// A step swaps the positions at two random levels, and is kept when it lowers the metric, or with
/// probability `exp(−Δ/T)` otherwise. The temperature starts at the average increase of a random
/// step and decreases geometrically over `STEPS_PER_PAIR · K²` steps. The random generator has a
/// fixed seed, so the order is the same on every run.
pub fn wes_order(patterns: &[ReadWritePattern], num_positions: usize) -> Vec<usize> {
    let mut order: Vec<usize> = (0..num_positions).collect();
    if num_positions < 2 {
        return order;
    }

    let events = Events::new(patterns, num_positions);
    let mut level = levels(&order);
    let mut terms: Vec<f64> = (0..events.positions.len())
        .map(|event| events.term(event, &level))
        .collect();
    let mut cost: f64 = terms.iter().sum();
    let initial = cost;

    let mut best = order.clone();
    let mut best_cost = cost;

    // Marks the events that a step changes, so that an event with both swapped positions is
    // evaluated once; the stamp of a step is its number.
    let mut stamp = vec![usize::MAX; events.positions.len()];
    let mut changed: Vec<(usize, f64)> = Vec::new();

    let mut rng = StdRng::seed_from_u64(0);

    // Swaps the positions at levels `a` and `b`, and returns the change of the metric, keeping the
    // new terms of the changed events in `changed`.
    let mut step = |order: &mut Vec<usize>,
                    level: &mut Vec<usize>,
                    terms: &[f64],
                    changed: &mut Vec<(usize, f64)>,
                    number: usize,
                    a: usize,
                    b: usize|
     -> f64 {
        let (p, q) = (order[a], order[b]);
        order.swap(a, b);
        level[p] = b;
        level[q] = a;

        changed.clear();
        let mut delta = 0.0;
        for &position in &[p, q] {
            for &event in &events.of_position[position] {
                if stamp[event] != number {
                    stamp[event] = number;
                    let term = events.term(event, level);
                    delta += term - terms[event];
                    changed.push((event, term));
                }
            }
        }
        delta
    };

    // The initial temperature: the average increase of random steps, each undone again.
    let samples = 1000;
    let mut increase = 0.0;
    let mut increases = 0;
    for number in 0..samples {
        let (a, b) = random_pair(&mut rng, num_positions);
        let delta = step(&mut order, &mut level, &terms, &mut changed, number, a, b);
        step(
            &mut order,
            &mut level,
            &terms,
            &mut changed,
            usize::MAX - 1 - number,
            a,
            b,
        );
        if delta > 0.0 {
            increase += delta;
            increases += 1;
        }
    }
    if increases == 0 {
        return order;
    }
    let initial_temperature = increase / increases as f64;

    let steps = STEPS_PER_PAIR * num_positions * num_positions;
    let cooling = FINAL_TEMPERATURE_RATIO.powf(1.0 / steps as f64);
    let mut temperature = initial_temperature;
    for number in samples..samples + steps {
        let (a, b) = random_pair(&mut rng, num_positions);
        let delta = step(&mut order, &mut level, &terms, &mut changed, number, a, b);
        if delta <= 0.0 || rng.random_range(0.0..1.0) < (-delta / temperature).exp() {
            for &(event, term) in &changed {
                terms[event] = term;
            }
            cost += delta;
            if cost < best_cost {
                best_cost = cost;
                best.clone_from(&order);
            }
        } else {
            // Undo the swap; the terms were not updated.
            let (p, q) = (order[a], order[b]);
            order.swap(a, b);
            level[p] = b;
            level[q] = a;
        }
        temperature *= cooling;
    }

    info!(
        "WES(1) of {} event(s) over {} position(s): {:.4} for the given order, {:.4} after {} annealing step(s)",
        events.positions.len(),
        num_positions,
        initial,
        best_cost,
        steps
    );
    best
}

/// Returns the level of every position in `order`.
fn levels(order: &[usize]) -> Vec<usize> {
    let mut level = vec![0; order.len()];
    for (l, &position) in order.iter().enumerate() {
        level[position] = l;
    }
    level
}

/// Returns two distinct random levels below `n`.
fn random_pair(rng: &mut StdRng, n: usize) -> (usize, usize) {
    let a = rng.random_range(0..n);
    let mut b = rng.random_range(0..n - 1);
    if b >= a {
        b += 1;
    }
    (a, b)
}

#[cfg(test)]
mod tests {
    use merc_explore::validate_permutation;

    use super::ReadWritePattern;
    use super::wes;
    use super::wes_order;

    /// Two chains of events, interleaved in the identity order: `0-2-4` and `1-3-5`.
    fn patterns() -> Vec<ReadWritePattern> {
        vec![
            ReadWritePattern::from_indices(6, &[0], &[2]).unwrap(),
            ReadWritePattern::from_indices(6, &[2], &[4]).unwrap(),
            ReadWritePattern::from_indices(6, &[1], &[3]).unwrap(),
            ReadWritePattern::from_indices(6, &[3], &[5]).unwrap(),
        ]
    }

    #[test]
    fn test_wes_order_is_a_permutation_that_does_not_increase_wes() {
        let order = wes_order(&patterns(), 6);
        validate_permutation(&order, 6).unwrap();

        let identity: Vec<usize> = (0..6).collect();
        assert!(wes(&patterns(), &order) < wes(&patterns(), &identity));
    }

    #[test]
    fn test_wes_prefers_low_events() {
        // The same event, once at the bottom and once at the top of the order.
        let patterns = vec![ReadWritePattern::from_indices(4, &[0], &[1]).unwrap()];
        assert!(wes(&patterns, &[2, 3, 0, 1]) < wes(&patterns, &[0, 1, 2, 3]));
    }
}
