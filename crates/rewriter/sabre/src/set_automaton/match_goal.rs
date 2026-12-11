use std::cmp::min;
use std::fmt;

use crate::utilities::DataPosition;
#[cfg(not(feature = "lean"))]
use log::trace;

use super::MatchAnnouncement;
use super::MatchObligation;

/// A match goal contains a number of obligations (positions that must still be
/// matched) and the corresponding rule that can be announced as being a match.
#[derive(Clone, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct MatchGoal {
    pub obligations: Vec<MatchObligation>,
    pub announcement: MatchAnnouncement,
}

impl MatchGoal {
    pub fn new(announcement: MatchAnnouncement, obligations: Vec<MatchObligation>) -> Self {
        Self {
            obligations,
            announcement,
        }
    }

    /// Derive the greatest common prefix of the announcement and obligation positions
    /// of a list of match goals.
    pub fn greatest_common_prefix(goals: &[MatchGoal]) -> DataPosition {
        // gcp is empty if there are no match goals
        // An index rather than `first()`, and `iter()` rather than `&v`, which Aeneas models.
        if goals.is_empty() {
            return DataPosition::empty();
        }
        let first = &goals[0];

        // Initialise the prefix with the first match goal, can only shrink afterwards
        let prefix = &first.announcement.position;
        let mut gcp_length = prefix.len();

        for g in goals {
            // Compare up to gcp_length or the length of the announcement position
            let compare_length = min(gcp_length, g.announcement.position.len());
            // gcp_length shrinks if they are not the same up to compare_length
            gcp_length = MatchGoal::common_prefix_length(
                &prefix.indices()[0..compare_length],
                &g.announcement.position.indices()[0..compare_length],
            );

            for mo in g.obligations.iter() {
                // Compare up to gcp_length or the length of the match obligation position
                let compare_length = min(gcp_length, mo.position.len());
                // gcp_length shrinks if they are not the same up to compare_length
                gcp_length = MatchGoal::common_prefix_length(
                    &prefix.indices()[0..compare_length],
                    &mo.position.indices()[0..compare_length],
                );
            }
        }

        // The gcp is constructed by taking the first gcp_length indices of the first match goal prefix
        DataPosition::new(&prefix.indices()[0..gcp_length])
    }

    /// Removes the first len position indices of the match goal and obligation positions
    pub fn remove_prefix(mut goals: Vec<MatchGoal>, len: usize) -> Vec<MatchGoal> {
        for goal in goals.iter_mut() {
            // update match announcement
            goal.announcement.position = DataPosition::new(&goal.announcement.position.indices()[len..]);
            for obligation in goal.obligations.iter_mut() {
                obligation.position = DataPosition::new(&obligation.position.indices()[len..]);
            }
        }
        goals
    }

    /// Returns a Vec of partitions of match goals. This partitioning can be
    /// done in multiple ways, but currently match goals are equivalent when
    /// their match announcements have a comparable position.
    #[cfg(not(feature = "lean"))]
    pub fn partition(goals: Vec<MatchGoal>) -> Vec<Vec<MatchGoal>> {
        trace!("=== partition(match_goals = [ ===");
        for mg in &goals {
            trace!("\t {mg:?}");
        }
        trace!("]");

        // If one of the goals has a root position all goals are related.
        let partitions = if goals.iter().any(|g| g.announcement.position.is_empty()) {
            vec![goals]
        } else {
            partition_by_position(&goals)
        };

        for goals in &partitions {
            trace!("{{");
            for mg in goals {
                trace!("\t {mg:?}");
            }
            trace!("}}");
        }

        partitions
    }

    /// As the `partition` above, without the tracing and the closure, for Aeneas.
    #[cfg(feature = "lean")]
    // `Vec::new()` and `push`: Aeneas fails on `vec![..]` in a dependency crate.
    #[allow(clippy::vec_init_then_push)]
    pub fn partition(goals: Vec<MatchGoal>) -> Vec<Vec<MatchGoal>> {
        // If one of the goals has a root position all goals are related.
        let mut has_root = false;
        let mut i = 0;
        while i < goals.len() {
            if goals[i].announcement.position.is_empty() {
                has_root = true;
            }
            i += 1;
        }

        if has_root {
            // Not `vec![goals]`: Aeneas fails on `vec![..]` in a dependency crate.
            let mut partitions = Vec::new();
            partitions.push(goals);
            partitions
        } else {
            partition_by_position(&goals)
        }
    }

    /// Computes the length of the longest common prefix of two slices.
    #[cfg(not(feature = "lean"))]
    fn common_prefix_length(pos1: &[usize], pos2: &[usize]) -> usize {
        pos1.iter().zip(pos2).take_while(|(a, b)| a == b).count()
    }

    /// As the `common_prefix_length` above, with an index loop, for Aeneas.
    #[cfg(feature = "lean")]
    fn common_prefix_length(pos1: &[usize], pos2: &[usize]) -> usize {
        let mut i = 0;
        while i < pos1.len() && i < pos2.len() && pos1[i] == pos2[i] {
            i += 1;
        }
        i
    }

    /// Checks for two positions whether one is a subposition of the other.
    /// For example 2.2.3 and 2 are comparable. 2.2.3 and 1 are not.
    pub fn pos_comparable(p1: &DataPosition, p2: &DataPosition) -> bool {
        let mut index = 0;
        loop {
            if p1.len() == index || p2.len() == index {
                return true;
            }

            if p1.indices()[index] != p2.indices()[index] {
                return false;
            }
            index += 1;
        }
    }
}

/// Partitions goals that all have a non-root announcement position: goals whose
/// positions are comparable (see [`MatchGoal::pos_comparable`]) are grouped.
fn partition_by_position(goals: &[MatchGoal]) -> Vec<Vec<MatchGoal>> {
    let mut keyed: Vec<(DataPosition, usize)> = Vec::new();
    let mut i = 0;
    while i < goals.len() {
        keyed.push((goals[i].announcement.position.clone(), i));
        i += 1;
    }
    // Sort the positions (breaking ties by original goal index). They are now in depth-first order.
    keyed.sort_unstable();

    // Compute the partitions, finished when all positions are processed.
    // Every partition starts at its least position p; because `keyed` is sorted, once we find a
    // position that is not comparable to p, all subsequent positions are also not comparable.
    let mut partitions = Vec::new();
    let mut k = 0;
    while k < keyed.len() {
        let first = k;
        let mut goals_in_partition = Vec::new();
        while k < keyed.len() && MatchGoal::pos_comparable(&keyed[first].0, &keyed[k].0) {
            goals_in_partition.push(goals[keyed[k].1].clone());
            k += 1;
        }
        partitions.push(goals_in_partition);
    }

    partitions
}

impl fmt::Debug for MatchGoal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut first = true;
        for obligation in &self.obligations {
            if !first {
                write!(f, ", ")?;
            }
            write!(f, "{obligation:?}")?;
            first = false;
        }

        write!(f, " ↪ {:?}", self.announcement)
    }
}
