use log::debug;
use oxidd::util::OptBool;

use merc_lts::LTS;
use merc_lts::LabelledTransitionSystem;
use merc_lts::LtsBuilderMem;
use merc_lts::TransitionLabel;
use merc_symbolic::BddBackend;
use merc_symbolic::CubeIterAll;
use merc_symbolic::FormatConfigSet;
use merc_symbolic::support;
use merc_utilities::MercError;
use merc_utilities::Timing;

use crate::FeatureDiagram;
use crate::FeatureTransitionSystem;
use crate::FeaturedLabel;

/// Projects all configurations of a featured transition system into standard labelled transition systems.
pub fn project_feature_transition_system_iter<'a, L: TransitionLabel, B: BddBackend>(
    backend: &'a B,
    fts: &'a FeatureTransitionSystem<L, B>,
    fd: &'a FeatureDiagram<B>,
    timing: &'a Timing,
) -> impl Iterator<Item = Result<(ProjectedLts<L, B>, &'a Timing), MercError>> {
    CubeIterAll::new(backend, fd.configuration(), fd.variables()).map(move |cube| {
        let cube = cube?;

        let bdd = backend.cube(fd.variables(), &cube)?;

        let lts = timing.measure("project", || -> Result<_, MercError> {
            project_feature_transition_system(backend, fts, &bdd)
        })?;

        Ok((ProjectedLts { bits: cube, bdd, lts }, timing))
    })
}

/// A projected configuration of a featured transition system.
pub struct ProjectedLts<L: TransitionLabel, B: BddBackend> {
    pub bits: Vec<OptBool>,
    pub bdd: B::Bdd,
    pub lts: LabelledTransitionSystem<FeaturedLabel<L, B>>,
}

/// Projects a featured transition system onto a specific feature selection, resulting in a standard labelled transition system.
pub fn project_feature_transition_system<L: TransitionLabel, B: BddBackend>(
    backend: &B,
    fts: &FeatureTransitionSystem<L, B>,
    feature_selection: &B::Bdd,
) -> Result<LabelledTransitionSystem<FeaturedLabel<L, B>>, MercError> {
    let mut builder = LtsBuilderMem::new(fts.labels().to_vec(), Vec::new());

    debug!(
        "Projecting on feature selection {}",
        FormatConfigSet::new(backend, feature_selection, &support(backend, feature_selection))
    );

    let builder_labels = builder.label_indices(fts.labels());
    let labels = fts
        .labels()
        .iter()
        .map(|label| -> Result<bool, MercError> {
            // Check if the edge is enabled by the feature selection, if so, include it.
            let result = !backend.is_false(&backend.and(feature_selection, label.feature_expr())?);
            debug!("Label {} is included: {}", label, result);

            Ok(result)
        })
        .collect::<Result<Vec<_>, _>>()?;

    for v in fts.iter_states() {
        for edge in fts.outgoing_transitions(v) {
            if labels[edge.label] {
                builder.add_transition_index(v, builder_labels[edge.label.value()], edge.to);
            }
        }
    }

    Ok(builder.finish(fts.initial_state_index(), false))
}
