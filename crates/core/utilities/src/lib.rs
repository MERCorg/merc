#![doc = include_str!("../README.md")]
#![forbid(unsafe_code)]

#[macro_use]
mod cast_macro;

mod debug_trace;
mod error;
mod fixed_cache_policy;
mod fixed_size_cache;
mod fresh_name;
mod generational_index;
mod helper;
mod kani_rng;
mod operator_chain;
mod optimized_boolean;
mod permutation;
mod pest_display_pair;
mod random_test;
mod recycle_vec;
mod scopes;
mod sharded_counter;
mod slot_list;
mod snapshot;
mod source_map;
mod span;
mod tagged_index;
mod tagged_ptr;
mod test_logger;
mod timing;
mod traversal;

pub use error::MercError;
pub use fixed_cache_policy::CachePolicy;
pub use fixed_cache_policy::FifoPolicy;
pub use fixed_cache_policy::LruPolicy;
pub use fixed_cache_policy::NoPolicy;
pub use fixed_size_cache::FixedSizeCache;
pub use fresh_name::FreshNameGenerator;
pub use generational_index::GenerationCounter;
pub use generational_index::GenerationalIndex;
pub use helper::PhantomUnsend;
pub use helper::PhantomUnsync;
pub use operator_chain::BinaryChain;
pub use operator_chain::ChainIter;
pub use operator_chain::ChainStack;
pub use operator_chain::unique_chain_operands;
pub use optimized_boolean::Boolean;
pub use optimized_boolean::BooleanChain;
pub use optimized_boolean::optimized_and;
pub use optimized_boolean::optimized_conjunction;
pub use optimized_boolean::optimized_conjunction_chain;
pub use optimized_boolean::optimized_disjunction;
pub use optimized_boolean::optimized_disjunction_chain;
pub use optimized_boolean::optimized_implies;
pub use optimized_boolean::optimized_not;
pub use optimized_boolean::optimized_or;
pub use permutation::is_valid_permutation;
pub use pest_display_pair::DisplayPair;
pub use random_test::random_test;
pub use random_test::random_test_threads;
pub use scopes::ScopeIndex;
pub use scopes::ScopeTag;
pub use scopes::Scopes;
pub use sharded_counter::ShardedCounter;
pub use slot_list::SlotList;
pub use snapshot::check_snapshot;
pub use source_map::SourceId;
pub use source_map::SourceMap;
pub use span::Span;
pub use span::Spanned;
pub use span::respan;
pub use tagged_index::IdAllocator;
pub use tagged_index::MercIndex;
pub use tagged_index::TagIndex;
pub use tagged_ptr::AtomicTaggedPtr;
pub use tagged_ptr::AtomicTaggedUsize;
pub use test_logger::silence_ena_logging;
pub use test_logger::test_logger;
pub use test_logger::test_threads;
pub use timing::Timing;
pub use traversal::Step;
pub use traversal::TermTraverse;
pub use traversal::Visit;

#[cfg(kani)]
pub use kani_rng::*;
