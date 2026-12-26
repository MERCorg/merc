use std::collections::HashMap;
use std::collections::HashSet;

use merc_syntax::ActDecl;
use merc_syntax::IdDecl;
use merc_syntax::ProcDecl;
use merc_syntax::ProcessExpr;
use merc_syntax::SortExpression;
use merc_syntax::SourceMap;
use merc_syntax::UntypedProcessSpecification;

use merc_typecheck::DataSpecification;
use merc_typecheck::NumberEncoding;
use merc_typecheck::TypingInfo;
use merc_typecheck::internal::ResolvedSortId;
use merc_typecheck::internal::add_context_sorts;
use merc_typecheck::internal::checking;

use crate::ProcessError;
use crate::ProcessTyping;
use crate::check;
use crate::disambiguation;

/// A type-checked mCRL2 process specification.
pub struct ProcessSpecification {
    /// The original specification, *minus* its data specification.
    spec: UntypedProcessSpecification,
    data: DataSpecification,
    /// Every process-body expression's `TypingInfo`.
    typing: TypingInfo,
    /// What the type checker resolved, for lowering.
    process_typing: ProcessTyping,
}

impl ProcessSpecification {
    /// Prefer [`Self::from_untyped_with`] with a real `sources`.
    pub fn from_untyped(spec: UntypedProcessSpecification) -> Result<Self, ProcessError> {
        Self::from_untyped_with(spec, NumberEncoding::default(), &mut SourceMap::new())
    }

    /// Type checks the given untyped process specification.
    ///
    /// Type checks the data specification first, see
    /// [`DataSpecification::from_untyped_with`], and then type checks every
    /// process and action declaration against it. The sorts that these use are context sorts of the
    /// data specification.
    pub fn from_untyped_with(
        mut spec: UntypedProcessSpecification,
        encoding: NumberEncoding,
        sources: &mut SourceMap,
    ) -> Result<Self, ProcessError> {
        // Semantic-aware disambiguation first.
        disambiguation::disambiguate_process_specification(&mut spec);

        // Resolve all process variables to ensure each one has a unique
        // identifier before further checking.
        crate::variable_resolution::resolve_process_variables(&mut spec);

        let data_spec = std::mem::take(&mut spec.data_specification);
        let mut data = DataSpecification::from_untyped_with(data_spec, encoding, sources)?;

        let tables = DeclarationTables::build(&mut data, &spec)?;
        let (typing, process_typing) = check::check_process_specification(&mut data, &tables, &spec)?;
        add_context_sorts(&mut data, process_typing.sorts(), process_typing.expressions.iter())?;

        Ok(ProcessSpecification {
            spec,
            data,
            typing,
            process_typing,
        })
    }

    /// The checked data specification.
    pub fn data_specification(&self) -> &DataSpecification {
        &self.data
    }

    /// Consumes `self`, returning the checked data specification.
    pub fn into_data_specification(self) -> DataSpecification {
        self.data
    }

    /// The `glob` declarations, in scope in every process body and in `init`.
    pub fn global_variables(&self) -> &[IdDecl] {
        &self.spec.global_variables
    }

    /// The `act` declarations.
    pub fn action_declarations(&self) -> &[ActDecl] {
        &self.spec.action_declarations
    }

    /// The `proc` declarations.
    pub fn process_declarations(&self) -> &[ProcDecl] {
        &self.spec.process_declarations
    }

    /// The `init` process, if the specification declares one. Absent is not itself an error: a
    /// library-only specification with no `init` is legitimate.
    pub fn init(&self) -> Option<&ProcessExpr> {
        self.spec.init.as_ref()
    }

    /// What the type checker resolved in the process declarations and `init`, which a lowering of
    /// this specification to terms needs.
    pub fn process_typing(&self) -> &ProcessTyping {
        &self.process_typing
    }

    /// Every checked expression's typing across the *whole* specification: every data equation
    /// (see [`DataSpecification::typing_info`]) plus every expression checked outside the data
    /// specification, span-keyed so hover/go-to-definition can look up a sub-expression by source
    /// position anywhere in the document (see [`TypingInfo::at_offset`]).
    pub fn typing_info(&self) -> TypingInfo {
        let mut info = self.data.typing_info();
        info.merge(self.typing.clone());
        info
    }
}

/// The resolved `act`/`proc` declaration tables, built once by [`Self::build`] and used by
/// [`super::check`]'s scoped walk to resolve every `Action`/`Id` process-expression node it
/// reaches, and by [`super::process_specification`] to check each declaration's own body against
/// its own parameters.
pub(super) struct DeclarationTables<'a> {
    /// Resolved sort of each `glob` declaration, parallel to `spec.global_variables`.
    pub(super) global_sorts: Vec<ResolvedSortId>,
    /// Every process declaration, in declaration order, with its resolved parameter sorts.
    pub(super) processes: Vec<ProcessDeclaration<'a>>,
    /// name -> indices into `processes` declaring it.
    pub(super) processes_by_name: HashMap<String, Vec<usize>>,
    /// The `act` declaration table, shared with `merc_formula` via [`checking::ActionTable`].
    pub(super) actions: checking::ActionTable,
}

/// A `proc` declaration together with the resolved sorts of its parameters.
pub(super) struct ProcessDeclaration<'a> {
    pub(super) declaration: &'a ProcDecl,
    /// The resolved sort of each parameter, parallel to `declaration.params`.
    pub(super) parameter_sorts: Vec<ResolvedSortId>,
}

impl ProcessDeclaration<'_> {
    /// The resolved sort of the parameter named `name`, if the process declares one.
    pub(super) fn parameter_sort(&self, name: &str) -> Option<ResolvedSortId> {
        self.declaration
            .params
            .iter()
            .zip(&self.parameter_sorts)
            .find(|(param, _)| param.identifier.node == name)
            .map(|(_, &sort)| sort)
    }
}

impl<'a> DeclarationTables<'a> {
    fn build(data: &mut DataSpecification, spec: &'a UntypedProcessSpecification) -> Result<Self, ProcessError> {
        let actions = checking::ActionTable::build(data, &spec.action_declarations, resolve_declared_sort)?;

        let mut processes = Vec::with_capacity(spec.process_declarations.len());
        let mut processes_by_name: HashMap<String, Vec<usize>> = HashMap::new();
        for (index, decl) in spec.process_declarations.iter().enumerate() {
            let mut parameter_sorts = Vec::with_capacity(decl.params.len());
            let mut seen = HashSet::new();
            for param in &decl.params {
                if !seen.insert(param.identifier.as_str()) {
                    return Err(ProcessError::DuplicateProcessParameter {
                        process: decl.identifier.node.clone(),
                        name: param.identifier.node.clone(),
                        span: param.identifier.span.clone(),
                    });
                }
                parameter_sorts.push(resolve_declared_sort(data, &param.sort)?);
            }
            processes_by_name
                .entry(decl.identifier.node.clone())
                .or_default()
                .push(index);
            processes.push(ProcessDeclaration {
                declaration: decl,
                parameter_sorts,
            });
        }

        // A name declared as both an action and a process would make `Action(name, args)`
        // (used for both an action instance and a positional process instantiation, see the crate
        // README) permanently ambiguous between the two tables. Iterated in source order, not via
        // `actions_by_name`'s (unordered) keys, so which conflicting name gets reported is
        // deterministic.
        for decl in &spec.action_declarations {
            if processes_by_name.contains_key(&decl.identifier.node) {
                return Err(ProcessError::ActionAndProcessConflict {
                    name: decl.identifier.node.clone(),
                    span: decl.identifier.span.clone(),
                });
            }
        }

        let mut global_sorts = Vec::with_capacity(spec.global_variables.len());
        let mut seen_globals = HashSet::new();
        for decl in &spec.global_variables {
            if !seen_globals.insert(decl.identifier.as_str()) {
                return Err(ProcessError::DuplicateGlobalVariable {
                    name: decl.identifier.node.clone(),
                    span: decl.identifier.span.clone(),
                });
            }
            global_sorts.push(resolve_declared_sort(data, &decl.sort)?);
        }

        Ok(DeclarationTables {
            global_sorts,
            processes,
            processes_by_name,
            actions,
        })
    }
}

/// Resolves a sort expression occurring in an `act`/`proc`/`glob` declaration: rejects an
/// anonymous `struct` (never legal here), then defers to
/// [`DataSpecification::resolve_declared_sort`] for the rest.
pub(super) fn resolve_declared_sort(
    data: &mut DataSpecification,
    sort: &SortExpression,
) -> Result<ResolvedSortId, ProcessError> {
    checking::resolve_declared_sort(data, sort, |span| ProcessError::AnonymousStructInDeclaration { span })
}
