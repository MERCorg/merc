use std::collections::HashSet;
use std::ops::ControlFlow;

use merc_data::DataExpression;
use merc_data::DataExpressionKind;
use merc_data::DataExpressionRef;
use merc_typecheck::NumberEncoding;
use merc_utilities::Step;
use merc_utilities::TermTraverse;

use crate::system_symbols::C_DUB;
use crate::system_symbols::C_NAT;

/// Determines the number encoding of already lowered `expressions`, from the constructors that
/// their numbers use.
///
/// The binary encoding is recognised by its `@cDub` and `@cNat` constructors. The constant `@c1`
/// is no evidence, since the machine-word encoding declares it as well. When `expressions` contain
/// neither, the encoding cannot be determined and the default [`NumberEncoding::MachineWord`] is
/// returned, which is the encoding the mCRL2 toolset uses.
pub fn number_encoding<I>(expressions: I) -> NumberEncoding
where
    I: IntoIterator<Item = DataExpression>,
{
    let expressions: Vec<DataExpression> = expressions.into_iter().collect();
    // Terms are maximally shared, so a subexpression that was seen before is pruned.
    let mut visited: HashSet<DataExpressionRef<'_>> = HashSet::new();

    for expression in &expressions {
        let binary = expression.copy().visit_with((), |expr, _kind, context| {
            if !visited.insert(expr.copy()) {
                return ControlFlow::Continue(Step::Prune);
            }
            // The visit does not visit the head of an application, which is the function symbol
            // of a number constructor, so the head is checked here.
            match expr.data_head().kind() {
                DataExpressionKind::FunctionSymbol(symbol) if matches!(symbol.name().value(), C_DUB | C_NAT) => {
                    ControlFlow::Break(())
                }
                _ => ControlFlow::Continue(Step::Into(context)),
            }
        });
        if binary.is_some() {
            return NumberEncoding::Binary;
        }
    }

    NumberEncoding::MachineWord
}

#[cfg(test)]
mod tests {
    use merc_data::DataExpression;
    use merc_syntax::DataExpr;
    use merc_syntax::SourceMap;
    use merc_syntax::UntypedDataSpecification;
    use merc_typecheck::DataSpecification;
    use merc_typecheck::NumberEncoding;

    use crate::lower_data_specification;
    use crate::lower_expression;
    use crate::number_encoding;

    fn typed(encoding: NumberEncoding) -> DataSpecification {
        let untyped = UntypedDataSpecification::parse("map n: Nat; p: Pos;").unwrap();
        DataSpecification::from_untyped_with(untyped, encoding, &mut SourceMap::new()).unwrap()
    }

    /// The lowered literal `5`, in the given encoding.
    fn number(encoding: NumberEncoding) -> DataExpression {
        let mut spec = typed(encoding);
        let typed = spec.typecheck_expression(&DataExpr::parse("5").unwrap()).unwrap();
        lower_expression(&spec, &typed)
    }

    /// Every constructor, mapping and equation side of the complete lowered specification, which
    /// includes the system defined numbers.
    fn lowered_specification(encoding: NumberEncoding) -> Vec<DataExpression> {
        let lowered = lower_data_specification(&typed(encoding));
        let equations = lowered.equations().iter().flat_map(|equation| {
            equation
                .condition()
                .into_iter()
                .chain([equation.lhs(), equation.rhs()])
                .map(|expression| expression.protect())
                .collect::<Vec<_>>()
        });
        lowered
            .constructors()
            .iter()
            .chain(lowered.mappings())
            .map(|symbol| DataExpression::from(symbol.clone()))
            .chain(equations)
            .collect()
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_number_encoding_of_literal_is_its_encoding() {
        for encoding in [NumberEncoding::Binary, NumberEncoding::MachineWord] {
            assert_eq!(number_encoding([number(encoding)]), encoding);
        }
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_number_encoding_of_lowered_specification_is_its_encoding() {
        for encoding in [NumberEncoding::Binary, NumberEncoding::MachineWord] {
            assert_eq!(number_encoding(lowered_specification(encoding)), encoding);
        }
    }

    #[test]
    fn test_number_encoding_without_numbers_is_machine_word() {
        assert_eq!(number_encoding([]), NumberEncoding::MachineWord);
    }
}
