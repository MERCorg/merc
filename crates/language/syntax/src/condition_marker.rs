//! Workaround for the quadratic/exponential PEG backtracking of `ProcExprIf`/`ProcExprIfThen`.
//!
//! Both rules start with a `DataExpr` that is only known to be a condition once its `->` is
//! found, and `DataExpr` shares its `+`, `.` and `||` tokens with the process operators. Pest
//! therefore walks the rest of a long operand chain at every operand position (quadratic), and
//! the optional `<>` tail of a bare condition makes chains of conditions exponential.
//!
//! Before parsing, a linear scan over the source inserts [`COND_MARKER`] in front of every
//! condition, or [`ELSE_MARKER`] when the condition has a matching `<>`. The grammar requires
//! these markers before it attempts `DataExpr` (and before the `<>` tail), so every other
//! position fails immediately. [`with_markers`] maps the spans of the parsed tree back to the
//! original text afterwards.
//!
//! A condition is a `DataExprUnit`, as in mCRL2's grammar (`DataExprUnit '->' ProcExpr`), so the
//! scan places a marker only where a unit starts that is followed by `->`. The `DataExpr` that the
//! grammar then parses after the marker ends at that `->`. A marker in front of a longer data
//! expression would change the AST: in `c | a . P + (x == 3) -> q` it would make
//! `a . P + (x == 3)` the condition, since `.` and `+` are also data operators. A missing marker
//! makes the parse fail.
//! There is no fallback to the unmarked text, so scan gaps surface as parse errors, and the
//! positions in such errors refer to the marked text.

use std::ops::Range;

use crate::Bound;
use crate::Keyword;
use crate::OffsetSpans;
use crate::PROC_EXPR_KEYWORDS;
use crate::Quantifier;

// Keyword spellings as constants, so that they can be used as `match` patterns.
const INIT: &str = Keyword::Init.name();
const WHR: &str = Keyword::Whr.name();
const END: &str = Keyword::End.name();
const LAMBDA: &str = Keyword::Lambda.name();
const DIST: &str = Keyword::Dist.name();
const FORALL: &str = Quantifier::Forall.name();
const EXISTS: &str = Quantifier::Exists.name();
const SUM: &str = Bound::Sum.name();

/// Private-use codepoint marking the start of a condition without a matching `<>`. Must match
/// `CondMarker` in the grammar.
const COND_MARKER: char = '\u{E000}';

/// Private-use codepoint marking the start of a condition with a matching `<>`. Must match
/// `ElseMarker` in the grammar.
const ELSE_MARKER: char = '\u{E001}';

/// Keywords that start a section whose contents are not process expressions.
const DATA_SECTION_KEYWORDS: &[&str] = &[
    Keyword::Sort.name(),
    Keyword::Cons.name(),
    Keyword::Map.name(),
    Keyword::Glob.name(),
    Keyword::Act.name(),
    Keyword::Var.name(),
    Keyword::Eqn.name(),
];

/// Keywords that start a section containing process expressions.
const PROCESS_SECTION_KEYWORDS: &[&str] = &[Keyword::Proc.name(), Keyword::Init.name()];

/// Keywords whose parenthesised argument is a process expression.
const PROCESS_OPERATOR_KEYWORDS: &[&str] = &[
    Keyword::Hide.name(),
    Keyword::Block.name(),
    Keyword::Allow.name(),
    Keyword::Comm.name(),
    Keyword::Rename.name(),
];

fn is_data_section_keyword(text: &str) -> bool {
    DATA_SECTION_KEYWORDS.contains(&text)
}

fn is_process_section_keyword(text: &str) -> bool {
    PROCESS_SECTION_KEYWORDS.contains(&text)
}

fn is_process_operator_keyword(text: &str) -> bool {
    PROCESS_OPERATOR_KEYWORDS.contains(&text)
}

/// Keywords that can never occur inside a data expression, so a data expression run ends there.
///
/// `tau` and `delta` are excluded: the grammar's `Id` accepts them, so pest may still parse them
/// as part of a condition, and stopping here would move the marker and change the AST.
fn is_stop_keyword(text: &str) -> bool {
    (PROC_EXPR_KEYWORDS.contains(&text) && text != Keyword::Tau.name() && text != Keyword::Delta.name())
        || is_data_section_keyword(text)
        || is_process_section_keyword(text)
}

/// Multi-character tokens, longest first, so that e.g. `->` is not read as `-` and `>`.
const OPERATORS: &[&str] = &[
    "||_", "||", "|>", "<>", "<|", "<<", "<=", ">=", "==", "!=", "=>", "->", "&&", "++",
];

/// Returns the source text with condition markers inserted, together with the sorted byte offsets
/// of the inserted markers in the *marked* text, or `None` when there is no condition to mark.
///
/// Walks the tokens once. At every position where a process operand may start it computes where
/// the `DataExprUnit` that starts there ends ([`unit_end`]); if it is followed by `->` the
/// position is a condition.
pub fn mark_process_conditions(source: &str) -> Option<(String, Vec<usize>)> {
    let tokens = tokenize(source);
    let (matching, process_like) = match_brackets(source, &tokens);

    // Conditions found so far as (byte offset in `source`, has a matching `<>`).
    let mut insertions: Vec<(usize, bool)> = Vec::new();
    // Conditions still waiting for a `<>`, innermost last, as (bracket depth, index into `insertions`).
    let mut pending_ifs: Vec<(usize, usize)> = Vec::new();
    let mut depth = 0;
    // Per bracket depth: whether the bracket contains process expressions. Argument lists and
    // sets contain data and sorts instead, where a `->` is not a condition.
    let mut proc_ctx = vec![true];
    // Whether the scan is inside a `proc` or `init` section.
    let mut in_proc = false;
    // Whether the current token can start a process operand.
    let mut operand = false;

    let mut i = 0;
    while i < tokens.len() {
        let text = &source[tokens[i].clone()];

        if is_data_section_keyword(text) {
            in_proc = false;
        } else if is_process_section_keyword(text) {
            in_proc = true;
        }

        if in_proc && operand && proc_ctx[depth] {
            // The unit starting here is a condition iff it is followed by `->`.
            if let Some(end) = unit_end(source, &tokens, &matching, &process_like, i)
                && end < tokens.len()
                && &source[tokens[end].clone()] == "->"
            {
                // Skip the condition itself; the process operand after the `->` is scanned next.
                insertions.push((tokens[i].start, false));
                pending_ifs.push((depth, insertions.len() - 1));
                i = end + 1;
                continue;
            }
        }

        let was_operand = operand;
        // `=` only declares a process at the top level; inside brackets it is an assignment.
        operand =
            (text == "=" && depth == 0) || matches!(text, "," | "+" | "." | "|" | "||" | "||_" | "<<" | "<>" | INIT);
        match text {
            "(" | "[" | "{" => {
                depth += 1;
                // Brackets around a process operand, or the arguments of the operators that take a
                // process as operand, contain process expressions.
                let process = text == "("
                    && (was_operand || i > 0 && is_process_operator_keyword(&source[tokens[i - 1].clone()]));
                proc_ctx.push(process);
                operand = process;
            }
            ")" | "]" | "}" => {
                pending_ifs.retain(|&(d, _)| d < depth);
                if depth > 0 {
                    depth -= 1;
                    proc_ctx.pop();
                }
            }
            ";" => pending_ifs.clear(),
            // A `<>` closes the nearest enclosing condition of the same bracket level.
            "<>" => {
                if let Some(&(_, index)) = pending_ifs.last().filter(|&&(d, _)| d == depth) {
                    pending_ifs.pop();
                    insertions[index].1 = true;
                }
            }
            _ => {}
        }
        i += 1;
    }

    if insertions.is_empty() {
        return None;
    }

    // Insert the markers, recording where they end up in the marked text.
    let mut marked = String::with_capacity(source.len() + insertions.len() * COND_MARKER.len_utf8());
    let mut offsets = Vec::with_capacity(insertions.len());
    let mut last = 0;
    for (at, has_else) in insertions {
        marked.push_str(&source[last..at]);
        offsets.push(marked.len());
        marked.push(if has_else { ELSE_MARKER } else { COND_MARKER });
        last = at;
    }
    marked.push_str(&source[last..]);
    Some((marked, offsets))
}

/// Runs `parse` on `spec` with condition markers inserted (if there are any), and maps the spans
/// of the result back to offsets in `spec`.
///
/// The offset of a marked position is corrected by the length of the markers that precede it.
pub fn with_markers<T: OffsetSpans, E>(spec: &str, parse: impl FnOnce(&str) -> Result<T, E>) -> Result<T, E> {
    let Some((marked, offsets)) = mark_process_conditions(spec) else {
        return parse(spec);
    };

    let mut result = parse(&marked)?;
    let len = COND_MARKER.len_utf8();
    let correct = |offset: usize| offset - len * offsets.partition_point(|&at| at < offset);
    result.map_spans(&mut |span| {
        span.start = correct(span.start);
        span.end = correct(span.end);
    });
    Ok(result)
}

/// Index of the first token after the `DataExprUnit` that starts at `start`, or `None` when no
/// unit starts there: prefixes (`!`, `-`, `#`, and the binders `forall`, `exists` and `lambda`
/// with their variables), a primary (an identifier, a number, or a bracketed group that is not
/// `process_like`, see [`match_brackets`]), and postfixes (application, function update and
/// `whr … end`).
fn unit_end(
    source: &str,
    tokens: &[Range<usize>],
    matching: &[Option<usize>],
    process_like: &[bool],
    start: usize,
) -> Option<usize> {
    let text = |j: usize| &source[tokens[j].clone()];
    // The index after the bracketed group that opens at `j`, if it is data.
    let group_end = |j: usize| -> Option<usize> {
        if process_like[j] {
            return None;
        }
        matching[j].map(|close| close + 1)
    };

    let mut j = start;
    // Prefixes.
    loop {
        match text(j) {
            "!" | "-" | "#" => j += 1,
            FORALL | EXISTS | LAMBDA => {
                // The variables end at the `.` of the binder.
                j += 1;
                while j < tokens.len() && text(j) != "." {
                    j += 1;
                }
                j += 1;
            }
            _ => break,
        }
        if j >= tokens.len() {
            return None;
        }
    }

    // The primary.
    let first = text(j);
    j = match first {
        "(" | "[" | "{" => group_end(j)?,
        _ if first
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'\'')
            && !is_stop_keyword(first) =>
        {
            j + 1
        }
        _ => return None,
    };

    // Postfixes.
    while j < tokens.len() {
        match text(j) {
            "(" | "[" => j = group_end(j)?,
            WHR => {
                // Skip to the matching `end`, past the `whr … end` pairs nested in the assignments.
                let mut nesting = 1usize;
                j += 1;
                while j < tokens.len() && nesting > 0 {
                    match text(j) {
                        WHR => nesting += 1,
                        END => nesting -= 1,
                        _ => {}
                    }
                    j += 1;
                }
            }
            _ => break,
        }
    }
    Some(j)
}

/// For every opening bracket, the index of its closing bracket (if any), and whether it is
/// `process_like`: a `(` group that contains, directly or in a nested group, tokens that can never
/// occur in a data expression, such as the `=` of a process assignment or an empty argument list.
fn match_brackets(source: &str, tokens: &[Range<usize>]) -> (Vec<Option<usize>>, Vec<bool>) {
    let mut matching = vec![None; tokens.len()];
    let mut process_like = vec![false; tokens.len()];
    let mut stack: Vec<usize> = Vec::new();
    for (index, token) in tokens.iter().enumerate() {
        match &source[token.clone()] {
            "(" | "[" | "{" => stack.push(index),
            ")" | "]" | "}" => {
                if let Some(open) = stack.pop() {
                    matching[open] = Some(index);
                    // An empty application `f()` is not a data expression.
                    process_like[open] |= open + 1 == index && &source[tokens[open].clone()] == "(";
                    if let Some(&parent) = stack.last() {
                        process_like[parent] |= process_like[open];
                    }
                }
            }
            "=" | "->" | "<>" | SUM | DIST | "|" | "||_" | "<<" | "@" => {
                if let Some(&open) = stack.last() {
                    process_like[open] |= &source[tokens[open].clone()] == "(";
                }
            }
            _ => {}
        }
    }
    (matching, process_like)
}

/// Splits `source` into identifier/number tokens, [`OPERATORS`] and single characters, skipping
/// whitespace and `%` comments. Returns the byte range of every token.
fn tokenize(source: &str) -> Vec<Range<usize>> {
    let bytes = source.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'\'';
    let mut tokens = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        let len = if b.is_ascii_whitespace() {
            i += 1;
            continue;
        } else if b == b'%' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        } else if is_id(b) {
            bytes[i..].iter().take_while(|&&c| is_id(c)).count()
        } else if let Some(op) = OPERATORS.iter().find(|op| source[i..].starts_with(**op)) {
            op.len()
        } else {
            // Single (possibly multi-byte) character.
            source[i..].chars().next().map_or(1, char::len_utf8)
        };
        tokens.push(i..i + len);
        i += len;
    }
    tokens
}

#[cfg(test)]
mod tests {
    use std::ops::ControlFlow;

    use crate::ProcessExprKind;
    use crate::Traverse;
    use crate::UntypedProcessSpecification;

    /// A chain that is exponential for the unmarked grammar, with spans that must still refer to
    /// the original text.
    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn long_condition_chain_parses_with_correct_spans() {
        let terms: Vec<String> = (0..200).map(|i| format!("(v == {i}) -> a{i}(v) . P(v)")).collect();
        let spec = format!("act a0: Nat;\nproc P(v: Nat) = {};\ninit P(0);", terms.join(" + "));
        let parsed = UntypedProcessSpecification::parse(&spec).unwrap();
        let body = &parsed.process_declarations[0].body;
        assert_eq!(&spec[body.span.start..body.span.end], terms.join(" + "));
        // Every guard is parsed as a condition without an else branch.
        let mut conditions = 0;
        body.visit::<(), _>(|node| {
            if let ProcessExprKind::Condition { else_, .. } = &node.node {
                assert!(else_.is_none());
                conditions += 1;
            }
            ControlFlow::Continue(())
        });
        assert_eq!(conditions, 200);
    }

    /// The condition of `->` is a unit, as in mCRL2: in `c(3) | a(x) . P(x) + (x == 3) -> e`
    /// the condition is `(x == 3)`, and `c(3) | a(x)` is a multi-action.
    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn condition_is_a_unit() {
        let spec = "act a, c: Nat; e;\nproc P(x: Nat) = c(3) | a(x) . P(x) + (x == 3) -> e;\ninit P(1);";
        let parsed = UntypedProcessSpecification::parse(spec).unwrap();
        assert_eq!(
            parsed.process_declarations[0].body.to_string(),
            "(((c(3) | a(x)) . P(x)) + ((x == 3) -> (e)))"
        );
    }

    /// `x -> y -> a <> b <> e` pairs the first `<>` with `y` and the second with `x`, as mCRL2 does.
    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn dangling_else_binds_to_nearest_if() {
        let spec = "act a, b, e;\nproc P(x, y: Bool) = x -> y -> a <> b <> e;\ninit P(true, true);";
        let parsed = UntypedProcessSpecification::parse(spec).unwrap();
        assert_eq!(
            parsed.process_declarations[0].body.to_string(),
            "(x -> ((y -> (a) <> (b))) <> (e))"
        );
    }
}
