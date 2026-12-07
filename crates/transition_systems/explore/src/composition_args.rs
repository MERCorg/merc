//! Command line arguments for the hide, allow and comm operators of a parallel composition.

use std::path::Path;
use std::path::PathBuf;

use merc_syntax::CommExpr;
use merc_syntax::MultiActionLabel;
use merc_syntax::parse_action_names;
use merc_syntax::parse_allow_action_names;
use merc_syntax::parse_comm_expr_set;
use merc_utilities::MercError;

/// The operators of hide(H, allow(A, comm(C, P_0 || ... || P_n))), given inline or read from files.
#[derive(clap::Args, Debug)]
pub struct CompositionArgs {
    /// Determines the outermost hide operator.
    #[arg(long)]
    hide: Option<String>,

    /// Reads the hide operator from a file.
    #[arg(long)]
    hide_file: Option<PathBuf>,

    /// Determines the action names for the allow operator.
    #[arg(long)]
    allow: Option<String>,

    /// Reads the allow operator from a file.
    #[arg(long)]
    allow_file: Option<PathBuf>,

    /// Determines the communication expressions for the comm operator.
    #[arg(long)]
    comm: Option<String>,

    /// Reads the comm operator from a file.
    #[arg(long)]
    comm_file: Option<PathBuf>,
}

/// The parsed operators of [`CompositionArgs`].
pub struct CompositionOperators {
    pub hide: Vec<String>,
    pub allow: Vec<MultiActionLabel>,
    pub comm: Vec<CommExpr>,
}

impl CompositionArgs {
    /// Parses the operators; the inline and file arguments of one operator are combined.
    pub fn parse(&self) -> Result<CompositionOperators, MercError> {
        Ok(CompositionOperators {
            hide: parse_operator("hide", self.hide.as_deref(), self.hide_file.as_deref(), parse_action_names)?,
            allow: parse_operator(
                "allow",
                self.allow.as_deref(),
                self.allow_file.as_deref(),
                parse_allow_action_names,
            )?,
            comm: parse_operator("comm", self.comm.as_deref(), self.comm_file.as_deref(), parse_comm_expr_set)?,
        })
    }
}

/// Parses the inline argument and the contents of the file argument of operator `name` with `parse`.
fn parse_operator<T, E: std::fmt::Display>(
    name: &str,
    inline: Option<&str>,
    file: Option<&Path>,
    parse: impl Fn(&str) -> Result<Vec<T>, E>,
) -> Result<Vec<T>, MercError> {
    let mut result = match inline {
        Some(arg) => parse(arg).map_err(|e| format!("Failed to parse --{name} argument:\n{e}"))?,
        None => Vec::new(),
    };

    if let Some(file) = file {
        if !file.is_file() {
            return Err(format!("--{name}-file path is not an existing file: {}", file.display()).into());
        }
        let contents = std::fs::read_to_string(file)?;
        result.extend(parse(&contents).map_err(|e| format!("Failed to parse --{name}-file argument:\n{e}"))?);
    }

    Ok(result)
}
