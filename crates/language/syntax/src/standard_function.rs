use std::fmt;

/// The functions of the standard sorts that have no operator syntax, as the bundled specifications
/// in [spec](crate::spec) declare them.
///
/// Their names are ordinary identifiers to the parser, which a specification can also use for a
/// variable or for a function with other argument sorts. An application of one is therefore not a
/// syntax node of its own, but an application of an identifier, see
/// [DataExpr::standard](crate::DataExpr::standard).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum StandardFunction {
    Abs,
    BagToSet,
    Ceil,
    Count,
    Exp,
    Floor,
    Head,
    If,
    IntToNat,
    IntToPos,
    IntToReal,
    Max,
    Min,
    NatToInt,
    NatToPos,
    NatToReal,
    Pick,
    PosToInt,
    PosToNat,
    PosToReal,
    Pred,
    RealToInt,
    RealToNat,
    RealToPos,
    Rhead,
    Round,
    Rtail,
    SetToBag,
    Sqrt,
    Succ,
    Tail,
}

impl StandardFunction {
    /// All standard functions.
    pub const ALL: &[StandardFunction] = &[
        StandardFunction::Abs,
        StandardFunction::BagToSet,
        StandardFunction::Ceil,
        StandardFunction::Count,
        StandardFunction::Exp,
        StandardFunction::Floor,
        StandardFunction::Head,
        StandardFunction::If,
        StandardFunction::IntToNat,
        StandardFunction::IntToPos,
        StandardFunction::IntToReal,
        StandardFunction::Max,
        StandardFunction::Min,
        StandardFunction::NatToInt,
        StandardFunction::NatToPos,
        StandardFunction::NatToReal,
        StandardFunction::Pick,
        StandardFunction::PosToInt,
        StandardFunction::PosToNat,
        StandardFunction::PosToReal,
        StandardFunction::Pred,
        StandardFunction::RealToInt,
        StandardFunction::RealToNat,
        StandardFunction::RealToPos,
        StandardFunction::Rhead,
        StandardFunction::Round,
        StandardFunction::Rtail,
        StandardFunction::SetToBag,
        StandardFunction::Sqrt,
        StandardFunction::Succ,
        StandardFunction::Tail,
    ];

    /// The identifier of the function.
    pub const fn name(self) -> &'static str {
        match self {
            StandardFunction::Abs => "abs",
            StandardFunction::BagToSet => "Bag2Set",
            StandardFunction::Ceil => "ceil",
            StandardFunction::Count => "count",
            StandardFunction::Exp => "exp",
            StandardFunction::Floor => "floor",
            StandardFunction::Head => "head",
            StandardFunction::If => "if",
            StandardFunction::IntToNat => "Int2Nat",
            StandardFunction::IntToPos => "Int2Pos",
            StandardFunction::IntToReal => "Int2Real",
            StandardFunction::Max => "max",
            StandardFunction::Min => "min",
            StandardFunction::NatToInt => "Nat2Int",
            StandardFunction::NatToPos => "Nat2Pos",
            StandardFunction::NatToReal => "Nat2Real",
            StandardFunction::Pick => "pick",
            StandardFunction::PosToInt => "Pos2Int",
            StandardFunction::PosToNat => "Pos2Nat",
            StandardFunction::PosToReal => "Pos2Real",
            StandardFunction::Pred => "pred",
            StandardFunction::RealToInt => "Real2Int",
            StandardFunction::RealToNat => "Real2Nat",
            StandardFunction::RealToPos => "Real2Pos",
            StandardFunction::Rhead => "rhead",
            StandardFunction::Round => "round",
            StandardFunction::Rtail => "rtail",
            StandardFunction::SetToBag => "Set2Bag",
            StandardFunction::Sqrt => "sqrt",
            StandardFunction::Succ => "succ",
            StandardFunction::Tail => "tail",
        }
    }
}

impl fmt::Display for StandardFunction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}
