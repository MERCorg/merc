use std::mem::ManuallyDrop;

use merc_data::ContainerSortKind;
use merc_data::DataFunctionSymbol;
use merc_data::SortArrow;
use merc_data::SortCons;
use merc_data::SortExpression;

/// `@c0: Nat`, the binary encoding of zero (`nat.mcrl2`, `nat64.mcrl2`).
pub const C0: &str = "@c0";
/// `@c1: Pos`, the binary encoding of one (`pos.mcrl2`).
pub const C1: &str = "@c1";
/// `@cDub: Bool # Pos -> Pos`, where `@cDub(b, p)` denotes `2 * p + b` (`pos.mcrl2`).
pub const C_DUB: &str = "@cDub";
/// `@cNat: Pos -> Nat`, embeds a `Pos` into `Nat` in the binary encoding (`nat.mcrl2`).
pub const C_NAT: &str = "@cNat";
/// `@cInt: Nat -> Int`, embeds a `Nat` into `Int` (`int.mcrl2`, `int64.mcrl2`).
pub const C_INT: &str = "@cInt";
/// `@cNeg: Pos -> Int`, the negation of a `Pos` (`int.mcrl2`, `int64.mcrl2`).
pub const C_NEG: &str = "@cNeg";
/// `@cReal: Int # Pos -> Real`, the fraction of an `Int` and a `Pos` (`real.mcrl2`, `real64.mcrl2`).
pub const C_REAL: &str = "@cReal";
/// `Pos2Nat: Pos -> Nat`, embeds a `Pos` into `Nat` in the machine-word encoding, which has no
/// `@cNat` constructor (`nat64.mcrl2`).
pub const POS2NAT: &str = "Pos2Nat";
/// `@most_significant_digit_pos: @word -> Pos`, where `@most_significant_digit_pos(w)` denotes
/// `w + 1`: the leading digit of a `Pos` in bijective base 2^64 (`pos64.mcrl2`).
pub const MOST_SIGNIFICANT_DIGIT_POS: &str = "@most_significant_digit_pos";
/// `@most_significant_digit_nat: @word -> Nat`, where `@most_significant_digit_nat(w)` denotes `w`:
/// a `Nat` below 2^64 (`nat64.mcrl2`).
pub const MOST_SIGNIFICANT_DIGIT_NAT: &str = "@most_significant_digit_nat";
/// `@concat_digit_pos: Pos # @word -> Pos`, where `@concat_digit_pos(p, w)` denotes
/// `2^64 * p + w + 1` (`pos64.mcrl2`).
pub const CONCAT_DIGIT_POS: &str = "@concat_digit_pos";
/// `@concat_digit_nat: Pos # @word -> Nat`, where `@concat_digit_nat(p, w)` denotes `2^64 * p + w`:
/// a `Nat` of at least 2^64, whose high part is a `Pos` (`nat64.mcrl2`).
pub const CONCAT_DIGIT_NAT: &str = "@concat_digit_nat";

/// `[]: List(S)`, the empty list (`list.mcrl2`, `list64.mcrl2`).
pub const EMPTY_LIST: &str = "[]";
/// `{}: FSet(S)`, the empty finite set (`fset.mcrl2`, `fset64.mcrl2`).
pub const EMPTY_FSET: &str = "{}";
/// `{:}: FBag(S)`, the empty finite bag (`fbag.mcrl2`, `fbag64.mcrl2`).
pub const EMPTY_FBAG: &str = "{:}";
/// `@fset_insert: S # FSet(S) -> FSet(S)` (`fset.mcrl2`, `fset64.mcrl2`).
pub const FSET_INSERT: &str = "@fset_insert";
/// `@fbag_cinsert: S # Nat # FBag(S) -> FBag(S)` (`fbag.mcrl2`, `fbag64.mcrl2`).
pub const FBAG_CINSERT: &str = "@fbag_cinsert";
/// `@false_: S -> Bool`, the characteristic function of the empty set (`set.mcrl2`, `set64.mcrl2`).
pub const FALSE_FUNCTION: &str = "@false_";
/// `@zero_: S -> Nat`, the multiplicity function of the empty bag (`bag.mcrl2`, `bag64.mcrl2`).
pub const ZERO_FUNCTION: &str = "@zero_";
/// `@set: (S -> Bool) # FSet(S) -> Set(S)` (`set.mcrl2`, `set64.mcrl2`).
pub const SET_CONSTRUCTOR: &str = "@set";
/// `@bag: (S -> Nat) # FBag(S) -> Bag(S)` (`bag.mcrl2`, `bag64.mcrl2`).
pub const BAG_CONSTRUCTOR: &str = "@bag";

/// Declares the names of internal symbols that raising recognises and lowering never builds, and
/// lists them for the test that the standard sorts declare them.
macro_rules! internal_names {
    ($($(#[$doc:meta])* $name:ident = $value:literal;)*) => {
        $($(#[$doc])* pub const $name: &str = $value;)*

        #[cfg(test)]
        pub const INTERNAL_NAMES: &[&str] = &[$($name),*];
    };
}

internal_names! {
    /// `@pospred: Pos -> Pos` (`pos.mcrl2`, `pos64.mcrl2`).
    POSPRED = "@pospred";
    /// `@addc: Bool # Pos # Pos -> Pos` (`pos.mcrl2`).
    ADDC = "@addc";
    /// `@powerlog2: Pos -> Pos` (`pos.mcrl2`).
    POWERLOG2 = "@powerlog2";
    /// `@succ_pos: Pos -> Pos` (`pos64.mcrl2`).
    SUCC_POS = "@succ_pos";
    /// `@equals_one: Pos -> Bool` (`pos64.mcrl2`), and `@equals_one: Nat -> Bool` (`nat64.mcrl2`).
    EQUALS_ONE = "@equals_one";
    /// `@add_with_carry: Pos # Pos -> Pos` (`pos64.mcrl2`).
    ADD_WITH_CARRY = "@add_with_carry";
    /// `@plus_pos: Pos # Pos -> Pos` (`pos64.mcrl2`).
    PLUS_POS = "@plus_pos";
    /// `@times_overflow: Pos # @word # @word -> Pos` (`pos64.mcrl2`).
    TIMES_OVERFLOW = "@times_overflow";
    /// `@times_ordered: Pos # Pos -> Pos` (`pos64.mcrl2`).
    TIMES_ORDERED = "@times_ordered";
    /// `@times_whr_mult_overflow: @word # @word -> Pos` (`pos64.mcrl2`).
    TIMES_WHR_MULT_OVERFLOW = "@times_whr_mult_overflow";
    /// `@times_digit: Pos # @word -> Pos` (`pos64.mcrl2`).
    TIMES_DIGIT = "@times_digit";
    /// `@times_base: Pos -> Pos` (`pos64.mcrl2`).
    TIMES_BASE = "@times_base";
    /// `@plus_shift: Pos # Pos -> Pos` (`pos64.mcrl2`).
    PLUS_SHIFT = "@plus_shift";
    /// `@cPair: Nat # Nat -> @NatPair` (`nat.mcrl2`).
    C_PAIR = "@cPair";
    /// `@natpred: Nat -> Nat` (`nat.mcrl2`, `nat64.mcrl2`).
    NATPRED = "@natpred";
    /// `@dub: Bool # Nat -> Nat` (`nat.mcrl2`).
    DUB = "@dub";
    /// `@dubsucc: Nat -> Pos` (`nat.mcrl2`).
    DUBSUCC = "@dubsucc";
    /// `@monuspos: Pos # Pos -> Nat` (`nat.mcrl2`).
    MONUSPOS = "@monuspos";
    /// `@even: Nat -> Bool` (`nat.mcrl2`).
    EVEN = "@even";
    /// `@monus: Nat # Nat -> Nat` (`nat.mcrl2`, `nat64.mcrl2`).
    MONUS = "@monus";
    /// `@swap_zero: Nat # Nat -> Nat` (`nat.mcrl2`, `nat64.mcrl2`).
    SWAP_ZERO = "@swap_zero";
    /// `@swap_zero_add: Nat # Nat # Nat # Nat -> Nat` (`nat.mcrl2`, `nat64.mcrl2`).
    SWAP_ZERO_ADD = "@swap_zero_add";
    /// `@swap_zero_min: Nat # Nat # Nat # Nat -> Nat` (`nat.mcrl2`, `nat64.mcrl2`).
    SWAP_ZERO_MIN = "@swap_zero_min";
    /// `@swap_zero_monus: Nat # Nat # Nat # Nat -> Nat` (`nat.mcrl2`, `nat64.mcrl2`).
    SWAP_ZERO_MONUS = "@swap_zero_monus";
    /// `@sqrt_nat: Nat # Nat # Pos -> Nat` (`nat.mcrl2`).
    SQRT_NAT = "@sqrt_nat";
    /// `@first: @NatPair -> Nat` (`nat.mcrl2`), and `@first: @NatNatPair -> Nat` (`nat64.mcrl2`).
    FIRST = "@first";
    /// `@last: @NatPair -> Nat` (`nat.mcrl2`), and `@last: @NatNatPair -> Nat` (`nat64.mcrl2`).
    LAST = "@last";
    /// `@divmod: Pos # Pos -> @NatPair` (`nat.mcrl2`).
    DIVMOD = "@divmod";
    /// `@gdivmod: @NatPair # Bool # Pos -> @NatPair` (`nat.mcrl2`).
    GDIVMOD = "@gdivmod";
    /// `@ggdivmod: Nat # Nat # Pos -> @NatPair` (`nat.mcrl2`).
    GGDIVMOD = "@ggdivmod";
    /// `@succ_nat: Nat -> Nat` (`nat64.mcrl2`).
    SUCC_NAT = "@succ_nat";
    /// `@nnPair: Nat # Nat -> @NatNatPair` (`nat64.mcrl2`).
    NN_PAIR = "@nnPair";
    /// `@equals_zero: Nat -> Bool` (`nat64.mcrl2`).
    EQUALS_ZERO = "@equals_zero";
    /// `@not_equals_zero: Nat -> Bool` (`nat64.mcrl2`).
    NOT_EQUALS_ZERO = "@not_equals_zero";
    /// `@plus_nat: Nat # Nat -> Nat` (`nat64.mcrl2`).
    PLUS_NAT = "@plus_nat";
    /// `@monus_pos: Pos # Pos -> Nat` (`nat64.mcrl2`).
    MONUS_POS = "@monus_pos";
    /// `@monus_whr: Pos # @word # Pos # @word # Nat -> Nat` (`nat64.mcrl2`).
    MONUS_WHR = "@monus_whr";
    /// `@is_odd: Nat -> Bool` (`nat64.mcrl2`).
    IS_ODD = "@is_odd";
    /// `@div2: Nat -> Nat` (`nat64.mcrl2`).
    DIV2 = "@div2";
    /// `@msd: Nat -> @word` (`nat64.mcrl2`).
    MSD = "@msd";
    /// `@exp_aux3n: Bool # Nat # @word -> Nat` (`nat64.mcrl2`).
    EXP_AUX3N = "@exp_aux3n";
    /// `@exp_aux4n: Bool # Nat # Nat # @word -> Nat` (`nat64.mcrl2`).
    EXP_AUX4N = "@exp_aux4n";
    /// `@exp_aux3p: Bool # Pos # @word -> Pos` (`nat64.mcrl2`).
    EXP_AUX3P = "@exp_aux3p";
    /// `@exp_aux4p: Bool # Pos # Nat # @word -> Pos` (`nat64.mcrl2`).
    EXP_AUX4P = "@exp_aux4p";
    /// `@exp_auxtruen: Nat # Nat # @word -> Nat` (`nat64.mcrl2`).
    EXP_AUXTRUEN = "@exp_auxtruen";
    /// `@exp_auxfalsen: Nat # Nat # @word -> Nat` (`nat64.mcrl2`).
    EXP_AUXFALSEN = "@exp_auxfalsen";
    /// `@exp_auxtruep: Pos # Nat # @word -> Pos` (`nat64.mcrl2`).
    EXP_AUXTRUEP = "@exp_auxtruep";
    /// `@exp_auxfalsep: Pos # Nat # @word -> Pos` (`nat64.mcrl2`).
    EXP_AUXFALSEP = "@exp_auxfalsep";
    /// `@div_nat: Nat # Nat -> Nat` (`nat64.mcrl2`).
    DIV_NAT = "@div_nat";
    /// `@mod_nat: Nat # Nat -> Nat` (`nat64.mcrl2`).
    MOD_NAT = "@mod_nat";
    /// `@mod_nat_word: Nat # @word -> @word` (`nat64.mcrl2`).
    MOD_NAT_WORD = "@mod_nat_word";
    /// `@divmod_word: Nat # @word -> @NatNatPair` (`nat64.mcrl2`).
    DIVMOD_WORD = "@divmod_word";
    /// `@divmod_word_whr: @word # @word # @NatNatPair -> @NatNatPair` (`nat64.mcrl2`).
    DIVMOD_WORD_WHR = "@divmod_word_whr";
    /// `@divmod_aux: Nat # Nat -> @NatNatPair` (`nat64.mcrl2`).
    DIVMOD_AUX = "@divmod_aux";
    /// `@divmod_aux_whr1: Nat # @NatNatPair # @word -> @NatNatPair` (`nat64.mcrl2`).
    DIVMOD_AUX_WHR1 = "@divmod_aux_whr1";
    /// `@divmod_aux_whr2: Nat # Nat # Nat -> @NatNatPair` (`nat64.mcrl2`).
    DIVMOD_AUX_WHR2 = "@divmod_aux_whr2";
    /// `@divmod_aux_whr3: Nat # Nat # Nat # @word -> @NatNatPair` (`nat64.mcrl2`).
    DIVMOD_AUX_WHR3 = "@divmod_aux_whr3";
    /// `@div_bold: Nat # Nat -> @word` (`nat64.mcrl2`).
    DIV_BOLD = "@div_bold";
    /// `@div_bold_whr1: Nat # Nat # Nat -> @word` (`nat64.mcrl2`).
    DIV_BOLD_WHR1 = "@div_bold_whr1";
    /// `@div_bold_whr2: Nat # @word # @word # @word -> @word` (`nat64.mcrl2`).
    DIV_BOLD_WHR2 = "@div_bold_whr2";
    /// `@div_bold_whr3: Nat # Nat # @word -> @word` (`nat64.mcrl2`).
    DIV_BOLD_WHR3 = "@div_bold_whr3";
    /// `@sqrt_whr1: Nat # Nat # @word -> Nat` (`nat64.mcrl2`).
    SQRT_WHR1 = "@sqrt_whr1";
    /// `@sqrt_whr2: Nat # Nat # @word # @word -> Nat` (`nat64.mcrl2`).
    SQRT_WHR2 = "@sqrt_whr2";
    /// `@sqrt_whr3: Nat # Nat # @word # @word # @word -> Nat` (`nat64.mcrl2`).
    SQRT_WHR3 = "@sqrt_whr3";
    /// `@sqrt_pair: Nat -> @NatNatPair` (`nat64.mcrl2`).
    SQRT_PAIR = "@sqrt_pair";
    /// `@sqrt_pair_whr1: Nat # Nat # @word -> @NatNatPair` (`nat64.mcrl2`).
    SQRT_PAIR_WHR1 = "@sqrt_pair_whr1";
    /// `@sqrt_pair_whr2: Nat # Nat -> @NatNatPair` (`nat64.mcrl2`).
    SQRT_PAIR_WHR2 = "@sqrt_pair_whr2";
    /// `@sqrt_pair_whr3: @word # @word # @NatNatPair -> @NatNatPair` (`nat64.mcrl2`).
    SQRT_PAIR_WHR3 = "@sqrt_pair_whr3";
    /// `@sqrt_pair_whr4: Nat # Nat -> @NatNatPair` (`nat64.mcrl2`).
    SQRT_PAIR_WHR4 = "@sqrt_pair_whr4";
    /// `@sqrt_pair_whr5: Nat # Nat # Nat -> @NatNatPair` (`nat64.mcrl2`).
    SQRT_PAIR_WHR5 = "@sqrt_pair_whr5";
    /// `@sqrt_pair_whr6: Nat # Nat # Nat -> @NatNatPair` (`nat64.mcrl2`).
    SQRT_PAIR_WHR6 = "@sqrt_pair_whr6";
    /// `@redfrac: Int # Int -> Real` (`real.mcrl2`, `real64.mcrl2`).
    REDFRAC = "@redfrac";
    /// `@redfracwhr: Pos # Int # Nat -> Real` (`real.mcrl2`), and `@redfracwhr: Nat # Int # Nat ->
    /// Real` (`real64.mcrl2`).
    REDFRACWHR = "@redfracwhr";
    /// `@redfrachlp: Real # Int -> Real` (`real.mcrl2`, `real64.mcrl2`).
    REDFRACHLP = "@redfrachlp";
    /// `@fset_cons: S # FSet(S) -> FSet(S)` (`fset.mcrl2`, `fset64.mcrl2`).
    FSET_CONS = "@fset_cons";
    /// `@fset_cinsert: S # Bool # FSet(S) -> FSet(S)` (`fset.mcrl2`, `fset64.mcrl2`).
    FSET_CINSERT = "@fset_cinsert";
    /// `@setfset: FSet(S) -> Set(S)` (`set.mcrl2`, `set64.mcrl2`).
    SETFSET = "@setfset";
    /// `@setcomp: (S -> Bool) -> Set(S)` (`set.mcrl2`, `set64.mcrl2`).
    SETCOMP = "@setcomp";
    /// `@true_: S -> Bool` (`set.mcrl2`, `set64.mcrl2`).
    TRUE_FUNCTION = "@true_";
    /// `@not_: (S -> Bool) -> S -> Bool` (`set.mcrl2`, `set64.mcrl2`).
    NOT_FUNCTION = "@not_";
    /// `@and_: (S -> Bool) # (S -> Bool) -> S -> Bool` (`set.mcrl2`, `set64.mcrl2`).
    AND_FUNCTION = "@and_";
    /// `@or_: (S -> Bool) # (S -> Bool) -> S -> Bool` (`set.mcrl2`, `set64.mcrl2`).
    OR_FUNCTION = "@or_";
    /// `@fset_union: (S -> Bool) # (S -> Bool) # FSet(S) # FSet(S) -> FSet(S)` (`set.mcrl2`,
    /// `set64.mcrl2`).
    FSET_UNION = "@fset_union";
    /// `@fset_inter: (S -> Bool) # (S -> Bool) # FSet(S) # FSet(S) -> FSet(S)` (`set.mcrl2`,
    /// `set64.mcrl2`).
    FSET_INTER = "@fset_inter";
    /// `@fbag_insert: S # Pos # FBag(S) -> FBag(S)` (`fbag.mcrl2`, `fbag64.mcrl2`).
    FBAG_INSERT = "@fbag_insert";
    /// `@fbag_cons: S # Pos # FBag(S) -> FBag(S)` (`fbag.mcrl2`, `fbag64.mcrl2`).
    FBAG_CONS = "@fbag_cons";
    /// `@fset2fbag: FSet(S) -> FBag(S)` (`fbag.mcrl2`, `bag64.mcrl2`).
    FSET2FBAG = "@fset2fbag";
    /// `@bagfbag: FBag(S) -> Bag(S)` (`bag.mcrl2`, `bag64.mcrl2`).
    BAGFBAG = "@bagfbag";
    /// `@bagcomp: (S -> Nat) -> Bag(S)` (`bag.mcrl2`, `bag64.mcrl2`).
    BAGCOMP = "@bagcomp";
    /// `@one_: S -> Nat` (`bag.mcrl2`, `bag64.mcrl2`).
    ONE_FUNCTION = "@one_";
    /// `@add_: (S -> Nat) # (S -> Nat) -> S -> Nat` (`bag.mcrl2`, `bag64.mcrl2`).
    ADD_FUNCTION = "@add_";
    /// `@min_: (S -> Nat) # (S -> Nat) -> S -> Nat` (`bag.mcrl2`, `bag64.mcrl2`).
    MIN_FUNCTION = "@min_";
    /// `@monus_: (S -> Nat) # (S -> Nat) -> S -> Nat` (`bag.mcrl2`, `bag64.mcrl2`).
    MONUS_FUNCTION = "@monus_";
    /// `@Nat2Bool_: (S -> Nat) -> S -> Bool` (`bag.mcrl2`, `bag64.mcrl2`).
    NAT2BOOL_FUNCTION = "@Nat2Bool_";
    /// `@Bool2Nat_: (S -> Bool) -> S -> Nat` (`bag.mcrl2`, `bag64.mcrl2`).
    BOOL2NAT_FUNCTION = "@Bool2Nat_";
    /// `@fbag_join: (S -> Nat) # (S -> Nat) # FBag(S) # FBag(S) -> FBag(S)` (`bag.mcrl2`,
    /// `bag64.mcrl2`).
    FBAG_JOIN = "@fbag_join";
    /// `@fbag_inter: (S -> Nat) # (S -> Nat) # FBag(S) # FBag(S) -> FBag(S)` (`bag.mcrl2`,
    /// `bag64.mcrl2`).
    FBAG_INTER = "@fbag_inter";
    /// `@fbag_diff: (S -> Nat) # (S -> Nat) # FBag(S) # FBag(S) -> FBag(S)` (`bag.mcrl2`,
    /// `bag64.mcrl2`).
    FBAG_DIFF = "@fbag_diff";
    /// `@fbag2fset: (S -> Nat) # FBag(S) -> FSet(S)` (`bag.mcrl2`, `bag64.mcrl2`).
    FBAG2FSET = "@fbag2fset";
    /// `@func_update: (D -> T) # D # T -> D -> T`, the function update `f[d -> t]`, which type
    /// checking generates for every function sort, as it does the three below.
    FUNC_UPDATE = "@func_update";
    /// `@func_update_stable: (D -> T) # D # T -> D -> T`, an update that changes the function.
    FUNC_UPDATE_STABLE = "@func_update_stable";
    /// `@is_not_an_update: (D -> T) -> Bool`, whether a function term is not an update.
    IS_NOT_AN_UPDATE = "@is_not_an_update";
    /// `@if_always_else: Bool # (D -> T) # (D -> T) -> D -> T`, a conditional of functions.
    IF_ALWAYS_ELSE = "@if_always_else";
}

thread_local! {
    static SYSTEM_SYMBOLS: SystemSymbols = SystemSymbols::new();
}

/// The monomorphic symbols, built once per thread.
///
/// The symbols are wrapped in `ManuallyDrop` so that their destructors never run at thread exit.
struct SystemSymbols {
    c0: ManuallyDrop<DataFunctionSymbol>,
    c1: ManuallyDrop<DataFunctionSymbol>,
    c_dub: ManuallyDrop<DataFunctionSymbol>,
    c_nat: ManuallyDrop<DataFunctionSymbol>,
    c_int: ManuallyDrop<DataFunctionSymbol>,
    c_real: ManuallyDrop<DataFunctionSymbol>,
    pos2nat: ManuallyDrop<DataFunctionSymbol>,
    most_significant_digit_pos: ManuallyDrop<DataFunctionSymbol>,
    most_significant_digit_nat: ManuallyDrop<DataFunctionSymbol>,
    concat_digit_pos: ManuallyDrop<DataFunctionSymbol>,
    concat_digit_nat: ManuallyDrop<DataFunctionSymbol>,
}

impl SystemSymbols {
    fn new() -> Self {
        let bool = SortExpression::bool();
        let pos = SortExpression::pos();
        let nat = SortExpression::nat();
        let int = SortExpression::int();
        let real = SortExpression::real();
        let word = SortExpression::machine_word();

        let symbol = |name: &str, domain: &[SortExpression], codomain: &SortExpression| {
            ManuallyDrop::new(if domain.is_empty() {
                DataFunctionSymbol::with_sort(name, codomain.copy())
            } else {
                DataFunctionSymbol::with_signature(name, domain, codomain)
            })
        };

        SystemSymbols {
            c0: symbol(C0, &[], &nat),
            c1: symbol(C1, &[], &pos),
            c_dub: symbol(C_DUB, &[bool, pos.clone()], &pos),
            c_nat: symbol(C_NAT, std::slice::from_ref(&pos), &nat),
            c_int: symbol(C_INT, std::slice::from_ref(&nat), &int),
            c_real: symbol(C_REAL, &[int, pos.clone()], &real),
            pos2nat: symbol(POS2NAT, std::slice::from_ref(&pos), &nat),
            most_significant_digit_pos: symbol(MOST_SIGNIFICANT_DIGIT_POS, std::slice::from_ref(&word), &pos),
            most_significant_digit_nat: symbol(MOST_SIGNIFICANT_DIGIT_NAT, std::slice::from_ref(&word), &nat),
            concat_digit_pos: symbol(CONCAT_DIGIT_POS, &[pos.clone(), word.clone()], &pos),
            concat_digit_nat: symbol(CONCAT_DIGIT_NAT, &[pos.clone(), word], &nat),
        }
    }
}

/// Returns a clone of the monomorphic symbol selected by `field`.
fn cached(field: impl FnOnce(&SystemSymbols) -> &ManuallyDrop<DataFunctionSymbol>) -> DataFunctionSymbol {
    SYSTEM_SYMBOLS.with(|symbols| DataFunctionSymbol::clone(field(symbols)))
}

/// See [C0].
pub fn c0() -> DataFunctionSymbol {
    cached(|s| &s.c0)
}

/// See [C1].
pub fn c1() -> DataFunctionSymbol {
    cached(|s| &s.c1)
}

/// See [C_DUB].
pub fn c_dub() -> DataFunctionSymbol {
    cached(|s| &s.c_dub)
}

/// See [C_NAT].
pub fn c_nat() -> DataFunctionSymbol {
    cached(|s| &s.c_nat)
}

/// See [C_INT].
pub fn c_int() -> DataFunctionSymbol {
    cached(|s| &s.c_int)
}

/// See [C_NEG]. Lowering never builds it, a negative literal is `-` applied to a `Pos`, so it is
/// only recognised when raising.
#[cfg(test)]
fn c_neg() -> DataFunctionSymbol {
    DataFunctionSymbol::with_signature(C_NEG, &[SortExpression::pos()], &SortExpression::int())
}

/// See [C_REAL].
pub fn c_real() -> DataFunctionSymbol {
    cached(|s| &s.c_real)
}

/// See [POS2NAT].
pub fn pos2nat() -> DataFunctionSymbol {
    cached(|s| &s.pos2nat)
}

/// See [MOST_SIGNIFICANT_DIGIT_POS].
pub fn most_significant_digit_pos() -> DataFunctionSymbol {
    cached(|s| &s.most_significant_digit_pos)
}

/// See [MOST_SIGNIFICANT_DIGIT_NAT].
pub fn most_significant_digit_nat() -> DataFunctionSymbol {
    cached(|s| &s.most_significant_digit_nat)
}

/// See [CONCAT_DIGIT_POS].
pub fn concat_digit_pos() -> DataFunctionSymbol {
    cached(|s| &s.concat_digit_pos)
}

/// See [CONCAT_DIGIT_NAT].
pub fn concat_digit_nat() -> DataFunctionSymbol {
    cached(|s| &s.concat_digit_nat)
}

/// See [EMPTY_LIST], instantiated for `element`.
pub fn empty_list(element: &SortExpression) -> DataFunctionSymbol {
    let list: SortExpression = SortCons::new(ContainerSortKind::List, element.clone()).into();
    DataFunctionSymbol::with_sort(EMPTY_LIST, list.copy())
}

/// See [EMPTY_FSET], instantiated for `element`.
pub fn empty_fset(element: &SortExpression) -> DataFunctionSymbol {
    DataFunctionSymbol::with_sort(EMPTY_FSET, fset(element).copy())
}

/// See [EMPTY_FBAG], instantiated for `element`.
pub fn empty_fbag(element: &SortExpression) -> DataFunctionSymbol {
    DataFunctionSymbol::with_sort(EMPTY_FBAG, fbag(element).copy())
}

/// See [FSET_INSERT], instantiated for `element`.
pub fn fset_insert(element: &SortExpression) -> DataFunctionSymbol {
    let fset = fset(element);
    DataFunctionSymbol::with_signature(FSET_INSERT, &[element.clone(), fset.clone()], &fset)
}

/// See [FBAG_CINSERT], instantiated for `element`.
pub fn fbag_cinsert(element: &SortExpression) -> DataFunctionSymbol {
    let fbag = fbag(element);
    DataFunctionSymbol::with_signature(
        FBAG_CINSERT,
        &[element.clone(), SortExpression::nat(), fbag.clone()],
        &fbag,
    )
}

/// See [FALSE_FUNCTION], instantiated for `element`.
pub fn false_function(element: &SortExpression) -> DataFunctionSymbol {
    DataFunctionSymbol::with_signature(FALSE_FUNCTION, std::slice::from_ref(element), &SortExpression::bool())
}

/// See [ZERO_FUNCTION], instantiated for `element`.
pub fn zero_function(element: &SortExpression) -> DataFunctionSymbol {
    DataFunctionSymbol::with_signature(ZERO_FUNCTION, std::slice::from_ref(element), &SortExpression::nat())
}

/// See [SET_CONSTRUCTOR], instantiated for `element`.
pub fn set_constructor(element: &SortExpression) -> DataFunctionSymbol {
    let set: SortExpression = SortCons::new(ContainerSortKind::Set, element.clone()).into();
    let predicate: SortExpression = SortArrow::new(std::slice::from_ref(element), &SortExpression::bool()).into();
    DataFunctionSymbol::with_signature(SET_CONSTRUCTOR, &[predicate, fset(element)], &set)
}

/// See [BAG_CONSTRUCTOR], instantiated for `element`.
pub fn bag_constructor(element: &SortExpression) -> DataFunctionSymbol {
    let bag: SortExpression = SortCons::new(ContainerSortKind::Bag, element.clone()).into();
    let multiplicity: SortExpression = SortArrow::new(std::slice::from_ref(element), &SortExpression::nat()).into();
    DataFunctionSymbol::with_signature(BAG_CONSTRUCTOR, &[multiplicity, fbag(element)], &bag)
}

/// `FSet(element)`.
fn fset(element: &SortExpression) -> SortExpression {
    SortCons::new(ContainerSortKind::FSet, element.clone()).into()
}

/// `FBag(element)`.
fn fbag(element: &SortExpression) -> SortExpression {
    SortCons::new(ContainerSortKind::FBag, element.clone()).into()
}

#[cfg(test)]
mod tests {
    use merc_data::BasicSort;
    use merc_data::DataFunctionSymbol;
    use merc_data::SortExpression;
    use merc_syntax::UntypedDataSpecification;

    use crate::lowering::lower_syntax_sort;
    use crate::system_symbols::C_NAT;

    use super::bag_constructor;
    use super::c_dub;
    use super::c_int;
    use super::c_nat;
    use super::c_neg;
    use super::c_real;
    use super::c0;
    use super::c1;
    use super::concat_digit_nat;
    use super::concat_digit_pos;
    use super::empty_fbag;
    use super::empty_fset;
    use super::empty_list;
    use super::false_function;
    use super::fbag_cinsert;
    use super::fset_insert;
    use super::most_significant_digit_nat;
    use super::most_significant_digit_pos;
    use super::pos2nat;
    use super::set_constructor;
    use super::zero_function;

    /// Declares the bundled specification files by name, so a failure names the file.
    macro_rules! spec {
        ($name:ident) => {
            (concat!(stringify!($name), ".mcrl2"), merc_syntax::spec::$name)
        };
    }

    /// Asserts that every file in `files` declares a constructor or mapping with the name and sort
    /// of `symbol`. The type variable `S` of a container template is matched by the basic sort
    /// `S`, which is what [lower_syntax_sort] makes of an unresolved template reference.
    #[track_caller]
    fn assert_declared(symbol: DataFunctionSymbol, files: &[(&str, &str)]) {
        for (file, text) in files {
            let spec = UntypedDataSpecification::parse(text)
                .unwrap_or_else(|error| panic!("the bundled specification {file} should parse: {error}"));
            let declared = spec
                .constructor_declarations
                .iter()
                .map(|decl| (decl.identifier.as_str(), &decl.sort))
                .chain(
                    spec.map_declarations
                        .iter()
                        .map(|decl| (decl.identifier.as_str(), &decl.sort)),
                )
                .any(|(name, sort)| DataFunctionSymbol::with_sort(name, lower_syntax_sort(sort).copy()) == symbol);
            assert!(declared, "{file} does not declare {symbol}: {}", symbol.sort());
        }
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_numeric_symbols_match_their_declarations() {
        assert_declared(c0(), &[spec!(NAT), spec!(NAT64)]);
        assert_declared(c1(), &[spec!(POS), spec!(POS64)]);
        assert_declared(c_dub(), &[spec!(POS)]);
        assert_declared(c_nat(), &[spec!(NAT)]);
        assert_declared(c_int(), &[spec!(INT), spec!(INT64)]);
        assert_declared(c_neg(), &[spec!(INT), spec!(INT64)]);
        assert_declared(c_real(), &[spec!(REAL), spec!(REAL64)]);
        assert_declared(pos2nat(), &[spec!(NAT), spec!(NAT64)]);
        assert_declared(most_significant_digit_pos(), &[spec!(POS64)]);
        assert_declared(most_significant_digit_nat(), &[spec!(NAT64)]);
        assert_declared(concat_digit_pos(), &[spec!(POS64)]);
        assert_declared(concat_digit_nat(), &[spec!(NAT64)]);
    }

    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    fn test_container_symbols_match_their_declarations() {
        let s: SortExpression = BasicSort::new("S").into();
        assert_declared(empty_list(&s), &[spec!(LIST), spec!(LIST64)]);
        assert_declared(empty_fset(&s), &[spec!(FSET), spec!(FSET64)]);
        assert_declared(empty_fbag(&s), &[spec!(FBAG), spec!(FBAG64)]);
        assert_declared(fset_insert(&s), &[spec!(FSET), spec!(FSET64)]);
        assert_declared(fbag_cinsert(&s), &[spec!(FBAG), spec!(FBAG64)]);
        assert_declared(false_function(&s), &[spec!(SET), spec!(SET64)]);
        assert_declared(zero_function(&s), &[spec!(BAG), spec!(BAG64)]);
        assert_declared(set_constructor(&s), &[spec!(SET), spec!(SET64)]);
        assert_declared(bag_constructor(&s), &[spec!(BAG), spec!(BAG64)]);
    }

    /// A symbol that the specification files do not declare with that sort must be rejected, so
    /// the tests above cannot pass vacuously.
    #[test]
    #[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
    #[should_panic(expected = "does not declare")]
    fn test_a_mismatching_sort_is_rejected() {
        let wrong = DataFunctionSymbol::with_signature(C_NAT, &[SortExpression::nat()], &SortExpression::nat());
        assert_declared(wrong, &[spec!(NAT)]);
    }
}
