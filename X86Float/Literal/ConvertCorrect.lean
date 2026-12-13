/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.ConvertCorrect
public import X86Float.Literal.Convert
public import X86Float.Literal.RoundNatCorrect

@[expose] public section

/-! The pre-split module `X86Float.Literal.ConvertCorrect`: its architecture-neutral content is in `IEEEFloat.Literal.ConvertCorrect`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.LitConv.WF
export IEEEFloat.LitConv.WF (emin_le_emax one_le_p)
end X86Float.LitConv.WF
namespace X86Float.LitConv
export IEEEFloat.LitConv (cellRound_zero_eq_tinyMant dec_val_neg dec_val_nonneg eight_pow_le_ten_pow exactDec_eq huge_of_estimate lower_of_log2 natCast_div_ten_pow_bounds)
export IEEEFloat.LitConv (ofDecimalImpl_eq ofDecimal_drop_zeros ofDecimal_eq_ofDecimalImpl ofDecimal_fold ofDecimal_of_huge ofDecimal_of_tiny ofHexImpl_eq ofHex_eq_ofHexImpl)
export IEEEFloat.LitConv (ten_ne_zero ten_pow_split ten_zpow_add ten_zpow_natCast ten_zpow_pos tinyShift_eq tiny_nat_of_shift tiny_of_nat)
end X86Float.LitConv
-- END GENERATED ALIASES
