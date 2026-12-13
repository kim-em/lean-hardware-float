/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Convert
public import X86Float.Literal.Spec
public import X86Float.Literal.RoundNat

@[expose] public section

/-! The pre-split module `X86Float.Literal.Convert`: its architecture-neutral content is in `IEEEFloat.Literal.Convert`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.LitConv.exactDec.eq_1
  have := @IEEEFloat.LitConv.ofDecimalImpl.eq_1
  have := @IEEEFloat.LitConv.ofHexImpl.eq_1
  have := @IEEEFloat.LitConv.overflowBits.eq_1
  have := @IEEEFloat.LitConv.tinyBits.eq_1
  have := @IEEEFloat.LitConv.tinyMant.eq_1
  have := @IEEEFloat.LitConv.tinyMant.eq_2
  have := @IEEEFloat.LitConv.tinyMant.eq_3
  have := @IEEEFloat.LitConv.tinyMant.eq_def
  have := @IEEEFloat.LitConv.tinyShift.eq_1
  trivial
namespace X86Float.LitConv
export IEEEFloat.LitConv (exactDec ofDecimalImpl ofHexImpl overflowBits tinyBits tinyMant tinyShift exactDec.eq_1)
export IEEEFloat.LitConv (ofDecimalImpl.eq_1 ofHexImpl.eq_1 overflowBits.eq_1 tinyBits.eq_1 tinyMant.eq_1 tinyMant.eq_2 tinyMant.eq_3 tinyMant.eq_def)
export IEEEFloat.LitConv (tinyShift.eq_1)
end X86Float.LitConv
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.LitConv.exactDec.eq_def : type_of% @IEEEFloat.LitConv.exactDec.eq_1 := @IEEEFloat.LitConv.exactDec.eq_1
theorem X86Float.LitConv.ofDecimalImpl.eq_def : type_of% @IEEEFloat.LitConv.ofDecimalImpl.eq_1 := @IEEEFloat.LitConv.ofDecimalImpl.eq_1
theorem X86Float.LitConv.ofHexImpl.eq_def : type_of% @IEEEFloat.LitConv.ofHexImpl.eq_1 := @IEEEFloat.LitConv.ofHexImpl.eq_1
theorem X86Float.LitConv.overflowBits.eq_def : type_of% @IEEEFloat.LitConv.overflowBits.eq_1 := @IEEEFloat.LitConv.overflowBits.eq_1
theorem X86Float.LitConv.tinyBits.eq_def : type_of% @IEEEFloat.LitConv.tinyBits.eq_1 := @IEEEFloat.LitConv.tinyBits.eq_1
theorem X86Float.LitConv.tinyShift.eq_def : type_of% @IEEEFloat.LitConv.tinyShift.eq_1 := @IEEEFloat.LitConv.tinyShift.eq_1
-- END GENERATED ALIASES
