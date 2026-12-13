/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.Monotone
public import X86Float.Theory.Characterisation

@[expose] public section

/-! The pre-split module `X86Float.Theory.Monotone`: its architecture-neutral content is in `IEEEFloat.Theory.Monotone`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Value.toExt.eq_1
  have := @IEEEFloat.Value.toExt.eq_2
  have := @IEEEFloat.Value.toExt.eq_3
  have := @IEEEFloat.Value.toExt.eq_4
  trivial
namespace X86Float
export IEEEFloat (ExtRat instDecidableEqExtRat instReprExtRat round_mono round_toRat?_mono)
end X86Float
namespace X86Float.ExtRat
export IEEEFloat.ExtRat (casesOn ctorElim ctorElimType ctorIdx fin fin_le_fin instLE le)
export IEEEFloat.ExtRat (le_refl le_trans negInf noConfusion noConfusionType posInf rec recOn)
end X86Float.ExtRat
namespace X86Float.ExtRat.fin
export IEEEFloat.ExtRat.fin (elim inj injEq noConfusion sizeOf_spec)
end X86Float.ExtRat.fin
namespace X86Float.ExtRat.negInf
export IEEEFloat.ExtRat.negInf (elim sizeOf_spec)
end X86Float.ExtRat.negInf
namespace X86Float.ExtRat.posInf
export IEEEFloat.ExtRat.posInf (elim sizeOf_spec)
end X86Float.ExtRat.posInf
namespace X86Float.Grid
export IEEEFloat.Grid (clampExt clampExt_mono lo_le_rmag rmag_le_hi rmag_mono rnd rnd_mono round_toExt)
export IEEEFloat.Grid (same_cell)
end X86Float.Grid
namespace X86Float.Value
export IEEEFloat.Value (toExt toExt.eq_1 toExt.eq_2 toExt.eq_3 toExt.eq_4 toExt_of_toRat?)
end X86Float.Value
namespace X86Float.instDecidableEqExtRat
export IEEEFloat.instDecidableEqExtRat (decEq)
end X86Float.instDecidableEqExtRat
namespace X86Float.instReprExtRat
export IEEEFloat.instReprExtRat (repr)
end X86Float.instReprExtRat
-- END GENERATED ALIASES
