/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.U128
public import X86Float.Fast.Core

@[expose] public section

/-! The pre-split module `X86Float.Fast.U128`: its architecture-neutral content is in `IEEEFloat.Fast.U128`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Fast.U128.toNat.eq_1
  trivial
namespace X86Float.Fast
export IEEEFloat.Fast (U128)
end X86Float.Fast
namespace X86Float.Fast.U128
export IEEEFloat.Fast.U128 (add add_toNat ble ble_eq casesOn ctorIdx hi isZero_eq)
export IEEEFloat.Fast.U128 (lo lo_toNat_of_lt log2 log2_eq lowNZ lowNZ_eq mask32 mask_toNat)
export IEEEFloat.Fast.U128 (mk mul32_lt mul64 mul64_toNat mul_split mul_toNat_of_lt noConfusion noConfusionType)
export IEEEFloat.Fast.U128 (oddify oddify_eq oddify_toNat rec recOn shl1 shl1_toNat shr)
export IEEEFloat.Fast.U128 (shr32 shrSticky shrStickyF shrStickyF_eq shrSticky_toNat shr_nat shr_toNat sub)
export IEEEFloat.Fast.U128 (sub_toNat toNat toNat.eq_1 toNat_lt toNat_mk)
end X86Float.Fast.U128
namespace X86Float.Fast.U128.mk
export IEEEFloat.Fast.U128.mk (inj injEq noConfusion sizeOf_spec)
end X86Float.Fast.U128.mk
-- END GENERATED ALIASES
