/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.Core
public import X86Float.Fast.Round
public import X86Float.Fast.Log2

@[expose] public section

/-! The pre-split module `X86Float.Fast.Core`: its architecture-neutral content is in `IEEEFloat.Fast.Core`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.Fast
export IEEEFloat.Fast (Consts Good add_toNat_of_lt beq_toNat beq_zero bne_zero fbU_toNat good_binary32)
export IEEEFloat.Fast (good_binary64 hidden_toNat infBits_lt infBits_toNat lor_one lt64_of_le63 maxFin_toNat normRound)
export IEEEFloat.Fast (ofFields_eq overflowBits overflowBits_eq packSub_toNat pack_toNat pick pick_spec pow_lt_pow64)
export IEEEFloat.Fast (quot_ge quot_lt roundCore roundCore_eq roundDiv_le_succ roundDiv_one sgn_le sgn_toNat)
export IEEEFloat.Fast (shiftRound shiftRoundInt shiftRoundInt_spec shiftRound_spec shl_toNat signBit_toNat sub_toNat_of_le toNat_log2)
export IEEEFloat.Fast (toNat_toUInt64_of_lt twoP_toNat two_pow_toUInt64)
end X86Float.Fast
namespace X86Float.Fast.Consts
export IEEEFloat.Fast.Consts (biasFb casesOn ctorIdx emin fb fbU fracMask hidden)
export IEEEFloat.Fast.Consts (infBits maxBE maxFin maxQ mk noConfusion noConfusionType of)
export IEEEFloat.Fast.Consts (of_biasFb of_emin of_fb of_maxQ rec recOn sgnSh signBit)
export IEEEFloat.Fast.Consts (twoP)
end X86Float.Fast.Consts
namespace X86Float.Fast.Consts.mk
export IEEEFloat.Fast.Consts.mk (inj injEq noConfusion sizeOf_spec)
end X86Float.Fast.Consts.mk
namespace X86Float.Fast.Good
export IEEEFloat.Fast.Good (casesOn e11 e2 e_fb fb_le mk p3 p53)
export IEEEFloat.Fast.Good (p_eq rec recOn two_pow_e_fb)
end X86Float.Fast.Good
-- END GENERATED ALIASES
