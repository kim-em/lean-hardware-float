/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.Round
public import X86Float.Ref.Correct

@[expose] public section

/-! The pre-split module `X86Float.Fast.Round`: its architecture-neutral content is in `IEEEFloat.Fast.Round`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.Fast
export IEEEFloat.Fast (half_iff log2_c log2_iff roundBits_of_rto roundDiv_compress roundDiv_congr roundDiv_mul_mul roundDiv_ratio)
export IEEEFloat.Fast (roundDiv_requant round_exact round_of_rto round_rto rto rtoAt rtoAt_pos rto_eq)
export IEEEFloat.Fast (rto_even rto_ratio rto_rto scale_eq scale_fst scale_pos_fst scale_ratio scale_snd)
export IEEEFloat.Fast (succ_div_of_even)
end X86Float.Fast
-- END GENERATED ALIASES
