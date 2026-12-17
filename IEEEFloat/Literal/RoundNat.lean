/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Ref.Round
public import IEEEFloat.Theory.RoundBasic

@[expose] public section

/-!
# Exact rounding of `±n/d · 2^k` in natural-number arithmetic

`LitConv.roundQ f rm neg n d k` rounds `(-1)^neg · n/d · 2^k` (with
`d > 0`) to format `f` using only `Nat` shifts, division and remainder.
It follows the structure of `IEEEFloat.round` step by step and is proved
equal to it (`LitConv.roundQ_eq_round` in
`IEEEFloat/Literal/RoundNatCorrect.lean`).  The literal converters use it
as their exact big-integer fallback.  The integer steps are those of the
reference rounder: `Ref.log2` for the binade, `Ref.scale` and `Ref.roundDiv`
for the scaled quotient; only the finishing step (`roundFinish`) differs.
-/

namespace IEEEFloat
namespace LitConv

/-- Tininess after rounding for `n/d · 2^k` with `⌊log₂⌋ = E`: round to `p`
bits with an unbounded exponent range and compare with `2^emin`.  Only a
value below `2^emin` can be tiny. -/
def tinyQ (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k E : Int) : Bool :=
  if E < f.emin then
    let Qu := E - f.fracBits
    let (Nu, Du) := Ref.scale n d (k - Qu)
    (Ref.roundDiv rm neg Nu Du).1 < 2 ^ (f.emin - Qu).toNat
  else false

/-- Round `(-1)^neg · n/d · 2^k` to format `f`. -/
def roundQ (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int) : Value f × Flags :=
  if n = 0 then (Value.zero false, {}) else
  let E := Ref.log2 n d k
  let Q := f.quantumExp E
  let (N, D) := Ref.scale n d (k - Q)
  let (m, inexact) := Ref.roundDiv rm neg N D
  roundFinish f rm neg m Q inexact (inexact && tinyQ f rm neg n d k E)

/-- `roundQ`, then encode. -/
def roundQBits (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int) : Bits f × Flags :=
  let (v, fl) := roundQ f rm neg n d k
  (encode v, fl)

end LitConv
end IEEEFloat
