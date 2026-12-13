/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.RoundBasic

@[expose] public section

/-!
# Exact rounding of `±n/d · 2^k` in natural-number arithmetic

`LitConv.roundQ f rm neg n d k` rounds `(-1)^neg · n/d · 2^k` (with
`d > 0`) to format `f` using only `Nat` shifts, division and remainder.
It follows the structure of `IEEEFloat.round` step by step and is proved
equal to it (`LitConv.roundQ_eq_round` in
`IEEEFloat/Literal/RoundNatCorrect.lean`).  The literal converters use it
as their exact big-integer fallback.

This is written independently of `IEEEFloat.Ref.round` (same algorithm, its
own correctness proof), so that literal conversion does not depend on the
reference layer's proof.
-/

namespace IEEEFloat
namespace LitConv

/-- Round `N / D` to an integer in direction `rm` (`neg`: the value being
rounded is really `-N/D`); also report whether the division was inexact. -/
def divRound (rm : RoundingMode) (neg : Bool) (N D : Nat) : Nat × Bool :=
  let t := N / D
  let r := N % D
  let m := match rm with
    | .nearestEven => if 2 * r < D then t else if D < 2 * r then t + 1 else if t % 2 = 0 then t else t + 1
    | .nearestAway => if 2 * r < D then t else t + 1
    | .towardZero => t
    | .up => if r = 0 || neg then t else t + 1
    | .down => if r = 0 || !neg then t else t + 1
    | .odd => if r = 0 || t % 2 = 1 then t else t + 1
  (m, r != 0)

/-- Numerator and denominator of `n/d · 2^s`. -/
def scale (n d : Nat) (s : Int) : Nat × Nat :=
  if 0 ≤ s then (n * 2 ^ s.toNat, d) else (n, d * 2 ^ (-s).toNat)

/-- `⌊log₂ (n/d · 2^k)⌋` for `n, d > 0`. -/
def log2Q (n d : Nat) (k : Int) : Int :=
  let l : Int := (Nat.log2 n : Int) - (Nat.log2 d : Int)
  let (N, D) := scale n d (-l)
  (if D ≤ N then l else l - 1) + k

/-- Tininess after rounding for `n/d · 2^k` with `⌊log₂⌋ = E`: round to `p`
bits with an unbounded exponent range and compare with `2^emin`.  Only a
value below `2^emin` can be tiny. -/
def tinyQ (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k E : Int) : Bool :=
  if E < f.emin then
    let Qu := E - f.fracBits
    let (Nu, Du) := scale n d (k - Qu)
    (divRound rm neg Nu Du).1 < 2 ^ (f.emin - Qu).toNat
  else false

/-- Round `(-1)^neg · n/d · 2^k` to format `f`. -/
def roundQ (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int) : Value f × Flags :=
  if n = 0 then (Value.zero false, {}) else
  let E := log2Q n d k
  let Q := f.quantumExp E
  let (N, D) := scale n d (k - Q)
  let (m, inexact) := divRound rm neg N D
  roundFinish f rm neg m Q inexact (inexact && tinyQ f rm neg n d k E)

/-- `roundQ`, then encode. -/
def roundQBits (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int) : Bits f × Flags :=
  let (v, fl) := roundQ f rm neg n d k
  (encode v, fl)

/-- The rational `(-1)^neg · n/d · 2^k`. -/
def ratOf (neg : Bool) (n d : Nat) (k : Int) : Rat :=
  (if neg then -1 else 1) * ((n : Rat) / (d : Rat) * (2 : Rat) ^ k)

end LitConv
end IEEEFloat
