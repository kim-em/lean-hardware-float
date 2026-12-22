/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Generic

@[expose] public section

/-!
# Rounding to an integral value

IEEE 754-2019 §5.9 defines `roundToIntegralTiesToEven`,
`roundToIntegralTiesToAway`, `roundToIntegralTowardZero`,
`roundToIntegralTowardPositive`, `roundToIntegralTowardNegative` and
`roundToIntegralExact`.  `Spec.roundIntegral P f rm exact a` is all of them
under the policy `P`:

* `rm` is the direction (`roundToIntegralExact` rounds in the current
  direction, which the caller passes as `rm`);
* `exact = true` is `roundToIntegralExact`, which signals inexact when the
  result differs in value from the operand; the other five never do (§5.9);
* the operand is unpacked by the policy (input flushing raises its flags);
  a NaN operand gives the policy's one-operand NaN result, so a signalling
  NaN is quieted with invalid (§6.2);
* an infinity is returned unchanged;
* a finite operand rounds to the integer `Spec.roundInt f rm`, which is
  then encoded exactly; a zero result has the sign of the operand (§6.3).

The integer is encoded through `Spec.finite`, which rounds it; for every
format whose range reaches `2^(p-1)` (all named formats, `fracBits ≤ bias`)
the integer is representable and the rounding is exact, with no flags
(`IEEEFloat/Fast/RoundIntegral.lean`, `roundIntegral_finite`).  No denormal
flag is raised here: an architecture layer adds it where its instruction
raises it.
-/

namespace IEEEFloat
namespace Spec

variable (P : Policy) (f : Format) (rm : RoundingMode)

/-- Round a finite or infinite operand (already unpacked, not a NaN) to an
integral value in direction `rm`; `exact` raises inexact when the value
changes. -/
def roundIntegralCore (exact : Bool) (a : Bits f) : Bits f × Flags :=
  match decode a with
  | .finite s _ _ =>
    let v := decode a
    let t := roundInt f rm v
    let r := Spec.finite f rm (t : Rat) s
    (r.1, r.2 ||| { precision := exact && decide ((t : Rat) ≠ v.rat) })
  | _ => (a, {})

/-- IEEE 754-2019 `roundToIntegral` in direction `rm` (`exact = false`) and
`roundToIntegralExact` (`exact = true`), under the policy `P`. -/
def roundIntegral (exact : Bool) (a : Bits f) : Bits f × Flags :=
  P.unpack1 a fun a =>
  match P.nan.nan1 a with
  | some r => r
  | none => roundIntegralCore f rm exact a

end Spec
end IEEEFloat
