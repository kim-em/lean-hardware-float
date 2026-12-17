/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.PolicyIndependence
public import IEEEFloat.Theory.DefaultNaN
public import X86Float.Theory.ClassTables
public import X86Float.Fast.Basic
public import IEEEFloat.Fast.CoreWith
public import IEEEFloat.Ref.Generic

open IEEEFloat

@[expose] public section

/-!
# The x86-64 policy is lawful; policy independence at x86

`x86Policy_nan_lawful`: the x86 NaN rules return no NaN when no operand is
a NaN, and the x86 default NaN is a NaN.  So the policy-independence
theorems of `IEEEFloat.Theory.PolicyIndependence` apply to x86 and any
lawful policy that differs from it only in its NaN rules; for example
(`add_x86_indep`), x86 addition with the NaN rules replaced by any lawful
`N` gives the same bits and flags on non-NaN operands whenever the x86
result is not a NaN; likewise `sub`, `mul`, `div`, `sqrt`, `fma`
(`sub_x86_indep`, …) and `convert` (`convert_x86_indep`).

`SSE.add_eq_default` and the rest: an x86 operation with no NaN operand whose
result is a NaN (an invalid operation) returns the default NaN `NaN.default f`,
*QNaN floating-point indefinite*: `0xFFF8000000000000` in binary64 and
`0xFFC00000` in binary32 (`NaN.default_binary64`, `NaN.default_binary32`).
Instances of `IEEEFloat.Spec.add_eq_defaultNaN` and the rest.

`roundCoreWith_x86Policy`: the policy-generic fast rounding core
(`IEEEFloat.Fast.roundCoreWith`, proved equal to `Policy.roundBits` for every
policy) is, at `x86Policy`, the x86 fast core `roundCore`.
-/

namespace X86Float

theorem x86Policy_nan_lawful : x86Policy.nan.Lawful where
  nan1_none _ ha := Fast.propagate1_none ha
  nan2_none _ _ ha hb := Fast.propagate2_none ha hb
  nan3_none _ _ _ hx hy hz := Fast.propagate3_none hx hy hz
  defaultNaN_isNaN _ hf := NaN.default_isNaN hf

/-- x86 addition does not depend on the NaN rules for non-NaN operands and a
non-NaN result (an instance of `IEEEFloat.Spec.add_indep`). -/
theorem add_x86_indep {f : Format} (hf : f.WF) (rm : RoundingMode) (N : IEEEFloat.NaNRules)
    (hN : N.Lawful) (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.add x86Policy f rm a b).1.isNaN = false) :
    IEEEFloat.Spec.add { x86Policy with nan := N } f rm a b = Spec.add x86Policy f rm a b :=
  IEEEFloat.Spec.add_withNaN x86Policy N x86Policy_nan_lawful hN hf a b ha hb hr

/-- x86 `sub` does not depend on the NaN rules (as `add_x86_indep`). -/
theorem sub_x86_indep {f : Format} (hf : f.WF) (rm : RoundingMode) (N : IEEEFloat.NaNRules)
    (hN : N.Lawful) (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.sub x86Policy f rm a b).1.isNaN = false) :
    IEEEFloat.Spec.sub { x86Policy with nan := N } f rm a b = Spec.sub x86Policy f rm a b :=
  IEEEFloat.Spec.sub_withNaN x86Policy N x86Policy_nan_lawful hN hf a b ha hb hr

/-- x86 `mul` does not depend on the NaN rules (as `add_x86_indep`). -/
theorem mul_x86_indep {f : Format} (hf : f.WF) (rm : RoundingMode) (N : IEEEFloat.NaNRules)
    (hN : N.Lawful) (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.mul x86Policy f rm a b).1.isNaN = false) :
    IEEEFloat.Spec.mul { x86Policy with nan := N } f rm a b = Spec.mul x86Policy f rm a b :=
  IEEEFloat.Spec.mul_withNaN x86Policy N x86Policy_nan_lawful hN hf a b ha hb hr

/-- x86 `div` does not depend on the NaN rules (as `add_x86_indep`). -/
theorem div_x86_indep {f : Format} (hf : f.WF) (rm : RoundingMode) (N : IEEEFloat.NaNRules)
    (hN : N.Lawful) (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.div x86Policy f rm a b).1.isNaN = false) :
    IEEEFloat.Spec.div { x86Policy with nan := N } f rm a b = Spec.div x86Policy f rm a b :=
  IEEEFloat.Spec.div_withNaN x86Policy N x86Policy_nan_lawful hN hf a b ha hb hr

/-- x86 `sqrt` does not depend on the NaN rules (as `add_x86_indep`). -/
theorem sqrt_x86_indep {f : Format} (hf : f.WF) (rm : RoundingMode) (N : IEEEFloat.NaNRules)
    (hN : N.Lawful) (a : Bits f) (ha : a.isNaN = false)
    (hr : (Spec.sqrt x86Policy f rm a).1.isNaN = false) :
    IEEEFloat.Spec.sqrt { x86Policy with nan := N } f rm a = Spec.sqrt x86Policy f rm a :=
  IEEEFloat.Spec.sqrt_withNaN x86Policy N x86Policy_nan_lawful hN hf a ha hr

/-- x86 `fma` does not depend on the NaN rules (as `add_x86_indep`). -/
theorem fma_x86_indep {f : Format} (hf : f.WF) (rm : RoundingMode) (N : IEEEFloat.NaNRules)
    (hN : N.Lawful) (x y z : Bits f) (hx : x.isNaN = false) (hy : y.isNaN = false)
    (hz : z.isNaN = false) (hr : (Spec.fma x86Policy f rm x y z).1.isNaN = false) :
    IEEEFloat.Spec.fma { x86Policy with nan := N } f rm x y z = Spec.fma x86Policy f rm x y z :=
  IEEEFloat.Spec.fma_withNaN x86Policy N x86Policy_nan_lawful hN hf x y z hx hy hz hr

/-- x86 `convert` of a non-NaN operand does not depend on the NaN rules. -/
theorem convert_x86_indep {src dst : Format} (hsrc : src.WF) (rm : RoundingMode)
    (N : IEEEFloat.NaNRules) (a : Bits src) (ha : a.isNaN = false) :
    IEEEFloat.Spec.convert { x86Policy with nan := N } rm src dst a = Spec.convert x86Policy rm src dst a :=
  IEEEFloat.Spec.convert_withNaN x86Policy N hsrc a ha

/-! ## Invalid operations give the x86 default NaN -/

section
variable {f : Format} (hf : f.WF) (rm : RoundingMode)
include hf

/-- **An invalid x86 addition gives the default NaN**: with no NaN operand, a
NaN result is `NaN.default f` (`0xFFF8000000000000`, `0xFFC00000`). -/
theorem SSE.add_eq_default {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (Spec.add x86Policy f rm a b).1.isNaN = true) : (Spec.add x86Policy f rm a b).1 = NaN.default f :=
  IEEEFloat.Spec.add_eq_defaultNaN x86Policy_nan_lawful hf ha hb h

/-- An invalid x86 subtraction gives the default NaN. -/
theorem SSE.sub_eq_default {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (Spec.sub x86Policy f rm a b).1.isNaN = true) : (Spec.sub x86Policy f rm a b).1 = NaN.default f :=
  IEEEFloat.Spec.sub_eq_defaultNaN x86Policy_nan_lawful hf ha hb h

/-- An invalid x86 multiplication gives the default NaN. -/
theorem SSE.mul_eq_default {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (Spec.mul x86Policy f rm a b).1.isNaN = true) : (Spec.mul x86Policy f rm a b).1 = NaN.default f :=
  IEEEFloat.Spec.mul_eq_defaultNaN x86Policy_nan_lawful hf ha hb h

/-- An invalid x86 division gives the default NaN. -/
theorem SSE.div_eq_default {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (Spec.div x86Policy f rm a b).1.isNaN = true) : (Spec.div x86Policy f rm a b).1 = NaN.default f :=
  IEEEFloat.Spec.div_eq_defaultNaN x86Policy_nan_lawful hf ha hb h

/-- An invalid x86 square root gives the default NaN. -/
theorem SSE.sqrt_eq_default {a : Bits f} (ha : a.isNaN = false)
    (h : (Spec.sqrt x86Policy f rm a).1.isNaN = true) : (Spec.sqrt x86Policy f rm a).1 = NaN.default f :=
  IEEEFloat.Spec.sqrt_eq_defaultNaN x86Policy_nan_lawful hf ha h

/-- An invalid x86 fused multiply-add gives the default NaN. -/
theorem SSE.fma_eq_default {x y z : Bits f} (hx : x.isNaN = false) (hy : y.isNaN = false)
    (hz : z.isNaN = false) (h : (Spec.fma x86Policy f rm x y z).1.isNaN = true) :
    (Spec.fma x86Policy f rm x y z).1 = NaN.default f :=
  IEEEFloat.Spec.fma_eq_defaultNaN x86Policy_nan_lawful hf hx hy hz h

end

/-- The policy-generic fast rounding core at the x86 policy is the x86 fast
core `roundCore` (which the x86 fast operations call), by definition. -/
theorem roundCoreWith_x86Policy (f : Format) :
    IEEEFloat.Fast.roundCoreWith (IEEEFloat.Fast.Consts.of f) x86Policy.tininess
      x86Policy.exactTinyUnderflow (x86Policy.flushOutput f) =
      IEEEFloat.Fast.roundCore (IEEEFloat.Fast.Consts.of f) := rfl

end X86Float
