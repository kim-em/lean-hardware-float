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

`add_eq_default` and the rest: an x86 operation with no NaN operand whose
result is a NaN (an invalid operation) returns the default NaN `NaN.default f`,
*QNaN floating-point indefinite*: `0xFFF8000000000000` in binary64 and
`0xFFC00000` in binary32 (`Bits.defaultNaN_binary64`, `Bits.defaultNaN_binary32`).
Instances of `IEEEFloat.Spec.add_eq_defaultNaN` and the rest.

`roundCoreWith_x86Policy`: the policy-generic fast rounding core
(`IEEEFloat.Fast.roundCoreWith`, proved equal to `Policy.roundBits` for every
policy) is, at `x86Policy`, the x86 fast core `roundCore`.

`Ref.add_eq_generic` and the rest: the x86 reference operations are the
policy-generic reference operations (`IEEEFloat.Ref.add`, …) at
`x86Policy`, by definition; `Ref.cvtt_eq_generic`: `cvtt` is
`IEEEFloat.Ref.toInt x86Policy` (toward zero, signed), by proof.
-/

namespace X86Float

theorem x86Policy_nan_lawful : x86Policy.nan.Lawful where
  nan1_none _ ha := Fast.propagate1_none ha
  nan2_none _ _ ha hb := Fast.propagate2_none ha hb
  nan3_none _ _ _ hx hy hz := Fast.propagate3_none hx hy hz
  defaultNaN_isNaN _ hf := Bits.defaultNaN_isNaN hf

/-- x86 addition does not depend on the NaN rules for non-NaN operands and a
non-NaN result (an instance of `IEEEFloat.Spec.add_indep`). -/
theorem add_x86_indep {f : Format} (hf : f.WF) (rm : RoundingMode) (N : IEEEFloat.NaNRules)
    (hN : N.Lawful) (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.add f rm a b).1.isNaN = false) :
    IEEEFloat.Spec.add { x86Policy with nan := N } f rm a b = Spec.add f rm a b :=
  IEEEFloat.Spec.add_withNaN x86Policy N x86Policy_nan_lawful hN hf a b ha hb hr

/-- x86 `sub` does not depend on the NaN rules (as `add_x86_indep`). -/
theorem sub_x86_indep {f : Format} (hf : f.WF) (rm : RoundingMode) (N : IEEEFloat.NaNRules)
    (hN : N.Lawful) (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.sub f rm a b).1.isNaN = false) :
    IEEEFloat.Spec.sub { x86Policy with nan := N } f rm a b = Spec.sub f rm a b :=
  IEEEFloat.Spec.sub_withNaN x86Policy N x86Policy_nan_lawful hN hf a b ha hb hr

/-- x86 `mul` does not depend on the NaN rules (as `add_x86_indep`). -/
theorem mul_x86_indep {f : Format} (hf : f.WF) (rm : RoundingMode) (N : IEEEFloat.NaNRules)
    (hN : N.Lawful) (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.mul f rm a b).1.isNaN = false) :
    IEEEFloat.Spec.mul { x86Policy with nan := N } f rm a b = Spec.mul f rm a b :=
  IEEEFloat.Spec.mul_withNaN x86Policy N x86Policy_nan_lawful hN hf a b ha hb hr

/-- x86 `div` does not depend on the NaN rules (as `add_x86_indep`). -/
theorem div_x86_indep {f : Format} (hf : f.WF) (rm : RoundingMode) (N : IEEEFloat.NaNRules)
    (hN : N.Lawful) (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.div f rm a b).1.isNaN = false) :
    IEEEFloat.Spec.div { x86Policy with nan := N } f rm a b = Spec.div f rm a b :=
  IEEEFloat.Spec.div_withNaN x86Policy N x86Policy_nan_lawful hN hf a b ha hb hr

/-- x86 `sqrt` does not depend on the NaN rules (as `add_x86_indep`). -/
theorem sqrt_x86_indep {f : Format} (hf : f.WF) (rm : RoundingMode) (N : IEEEFloat.NaNRules)
    (hN : N.Lawful) (a : Bits f) (ha : a.isNaN = false)
    (hr : (Spec.sqrt f rm a).1.isNaN = false) :
    IEEEFloat.Spec.sqrt { x86Policy with nan := N } f rm a = Spec.sqrt f rm a :=
  IEEEFloat.Spec.sqrt_withNaN x86Policy N x86Policy_nan_lawful hN hf a ha hr

/-- x86 `fma` does not depend on the NaN rules (as `add_x86_indep`). -/
theorem fma_x86_indep {f : Format} (hf : f.WF) (rm : RoundingMode) (N : IEEEFloat.NaNRules)
    (hN : N.Lawful) (x y z : Bits f) (hx : x.isNaN = false) (hy : y.isNaN = false)
    (hz : z.isNaN = false) (hr : (Spec.fma f rm x y z).1.isNaN = false) :
    IEEEFloat.Spec.fma { x86Policy with nan := N } f rm x y z = Spec.fma f rm x y z :=
  IEEEFloat.Spec.fma_withNaN x86Policy N x86Policy_nan_lawful hN hf x y z hx hy hz hr

/-- x86 `convert` of a non-NaN operand does not depend on the NaN rules. -/
theorem convert_x86_indep {src dst : Format} (hsrc : src.WF) (rm : RoundingMode)
    (N : IEEEFloat.NaNRules) (a : Bits src) (ha : a.isNaN = false) :
    IEEEFloat.Spec.convert { x86Policy with nan := N } rm src dst a = Spec.convert src dst rm a :=
  IEEEFloat.Spec.convert_withNaN x86Policy N hsrc a ha

/-! ## Invalid operations give the x86 default NaN -/

section
variable {f : Format} (hf : f.WF) (rm : RoundingMode)
include hf

/-- **An invalid x86 addition gives the default NaN**: with no NaN operand, a
NaN result is `NaN.default f` (`0xFFF8000000000000`, `0xFFC00000`). -/
theorem Spec.add_eq_default {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (Spec.add f rm a b).1.isNaN = true) : (Spec.add f rm a b).1 = NaN.default f :=
  IEEEFloat.Spec.add_eq_defaultNaN x86Policy_nan_lawful hf ha hb h

/-- An invalid x86 subtraction gives the default NaN. -/
theorem Spec.sub_eq_default {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (Spec.sub f rm a b).1.isNaN = true) : (Spec.sub f rm a b).1 = NaN.default f :=
  IEEEFloat.Spec.sub_eq_defaultNaN x86Policy_nan_lawful hf ha hb h

/-- An invalid x86 multiplication gives the default NaN. -/
theorem Spec.mul_eq_default {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (Spec.mul f rm a b).1.isNaN = true) : (Spec.mul f rm a b).1 = NaN.default f :=
  IEEEFloat.Spec.mul_eq_defaultNaN x86Policy_nan_lawful hf ha hb h

/-- An invalid x86 division gives the default NaN. -/
theorem Spec.div_eq_default {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (Spec.div f rm a b).1.isNaN = true) : (Spec.div f rm a b).1 = NaN.default f :=
  IEEEFloat.Spec.div_eq_defaultNaN x86Policy_nan_lawful hf ha hb h

/-- An invalid x86 square root gives the default NaN. -/
theorem Spec.sqrt_eq_default {a : Bits f} (ha : a.isNaN = false)
    (h : (Spec.sqrt f rm a).1.isNaN = true) : (Spec.sqrt f rm a).1 = NaN.default f :=
  IEEEFloat.Spec.sqrt_eq_defaultNaN x86Policy_nan_lawful hf ha h

/-- An invalid x86 fused multiply-add gives the default NaN. -/
theorem Spec.fma_eq_default {x y z : Bits f} (hx : x.isNaN = false) (hy : y.isNaN = false)
    (hz : z.isNaN = false) (h : (Spec.fma f rm x y z).1.isNaN = true) :
    (Spec.fma f rm x y z).1 = NaN.default f :=
  IEEEFloat.Spec.fma_eq_defaultNaN x86Policy_nan_lawful hf hx hy hz h

end

/-- The policy-generic fast rounding core at the x86 policy is the x86 fast
core `roundCore` (which the x86 fast operations call), by definition. -/
theorem roundCoreWith_x86Policy (f : Format) :
    IEEEFloat.Fast.roundCoreWith (IEEEFloat.Fast.Consts.of f) x86Policy.tininess
      x86Policy.exactTinyUnderflow (x86Policy.flushOutput f) =
      IEEEFloat.Fast.roundCore (IEEEFloat.Fast.Consts.of f) := rfl

/-! ## The x86 reference implementation is the generic one at `x86Policy`

By definition: `IEEEFloat.Ref.add x86Policy` (and the rest) unfold to the
x86 reference operations. -/

namespace Ref
open IEEEFloat.Ref

variable (f : Format) (rm : RoundingMode)

theorem add_eq_generic : Ref.add f rm = IEEEFloat.Ref.add x86Policy f rm := rfl
theorem sub_eq_generic : Ref.sub f rm = IEEEFloat.Ref.sub x86Policy f rm := rfl
theorem mul_eq_generic : Ref.mul f rm = IEEEFloat.Ref.mul x86Policy f rm := rfl
theorem div_eq_generic : Ref.div f rm = IEEEFloat.Ref.div x86Policy f rm := rfl
theorem sqrt_eq_generic : Ref.sqrt f rm = IEEEFloat.Ref.sqrt x86Policy f rm := rfl
theorem fma_eq_generic : Ref.fma f rm = IEEEFloat.Ref.fma x86Policy f rm := rfl
theorem convert_eq_generic (src dst : Format) :
    Ref.convert src dst rm = IEEEFloat.Ref.convert x86Policy rm src dst := rfl
theorem ofInt_eq_generic : Ref.ofInt f rm = IEEEFloat.Ref.ofInt x86Policy f rm := rfl

/-- `cvtt` (truncating, signed) is the generic reference conversion to
integers at `x86Policy`.  Not by definition: `cvtt` tests exactness on the
significand and the generic one on the scaled quotient; both equal
`Spec.cvtt` (`Ref.cvtt_eq`, `IEEEFloat.Ref.toInt_eq`). -/
theorem cvtt_eq_generic (w : Nat) (a : Bits f) :
    Ref.cvtt f w a = IEEEFloat.Ref.toInt x86Policy f .towardZero true w a := by
  rw [Ref.cvtt_eq, IEEEFloat.Ref.toInt_eq]; rfl

end Ref

end X86Float
