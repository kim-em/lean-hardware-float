/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.PolicyIndependence
public import X86Float.Theory.ClassTables
public import X86Float.Fast.Basic

@[expose] public section

/-!
# The x86-64 policy is lawful; policy independence at x86

`x86Policy_nan_lawful`: the x86 NaN rules return no NaN when no operand is
a NaN, and the x86 default NaN is a NaN.  So the policy-independence
theorems of `IEEEFloat.Theory.PolicyIndependence` apply to x86 and any
lawful policy that differs from it only in its NaN rules; for example
(`add_x86_indep`), x86 addition with the NaN rules replaced by any lawful
`N` gives the same bits and flags on non-NaN operands whenever the x86
result is not a NaN.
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

end X86Float
