/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.PolicyIndependence

@[expose] public section

/-!
# Result bits depend only on the NaN rules, tininess and flushing

The denormal-operand flag (`denormalOperand`), trapped-underflow reporting
(`exactTinyUnderflow`) and the integer invalid result (`intInvalid`) of a
policy affect flags or integer results only, and the `fmaZeroInfQNaN` rule
affects only operations with a NaN operand.  So two policies with the same
input and output flushing and conversion hook, and the same tininess rule
wherever results are flushed (`Policy.SameRounding`; without flushing,
tininess affects only the underflow flag), give the same result *bits* on
non-NaN operands whenever the first result is not a NaN, if both have
lawful NaN rules:
`Spec.add_bits`, `sub_bits`, `mul_bits`, `div_bits`, `sqrt_bits`,
`fma_bits`, and `convert_bits` (every non-NaN operand).  This extends
`IEEEFloat.Theory.PolicyIndependence` (which fixes everything but the NaN
rules, and gives the flags too).

The core C contract (`IEEEFloat/C/Permitted.lean`) uses this to compare an
architecture's results with its target-independent reference.
-/

namespace IEEEFloat

/-- `P` and `Q` round and flush alike: the same input and output flushing
and conversion hook, and the same tininess rule for every format with
output flushing (without flushing, tininess affects only the underflow
flag).  The other fields (NaN rules,
`fmaZeroInfQNaN`, `denormalOperand`, `exactTinyUnderflow`, `intInvalid`) may
differ. -/
structure Policy.SameRounding (P Q : Policy) : Prop where
  tininess : ∀ f, P.flushOutput f ≠ none → P.tininess = Q.tininess
  flushInput : P.flushInput = Q.flushInput
  flushOutput : P.flushOutput = Q.flushOutput
  convertHook : P.convertHook = Q.convertHook

theorem Policy.SameRounding.symm {P Q : Policy} (h : P.SameRounding Q) : Q.SameRounding P :=
  ⟨fun f hq => (h.tininess f (h.flushOutput ▸ hq)).symm, h.flushInput.symm, h.flushOutput.symm,
    h.convertHook.symm⟩

namespace PolicyBits

variable {f : Format} {rm : RoundingMode}

theorem roundWith_fst (t t' : Tininess) (q : Rat) :
    (roundWith t f rm q).1 = (roundWith t' f rm q).1 := by
  unfold roundWith
  generalize isTinyWith t f rm q = b1
  generalize isTinyWith t' f rm q = b2
  split
  · rfl
  dsimp only
  (repeat' split) <;> rfl

theorem round_fst {P Q : Policy} (ht : P.flushOutput f ≠ none → P.tininess = Q.tininess)
    (ho : P.flushOutput = Q.flushOutput) (q : Rat) : (P.round f rm q).1 = (Q.round f rm q).1 := by
  unfold Policy.round
  rw [← ho]
  split
  · simp only
    rw [show ∀ (c : Bool) (r : Value f × Flags) (g : Flags), (bif c then (r.1, g) else r).1 = r.1 from
      fun c _ _ => by cases c <;> rfl,
      show ∀ (c : Bool) (r : Value f × Flags) (g : Flags), (bif c then (r.1, g) else r).1 = r.1 from
      fun c _ _ => by cases c <;> rfl]
    exact roundWith_fst _ _ q
  · rw [← ht (by simp_all)]

theorem finite_fst {P Q : Policy} (ht : P.flushOutput f ≠ none → P.tininess = Q.tininess)
    (ho : P.flushOutput = Q.flushOutput)
    (q : Rat) (zs : Bool) : (P.finite f rm q zs).1 = (Q.finite f rm q zs).1 := by
  unfold Policy.finite Policy.roundBits
  split
  · rfl
  · show encode (P.round f rm q).1 = encode (Q.round f rm q).1
    rw [round_fst ht ho]

theorem sqrtPosP_fst {P Q : Policy} (ht : P.flushOutput f ≠ none → P.tininess = Q.tininess)
    (ho : P.flushOutput = Q.flushOutput) (x : Rat) :
    (Spec.sqrtPosP P f rm x).1 = (Spec.sqrtPosP Q f rm x).1 := by
  unfold Spec.sqrtPosP
  rw [← ho]
  split
  · simp only
    rw [show ∀ (c : Bool) (r : Bits f × Flags) (g : Flags), (bif c then (r.1, g) else r).1 = r.1 from
      fun c _ _ => by cases c <;> rfl,
      show ∀ (c : Bool) (r : Bits f × Flags) (g : Flags), (bif c then (r.1, g) else r).1 = r.1 from
      fun c _ _ => by cases c <;> rfl]
    rfl
  · rw [← ht (by simp_all)]

theorem unpack1_fst {P Q : Policy} (hi : P.flushInput = Q.flushInput) {α : Type} (a : Bits f)
    {k k' : Bits f → α × Flags} (h : ∀ a, (k a).1 = (k' a).1) :
    (P.unpack1 a k).1 = (Q.unpack1 a k').1 := by
  unfold Policy.unpack1; rw [← hi]; split
  · exact h a
  · exact h _

theorem unpack2_fst {P Q : Policy} (hi : P.flushInput = Q.flushInput) {α : Type} (a b : Bits f)
    {k k' : Bits f → Bits f → α × Flags} (h : ∀ a b, (k a b).1 = (k' a b).1) :
    (P.unpack2 a b k).1 = (Q.unpack2 a b k').1 := by
  unfold Policy.unpack2; rw [← hi]; split
  · exact h a b
  · exact h _ _

theorem unpack3_fst {P Q : Policy} (hi : P.flushInput = Q.flushInput) {α : Type} (x y z : Bits f)
    {k k' : Bits f → Bits f → Bits f → α × Flags} (h : ∀ x y z, (k x y z).1 = (k' x y z).1) :
    (P.unpack3 x y z k).1 = (Q.unpack3 x y z k').1 := by
  unfold Policy.unpack3; rw [← hi]; split
  · exact h x y z
  · exact h _ _ _

private theorem unpack3_fst' {P Q : Policy} (hi : P.flushInput = Q.flushInput) (hf : f.WF) {α : Type}
    {x y z : Bits f} (hx : x.isNaN = false) (hy : y.isNaN = false) (hz : z.isNaN = false)
    {k k' : Bits f → Bits f → Bits f → α × Flags}
    (h : ∀ x y z : Bits f, x.isNaN = false → y.isNaN = false → z.isNaN = false →
      (k x y z).1 = (k' x y z).1) :
    (P.unpack3 x y z k).1 = (Q.unpack3 x y z k').1 := by
  unfold Policy.unpack3; rw [← hi]; split
  · exact h x y z hx hy hz
  · rename_i fl _
    exact h _ _ _ (PolicyIndependence.flushIn_isNaN hf fl hx) (PolicyIndependence.flushIn_isNaN hf fl hy)
      (PolicyIndependence.flushIn_isNaN hf fl hz)

end PolicyBits

open PolicyBits PolicyIndependence

namespace Spec

variable {f : Format} {rm : RoundingMode}

/-! ## Same NaN rules: the bits agree on every operand -/

section
variable {P Q : Policy} (hn : P.nan = Q.nan) (hPQ : P.SameRounding Q)
include hn hPQ

theorem add_fst (a b : Bits f) : (add P f rm a b).1 = (add Q f rm a b).1 := by
  unfold add
  refine unpack2_fst hPQ.flushInput a b (fun a b => ?_)
  rw [← hn]
  split
  · rfl
  generalize decode a = x; generalize decode b = y
  have hfin := fun q zs => finite_fst (f := f) (rm := rm) (hPQ.tininess f) hPQ.flushOutput q zs
  cases x <;> cases y <;> simp only <;> (try split) <;> simp [Policy.invalid, hn, hfin]

theorem sub_fst (a b : Bits f) : (sub P f rm a b).1 = (sub Q f rm a b).1 := by
  unfold sub
  refine unpack2_fst hPQ.flushInput a b (fun a b => ?_)
  rw [← hn]
  split
  · rfl
  generalize decode a = x; generalize decode b = y
  have hfin := fun q zs => finite_fst (f := f) (rm := rm) (hPQ.tininess f) hPQ.flushOutput q zs
  cases x <;> cases y <;> simp only <;> (try split) <;> simp [Policy.invalid, hn, hfin]

theorem mul_fst (a b : Bits f) : (mul P f rm a b).1 = (mul Q f rm a b).1 := by
  unfold mul
  refine unpack2_fst hPQ.flushInput a b (fun a b => ?_)
  rw [← hn]
  split
  · rfl
  generalize decode a = x; generalize decode b = y
  have hfin := fun q zs => finite_fst (f := f) (rm := rm) (hPQ.tininess f) hPQ.flushOutput q zs
  cases x <;> cases y <;> simp only <;> (try split) <;> simp [Policy.invalid, hn, hfin]

theorem div_fst (a b : Bits f) : (div P f rm a b).1 = (div Q f rm a b).1 := by
  unfold div
  refine unpack2_fst hPQ.flushInput a b (fun a b => ?_)
  rw [← hn]
  split
  · rfl
  generalize decode a = x; generalize decode b = y
  have hfin := fun q zs => finite_fst (f := f) (rm := rm) (hPQ.tininess f) hPQ.flushOutput q zs
  cases x <;> cases y <;> simp only <;> (repeat' split) <;> simp [Policy.invalid, hn, hfin]

theorem sqrt_fst (a : Bits f) : (sqrt P f rm a).1 = (sqrt Q f rm a).1 := by
  unfold sqrt
  refine unpack1_fst hPQ.flushInput a (fun a => ?_)
  rw [← hn]
  split
  · rfl
  have hs := fun x => sqrtPosP_fst (f := f) (rm := rm) (hPQ.tininess f) hPQ.flushOutput x
  generalize decode a = x
  cases x <;> simp only <;> (repeat' split) <;> simp [Policy.invalid, hn, hs]

/-- `fma` with operands that are not NaNs (the `fmaZeroInfQNaN` rule may
differ). -/
theorem fma_fst (hN : P.nan.Lawful) (hf : f.WF) (x y z : Bits f) (hx : x.isNaN = false)
    (hy : y.isNaN = false) (hz : z.isNaN = false) :
    (fma P f rm x y z).1 = (fma Q f rm x y z).1 := by
  unfold fma
  refine unpack3_fst' hPQ.flushInput hf hx hy hz (fun x y z hx hy hz => ?_)
  rw [← hn, hN.nan3_none x y z hx hy hz]
  have hfin := fun q zs => finite_fst (f := f) (rm := rm) (hPQ.tininess f) hPQ.flushOutput q zs
  simp only
  (repeat' split) <;> simp [Policy.invalid, hn, hfin]

theorem convert_fst {src dst : Format} (a : Bits src) :
    (convert P rm src dst a).1 = (convert Q rm src dst a).1 := by
  unfold convert
  rw [← hPQ.convertHook]
  split
  · rfl
  refine unpack1_fst hPQ.flushInput a (fun a => ?_)
  rw [← hn]
  split
  · rfl
  · rfl
  · exact finite_fst (hPQ.tininess dst) hPQ.flushOutput _ _

end

/-! ## Lawful NaN rules: the bits agree on non-NaN operands -/

private theorem withNaN_same {P Q : Policy} (hPQ : P.SameRounding Q) :
    ({ P with nan := Q.nan } : Policy).SameRounding Q :=
  ⟨hPQ.tininess, hPQ.flushInput, hPQ.flushOutput, hPQ.convertHook⟩

section
variable {P Q : Policy} (hPQ : P.SameRounding Q) (hP : P.nan.Lawful) (hQ : Q.nan.Lawful) (hf : f.WF)
include hPQ hP hQ hf

theorem add_bits (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (add P f rm a b).1.isNaN = false) : (add Q f rm a b).1 = (add P f rm a b).1 := by
  rw [← add_withNaN P Q.nan hP hQ hf a b ha hb hr]
  exact (add_fst (P := { P with nan := Q.nan }) (Q := Q) rfl (withNaN_same hPQ) a b).symm

theorem sub_bits (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (sub P f rm a b).1.isNaN = false) : (sub Q f rm a b).1 = (sub P f rm a b).1 := by
  rw [← sub_withNaN P Q.nan hP hQ hf a b ha hb hr]
  exact (sub_fst (P := { P with nan := Q.nan }) (Q := Q) rfl (withNaN_same hPQ) a b).symm

theorem mul_bits (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (mul P f rm a b).1.isNaN = false) : (mul Q f rm a b).1 = (mul P f rm a b).1 := by
  rw [← mul_withNaN P Q.nan hP hQ hf a b ha hb hr]
  exact (mul_fst (P := { P with nan := Q.nan }) (Q := Q) rfl (withNaN_same hPQ) a b).symm

theorem div_bits (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (div P f rm a b).1.isNaN = false) : (div Q f rm a b).1 = (div P f rm a b).1 := by
  rw [← div_withNaN P Q.nan hP hQ hf a b ha hb hr]
  exact (div_fst (P := { P with nan := Q.nan }) (Q := Q) rfl (withNaN_same hPQ) a b).symm

theorem sqrt_bits (a : Bits f) (ha : a.isNaN = false)
    (hr : (sqrt P f rm a).1.isNaN = false) : (sqrt Q f rm a).1 = (sqrt P f rm a).1 := by
  rw [← sqrt_withNaN P Q.nan hP hQ hf a ha hr]
  exact (sqrt_fst (P := { P with nan := Q.nan }) (Q := Q) rfl (withNaN_same hPQ) a).symm

theorem fma_bits (x y z : Bits f) (hx : x.isNaN = false) (hy : y.isNaN = false)
    (hz : z.isNaN = false) (hr : (fma P f rm x y z).1.isNaN = false) :
    (fma Q f rm x y z).1 = (fma P f rm x y z).1 := by
  rw [← fma_withNaN P Q.nan hP hQ hf x y z hx hy hz hr]
  exact (fma_fst (P := { P with nan := Q.nan }) (Q := Q) rfl (withNaN_same hPQ) hQ hf x y z hx hy hz).symm

end

/-- Conversions between formats: the bits agree on every non-NaN operand. -/
theorem convert_bits {P Q : Policy} (hPQ : P.SameRounding Q) {src dst : Format} (hsrc : src.WF)
    (a : Bits src) (ha : a.isNaN = false) :
    (convert Q rm src dst a).1 = (convert P rm src dst a).1 := by
  rw [← convert_withNaN P Q.nan hsrc a ha]
  exact (convert_fst (P := { P with nan := Q.nan }) (Q := Q) rfl (withNaN_same hPQ) a).symm

end Spec

end IEEEFloat
