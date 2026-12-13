/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Generic
public import IEEEFloat.Spec.Bijection

@[expose] public section

/-!
# The NaN rules do not affect non-NaN arithmetic

**Policy independence.**  Let `P` and `Q` be policies that differ only in
their NaN rules (`P.EqExceptNaN Q`: NaN selection, quieting, the default
NaN, and NaN conversion), both lawful (`NaNRules.Lawful`).  For non-NaN
operands (finite or infinite) of a well-formed format, whenever `P`'s
result is not a NaN, `Q` gives the same result bits *and* flags:
`add_indep`, `sub_indep`, `mul_indep`, `div_indep`, `sqrt_indep`,
`fma_indep`.  The hypothesis on the result excludes exactly the invalid
operations, such as `+0 / +0`, `∞ − ∞` or `√−1`, which return each policy's
own default NaN.  Conversions between formats need no such hypothesis
(`convert_indep`), nor do integer-to-float (`ofInt_indep`) and
float-to-integer (`toInt_indep`, for every operand: their invalid results
are not NaN rules).

Tininess and flushing do affect finite results and flags, so they are part
of what the two policies share.

Each theorem is first proved with `Q` written as `{ P with nan := N }`
(`add_withNaN` and the rest).
-/

namespace IEEEFloat

namespace PolicyIndependence

variable {f : Format}

theorem zero_isNaN (hf : f.WF) (s : Bool) : (encode (Value.zero s) : Bits f).isNaN = false := by
  have hv : (Value.zero s : Value f).Valid := by
    have := hf.1
    have h1 : 0 < f.maxBExp := by unfold Format.maxBExp; have := Nat.one_lt_two_pow (n := f.e) (by omega); omega
    exact ⟨h1, Nat.two_pow_pos _⟩
  show (decode (encode (Value.zero s : Value f))).isNaN = false
  rw [decode_encode hv]; rfl

theorem flushIn_isNaN (hf : f.WF) (fl : Flags) {a : Bits f} (ha : a.isNaN = false) :
    (flushIn fl a).1.isNaN = false := by
  unfold flushIn; split
  · exact zero_isNaN hf _
  · exact ha

theorem invalid_isNaN {P : Policy} (hP : P.nan.Lawful) (hf : f.WF) :
    (P.invalid f).1.isNaN = true := hP.defaultNaN_isNaN f hf

theorem or_fst {α : Type} (r : α × Flags) (g : Flags) : ((r.1, r.2 ||| g) : α × Flags).1 = r.1 := rfl

/-- Unpacking passes non-NaN operands on as non-NaN operands. -/
theorem unpack1_congr {P P' : Policy} (hfl : P'.flushInput = P.flushInput) (hf : f.WF)
    {a : Bits f} (ha : a.isNaN = false) {k k' : Bits f → Bits f × Flags}
    (h : ∀ a', a'.isNaN = false → (k a').1.isNaN = false → k' a' = k a')
    (hr : (P.unpack1 a k).1.isNaN = false) : P'.unpack1 a k' = P.unpack1 a k := by
  unfold Policy.unpack1 at *
  rw [hfl]
  cases hfi : P.flushInput f with
  | none => rw [hfi] at hr; exact h a ha hr
  | some fl =>
    rw [hfi] at hr
    have ha' := flushIn_isNaN hf fl ha
    simp only at hr ⊢
    rw [h _ ha' hr]

theorem unpack2_congr {P P' : Policy} (hfl : P'.flushInput = P.flushInput) (hf : f.WF)
    {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    {k k' : Bits f → Bits f → Bits f × Flags}
    (h : ∀ a' b', a'.isNaN = false → b'.isNaN = false → (k a' b').1.isNaN = false → k' a' b' = k a' b')
    (hr : (P.unpack2 a b k).1.isNaN = false) : P'.unpack2 a b k' = P.unpack2 a b k := by
  unfold Policy.unpack2 at *
  rw [hfl]
  cases hfi : P.flushInput f with
  | none => rw [hfi] at hr; exact h a b ha hb hr
  | some fl =>
    rw [hfi] at hr
    have ha' := flushIn_isNaN hf fl ha
    have hb' := flushIn_isNaN hf fl hb
    simp only at hr ⊢
    rw [h _ _ ha' hb' hr]

theorem unpack3_congr {P P' : Policy} (hfl : P'.flushInput = P.flushInput) (hf : f.WF)
    {x y z : Bits f} (hx : x.isNaN = false) (hy : y.isNaN = false) (hz : z.isNaN = false)
    {k k' : Bits f → Bits f → Bits f → Bits f × Flags}
    (h : ∀ x' y' z', x'.isNaN = false → y'.isNaN = false → z'.isNaN = false →
      (k x' y' z').1.isNaN = false → k' x' y' z' = k x' y' z')
    (hr : (P.unpack3 x y z k).1.isNaN = false) : P'.unpack3 x y z k' = P.unpack3 x y z k := by
  unfold Policy.unpack3 at *
  rw [hfl]
  cases hfi : P.flushInput f with
  | none => rw [hfi] at hr; exact h x y z hx hy hz hr
  | some fl =>
    rw [hfi] at hr
    have hx' := flushIn_isNaN hf fl hx
    have hy' := flushIn_isNaN hf fl hy
    have hz' := flushIn_isNaN hf fl hz
    simp only at hr ⊢
    rw [h _ _ _ hx' hy' hz' hr]

/-- Unpacking passes a non-NaN operand on as a non-NaN operand (any result type). -/
theorem unpack1_congr' {P P' : Policy} (hfl : P'.flushInput = P.flushInput) (hf : f.WF)
    {α : Type} {a : Bits f} (ha : a.isNaN = false) {k k' : Bits f → α × Flags}
    (h : ∀ a', a'.isNaN = false → k' a' = k a') : P'.unpack1 a k' = P.unpack1 a k := by
  unfold Policy.unpack1
  rw [hfl]
  cases hfi : P.flushInput f with
  | none => exact h a ha
  | some fl => simp only; rw [h _ (flushIn_isNaN hf fl ha)]

end PolicyIndependence

open PolicyIndependence

namespace Spec

variable {f : Format} {rm : RoundingMode}

theorem add_withNaN (P : Policy) (N : NaNRules) (hP : P.nan.Lawful) (hN : N.Lawful) (hf : f.WF)
    (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (add P f rm a b).1.isNaN = false) :
    add { P with nan := N } f rm a b = add P f rm a b := by
  unfold add at *
  refine unpack2_congr (P := P) (P' := { P with nan := N }) rfl hf ha hb (fun a' b' ha' hb' hr' => ?_) hr
  simp only [hN.nan2_none a' b' ha' hb', hP.nan2_none a' b' ha' hb'] at hr' ⊢
  have hinv := hP.defaultNaN_isNaN f hf
  generalize decode a' = x at hr' ⊢
  generalize decode b' = y at hr' ⊢
  cases x <;> cases y <;> simp only at hr' ⊢ <;> (repeat' split) <;> (try rfl) <;>
    simp_all [Policy.invalid]

theorem sub_withNaN (P : Policy) (N : NaNRules) (hP : P.nan.Lawful) (hN : N.Lawful) (hf : f.WF)
    (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (sub P f rm a b).1.isNaN = false) :
    sub { P with nan := N } f rm a b = sub P f rm a b := by
  unfold sub at *
  refine unpack2_congr (P := P) (P' := { P with nan := N }) rfl hf ha hb (fun a' b' ha' hb' hr' => ?_) hr
  simp only [hN.nan2_none a' b' ha' hb', hP.nan2_none a' b' ha' hb'] at hr' ⊢
  have hinv := hP.defaultNaN_isNaN f hf
  generalize decode a' = x at hr' ⊢
  generalize decode b' = y at hr' ⊢
  cases x <;> cases y <;> simp only at hr' ⊢ <;> (repeat' split) <;> (try rfl) <;>
    simp_all [Policy.invalid]

theorem mul_withNaN (P : Policy) (N : NaNRules) (hP : P.nan.Lawful) (hN : N.Lawful) (hf : f.WF)
    (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (mul P f rm a b).1.isNaN = false) :
    mul { P with nan := N } f rm a b = mul P f rm a b := by
  unfold mul at *
  refine unpack2_congr (P := P) (P' := { P with nan := N }) rfl hf ha hb (fun a' b' ha' hb' hr' => ?_) hr
  simp only [hN.nan2_none a' b' ha' hb', hP.nan2_none a' b' ha' hb'] at hr' ⊢
  have hinv := hP.defaultNaN_isNaN f hf
  generalize decode a' = x at hr' ⊢
  generalize decode b' = y at hr' ⊢
  cases x <;> cases y <;> simp only at hr' ⊢ <;> (repeat' split) <;> (try rfl) <;>
    simp_all [Policy.invalid]

theorem div_withNaN (P : Policy) (N : NaNRules) (hP : P.nan.Lawful) (hN : N.Lawful) (hf : f.WF)
    (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (div P f rm a b).1.isNaN = false) :
    div { P with nan := N } f rm a b = div P f rm a b := by
  unfold div at *
  refine unpack2_congr (P := P) (P' := { P with nan := N }) rfl hf ha hb (fun a' b' ha' hb' hr' => ?_) hr
  simp only [hN.nan2_none a' b' ha' hb', hP.nan2_none a' b' ha' hb'] at hr' ⊢
  have hinv := hP.defaultNaN_isNaN f hf
  generalize decode a' = x at hr' ⊢
  generalize decode b' = y at hr' ⊢
  cases x <;> cases y <;> simp only at hr' ⊢ <;> (repeat' split) <;> (try rfl) <;>
    simp_all [Policy.invalid]

theorem sqrt_withNaN (P : Policy) (N : NaNRules) (hP : P.nan.Lawful) (hN : N.Lawful) (hf : f.WF)
    (a : Bits f) (ha : a.isNaN = false) (hr : (sqrt P f rm a).1.isNaN = false) :
    sqrt { P with nan := N } f rm a = sqrt P f rm a := by
  unfold sqrt at *
  refine unpack1_congr (P := P) (P' := { P with nan := N }) rfl hf ha (fun a' ha' hr' => ?_) hr
  simp only [hN.nan1_none a' ha', hP.nan1_none a' ha'] at hr' ⊢
  have hinv := hP.defaultNaN_isNaN f hf
  generalize decode a' = x at hr' ⊢
  cases x <;> (try simp only at hr' ⊢) <;> (repeat' split) <;> (try rfl) <;>
    simp_all [Policy.invalid]

theorem fma_withNaN (P : Policy) (N : NaNRules) (hP : P.nan.Lawful) (hN : N.Lawful) (hf : f.WF)
    (x y z : Bits f) (hx : x.isNaN = false) (hy : y.isNaN = false) (hz : z.isNaN = false)
    (hr : (fma P f rm x y z).1.isNaN = false) :
    fma { P with nan := N } f rm x y z = fma P f rm x y z := by
  unfold fma at *
  refine unpack3_congr (P := P) (P' := { P with nan := N }) rfl hf hx hy hz
    (fun x' y' z' hx' hy' hz' hr' => ?_) hr
  simp only [hN.nan3_none x' y' z' hx' hy' hz', hP.nan3_none x' y' z' hx' hy' hz'] at hr' ⊢
  have hinv := hP.defaultNaN_isNaN f hf
  (repeat' split) <;> (try rfl) <;> simp_all [Policy.invalid]

theorem convert_withNaN (P : Policy) (N : NaNRules) {src dst : Format} (hsrc : src.WF)
    (a : Bits src) (ha : a.isNaN = false) :
    convert { P with nan := N } rm src dst a = convert P rm src dst a := by
  unfold convert
  show (match P.convertHook rm src dst a with | some r => r | none => _) =
    (match P.convertHook rm src dst a with | some r => r | none => _)
  split
  · rfl
  refine unpack1_congr' (P := P) (P' := { P with nan := N }) rfl hsrc ha (fun a' ha' => ?_)
  simp only
  cases hd : decode a' with
  | nan s m => simp [Bits.isNaN, hd, Value.isNaN] at ha'
  | inf s => rfl
  | finite s be m => rfl

/-- Integer to float uses no NaN rule. -/
theorem ofInt_withNaN (P : Policy) (N : NaNRules) (n : Int) :
    ofInt { P with nan := N } f rm n = ofInt P f rm n := rfl

/-- Float to integer uses no NaN rule (its NaN result is `intInvalid`). -/
theorem toInt_withNaN (P : Policy) (N : NaNRules) (signed : Bool) (w : Nat) (a : Bits f) :
    toInt { P with nan := N } f rm signed w a = toInt P f rm signed w a := rfl

/-! ## Policies that differ only in their NaN rules -/

section
variable {P Q : Policy} (hPQ : P.EqExceptNaN Q) (hP : P.nan.Lawful) (hQ : Q.nan.Lawful) (hf : f.WF)
include hPQ hP hQ hf

/-- **Policy independence of `add`.** -/
theorem add_indep (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (add P f rm a b).1.isNaN = false) : add Q f rm a b = add P f rm a b := by
  rw [← hPQ]; exact add_withNaN P Q.nan hP hQ hf a b ha hb hr

/-- **Policy independence of `sub`.** -/
theorem sub_indep (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (sub P f rm a b).1.isNaN = false) : sub Q f rm a b = sub P f rm a b := by
  rw [← hPQ]; exact sub_withNaN P Q.nan hP hQ hf a b ha hb hr

/-- **Policy independence of `mul`.** -/
theorem mul_indep (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (mul P f rm a b).1.isNaN = false) : mul Q f rm a b = mul P f rm a b := by
  rw [← hPQ]; exact mul_withNaN P Q.nan hP hQ hf a b ha hb hr

/-- **Policy independence of `div`.** -/
theorem div_indep (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (div P f rm a b).1.isNaN = false) : div Q f rm a b = div P f rm a b := by
  rw [← hPQ]; exact div_withNaN P Q.nan hP hQ hf a b ha hb hr

/-- **Policy independence of `sqrt`.** -/
theorem sqrt_indep (a : Bits f) (ha : a.isNaN = false)
    (hr : (sqrt P f rm a).1.isNaN = false) : sqrt Q f rm a = sqrt P f rm a := by
  rw [← hPQ]; exact sqrt_withNaN P Q.nan hP hQ hf a ha hr

/-- **Policy independence of `fma`.** -/
theorem fma_indep (x y z : Bits f) (hx : x.isNaN = false) (hy : y.isNaN = false)
    (hz : z.isNaN = false) (hr : (fma P f rm x y z).1.isNaN = false) :
    fma Q f rm x y z = fma P f rm x y z := by
  rw [← hPQ]; exact fma_withNaN P Q.nan hP hQ hf x y z hx hy hz hr

end

/-- **Policy independence of conversions between formats**, for every
non-NaN operand. -/
theorem convert_indep {P Q : Policy} (hPQ : P.EqExceptNaN Q) {src dst : Format} (hsrc : src.WF)
    (a : Bits src) (ha : a.isNaN = false) : convert Q rm src dst a = convert P rm src dst a := by
  rw [← hPQ]; exact convert_withNaN P Q.nan hsrc a ha

theorem ofInt_indep {P Q : Policy} (hPQ : P.EqExceptNaN Q) (n : Int) :
    ofInt Q f rm n = ofInt P f rm n := by
  rw [← hPQ]; rfl

theorem toInt_indep {P Q : Policy} (hPQ : P.EqExceptNaN Q) (signed : Bool) (w : Nat) (a : Bits f) :
    toInt Q f rm signed w a = toInt P f rm signed w a := by
  rw [← hPQ]; rfl

/-! ## Finite operands

The statements of PLAN.md: finite operands, a non-NaN result.  (A finite
encoding is not a NaN.) -/

theorem isNaN_of_isFinite {a : Bits f} (h : a.isFinite = true) : a.isNaN = false := by
  unfold Bits.isFinite at h; unfold Bits.isNaN
  cases hd : decode a <;> simp_all [Value.isFinite, Value.isNaN]

section
variable {P Q : Policy} (hPQ : P.EqExceptNaN Q) (hP : P.nan.Lawful) (hQ : Q.nan.Lawful) (hf : f.WF)
include hPQ hP hQ hf

theorem add_indep_finite (a b : Bits f) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hr : (add P f rm a b).1.isNaN = false) : add Q f rm a b = add P f rm a b :=
  add_indep hPQ hP hQ hf a b (isNaN_of_isFinite ha) (isNaN_of_isFinite hb) hr
theorem sub_indep_finite (a b : Bits f) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hr : (sub P f rm a b).1.isNaN = false) : sub Q f rm a b = sub P f rm a b :=
  sub_indep hPQ hP hQ hf a b (isNaN_of_isFinite ha) (isNaN_of_isFinite hb) hr
theorem mul_indep_finite (a b : Bits f) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hr : (mul P f rm a b).1.isNaN = false) : mul Q f rm a b = mul P f rm a b :=
  mul_indep hPQ hP hQ hf a b (isNaN_of_isFinite ha) (isNaN_of_isFinite hb) hr
theorem div_indep_finite (a b : Bits f) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hr : (div P f rm a b).1.isNaN = false) : div Q f rm a b = div P f rm a b :=
  div_indep hPQ hP hQ hf a b (isNaN_of_isFinite ha) (isNaN_of_isFinite hb) hr
theorem sqrt_indep_finite (a : Bits f) (ha : a.isFinite = true)
    (hr : (sqrt P f rm a).1.isNaN = false) : sqrt Q f rm a = sqrt P f rm a :=
  sqrt_indep hPQ hP hQ hf a (isNaN_of_isFinite ha) hr
theorem fma_indep_finite (x y z : Bits f) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hz : z.isFinite = true) (hr : (fma P f rm x y z).1.isNaN = false) :
    fma Q f rm x y z = fma P f rm x y z :=
  fma_indep hPQ hP hQ hf x y z (isNaN_of_isFinite hx) (isNaN_of_isFinite hy) (isNaN_of_isFinite hz) hr

end

end Spec

end IEEEFloat
