/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.Characterisation
public import IEEEFloat.Theory.Tininess
public import IEEEFloat.Theory.PolicyIndependence

@[expose] public section

/-!
# Rounding gives no NaN; invalid operations give the default NaN

* **Rounding never produces a NaN** (for a well-formed format): `roundBits`
  and `Spec.finite` of any rational (`roundBits_isNaN`, `Spec.finite_isNaN`),
  and the same under any policy, with its tininess rule and flushing
  (`Policy.round_valid`, `Policy.roundBits_isNaN`, `Policy.finite_isNaN`).
* **An invalid operation gives the default NaN** (IEEE 754-2019 §7.2): for
  `add`, `sub`, `mul`, `div`, `sqrt` and `fma` under a policy with lawful NaN
  rules, with no NaN operand, a NaN result is exactly the policy's default
  NaN `P.nan.defaultNaN f` (`Spec.add_eq_defaultNaN` and the rest).  The
  x86 instances (the default NaN `0xFFF8000000000000` / `0xFFC00000`) are
  `X86Float.Spec.add_eq_default` and the rest, the A64 ones
  `AArch64Float.fadd_eq_defaultNaN` and the rest.
-/

namespace IEEEFloat

variable {f : Format}

/-! ## Rounding never produces a NaN -/

/-- **`roundBits` never produces a NaN encoding.** -/
theorem roundBits_isNaN (hf : f.WF) (rm : RoundingMode) (q : Rat) :
    (roundBits f rm q).1.isNaN = false := by
  show (decode (encode (round f rm q).1)).isNaN = false
  rw [decode_encode (round_valid hf rm q)]; exact round_not_nan hf rm q

/-- **`Spec.finite` never produces a NaN encoding**: the rounding of an exact
result, or the zero of the given sign. -/
theorem Spec.finite_isNaN (hf : f.WF) (rm : RoundingMode) (q : Rat) (zs : Bool) :
    (Spec.finite f rm q zs).1.isNaN = false := by
  unfold Spec.finite
  split
  · exact PolicyIndependence.zero_isNaN hf zs
  · exact roundBits_isNaN hf rm q

namespace Policy

variable (P : Policy)

/-- Rounding under a policy gives a valid value that is not a NaN. -/
theorem round_valid (hf : f.WF) (rm : RoundingMode) (q : Rat) :
    (P.round f rm q).1.Valid ∧ (P.round f rm q).1.isNaN = false := by
  have h1 := IEEEFloat.round_valid hf rm q
  have h2 := round_not_nan hf rm q
  unfold Policy.round
  split
  · simp only
    cases P.exactTinyUnderflow && P.isTiny f rm q <;>
      simp only [Bool.cond_false, Bool.cond_true, roundWith_fst] <;> exact ⟨h1, h2⟩
  · split
    · have := hf.1
      have h1 : 0 < f.maxBExp := by
        unfold Format.maxBExp; have := Nat.one_lt_two_pow (n := f.e) (by lia); lia
      exact ⟨⟨h1, Nat.two_pow_pos _⟩, rfl⟩
    · rw [roundWith_fst]; exact ⟨h1, h2⟩

/-- `Policy.roundBits` never produces a NaN encoding. -/
theorem roundBits_isNaN (hf : f.WF) (rm : RoundingMode) (q : Rat) :
    (P.roundBits f rm q).1.isNaN = false := by
  show (decode (encode (P.round f rm q).1)).isNaN = false
  rw [decode_encode (P.round_valid hf rm q).1]; exact (P.round_valid hf rm q).2

/-- **Rounding never produces a NaN**, under any policy: `Policy.finite`,
the finite result of every operation. -/
theorem finite_isNaN (hf : f.WF) (rm : RoundingMode) (q : Rat) (zs : Bool) :
    (P.finite f rm q zs).1.isNaN = false := by
  unfold Policy.finite
  split
  · exact PolicyIndependence.zero_isNaN hf zs
  · exact P.roundBits_isNaN hf rm q

end Policy

/-! ## Invalid operations give the default NaN -/

namespace Spec

open PolicyIndependence

variable {P : Policy} {rm : RoundingMode}

private theorem inf_isNaN' (s : Bool) : (inf f s).isNaN = false := by
  show (decode (encode (Value.inf s : Value f))).isNaN = false
  rw [decode_encode (v := (Value.inf s : Value f)) trivial]; rfl

private theorem zero_isNaN' (hf : f.WF) (s : Bool) : (zero f s).isNaN = false := zero_isNaN hf s

private theorem sqrtPosP_isNaN' (hf : f.WF) (x : Rat) : (sqrtPosP P f rm x).1.isNaN = false := by
  have h : ∀ t, (sqrtPosWith t f rm x).1.isNaN = false := fun t => by
    unfold sqrtPosWith; exact roundBits_isNaN hf rm _
  unfold sqrtPosP
  split
  · cases P.exactTinyUnderflow && sqrtTiny P.tininess f rm x <;> exact h P.tininess
  · split
    · exact zero_isNaN hf false
    · exact h P.tininess

/-- The property of a result `r`: if it is a NaN, it is the default NaN. -/
private abbrev DefNaN (P : Policy) (f : Format) (r : Bits f) : Prop :=
  r.isNaN = true → r = P.nan.defaultNaN f

private theorem defNaN_of (P : Policy) {r : Bits f} (h : r.isNaN = false) : DefNaN P f r :=
  fun h' => by rw [h] at h'; cases h'

private theorem unpack1_defNaN (hf : f.WF) {a : Bits f} (ha : a.isNaN = false)
    (k : Bits f → Bits f × Flags) (h : ∀ a', a'.isNaN = false → DefNaN P f (k a').1) :
    DefNaN P f (P.unpack1 a k).1 := by
  unfold Policy.unpack1
  split
  · exact h a ha
  · exact h _ (flushIn_isNaN hf _ ha)

private theorem unpack2_defNaN (hf : f.WF) {a b : Bits f} (ha : a.isNaN = false)
    (hb : b.isNaN = false) (k : Bits f → Bits f → Bits f × Flags)
    (h : ∀ a' b', a'.isNaN = false → b'.isNaN = false → DefNaN P f (k a' b').1) :
    DefNaN P f (P.unpack2 a b k).1 := by
  unfold Policy.unpack2
  split
  · exact h a b ha hb
  · exact h _ _ (flushIn_isNaN hf _ ha) (flushIn_isNaN hf _ hb)

private theorem unpack3_defNaN (hf : f.WF) {x y z : Bits f} (hx : x.isNaN = false)
    (hy : y.isNaN = false) (hz : z.isNaN = false) (k : Bits f → Bits f → Bits f → Bits f × Flags)
    (h : ∀ x' y' z', x'.isNaN = false → y'.isNaN = false → z'.isNaN = false →
      DefNaN P f (k x' y' z').1) :
    DefNaN P f (P.unpack3 x y z k).1 := by
  unfold Policy.unpack3
  split
  · exact h x y z hx hy hz
  · exact h _ _ _ (flushIn_isNaN hf _ hx) (flushIn_isNaN hf _ hy) (flushIn_isNaN hf _ hz)

/-- Close one row of an operation's case split: the default NaN, an infinity,
a zero, a rounded result, or an operand that is not a NaN. -/
local macro "defnan_row" : tactic => `(tactic| first
  | (with_reducible show DefNaN P f (P.invalid f).1); exact fun _ => rfl
  | with_reducible exact defNaN_of _ (inf_isNaN' _)
  | with_reducible exact defNaN_of _ (zero_isNaN ‹_› _)
  | with_reducible exact defNaN_of _ (zero_isNaN' ‹_› _)
  | with_reducible exact defNaN_of _ (P.finite_isNaN ‹_› _ _ _)
  | with_reducible exact defNaN_of _ (sqrtPosP_isNaN' ‹_› _)
  | exact defNaN_of _ (by with_reducible assumption))

variable (hP : P.nan.Lawful) (hf : f.WF)
include hP hf

/-- **An invalid addition gives the default NaN**: with no NaN operand, a NaN
result (`∞ − ∞`) is the policy's default NaN. -/
theorem add_eq_defaultNaN {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (add P f rm a b).1.isNaN = true) : (add P f rm a b).1 = P.nan.defaultNaN f := by
  unfold add at *
  refine unpack2_defNaN hf ha hb _ (fun a b ha hb => ?_) h
  simp only [hP.nan2_none a b ha hb]
  generalize decode a = x
  generalize decode b = y
  cases x <;> cases y <;> (try simp only) <;> (repeat' split) <;> (try simp only) <;> defnan_row

/-- An invalid subtraction gives the default NaN. -/
theorem sub_eq_defaultNaN {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (sub P f rm a b).1.isNaN = true) : (sub P f rm a b).1 = P.nan.defaultNaN f := by
  unfold sub at *
  refine unpack2_defNaN hf ha hb _ (fun a b ha hb => ?_) h
  simp only [hP.nan2_none a b ha hb]
  generalize decode a = x
  generalize decode b = y
  cases x <;> cases y <;> (try simp only) <;> (repeat' split) <;> (try simp only) <;> defnan_row

/-- An invalid multiplication (`0 × ∞`) gives the default NaN. -/
theorem mul_eq_defaultNaN {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (mul P f rm a b).1.isNaN = true) : (mul P f rm a b).1 = P.nan.defaultNaN f := by
  unfold mul at *
  refine unpack2_defNaN hf ha hb _ (fun a b ha hb => ?_) h
  simp only [hP.nan2_none a b ha hb]
  generalize decode a = x
  generalize decode b = y
  cases x <;> cases y <;> (try simp only) <;> (repeat' split) <;> (try simp only) <;> defnan_row

/-- An invalid division (`0 / 0`, `∞ / ∞`) gives the default NaN. -/
theorem div_eq_defaultNaN {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (div P f rm a b).1.isNaN = true) : (div P f rm a b).1 = P.nan.defaultNaN f := by
  unfold div at *
  refine unpack2_defNaN hf ha hb _ (fun a b ha hb => ?_) h
  simp only [hP.nan2_none a b ha hb]
  generalize decode a = x
  generalize decode b = y
  cases x <;> cases y <;> (try simp only) <;> (repeat' split) <;> (try simp only) <;> defnan_row

/-- An invalid square root (of a negative nonzero number or `−∞`) gives the
default NaN. -/
theorem sqrt_eq_defaultNaN {a : Bits f} (ha : a.isNaN = false)
    (h : (sqrt P f rm a).1.isNaN = true) : (sqrt P f rm a).1 = P.nan.defaultNaN f := by
  unfold sqrt at *
  refine unpack1_defNaN hf ha _ (fun a ha => ?_) h
  simp only [hP.nan1_none a ha]
  generalize decode a = x
  cases x <;> (try simp only) <;> (repeat' split) <;> (try simp only) <;> defnan_row

/-- An invalid fused multiply-add (`0 × ∞ + z`, `∞ − ∞` after the product)
gives the default NaN. -/
theorem fma_eq_defaultNaN {x y z : Bits f} (hx : x.isNaN = false) (hy : y.isNaN = false)
    (hz : z.isNaN = false) (h : (fma P f rm x y z).1.isNaN = true) :
    (fma P f rm x y z).1 = P.nan.defaultNaN f := by
  unfold fma at *
  refine unpack3_defNaN hf hx hy hz _ (fun x y z hx hy hz => ?_) h
  simp only [hP.nan3_none x y z hx hy hz]
  (repeat' split) <;> (try simp only) <;> defnan_row

end Spec

end IEEEFloat
