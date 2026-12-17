/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.NatSum

@[expose] public section

/-!
# Encodings as natural numbers: fields, classes, results

The `Nat` kernels read an encoding's fields with shifts and masks
(`bexpN`, `fracN`, `signN`), classify it from the fields (`isNaNF`,
`isSNaNF`), and form the significand and exponent of a finite value
(`sigN`, `qexpN`), with lemmas equating each to the definitions on `Bits f`
and `Value f` (`decode_fields`: `decode` is the field case split).  Results
are assembled from fields too (`fields_eq`).

`finish` rounds a compressed sum (`sum2`) or returns the exact zero, and
`finish_eq` proves it equal to `Ref.finiteIntP P` of the exact sum for the
policies of `round_eq`.  `roundOr` is the same for an exact product.
-/

namespace IEEEFloat
namespace Fast
namespace N

open Ref

variable {f : Format}

@[inline] def signN (C : NC) (x : Nat) : Bool := (x >>> C.sgnSh) % 2 == 1
@[inline] def bexpN (C : NC) (x : Nat) : Nat := (x >>> C.fb) &&& C.maxBE
@[inline] def fracN (C : NC) (x : Nat) : Nat := x &&& C.fracMask

theorem signN_eq (a : Bits f) : signN (NC.of f) a.toNat = a.sign := by
  unfold signN Bits.sign; rw [Nat.shiftRight_eq_div_pow]; rfl

theorem bexpN_eq (a : Bits f) : bexpN (NC.of f) a.toNat = a.bexp := by
  unfold bexpN Bits.bexp
  rw [Nat.shiftRight_eq_div_pow, NC.of_maxBE, Nat.and_two_pow_sub_one_eq_mod]; rfl

theorem fracN_eq (a : Bits f) : fracN (NC.of f) a.toNat = a.frac := by
  unfold fracN Bits.frac; rw [NC.of_fracMask, Nat.and_two_pow_sub_one_eq_mod]

/-- The integer significand of a finite value from its fields (`Value.sig`). -/
@[inline] def sigN (C : NC) (be m : Nat) : Nat := if be = 0 then m else C.hidden + m

/-- The exponent of its last significand bit (`Value.qexp`). -/
@[inline] def qexpN (C : NC) (be : Nat) : Int := ((max be 1 : Nat) : Int) - C.biasFb

theorem sigN_eq (s : Bool) (be m : Nat) : sigN (NC.of f) be m = (Value.finite s be m : Value f).sig := by
  unfold sigN Value.sig; rfl

theorem qexpN_eq (s : Bool) (be m : Nat) :
    qexpN (NC.of f) be = (Value.finite s be m : Value f).qexp := by
  unfold qexpN Value.qexp; simp only [NC.of_biasFb]; lia

/-- `decode` is the case split on the fields. -/
theorem decode_fields (a : Bits f) :
    decode a = if a.bexp = f.maxBExp then (if a.frac = 0 then .inf a.sign else .nan a.sign a.frac)
      else .finite a.sign a.bexp a.frac := by
  rw [decode_eq_decodeFields]; rfl

theorem maxBE_eq : (NC.of f).maxBE = f.maxBExp := rfl

/-! ## Classes from the fields -/

@[inline] def isNaNF (C : NC) (be m : Nat) : Bool := be == C.maxBE && m != 0
/-- Signalling: a NaN with the quiet bit (the top fraction bit) clear. -/
@[inline] def isSNaNF (C : NC) (be m : Nat) : Bool := isNaNF C be m && (m >>> (C.fb - 1)) % 2 != 1

theorem isNaN_eq (a : Bits f) : a.isNaN = (a.bexp == f.maxBExp && a.frac != 0) := by
  unfold Bits.isNaN; rw [decode_fields]
  by_cases h1 : a.bexp = f.maxBExp <;> by_cases h2 : a.frac = 0 <;> simp [h1, h2, Value.isNaN]

theorem isNaNF_eq (a : Bits f) : isNaNF (NC.of f) a.bexp a.frac = a.isNaN := by
  rw [isNaN_eq]; rfl

theorem isSNaN_eq (a : Bits f) :
    a.isSNaN = (a.isNaN && a.frac / 2 ^ (f.fracBits - 1) % 2 != 1) := by
  rw [isNaN_eq]
  unfold Bits.isSNaN; rw [decode_fields]
  by_cases h1 : a.bexp = f.maxBExp <;> by_cases h2 : a.frac = 0 <;>
    by_cases h3 : a.frac / 2 ^ (f.fracBits - 1) % 2 = 1 <;>
    simp [h1, h2, h3, Value.isSNaN, Value.cls, Value.quietBit, Bool.beq_eq_decide_eq, bne] <;> (try split) <;> simp_all

theorem isSNaNF_eq (a : Bits f) : isSNaNF (NC.of f) a.bexp a.frac = a.isSNaN := by
  rw [isSNaN_eq, ← isNaNF_eq]
  unfold isSNaNF
  rw [Nat.shiftRight_eq_div_pow]; rfl

theorem isQNaN_eq (a : Bits f) : a.isQNaN = (a.isNaN && !a.isSNaN) := by
  rw [isSNaN_eq, isNaN_eq]
  unfold Bits.isQNaN; rw [decode_fields]
  by_cases h1 : a.bexp = f.maxBExp <;> by_cases h2 : a.frac = 0 <;>
    by_cases h3 : a.frac / 2 ^ (f.fracBits - 1) % 2 = 1 <;>
    simp [h1, h2, h3, Value.isQNaN, Value.cls, Value.quietBit, Bool.beq_eq_decide_eq, bne] <;> (try split) <;> simp_all

/-! ## Results from fields -/

theorem inf_eq (s : Bool) : BitVec.ofNat f.width (fields (NC.of f) s (NC.of f).maxBE 0) = Spec.inf f s := by
  unfold Spec.inf; rw [encode_eq_encodeFields, encodeFields, fields_eq]; rfl

theorem zero_eq (s : Bool) :
    BitVec.ofNat f.width (fields (NC.of f) s 0 0) = encode (Value.zero s : Value f) := by
  rw [encode_eq_encodeFields, Value.zero, encodeFields, fields_eq]

/-- Round `(-1)^neg · c · 2^j`, as bits of `f`. -/
@[inline] def roundB (f : Format) (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int) : Bits f × Flags :=
  let q := round (NC.of f) rm neg c j
  (BitVec.ofNat f.width q.1, q.2)

/-- The exact zero of sign `zs`, or the rounding of a compressed sum. -/
@[inline] def finish (f : Format) (rm : RoundingMode) (r : Nat × Bool × Int) (zs : Bool) : Bits f × Flags :=
  if r.1 = 0 then (BitVec.ofNat f.width (fields (NC.of f) zs 0 0), {}) else roundB f rm r.2.1 r.1 r.2.2

/-- The policies of the `Nat` kernels: tininess before rounding, no output
flushing, underflow only when inexact. -/
structure Rounds (P : Policy) (f : Format) : Prop where
  tin : P.tininess = .beforeRounding
  flush : P.flushOutput f = none
  exact : P.exactTinyUnderflow = false

theorem roundB_eq (P : Policy) (hP : Rounds P f) (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int)
    (hc : 0 < c) : roundB f rm neg c j = roundBitsP P f rm neg c 1 j :=
  round_eq P f rm neg c j hc hP.tin hP.flush hP.exact

/-- **A compressed sum, finished, is the reference rounding of the exact
sum.** -/
theorem finish_eq (P : Policy) (hP : Rounds P f) (hp : 1 ≤ f.p) (rm : RoundingMode)
    (sa : Bool) (A : Nat) (ka : Int) (sb : Bool) (B : Nat) (kb : Int) (zs : Bool) :
    finish f rm (sum2 f.p sa A ka sb B kb) zs = finiteIntP P f rm (sumI sa A ka sb B kb) (min ka kb) zs := by
  have h := sum2_spec f.p sa A ka sb B kb
  generalize sum2 f.p sa A ka sb B kb = r at h
  generalize sumI sa A ka sb B kb = s at h
  obtain ⟨h0, h1⟩ := h
  unfold finish finiteIntP
  by_cases hs : s = 0
  · rw [ite_eq_left (h0.2 hs), ite_eq_left hs, zero_eq]
  · rw [ite_eq_right (fun h => hs (h0.1 h)), ite_eq_right hs]
    obtain ⟨hn, hc, hb⟩ := h1 hs
    rw [roundB_eq P hP rm _ _ _ (by lia), hn]
    exact (roundBitsP_of_rto P f rm _ s.natAbs 1 r.1 _ r.2.2 Nat.one_pos hp hc hb).symm

/-- The exact zero of sign `zs` for `p = 0`, else the rounding of `p · 2^k`. -/
@[inline] def roundOr (f : Format) (rm : RoundingMode) (neg : Bool) (p : Nat) (k : Int) (zs : Bool) :
    Bits f × Flags :=
  if p = 0 then (BitVec.ofNat f.width (fields (NC.of f) zs 0 0), {}) else roundB f rm neg p k

theorem roundOr_eq (P : Policy) (hP : Rounds P f) (rm : RoundingMode) (neg : Bool) (p : Nat) (k : Int)
    (zs : Bool) : roundOr f rm neg p k zs =
      (if p = 0 then (encode (Value.zero zs), ({} : Flags)) else roundBitsP P f rm neg p 1 k) := by
  unfold roundOr
  split
  · rw [zero_eq]
  · rw [roundB_eq P hP rm _ _ _ (by lia)]

end N
end Fast
end IEEEFloat
