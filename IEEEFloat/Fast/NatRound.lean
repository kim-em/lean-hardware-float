/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.RoundP

@[expose] public section

/-!
# The rounding core in `Nat` arithmetic, for every format

`Fast.N.round C rm neg c j` rounds `(-1)^neg · c · 2^j` (`c > 0` a natural
number of any size) to the format whose constants are `C`, and returns the
encoding as a natural number with the flags, tininess detected before
rounding.  It is the reference rounding `Ref.round` with `d = 1`, the
division by a power of two done by shifts (`shr`): a shift by more than the
width of `c` sees a value below half and never materialises the power of
two.  `round_eq` proves it equal to `Ref.roundBitsP P` for every format and
every policy whose rounding detects tininess before rounding, does not flush
and raises underflow only for inexact results (the binary128 policy).

Unlike the `UInt64` core (`Fast.roundCore`), nothing here bounds the format
or the width of `c`: the binary128 kernels use it directly, and the same
code runs on the tiny formats of the exhaustive tests.
-/

namespace IEEEFloat
namespace Fast
namespace N

open Ref

/-- Precomputed constants of a format, as natural numbers. -/
structure NC where
  fb : Nat
  emin : Int
  maxQ : Int
  /-- `2^fb` -/
  hidden : Nat
  /-- `2^p` -/
  twoP : Nat
  /-- `2^(e + fb)`, the sign bit -/
  signBit : Nat
  /-- `2^e - 1` -/
  maxBE : Nat
  /-- `2^fb - 1` -/
  fracMask : Nat
  /-- `e + fb` -/
  sgnSh : Nat
  /-- `bias + fb` -/
  biasFb : Int
  /-- `2^(fb - 1)`, the quiet bit -/
  qbit : Nat

def NC.of (f : Format) : NC where
  fb := f.fracBits
  emin := f.emin
  maxQ := f.maxQuantumExp
  hidden := 2 ^ f.fracBits
  twoP := 2 ^ f.p
  signBit := 2 ^ (f.e + f.fracBits)
  maxBE := 2 ^ f.e - 1
  fracMask := 2 ^ f.fracBits - 1
  sgnSh := f.e + f.fracBits
  biasFb := (f.bias : Int) + f.fracBits
  qbit := 2 ^ (f.fracBits - 1)

section
variable {f : Format}
@[simp] theorem NC.of_fb : (NC.of f).fb = f.fracBits := rfl
@[simp] theorem NC.of_emin : (NC.of f).emin = f.emin := rfl
@[simp] theorem NC.of_maxQ : (NC.of f).maxQ = f.maxQuantumExp := rfl
@[simp] theorem NC.of_hidden : (NC.of f).hidden = 2 ^ f.fracBits := rfl
@[simp] theorem NC.of_twoP : (NC.of f).twoP = 2 ^ f.p := rfl
@[simp] theorem NC.of_signBit : (NC.of f).signBit = 2 ^ (f.e + f.fracBits) := rfl
@[simp] theorem NC.of_maxBE : (NC.of f).maxBE = 2 ^ f.e - 1 := rfl
@[simp] theorem NC.of_fracMask : (NC.of f).fracMask = 2 ^ f.fracBits - 1 := rfl
@[simp] theorem NC.of_sgnSh : (NC.of f).sgnSh = f.e + f.fracBits := rfl
@[simp] theorem NC.of_biasFb : (NC.of f).biasFb = (f.bias : Int) + f.fracBits := rfl
@[simp] theorem NC.of_qbit : (NC.of f).qbit = 2 ^ (f.fracBits - 1) := rfl
end

/-- Assemble an encoding from its fields (`Bits.ofFields`). -/
@[inline] def fields (C : NC) (s : Bool) (be m : Nat) : Nat :=
  (if s then C.signBit else 0) + (be <<< C.fb) + m

theorem fields_eq (f : Format) (s : Bool) (be m : Nat) :
    BitVec.ofNat f.width (fields (NC.of f) s be m) = Bits.ofFields s be m := by
  unfold fields Bits.ofFields NC.of
  simp only [Nat.shiftLeft_eq]

/-- The rounding decision of `Ref.roundDiv` from the truncation `t` and the
comparisons of the remainder: `lt` (`2r < D`), `gt` (`D < 2r`), `z`
(`r = 0`). -/
@[inline] def pick (rm : RoundingMode) (neg : Bool) (t : Nat) (lt gt z : Bool) : Nat :=
  match rm with
  | .nearestEven => if lt then t else if gt then t + 1 else if t % 2 = 0 then t else t + 1
  | .nearestAway => if lt then t else t + 1
  | .towardZero => t
  | .up => if z || neg then t else t + 1
  | .down => if z || !neg then t else t + 1
  | .odd => if z || t % 2 = 1 then t else t + 1

theorem roundDiv_pick (rm : RoundingMode) (neg : Bool) (N D : Nat) :
    roundDiv rm neg N D =
      (pick rm neg (N / D) (decide (2 * (N % D) < D)) (decide (D < 2 * (N % D))) (decide (N % D = 0)),
        N % D != 0) := by
  unfold roundDiv pick
  cases rm <;> simp

/-- Round `c / 2^sh` (`sh ≥ 1`) to an integer, with inexactness: a shift that
leaves nothing above half (`c < 2^(sh-1)`) is decided without `2^sh`. -/
@[inline] def shr (rm : RoundingMode) (neg : Bool) (c sh : Nat) : Nat × Bool :=
  if c >>> (sh - 1) = 0 then (pick rm neg 0 true false (c == 0), c != 0)
  else
    let t := c >>> sh
    let r := c - (t <<< sh)
    let half := 1 <<< (sh - 1)
    (pick rm neg t (decide (r < half)) (decide (half < r)) (r == 0), r != 0)

theorem shr_eq (rm : RoundingMode) (neg : Bool) (c sh : Nat) (hsh : 1 ≤ sh) :
    shr rm neg c sh = roundDiv rm neg c (2 ^ sh) := by
  have hD : 2 ^ sh = 2 * 2 ^ (sh - 1) := by
    rw [← Nat.pow_succ']; congr 1; lia
  rw [roundDiv_pick]
  unfold shr
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]
  split
  · rename_i h
    have hlt : c < 2 ^ (sh - 1) := by
      rcases Nat.lt_or_ge c (2 ^ (sh - 1)) with h' | h'
      · exact h'
      · have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by rw [Nat.one_mul]; exact h')
        lia
    have h1 : c / 2 ^ sh = 0 := Nat.div_eq_of_lt (by lia)
    have h2 : c % 2 ^ sh = c := Nat.mod_eq_of_lt (by lia)
    rw [h1, h2]
    simp only [Prod.mk.injEq, and_true]
    congr 1
    · simp; lia
    · simp; lia
  · have e := Nat.div_add_mod c (2 ^ sh)
    have hr : c - c / 2 ^ sh * 2 ^ sh = c % 2 ^ sh := by
      rw [Nat.mul_comm]; lia
    rw [hr]
    simp only [Prod.mk.injEq]
    refine ⟨?_, by simp⟩
    congr 1
    · simp only [decide_eq_decide]; lia
    · simp only [decide_eq_decide]; lia

/-- The encoding of the overflow result (`overflowValue`), by direction. -/
@[inline] def overflowBits (C : NC) (rm : RoundingMode) (neg : Bool) : Nat :=
  match rm with
  | .nearestEven | .nearestAway => fields C neg C.maxBE 0
  | .towardZero | .odd => fields C neg (C.maxBE - 1) C.fracMask
  | .up => if neg then fields C true (C.maxBE - 1) C.fracMask else fields C false C.maxBE 0
  | .down => if neg then fields C true C.maxBE 0 else fields C false (C.maxBE - 1) C.fracMask

private theorem overflowBits_eq (f : Format) (rm : RoundingMode) (neg : Bool) :
    BitVec.ofNat f.width (overflowBits (NC.of f) rm neg) = encode (overflowValue f rm neg) := by
  rw [encode_eq_encodeFields]
  unfold overflowBits overflowValue
  cases rm <;> (try cases neg) <;>
    simp only [encodeFields, Value.maxFinite, fields_eq, Bool.false_eq_true, ite_true, ite_false] <;>
    rfl

/-- Round `c / 2^sh` to an integer for any integer `sh`; a nonpositive `sh`
is an exact left shift. -/
@[inline] def shrInt (rm : RoundingMode) (neg : Bool) (c : Nat) (sh : Int) : Nat × Bool :=
  if sh ≤ 0 then (c <<< (-sh).toNat, false) else shr rm neg c sh.toNat

/-- **The rounding core**: `(-1)^neg · c · 2^j` (`c > 0`) rounded to the
format of `C`, tininess before rounding, as an encoding and the flags. -/
@[inline] def round (C : NC) (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int) : Nat × Flags :=
  let E : Int := (Nat.log2 c : Int) + j
  let Q : Int := max E C.emin - C.fb
  let sh : Int := Q - j
  let r := shrInt rm neg c sh
  let mQ : Nat × Int := if r.1 = C.twoP then (C.hidden, Q + 1) else (r.1, Q)
  if C.maxQ < mQ.2 then (overflowBits C rm neg, { overflow := true, precision := true })
  else
    let fl : Flags := { precision := r.2, underflow := r.2 && decide (E < C.emin) }
    if mQ.1 < C.hidden then (fields C neg 0 mQ.1, fl)
    else (fields C neg (mQ.2 - (C.emin - C.fb) + 1).toNat (mQ.1 - C.hidden), fl)

private theorem roundDiv_one' (rm : RoundingMode) (neg : Bool) (N : Nat) :
    roundDiv rm neg N 1 = (N, false) := by
  unfold roundDiv; cases rm <;> simp [Nat.mod_one]

/-- The rounding division of `Ref.round` at `d = 1` is `round`'s shift. -/
private theorem shift_eq (rm : RoundingMode) (neg : Bool) (c : Nat) (s : Int) :
    roundDiv rm neg (scale c 1 s).1 (scale c 1 s).2 = shrInt rm neg c (-s) := by
  rw [scale_eq]; unfold shrInt
  split
  · rename_i h
    have : (-s).toNat = 0 := by lia
    simp only [this, Nat.pow_zero, Nat.mul_one, Nat.shiftLeft_eq, Int.neg_neg]
    exact roundDiv_one' rm neg _
  · rename_i h
    rw [shr_eq rm neg c _ (by lia)]
    have : s.toNat = 0 := by lia
    simp [this]

/-- Tininess before rounding, flush to none, underflow only when inexact:
the policy rounding is `roundBitsWith .beforeRounding`. -/
theorem roundBitsP_before (P : Policy) (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat)
    (k : Int) (ht : P.tininess = .beforeRounding) (hfl : P.flushOutput f = none)
    (het : P.exactTinyUnderflow = false) :
    roundBitsP P f rm neg n d k = Ref.roundBitsWith .beforeRounding f rm neg n d k := by
  unfold roundBitsP roundP Ref.roundBitsWith
  rw [hfl, het, ht]
  rfl

/-- **The `Nat` rounding core is the reference rounding**, for every format. -/
theorem round_eq (P : Policy) (f : Format) (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int)
    (hc : 0 < c) (ht : P.tininess = .beforeRounding) (hfl : P.flushOutput f = none)
    (het : P.exactTinyUnderflow = false) :
    (BitVec.ofNat f.width (round (NC.of f) rm neg c j).1, (round (NC.of f) rm neg c j).2) =
      roundBitsP P f rm neg c 1 j := by
  rw [roundBitsP_before P f rm neg c 1 j ht hfl het]
  unfold Ref.roundBitsWith Ref.roundWith Ref.tinyWith Ref.round round
  have hc0 : (c = 0) = False := by simp; lia
  have hc1 : (c != 0) = true := by simp; lia
  simp only [hc0, ite_false, log2_c c j hc, hc1, Bool.true_and]
  have hS := shift_eq rm neg c (j - (max ((Nat.log2 c : Int) + j) f.emin - f.fracBits))
  have e : -(j - (max ((Nat.log2 c : Int) + j) f.emin - f.fracBits)) =
      max ((Nat.log2 c : Int) + j) f.emin - f.fracBits - j := by lia
  rw [e] at hS
  simp only [Format.quantumExp, NC.of_fb, NC.of_emin, NC.of_maxQ, NC.of_hidden, NC.of_twoP]
  simp only [hS]
  obtain ⟨⟨m, inex⟩, hr⟩ : ∃ r, shrInt rm neg c (max ((Nat.log2 c : Int) + j) f.emin - f.fracBits - j) = r :=
    ⟨_, rfl⟩
  simp only [hr]
  by_cases hm : m = 2 ^ f.p
  all_goals
    simp only [hm, ite_true, ite_false]
    split
    · rw [overflowBits_eq]; rfl
    · split
      all_goals
        refine Prod.ext ?_ ?_
        · simp only [encode_eq_encodeFields, encodeFields]; rw [← fields_eq]
        · cases inex <;> rfl

end N
end Fast
end IEEEFloat
