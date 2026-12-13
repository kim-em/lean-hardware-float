/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Ref.Correct
public import X86Float.API

@[expose] public section

/-!
# Float to integer

* `truncate` is truncation toward zero (`truncate_eq_iff`): for a finite
  value `q`, `t = truncate q` is the integer with `|t| ≤ |q| < |t| + 1`
  and the sign of `q` (or zero);
* the specification form `toInt? lo hi` returns `some (truncate q)` for a
  finite input whose truncation lies in `[lo, hi]` and `none` otherwise
  (`toInt?_eq_some_iff`, `toInt?_eq_none_iff`);
* the x86 form `cvtt w` agrees with it (as `BitVec.ofInt w t`, precision iff
  inexact) when it returns `some`, and otherwise returns the integer
  indefinite value `0x80…0` and raises invalid (`cvtt_of_toInt?_some`,
  `cvtt_of_toInt?_none`, `cvtt_invalid_iff`);
* a valid input whose result is `INT_MIN = -2^(w-1)` gives the same bits as
  the indefinite value, but no invalid flag (`cvtt_intMin`,
  `cvtt_of_rat_eq_intMin`), with concrete binary32/binary64 instances.
-/

namespace X86Float
namespace Spec

open RatPow

variable {f : Format}

/-- The range bounds `cvtt` uses at width `w`. -/
abbrev cvttLo (w : Nat) : Int := -(2 ^ (w - 1) : Int)
abbrev cvttHi (w : Nat) : Int := 2 ^ (w - 1) - 1

/-! ## Truncation -/

private theorem truncate_rat_sign_false {v : Value f} (h : v.sign = false) : 0 ≤ v.rat := by
  rw [Ref.rat_eq, h]
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := v.sig)) (Rat.le_of_lt (two_zpow_pos v.qexp))
  simp [Value.signRat]; grind

private theorem truncate_rat_sign_true {v : Value f} (h : v.sign = true) : v.rat ≤ 0 := by
  rw [Ref.rat_eq, h]
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := v.sig)) (Rat.le_of_lt (two_zpow_pos v.qexp))
  simp [Value.signRat]; grind

/-- For a nonnegative value, truncation is the floor. -/
theorem truncate_of_nonneg {v : Value f} (h : 0 ≤ v.rat) : truncate f v = v.rat.floor := by
  unfold truncate
  cases hs : v.sign
  · rfl
  · have h0 : v.rat = 0 := Rat.le_antisymm (truncate_rat_sign_true hs) h
    simp [h0]; decide

/-- For a nonpositive value, truncation is `-⌊-q⌋` (the ceiling). -/
theorem truncate_of_nonpos {v : Value f} (h : v.rat ≤ 0) :
    truncate f v = -((-v.rat).floor) := by
  unfold truncate
  cases hs : v.sign
  · have h0 : v.rat = 0 := Rat.le_antisymm h (truncate_rat_sign_false hs)
    simp [h0]; decide
  · rfl

/-- The integer `t` is the truncation toward zero of the rational value `q`
of `v` exactly when `|t| ≤ |q| < |t| + 1` with `t` of the sign of `q`
(or zero); written without absolute values. -/
theorem truncate_eq_iff (v : Value f) (t : Int) :
    truncate f v = t ↔
      (0 ≤ v.rat ∧ 0 ≤ t ∧ (t : Rat) ≤ v.rat ∧ v.rat < t + 1) ∨
      (v.rat ≤ 0 ∧ t ≤ 0 ∧ v.rat ≤ t ∧ (t : Rat) < v.rat + 1) := by
  constructor
  · rintro rfl
    by_cases h : 0 ≤ v.rat
    · left
      rw [truncate_of_nonneg h]
      refine ⟨h, Rat.le_floor_iff.2 (by simpa using h), Rat.floor_le _, ?_⟩
      have := Rat.lt_floor_add_one v.rat; simpa using this
    · right
      have h' : v.rat ≤ 0 := Rat.le_of_lt (Rat.not_le.1 h)
      rw [truncate_of_nonpos h']
      have h1 := Rat.floor_le (-v.rat)
      have h2 := Rat.lt_floor_add_one (-v.rat)
      have h3 : (0 : Int) ≤ (-v.rat).floor := Rat.le_floor_iff.2 (by simp; grind)
      refine ⟨h', by omega, ?_, ?_⟩
      · rw [Rat.intCast_neg]; grind
      · rw [Rat.intCast_neg]; simp at h2; grind
  · rintro (⟨h, _, h1, h2⟩ | ⟨h, _, h1, h2⟩)
    · rw [truncate_of_nonneg h, floor_eq_of_bounds h1 h2]
    · rw [truncate_of_nonpos h]
      have : (-v.rat).floor = -t :=
        floor_eq_of_bounds (by rw [Rat.intCast_neg]; grind) (by rw [Rat.intCast_neg]; grind)
      omega

/-- Truncation of an exact integer value is that integer. -/
theorem truncate_of_rat_eq_int {v : Value f} {n : Int} (h : v.rat = n) : truncate f v = n := by
  rw [truncate_eq_iff, h]
  by_cases hn : 0 ≤ n
  · left
    have : (0 : Rat) ≤ n := by exact_mod_cast hn
    exact ⟨this, hn, Rat.le_refl, by grind⟩
  · right
    have : (n : Rat) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
    exact ⟨this, by omega, Rat.le_refl, by grind⟩

/-! ## The specification form -/

/-- `toInt?` returns `some t` exactly for a finite input whose truncation
`t` is in range. -/
theorem toInt?_eq_some_iff (lo hi : Int) (a : Bits f) (t : Int) :
    toInt? f lo hi a = some t ↔
      a.isFinite = true ∧ truncate f (decode a) = t ∧ lo ≤ t ∧ t ≤ hi := by
  unfold toInt?
  show _ ↔ (decode a).isFinite = true ∧ _
  generalize decode a = v
  cases v with
  | finite =>
    simp only [Value.isFinite, true_and]
    split
    · constructor
      · intro h; cases h; exact ⟨rfl, ‹_ ∧ _›⟩
      · rintro ⟨rfl, _⟩; rfl
    · constructor
      · intro h; cases h
      · rintro ⟨rfl, h⟩; exact absurd h ‹_›
  | inf => simp [Value.isFinite]
  | nan => simp [Value.isFinite]

/-- `toInt?` returns `none` exactly for a NaN, an infinity, or a finite
input whose truncation is out of range. -/
theorem toInt?_eq_none_iff (lo hi : Int) (a : Bits f) :
    toInt? f lo hi a = none ↔
      a.isNaN = true ∨ a.isInf = true ∨
      (a.isFinite = true ∧ (truncate f (decode a) < lo ∨ hi < truncate f (decode a))) := by
  unfold toInt?
  show _ ↔ (decode a).isNaN = true ∨ (decode a).isInf = true ∨ ((decode a).isFinite = true ∧ _)
  generalize decode a = v
  cases v with
  | finite =>
    simp only [Value.isFinite, Value.isNaN, Value.isInf, true_and]
    split
    · simp only [reduceCtorEq, false_iff, Bool.false_eq_true, false_or]; omega
    · simp only [true_iff, Bool.false_eq_true, false_or]; omega
  | inf => simp [Value.isInf]
  | nan => simp [Value.isNaN]

theorem toInt?_of_isNaN (lo hi : Int) {a : Bits f} (h : a.isNaN = true) : toInt? f lo hi a = none :=
  (toInt?_eq_none_iff lo hi a).2 (.inl h)

theorem toInt?_of_isInf (lo hi : Int) {a : Bits f} (h : a.isInf = true) : toInt? f lo hi a = none :=
  (toInt?_eq_none_iff lo hi a).2 (.inr (.inl h))

/-! ## The x86 form -/

/-- `cvtt` agrees with `toInt?` when that returns `some t`: the result is
`t` as a `w`-bit two's-complement integer, precision is raised iff the
truncation is inexact, and nothing else. -/
theorem cvtt_of_toInt?_some (w : Nat) {a : Bits f} {t : Int}
    (h : toInt? f (cvttLo w) (cvttHi w) a = some t) :
    cvtt f w a = (BitVec.ofInt w t, { precision := ((t : Rat) != (decode a).rat) }) := by
  unfold cvtt; rw [h]

/-- Otherwise `cvtt` returns the integer indefinite value and raises invalid. -/
theorem cvtt_of_toInt?_none (w : Nat) {a : Bits f} (h : toInt? f (cvttLo w) (cvttHi w) a = none) :
    cvtt f w a = (intIndefinite w, { invalid := true }) := by
  unfold cvtt; rw [h]

/-- `cvtt` raises invalid exactly when the specification form is `none`. -/
theorem cvtt_invalid_iff (w : Nat) (a : Bits f) :
    (cvtt f w a).2.invalid = true ↔ toInt? f (cvttLo w) (cvttHi w) a = none := by
  cases h : toInt? f (cvttLo w) (cvttHi w) a with
  | none => simp [cvtt_of_toInt?_none w h]
  | some t => simp [cvtt_of_toInt?_some w h]

/-- In the valid case precision is raised exactly when the input is not an
integer. -/
theorem cvtt_precision_iff (w : Nat) {a : Bits f} {t : Int}
    (h : toInt? f (cvttLo w) (cvttHi w) a = some t) :
    (cvtt f w a).2.precision = true ↔ (t : Rat) ≠ (decode a).rat := by
  rw [cvtt_of_toInt?_some w h]; simp

/-- The integer indefinite value is the bit pattern of `INT_MIN = -2^(w-1)`. -/
theorem intIndefinite_eq_ofInt {w : Nat} (hw : 1 ≤ w) :
    intIndefinite w = BitVec.ofInt w (-(2 ^ (w - 1) : Int)) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [intIndefinite, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  simp only [Nat.add_sub_cancel]
  have hp : (2 : Nat) ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hk := Nat.two_pow_pos k
  rw [Nat.mod_eq_of_lt (by omega)]
  have e : (-(2 ^ k : Int)) = (2 ^ k : Int) + (-1) * ((2 ^ (k + 1) : Nat) : Int) := by
    rw [hp]; push_cast; omega
  rw [e, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by rw [hp]; push_cast; omega)]
  rw [show ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) by push_cast; rfl, Int.toNat_natCast]

/-- A *valid* conversion whose result is `INT_MIN = -2^(w-1)` has the same
result bits as the integer indefinite value, but does not raise invalid. -/
theorem cvtt_intMin {w : Nat} (hw : 1 ≤ w) {a : Bits f} (ha : a.isFinite = true)
    (ht : truncate f (decode a) = -(2 ^ (w - 1) : Int)) :
    (cvtt f w a).1 = intIndefinite w ∧ (cvtt f w a).2.invalid = false := by
  have hs : toInt? f (cvttLo w) (cvttHi w) a = some (-(2 ^ (w - 1) : Int)) := by
    rw [toInt?_eq_some_iff]
    have := Int.pow_pos (m := w - 1) (show (0 : Int) < 2 by decide)
    exact ⟨ha, ht, Int.le_refl _, by unfold cvttHi; omega⟩
  rw [cvtt_of_toInt?_some w hs, intIndefinite_eq_ofInt hw]
  simp

/-- The input `-2^(w-1)` exactly: the result is `0x80…0` with no flags at
all. -/
theorem cvtt_of_rat_eq_intMin {w : Nat} (hw : 1 ≤ w) {a : Bits f} (ha : a.isFinite = true)
    (hq : (decode a).rat = ((-(2 ^ (w - 1) : Int) : Int) : Rat)) :
    cvtt f w a = (intIndefinite w, {}) := by
  have ht := truncate_of_rat_eq_int hq
  have hs : toInt? f (cvttLo w) (cvttHi w) a = some (-(2 ^ (w - 1) : Int)) := by
    rw [toInt?_eq_some_iff]
    have := Int.pow_pos (m := w - 1) (show (0 : Int) < 2 by decide)
    exact ⟨ha, ht, Int.le_refl _, by unfold cvttHi; omega⟩
  rw [cvtt_of_toInt?_some w hs, intIndefinite_eq_ofInt hw, ← hq]
  simp

end Spec

/-! ## Concrete instances (binary64/binary32 to int32/int64) -/

/-- `cvttsd2si r32` of `-2^31`: `INT_MIN`, no flags. -/
theorem F64.cvtt32With_intMin : F64.cvtt32With 0xC1E0000000000000#64 = (0x80000000#32, {}) := by
  decide +kernel

/-- `cvttsd2si r32` of `-2^31 - 0.5`: truncates to `INT_MIN`, only precision. -/
theorem F64.cvtt32With_intMin_sub_half :
    F64.cvtt32With 0xC1E0000000100000#64 = (0x80000000#32, { precision := true }) := by
  decide +kernel

/-- `cvttsd2si r32` of `-2^31 - 1`: out of range, the indefinite value with
invalid. -/
theorem F64.cvtt32With_intMin_sub_one :
    F64.cvtt32With 0xC1E0000000200000#64 = (0x80000000#32, { invalid := true }) := by
  decide +kernel

/-- `cvttsd2si r32` of the default NaN: the indefinite value with invalid. -/
theorem F64.cvtt32With_nan :
    F64.cvtt32With 0xFFF8000000000000#64 = (0x80000000#32, { invalid := true }) := by
  decide +kernel

/-- `cvttsd2si r32` of `2^31`: out of range. -/
theorem F64.cvtt32With_two_pow_31 :
    F64.cvtt32With 0x41E0000000000000#64 = (0x80000000#32, { invalid := true }) := by
  decide +kernel

/-- `cvttsd2si r64` of `-2^63`: `INT64_MIN`, no flags. -/
theorem F64.cvtt64With_intMin :
    F64.cvtt64With 0xC3E0000000000000#64 = (0x8000000000000000#64, {}) := by
  decide +kernel

/-- `cvttsd2si r64` of `2^63`: out of range. -/
theorem F64.cvtt64With_two_pow_63 :
    F64.cvtt64With 0x43E0000000000000#64 = (0x8000000000000000#64, { invalid := true }) := by
  decide +kernel

/-- `cvttss2si r32` of `-2^31`: `INT_MIN`, no flags. -/
theorem F32.cvtt32With_intMin : F32.cvtt32With 0xCF000000#32 = (0x80000000#32, {}) := by
  decide +kernel

/-- `cvttss2si r32` of `2^31`: out of range. -/
theorem F32.cvtt32With_two_pow_31 :
    F32.cvtt32With 0x4F000000#32 = (0x80000000#32, { invalid := true }) := by
  decide +kernel

/-- `cvttss2si r64` of `-2^63`: `INT64_MIN`, no flags. -/
theorem F32.cvtt64With_intMin :
    F32.cvtt64With 0xDF000000#32 = (0x8000000000000000#64, {}) := by
  decide +kernel

/-- `cvttss2si r64` of `2^63`: out of range. -/
theorem F32.cvtt64With_two_pow_63 :
    F32.cvtt64With 0x5F000000#32 = (0x8000000000000000#64, { invalid := true }) := by
  decide +kernel

end X86Float
