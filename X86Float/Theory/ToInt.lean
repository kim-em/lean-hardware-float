/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Ref.Correct
public import X86Float.Theory.ToIntBasic

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
-- END GENERATED ALIASES

/-!
# Float to integer

* `truncate` is truncation toward zero (`truncate_eq_iff`): for a finite
  value `q`, `t = truncate q` is the integer with `|t| ≤ |q| < |t| + 1`
  and the sign of `q` (or zero);
* the specification form `toInt?` and the x86 form `cvtt` agree whenever
  `toInt?` is `some` (`X86Float/Theory/ToIntBasic.lean`, which needs only the
  API: `toInt?_eq_some_iff`, `cvtt_of_toInt?_some`, `F64.cvtt32_of_toInt32?`, …);
* a valid input whose result is `INT_MIN = -2^(w-1)` gives the same bits as
  the indefinite value, but no invalid flag (`cvtt_intMin`,
  `cvtt_of_rat_eq_intMin`), with concrete binary32/binary64 instances.
-/

namespace X86Float
namespace Spec

open RatPow

variable {f : Format}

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
