/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Ref.Correct
public import X86Float.Theory.ToIntBasic
public import IEEEFloat.Theory.ToInt
public import X86Float.Theory.ClassTables
public import X86Float.Theory.Representable

open IEEEFloat

@[expose] public section

/-!
# Float to integer

* `truncate` is truncation toward zero (`truncate_eq_iff`, proved in the
  core, `IEEEFloat.Theory.ToInt`, and exported here): for a finite
  value `q`, `t = truncate q` is the integer with `|t| ≤ |q| < |t| + 1`
  and the sign of `q` (or zero);
* the specification form `toInt?` and the x86 form `cvtt` agree whenever
  `toInt?` is `some` (`X86Float/Theory/ToIntBasic.lean`, which needs only the
  API: `toInt?_eq_some_iff`, `cvtt_of_toInt?_some`, `F64.cvtt32_of_toInt32?`, …);
* a valid input whose result is `INT_MIN = -2^(w-1)` gives the same bits as
  the indefinite value, but no invalid flag (`cvtt_intMin`,
  `cvtt_of_rat_eq_intMin`), with concrete binary32/binary64 instances;
* widening before truncation changes nothing: if `f` fits in `g` (no more
  precision and no wider exponent field), `toInt? g lo hi` of the
  conversion of `x` to `g` is `toInt? f lo hi x`, for every `x`
  (`toInt?_convert`).
-/

namespace X86Float
namespace SSE
open IEEEFloat.Spec

open RatPow

variable {f : Format}

/-- **Widening before truncation changes nothing**: if `f` fits in `g` (at
least as much precision and exponent width), truncating the conversion of `x`
to `g` is truncating `x`, with the same range check, for every `x`: a NaN
stays a NaN, an infinity an infinity, and a finite value is converted
exactly. -/
theorem toInt?_convert {g : Format} (hf : f.WF) (hg : g.WF) (hp : f.p ≤ g.p) (he : f.e ≤ g.e)
    (rm : RoundingMode) (lo hi : Int) (x : Bits f) :
    toInt? g lo hi (Spec.convert x86Policy rm f g x).1 = toInt? f lo hi x := by
  rcases Bits.trichotomy x with ⟨hn, -, -⟩ | ⟨-, hi', -⟩ | ⟨-, -, hfin⟩
  · rw [convert_nan _ _ _ hn, toInt?_of_isNaN _ _ (NaN.convert_isNaN f g hg x),
      toInt?_of_isNaN _ _ hn]
  · rw [convert_table]
    simp only [Bits.isNaN_eq_false_of_isInf hi', hi', Bool.false_eq_true, ↓reduceIte]
    rw [toInt?_of_isInf _ _ (inf_isInf _), toInt?_of_isInf _ _ hi']
  · obtain ⟨v, h1, h2, h3, h4, h5⟩ := X86Float.convert_finite hf hg hp he rm x hfin
    rw [h1]
    have hd : decode (encode v) = v := decode_encode h2
    have htr : truncate g (decode (encode v)) = truncate f (decode x) := by
      rw [hd]; unfold truncate; unfold Value.rat; rw [h4, h5]
    have hfin' : (encode v).isFinite = true := by unfold Bits.isFinite; rw [hd]; exact h3
    cases h : toInt? f lo hi x with
    | some t =>
      obtain ⟨-, ht, hl, hh⟩ := (toInt?_eq_some_iff _ _ _ _).mp h
      exact (toInt?_eq_some_iff _ _ _ _).mpr ⟨hfin', by rw [htr, ht], hl, hh⟩
    | none =>
      rcases (toInt?_eq_none_iff _ _ _).mp h with h' | h' | ⟨-, h'⟩
      · rw [Bits.isNaN_eq_false_of_isFinite hfin] at h'; cases h'
      · rw [Bits.isInf_eq_false_of_isFinite hfin] at h'; cases h'
      · exact (toInt?_eq_none_iff _ _ _).mpr (.inr (.inr ⟨hfin', by rw [htr]; exact h'⟩))

/-- A *valid* conversion whose result is `INT_MIN = -2^(w-1)` has the same
result bits as the integer indefinite value, but does not raise invalid. -/
theorem cvtt_intMin {w : Nat} (hw : 1 ≤ w) {a : Bits f} (ha : a.isFinite = true)
    (ht : truncate f (decode a) = -(2 ^ (w - 1) : Int)) :
    (Spec.toInt x86Policy f .towardZero true w a).1 = intIndefinite w ∧ (Spec.toInt x86Policy f .towardZero true w a).2.invalid = false := by
  have hs : toInt? f (cvttLo w) (cvttHi w) a = some (-(2 ^ (w - 1) : Int)) := by
    rw [toInt?_eq_some_iff]
    have := Int.pow_pos (m := w - 1) (show (0 : Int) < 2 by decide)
    exact ⟨ha, ht, Int.le_refl _, by unfold cvttHi; lia⟩
  rw [cvtt_of_toInt?_some w hs, intIndefinite_eq_ofInt hw]
  simp

/-- The input `-2^(w-1)` exactly: the result is `0x80…0` with no flags at
all. -/
theorem cvtt_of_rat_eq_intMin {w : Nat} (hw : 1 ≤ w) {a : Bits f} (ha : a.isFinite = true)
    (hq : (decode a).rat = ((-(2 ^ (w - 1) : Int) : Int) : Rat)) :
    Spec.toInt x86Policy f .towardZero true w a = (intIndefinite w, {}) := by
  have ht := truncate_of_rat_eq_int hq
  have hs : toInt? f (cvttLo w) (cvttHi w) a = some (-(2 ^ (w - 1) : Int)) := by
    rw [toInt?_eq_some_iff]
    have := Int.pow_pos (m := w - 1) (show (0 : Int) < 2 by decide)
    exact ⟨ha, ht, Int.le_refl _, by unfold cvttHi; lia⟩
  rw [cvtt_of_toInt?_some w hs, intIndefinite_eq_ofInt hw, ← hq]
  simp

end SSE

/-! ## Concrete instances (binary64/binary32 to int32/int64) -/

/-- `cvttsd2si r32` of `-2^31`: `INT_MIN`, no flags. -/
theorem F64.cvtt32With_intMin : F64.cvtt32With (F64.ofBits 0xC1E0000000000000#64) = (Int32.minValue, {}) := by
  decide +kernel

/-- `cvttsd2si r32` of `-2^31 - 0.5`: truncates to `INT_MIN`, only precision. -/
theorem F64.cvtt32With_intMin_sub_half :
    F64.cvtt32With (F64.ofBits 0xC1E0000000100000#64) = (Int32.minValue, { precision := true }) := by
  decide +kernel

/-- `cvttsd2si r32` of `-2^31 - 1`: out of range, the indefinite value with
invalid. -/
theorem F64.cvtt32With_intMin_sub_one :
    F64.cvtt32With (F64.ofBits 0xC1E0000000200000#64) = (Int32.minValue, { invalid := true }) := by
  decide +kernel

/-- `cvttsd2si r32` of the default NaN: the indefinite value with invalid. -/
theorem F64.cvtt32With_nan :
    F64.cvtt32With (F64.ofBits 0xFFF8000000000000#64) = (Int32.minValue, { invalid := true }) := by
  decide +kernel

/-- `cvttsd2si r32` of `2^31`: out of range. -/
theorem F64.cvtt32With_two_pow_31 :
    F64.cvtt32With (F64.ofBits 0x41E0000000000000#64) = (Int32.minValue, { invalid := true }) := by
  decide +kernel

/-- `cvttsd2si r64` of `-2^63`: `INT64_MIN`, no flags. -/
theorem F64.cvtt64With_intMin :
    F64.cvtt64With (F64.ofBits 0xC3E0000000000000#64) = (Int64.minValue, {}) := by
  decide +kernel

/-- `cvttsd2si r64` of `2^63`: out of range. -/
theorem F64.cvtt64With_two_pow_63 :
    F64.cvtt64With (F64.ofBits 0x43E0000000000000#64) = (Int64.minValue, { invalid := true }) := by
  decide +kernel

/-- `cvttss2si r32` of `-2^31`: `INT_MIN`, no flags. -/
theorem F32.cvtt32With_intMin : F32.cvtt32With (F32.ofBits 0xCF000000#32) = (Int32.minValue, {}) := by
  decide +kernel

/-- `cvttss2si r32` of `2^31`: out of range. -/
theorem F32.cvtt32With_two_pow_31 :
    F32.cvtt32With (F32.ofBits 0x4F000000#32) = (Int32.minValue, { invalid := true }) := by
  decide +kernel

/-- `cvttss2si r64` of `-2^63`: `INT64_MIN`, no flags. -/
theorem F32.cvtt64With_intMin :
    F32.cvtt64With (F32.ofBits 0xDF000000#32) = (Int64.minValue, {}) := by
  decide +kernel

/-- `cvttss2si r64` of `2^63`: out of range. -/
theorem F32.cvtt64With_two_pow_63 :
    F32.cvtt64With (F32.ofBits 0x5F000000#32) = (Int64.minValue, { invalid := true }) := by
  decide +kernel

end X86Float
