/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Basic
public import IEEEFloat.Fast.ToIntOpt

open IEEEFloat

@[expose] public section

/-!
# Fast x87 integer stores: `fist`, `fistp`, `fisttp` and `toInt16?` … `toUInt128?`

A supported finite x87 operand `(-1)^s · lo · 2^q` (`Fast/Basic.lean`) is rounded
to an integer by a shift of its 64-bit significand (`toIntMag`): an exact
left shift when `q ≥ 0` and the result fits in 64 bits, a rounding right
shift (`shiftRound64`, the core's `shiftRound` extended to significands with
bit 63 set) otherwise.  One comparison with the largest magnitude of the
range (`toIntLim`) decides invalid; `C1` (inexact and rounded up in
magnitude) is the rounded magnitude exceeding the truncated one.
Widths outside `1..64` and the all-ones biased exponent take the reference.
The 128-bit forms `toInt128?` and `toUInt128?` truncate by a shift of a
natural number (`magTZ`), at most 192 bits wide, and build the pattern from
the magnitude (`toI128`); `toIntBig` is the same truncation to an `Int`.
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref

/-! ## Rounding a 64-bit significand to an integer -/

/-- Round `c / 2^sh` to an integer (`0 < c < 2^64`, `sh ≥ 1`); also report
inexactness. -/
@[inline] def shiftRound64 (rm : RoundingMode) (neg : Bool) (c : UInt64) (sh : Nat) : UInt64 × Bool :=
  if sh < 64 then shiftRound rm neg c sh
  else if sh == 64 then
    (pick rm neg 0 (c < 0x8000000000000000) (0x8000000000000000 < c) false, true)
  else (pick rm neg 0 true false false, true)

theorem shiftRound64_spec (rm : RoundingMode) (neg : Bool) (c : UInt64) (sh : Nat)
    (hc : 0 < c.toNat) (hsh : 0 < sh) :
    (shiftRound64 rm neg c sh).1.toNat = (roundDiv rm neg c.toNat (2 ^ sh)).1 ∧
      (shiftRound64 rm neg c sh).2 = (roundDiv rm neg c.toNat (2 ^ sh)).2 := by
  have hD : 0 < 2 ^ sh := Nat.two_pow_pos sh
  have hc64 := c.toNat_lt
  have hsnd : (roundDiv rm neg c.toNat (2 ^ sh)).2 = (c.toNat % 2 ^ sh != 0) := by
    unfold roundDiv; cases rm <;> rfl
  unfold shiftRound64
  split
  · rename_i hlt
    unfold shiftRound
    rw [ite_eq_left hlt]
    simp only
    have hs : sh.toUInt64.toNat = sh := toNat_toUInt64_of_lt (by lia)
    have ht : (c >>> sh.toUInt64).toNat = c.toNat / 2 ^ sh := by
      rw [UInt64.toNat_shiftRight, hs, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
    have hp := two_pow_toUInt64 sh hlt
    have hm : ((1 : UInt64) <<< sh.toUInt64 - 1).toNat = 2 ^ sh - 1 := by
      rw [UInt64.toNat_sub_of_le, hp]; · rfl
      rw [UInt64.le_iff_toNat_le, hp]; simp; exact Nat.one_le_two_pow
    have hr : (c &&& ((1 : UInt64) <<< sh.toUInt64 - 1)).toNat = c.toNat % 2 ^ sh := by
      rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    have hh : ((1 : UInt64) <<< (sh.toUInt64 - 1)).toNat = 2 ^ (sh - 1) := by
      have : sh.toUInt64 - 1 = (sh - 1).toUInt64 := by
        apply UInt64.toNat_inj.1
        rw [UInt64.toNat_sub_of_le, hs, toNat_toUInt64_of_lt (by lia)]; · rfl
        rw [UInt64.le_iff_toNat_le, hs]; simp; lia
      rw [this, two_pow_toUInt64 _ (by lia)]
    have e2 : 2 ^ sh = 2 * 2 ^ (sh - 1) := by rw [← Nat.pow_succ']; congr 1; lia
    have hlt' : decide (c &&& ((1 : UInt64) <<< sh.toUInt64 - 1) < (1 : UInt64) <<< (sh.toUInt64 - 1)) =
        decide (2 * (c.toNat % 2 ^ sh) < 2 ^ sh) := by
      simp only [UInt64.lt_iff_toNat_lt, hr, hh, e2, decide_eq_decide]; lia
    have hgt' : decide ((1 : UInt64) <<< (sh.toUInt64 - 1) < (c &&& ((1 : UInt64) <<< sh.toUInt64 - 1))) =
        decide (2 ^ sh < 2 * (c.toNat % 2 ^ sh)) := by
      simp only [UInt64.lt_iff_toNat_lt, hr, hh, e2, decide_eq_decide]; lia
    have hz : ((c &&& ((1 : UInt64) <<< sh.toUInt64 - 1)) == 0) = decide (c.toNat % 2 ^ sh = 0) := by
      rw [beq_zero, hr]; rfl
    have hnz : ((c &&& ((1 : UInt64) <<< sh.toUInt64 - 1)) != 0) = (c.toNat % 2 ^ sh != 0) := by
      rw [bne_zero, hr]
    refine ⟨?_, by rw [hsnd, hnz]⟩
    have hdl : c.toNat / 2 ^ sh ≤ c.toNat / 2 := Nat.div_le_div_left
      (Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hsh)) (by decide)
    have := pick_spec rm neg (c >>> sh.toUInt64) c.toNat (2 ^ sh) ht (by rw [ht]; lia)
    rw [← this, hlt', hgt', hz]
  · rename_i hge
    split
    · rename_i h64
      have h64 : sh = 64 := by simpa using h64
      subst h64
      have hdiv : c.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt hc64
      have hmod : c.toNat % 2 ^ 64 = c.toNat := Nat.mod_eq_of_lt hc64
      have := pick_spec rm neg 0 c.toNat (2 ^ 64) (by simp [hdiv]) (by simp)
      rw [hmod] at this
      have d1 : decide (c < 0x8000000000000000) = decide (2 * c.toNat < 2 ^ 64) := by
        rw [decide_eq_decide, UInt64.lt_iff_toNat_lt]; simp; lia
      have d2 : decide (0x8000000000000000 < c) = decide (2 ^ 64 < 2 * c.toNat) := by
        rw [decide_eq_decide, UInt64.lt_iff_toNat_lt]; simp; lia
      have d3 : decide (c.toNat = 0) = false := by simp; lia
      rw [d3] at this
      rw [← d1, ← d2] at this
      refine ⟨this, ?_⟩
      rw [hsnd, hmod]; simp; lia
    · rename_i h64
      have h64 : sh ≠ 64 := by simpa using h64
      have hlt : c.toNat < 2 ^ sh := Nat.lt_of_lt_of_le hc64 (Nat.pow_le_pow_right (by decide) (by lia))
      have hdiv : c.toNat / 2 ^ sh = 0 := Nat.div_eq_of_lt hlt
      have hmod : c.toNat % 2 ^ sh = c.toNat := Nat.mod_eq_of_lt hlt
      have e2 : 2 ^ sh = 2 * 2 ^ (sh - 1) := by rw [← Nat.pow_succ']; congr 1; lia
      have h64' : 2 ^ 64 ≤ 2 ^ (sh - 1) := Nat.pow_le_pow_right (by decide) (by lia)
      have := pick_spec rm neg 0 c.toNat (2 ^ sh) (by simp [hdiv]) (by simp)
      rw [hmod] at this
      have d1 : decide (2 * c.toNat < 2 ^ sh) = true := by simp; lia
      have d2 : decide (2 ^ sh < 2 * c.toNat) = false := by simp; lia
      have d3 : decide (c.toNat = 0) = false := by simp; lia
      rw [d1, d2, d3] at this
      refine ⟨this, ?_⟩
      rw [hsnd, hmod]; simp; lia

/-- The rounded magnitude of `c · 2^q` (`0 < c < 2^64`), whether it is
inexact, and whether it is above the exact value (`C1`); `none` if it does
not fit in 64 bits. -/
@[inline] def toIntMag (rm : RoundingMode) (neg : Bool) (c : UInt64) (q : Int) :
    Option (UInt64 × Bool × Bool) :=
  if 0 ≤ q then
    if ((log2U c).toNat : Int) + q < 64 then some (c <<< q.toNat.toUInt64, false, false) else none
  else
    let k := (-q).toNat
    let r := shiftRound64 rm neg c k
    let tr : UInt64 := if k < 64 then c >>> k.toUInt64 else 0
    some (r.1, r.2, r.2 && tr < r.1)

/-- The exact rounded magnitude of `c · 2^q` in the reference. -/
def magRef (rm : RoundingMode) (neg : Bool) (c : Nat) (q : Int) : Nat :=
  (roundDiv rm neg (scale c 1 q).1 (scale c 1 q).2).1

open RatPow in
theorem toIntMag_spec (rm : RoundingMode) (neg : Bool) (c : UInt64) (q : Int) (hc : 0 < c.toNat) :
    match toIntMag rm neg c q with
    | none => 2 ^ 64 ≤ magRef rm neg c.toNat q
    | some (t, inex, up) => t.toNat = magRef rm neg c.toNat q ∧
        inex = ((scale c.toNat 1 q).1 % (scale c.toNat 1 q).2 != 0) ∧
        up = (inex && decide ((c.toNat : Rat) * 2 ^ q < (magRef rm neg c.toNat q : Rat))) := by
  unfold toIntMag magRef
  have hL1 := Nat.log2_self_le (n := c.toNat) (by lia)
  have hL2 := @Nat.lt_log2_self c.toNat
  have hL64 := (Nat.log2_lt (n := c.toNat) (by lia)).2 c.toNat_lt
  by_cases hq : 0 ≤ q
  · rw [ite_eq_left hq]
    have hs : scale c.toNat 1 q = (c.toNat * 2 ^ q.toNat, 1) := by unfold scale; rw [ite_eq_left hq]
    rw [hs, roundDiv_one]
    by_cases hlt : ((log2U c).toNat : Int) + q < 64
    · rw [ite_eq_left hlt]
      rw [toNat_log2U] at hlt
      have hfit : c.toNat * 2 ^ q.toNat < 2 ^ 64 := by
        have := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos q.toNat)
        rw [← Nat.pow_add] at this
        have : 2 ^ (Nat.log2 c.toNat + 1 + q.toNat) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by lia)
        lia
      simp only
      refine ⟨shl_toNat _ _ (by lia) hfit, by simp [Nat.mod_one], by simp⟩
    · rw [ite_eq_right hlt]
      rw [toNat_log2U] at hlt
      simp only
      have := Nat.mul_le_mul_right (2 ^ q.toNat) hL1
      rw [← Nat.pow_add] at this
      have : 2 ^ 64 ≤ 2 ^ (Nat.log2 c.toNat + q.toNat) := Nat.pow_le_pow_right (by decide) (by lia)
      lia
  · rw [ite_eq_right hq]
    have hs : scale c.toNat 1 q = (c.toNat, 2 ^ (-q).toNat) := by
      unfold scale; rw [ite_eq_right hq]; simp
    rw [hs]
    simp only
    obtain ⟨r1, r2⟩ := shiftRound64_spec rm neg c (-q).toNat hc (by lia)
    have hsnd : (roundDiv rm neg c.toNat (2 ^ (-q).toNat)).2 = (c.toNat % 2 ^ (-q).toNat != 0) := by
      unfold roundDiv; cases rm <;> rfl
    refine ⟨r1, by rw [r2, hsnd], ?_⟩
    rw [r2]
    congr 1
    have htr : (if (-q).toNat < 64 then c >>> (-q).toNat.toUInt64 else (0 : UInt64)).toNat =
        c.toNat / 2 ^ (-q).toNat := by
      split
      · rename_i h
        rw [UInt64.toNat_shiftRight, toNat_toUInt64_of_lt (by lia), Nat.mod_eq_of_lt h,
          Nat.shiftRight_eq_div_pow]
      · rename_i h
        rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le c.toNat_lt (Nat.pow_le_pow_right (by decide) (by lia)))]
        rfl
    simp only [UInt64.lt_iff_toNat_lt]
    rw [decide_eq_decide, htr, r1]
    generalize (roundDiv rm neg c.toNat (2 ^ (-q).toNat)).1 = n
    have hk : (((-q).toNat : Nat) : Int) = -q := by lia
    have e : (c.toNat : Rat) * 2 ^ q * 2 ^ (((-q).toNat : Nat) : Int) = (c.toNat : Rat) := by
      rw [Rat.mul_assoc, ← two_zpow_add, hk, show q + -q = 0 by lia, Rat.zpow_zero, Rat.mul_one]
    rw [← mul_zpow_lt_iff _ _ (((-q).toNat : Nat) : Int), e, two_zpow_natCast]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    exact_mod_cast Iff.rfl

theorem magRef_zero (rm : RoundingMode) (neg : Bool) (q : Int) : magRef rm neg 0 q = 0 := by
  unfold magRef scale
  split
  · simp [roundDiv_one]
  · unfold roundDiv; have := Nat.two_pow_pos (-q).toNat
    cases rm <;> simp <;> lia

/-! ## The value of a supported finite operand -/

theorem roundIntI_fin (rm : RoundingMode) (s : Bool) (be fr : Nat) :
    roundIntI fmt rm (Value.finite s be fr) =
      (if s then -((magRef rm s (Value.finite s be fr : Value fmt).sig
        (Value.finite s be fr : Value fmt).qexp : Nat) : Int)
      else (magRef rm s (Value.finite s be fr : Value fmt).sig (Value.finite s be fr : Value fmt).qexp : Nat)) := rfl

theorem isIntI_fin (s : Bool) (be fr : Nat) :
    isIntI fmt (Value.finite s be fr) =
      ((scale (Value.finite s be fr : Value fmt).sig 1 (Value.finite s be fr : Value fmt).qexp).1 %
        (scale (Value.finite s be fr : Value fmt).sig 1 (Value.finite s be fr : Value fmt).qexp).2 == 0) := rfl

/-! ## `fist`, `fistp`, `fisttp` -/

/-- The integer store of a supported finite operand `(-1)^neg · lo · 2^q`. -/
@[inline] def fistFin (rm : RoundingMode) (w : Nat) (neg : Bool) (lo : UInt64) (q : Int) :
    BitVec w × Status :=
  if lo == 0 then (BitVec.ofNat w 0, {})
  else match toIntMag rm neg lo q with
    | none => (intIndefinite w, { flags := { invalid := true } })
    | some (t, inex, up) =>
      if t ≤ toIntLim true w neg then
        (BitVec.ofNat w (toIntPat w neg t).toNat, { flags := { precision := inex }, c1 := up })
      else (intIndefinite w, { flags := { invalid := true } })

theorem natAbs_pm (neg : Bool) (n : Nat) : (if neg then -(n : Int) else n).natAbs = n := by
  cases neg <;> simp

theorem pat_ofNat (w : Nat) (neg : Bool) (t : UInt64) (h1 : 1 ≤ w) (h2 : w ≤ 64)
    (ht : t.toNat < 2 ^ w) :
    BitVec.ofNat w (toIntPat w neg t).toNat = BitVec.ofInt w (if neg then -(t.toNat : Int) else t.toNat) := by
  rw [toIntPat_eq w neg t h1 h2 ht]
  have hw : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h2
  rw [toNat_toUInt64_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) hw)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem fistFin_eq (rm : RoundingMode) (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64) (b : Bits fmt)
    (s : Bool) (be fr : Nat) (lo : UInt64) (q : Int) (hd : decode b = .finite s be fr)
    (hsig : (Value.finite s be fr : Value fmt).sig = lo.toNat)
    (hq : (Value.finite s be fr : Value fmt).qexp = q) :
    fistFin rm w s lo q =
      ((IEEEFloat.Ref.toInt x87Policy fmt rm true w b).1,
        { flags := (IEEEFloat.Ref.toInt x87Policy fmt rm true w b).2,
          c1 := roundedUpInt (decode b).rat (IEEEFloat.Ref.toInt x87Policy fmt rm true w b).1.toInt
            (IEEEFloat.Ref.toInt x87Policy fmt rm true w b).2 }) := by
  have hrat : (decode b).rat = Value.signRat s * (lo.toNat : Rat) * 2 ^ q := by
    rw [rat_eq, hd, hsig, hq]; rfl
  rw [hrat]
  unfold IEEEFloat.Ref.toInt
  rw [unpack1_keep x87Policy _ b (Or.inl rfl)]
  unfold toIntRoundI?
  rw [hd]
  simp only
  rw [roundIntI_fin, isIntI_fin, hsig, hq]
  simp only [Bool.cond_true]
  have hlim := toIntLim_toNat true w s h1 h2
  have hrg := toInt_range_iff true w s
  simp only [Bool.cond_true] at hrg
  unfold fistFin
  by_cases h0 : lo.toNat = 0
  · rw [ite_eq_left (by rw [beq_zero, h0]; rfl), h0, magRef_zero]
    have hin := (hrg 0 h1).2 (Nat.zero_le _)
    have e0 : (if s then -((0 : Nat) : Int) else ((0 : Nat) : Int)) = 0 := by cases s <;> rfl
    rw [e0] at hin ⊢
    rw [ite_eq_left hin]
    have hz : (scale 0 1 q).1 % (scale 0 1 q).2 = 0 := by unfold scale; split <;> simp
    simp only [hz, beq_self_eq_true, Bool.not_true]
    rfl
  rw [ite_eq_right (by rw [beq_zero]; simpa using h0)]
  have hspec := toIntMag_spec rm s lo q (Nat.pos_of_ne_zero h0)
  revert hspec
  cases toIntMag rm s lo q with
  | none =>
    intro hspec
    simp only at hspec
    simp only
    have hout : ¬ ((-(2 ^ (w - 1) : Int)) ≤ (if s then -((magRef rm s lo.toNat q : Nat) : Int)
        else (magRef rm s lo.toNat q : Nat)) ∧ (if s then -((magRef rm s lo.toNat q : Nat) : Int)
        else (magRef rm s lo.toNat q : Nat)) ≤ 2 ^ (w - 1) - 1) := by
      rw [hrg _ h1]
      have : 2 ^ (w - 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by lia)
      cases s <;> simp <;> lia
    rw [ite_eq_right hout]
    rfl
  | some r =>
    obtain ⟨t, inex, up⟩ := r
    intro hspec
    obtain ⟨ht, hinex, hup⟩ := hspec
    simp only
    simp only [UInt64.le_iff_toNat_le]
    rw [hlim, ht]
    by_cases hin : magRef rm s lo.toNat q ≤
        (if true then 2 ^ (w - 1) - (if s then 0 else 1) else if s then 0 else 2 ^ w - 1)
    · rw [ite_eq_left hin, ite_eq_left ((hrg _ h1).2 hin)]
      have htw : t.toNat < 2 ^ w := by
        have e : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; lia
        have := Nat.two_pow_pos (w - 1)
        simp at hin; lia
      rw [pat_ofNat w s t h1 h2 htw, ht]
      have hti : (BitVec.ofInt w (if s then -((magRef rm s lo.toNat q : Nat) : Int)
          else (magRef rm s lo.toNat q : Nat))).toInt =
          (if s then -((magRef rm s lo.toNat q : Nat) : Int) else (magRef rm s lo.toNat q : Nat)) := by
        apply BitVec.toInt_ofInt_eq_self (by lia)
        · have := (hrg _ h1).2 hin; lia
        · have := (hrg _ h1).2 hin; lia
      have hinex' : (!((scale lo.toNat 1 q).1 % (scale lo.toNat 1 q).2 == 0)) = inex := by
        rw [hinex]; rfl
      rw [hti, hinex']
      unfold roundedUpInt
      simp only
      rw [hup, Rat.mul_assoc, abs_signRat _ _
        (Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt (RatPow.two_zpow_pos _))),
        natAbs_pm]
    · rw [ite_eq_right hin, ite_eq_right (fun h => hin ((hrg _ h1).1 h))]
      rfl

/-- The reference conversion of an infinity or a NaN is `none` (stated for
every format, where the kernel need not evaluate the decoding). -/
theorem toIntRoundI?_of_decode {f : Format} (rm : RoundingMode) (lo hi : Int) (b : Bits f)
    (v : Value f) (hv : decode b = v) (hnf : v.isFinite = false) :
    toIntRoundI? f rm lo hi b = none := by
  unfold toIntRoundI?
  rw [hv]
  cases v with
  | finite => simp [Value.isFinite] at hnf
  | inf => rfl
  | nan => rfl

/-- The reference `fist` of an infinity or a NaN register is the integer
indefinite with only the invalid flag. -/
theorem Ref.fist_max (rm : RoundingMode) (w : Nat) (x : F80) (hu : ¬ unsupported x)
    (hmx : x.dropJ.bexp = 32767) :
    Ref.fist rm w x = (intIndefinite w, { flags := { invalid := true } }) := by
  unfold Ref.fist
  rw [Ref.fistX_some rm w x _ _ (operand_some x hu), opBits_max x hmx]
  have hv := decode_dropJ x
  rw [ite_eq_left hmx] at hv
  have ht : IEEEFloat.Ref.toInt x87Policy fmt rm true w x.dropJ =
      (intIndefinite w, { invalid := true }) := by
    unfold IEEEFloat.Ref.toInt
    rw [unpack1_keep x87Policy _ _ (Or.inl rfl)]
    have := toIntRoundI?_of_decode (f := fmt) rm (bif true then -(2 ^ (w - 1) : Int) else 0)
      (bif true then 2 ^ (w - 1) - 1 else 2 ^ w - 1) _ _ hv (by split <;> rfl)
    simp only [this]
    rfl
  rw [ht]
  rfl

/-- `fist`/`fistp` on the words, for `1 ≤ w ≤ 64` (an unsupported encoding,
an infinity or a NaN gives the integer indefinite); the reference for any
other width. -/
@[inline] def fist (rm : RoundingMode) (w : Nat) (x : Ext) : BitVec w × Status :=
  if 1 ≤ w ∧ w ≤ 64 then
    let hi := x.se
    let lo := x.sig
    let be := beU hi
    if (be != 0 && !jU lo) || be == 0x7FFF then
      (intIndefinite w, { flags := { invalid := true } })
    else fistFin rm w (sgnU hi) lo (((max be.toNat 1 : Nat) : Int) - 16446)
  else Ref.fist rm w x.toBits

theorem fist_eq_ref (rm : RoundingMode) (w : Nat) (x : Ext) : fist rm w x = Ref.fist rm w x.toBits := by
  unfold fist
  split
  · rename_i hw
    simp only
    by_cases hu : unsupported x.toBits
    · rw [ite_eq_left (by rw [(unsupported_iff x).2 hu]; rfl)]
      unfold Ref.fist; rw [Ref.fistX_none rm w x.toBits (operand_none x.toBits hu)]
    have hu' : (beU x.se != 0 && !jU x.sig) = false := by
      cases h : (beU x.se != 0 && !jU x.sig)
      · rfl
      · exact absurd ((unsupported_iff x).1 h) hu
    by_cases hmx' : x.toBits.dropJ.bexp = 32767
    · rw [ite_eq_left (by rw [hu', beU_beq, hmx']; rfl), Ref.fist_max rm w x.toBits hu hmx']
    rw [ite_eq_right (by rw [hu', beU_beq]; simpa using hmx')]
    unfold Ref.fist
    rw [Ref.fistX_some rm w x.toBits _ _ (operand_some x.toBits hu)]
    have hdec := decode_opBits_finite x.toBits hu hmx'
    have hsig := sig_opBits x hu hmx'
    have hq := qexp_opBits x.toBits hu hmx'
    rw [hdec] at hsig hq
    rw [beU_toNat, sgnU_eq]
    exact fistFin_eq rm w hw.1 hw.2 (opBits x.toBits) _ _ _ _ _ hdec hsig hq
  · rfl

/-- `fisttp`: truncation, `C1` cleared. -/
@[inline] def fisttp (w : Nat) (x : Ext) : BitVec w × Status :=
  let r := fist .towardZero w x
  (r.1, { r.2 with c1 := false })

theorem fisttp_eq_ref (w : Nat) (x : Ext) : fisttp w x = Ref.fisttp w x.toBits := by
  unfold fisttp Ref.fisttp; rw [fist_eq_ref]

/-! ## The stores as words

The fixed-width stores behind `Ext.cvt16` … `Ext.cvtt64` compute the result
as a zero-extended `w`-bit pattern in a `UInt64`, so the typed wrappers never
build a `BitVec`. -/

/-- The integer indefinite `2^(w-1)` as a word. -/
@[inline] def indefW (w : Nat) : UInt64 := (1 : UInt64) <<< (w - 1).toUInt64

/-- `fistFin` with the result as a zero-extended word. -/
@[inline] def fistFinW (rm : RoundingMode) (w : Nat) (neg : Bool) (lo : UInt64) (q : Int) :
    UInt64 × Status :=
  if lo == 0 then (0, {})
  else match toIntMag rm neg lo q with
    | none => (indefW w, { flags := { invalid := true } })
    | some (t, inex, up) =>
      if t ≤ toIntLim true w neg then (toIntPat w neg t, { flags := { precision := inex }, c1 := up })
      else (indefW w, { flags := { invalid := true } })

/-- `fist` with the result as a zero-extended word (`1 ≤ w ≤ 64`). -/
@[inline] def fistW (rm : RoundingMode) (w : Nat) (x : Ext) : UInt64 × Status :=
  let hi := x.se
  let lo := x.sig
  let be := beU hi
  if (be != 0 && !jU lo) || be == 0x7FFF then (indefW w, { flags := { invalid := true } })
  else fistFinW rm w (sgnU hi) lo (((max be.toNat 1 : Nat) : Int) - 16446)

/-- `fisttp` with the result as a zero-extended word (`1 ≤ w ≤ 64`). -/
@[inline] def fisttpW (w : Nat) (x : Ext) : UInt64 × Status :=
  let r := fistW .towardZero w x
  (r.1, { r.2 with c1 := false })

theorem indefW_eq (w : Nat) (h2 : w ≤ 64) :
    BitVec.ofNat w (indefW w).toNat = intIndefinite w := by
  unfold indefW intIndefinite
  have hk : (w - 1).toUInt64.toNat = w - 1 := toNat_toUInt64_of_lt (by lia)
  have hp : 2 ^ (w - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by lia)
  rw [UInt64.toNat_shiftLeft, hk, Nat.mod_eq_of_lt (show w - 1 < 64 by lia), UInt64.toNat_one,
    Nat.one_shiftLeft, Nat.mod_eq_of_lt hp]

theorem fistFin_eq_W (rm : RoundingMode) (w : Nat) (h2 : w ≤ 64) (neg : Bool) (lo : UInt64)
    (q : Int) :
    fistFin rm w neg lo q =
      (BitVec.ofNat w (fistFinW rm w neg lo q).1.toNat, (fistFinW rm w neg lo q).2) := by
  unfold fistFin fistFinW
  split
  · rfl
  · split
    · rw [indefW_eq w h2]
    · split
      · rfl
      · rw [indefW_eq w h2]

theorem fist_eq_W (rm : RoundingMode) (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64) (x : Ext) :
    fist rm w x = (BitVec.ofNat w (fistW rm w x).1.toNat, (fistW rm w x).2) := by
  unfold fist fistW
  rw [ite_eq_left ⟨h1, h2⟩]
  simp only
  split
  · rw [indefW_eq w h2]
  · exact fistFin_eq_W rm w h2 _ _ _

theorem fisttp_eq_W (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64) (x : Ext) :
    fisttp w x = (BitVec.ofNat w (fisttpW w x).1.toNat, (fisttpW w x).2) := by
  unfold fisttp fisttpW; rw [fist_eq_W .towardZero w h1 h2]

/-! ## The specification forms `toInt16?` … `toUInt64?` -/

/-- Truncation to a `w`-bit integer (`signed` or not, `1 ≤ w ≤ 64`) as the
zero-extended `w`-bit pattern; `none` for an unsupported encoding, an
infinity, a NaN or out of range. -/
@[inline] def toIntOptFin (signed : Bool) (w : Nat) (neg : Bool) (lo : UInt64) (q : Int) :
    Option UInt64 :=
  if lo == 0 then some 0
  else
    match toIntMag .towardZero neg lo q with
    | none => none
    | some (t, _, _) => if t ≤ toIntLim signed w neg then some (toIntPat w neg t) else none

@[inline] def toIntOpt (signed : Bool) (w : Nat) (x : Ext) : Option UInt64 :=
  let hi := x.se
  let lo := x.sig
  let be := beU hi
  if be != 0 && !jU lo then none
  else if be == 0x7FFF then none
  else toIntOptFin signed w (sgnU hi) lo (((max be.toNat 1 : Nat) : Int) - 16446)

theorem toIntOptFin_eq (signed : Bool) (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64) (b : Bits fmt)
    (s : Bool) (be fr : Nat) (lo : UInt64) (q : Int) (hd : decode b = .finite s be fr)
    (hsig : (Value.finite s be fr : Value fmt).sig = lo.toNat)
    (hq : (Value.finite s be fr : Value fmt).qexp = q) :
    toIntOptFin signed w s lo q =
      (toIntRoundI? fmt .towardZero (bif signed then -(2 ^ (w - 1) : Int) else 0)
        (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1) b).map
        (fun t => (BitVec.ofInt w t).toNat.toUInt64) := by
  unfold toIntRoundI? toIntOptFin
  rw [hd]
  simp only
  rw [roundIntI_fin, hsig, hq]
  have hlim := toIntLim_toNat signed w s h1 h2
  have hrg := toInt_range_iff signed w s
  by_cases h0 : lo.toNat = 0
  · rw [ite_eq_left (by rw [beq_zero, h0]; rfl), h0, magRef_zero]
    have hin := (hrg 0 h1).2 (Nat.zero_le _)
    have e0 : (if s then -((0 : Nat) : Int) else ((0 : Nat) : Int)) = 0 := by
      cases s <;> rfl
    rw [e0] at hin ⊢
    rw [ite_eq_left hin]
    rfl
  rw [ite_eq_right (by rw [beq_zero]; simpa using h0)]
  have hspec := toIntMag_spec .towardZero s lo q (Nat.pos_of_ne_zero h0)
  revert hspec
  cases toIntMag .towardZero s lo q with
  | none =>
    intro hspec
    simp only at hspec
    simp only
    rw [ite_eq_right]
    · rfl
    rw [hrg _ h1]
    have : 2 ^ (w - 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by lia)
    have : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by lia)
    cases signed <;> cases s <;> simp <;> lia
  | some r =>
    obtain ⟨t, inex, up⟩ := r
    intro hspec
    obtain ⟨ht, -, -⟩ := hspec
    simp only
    simp only [UInt64.le_iff_toNat_le]
    rw [hlim, ht]
    by_cases hin : magRef .towardZero s lo.toNat q ≤
        (if signed then 2 ^ (w - 1) - (if s then 0 else 1) else if s then 0 else 2 ^ w - 1)
    · rw [ite_eq_left hin, ite_eq_left ((hrg _ h1).2 hin)]
      have htw : t.toNat < 2 ^ w := by
        have e : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; lia
        have := Nat.two_pow_pos (w - 1)
        cases signed <;> cases s <;> simp at hin <;> lia
      rw [toIntPat_eq w _ t h1 h2 htw, ht]
      rfl
    · rw [ite_eq_right hin, ite_eq_right (fun h => hin ((hrg _ h1).1 h))]
      rfl

theorem toIntOpt_eq_ref (signed : Bool) (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64) (x : Ext) :
    toIntOpt signed w x =
      (Ref.toInt? (bif signed then -(2 ^ (w - 1) : Int) else 0)
        (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1) x.toBits).map
        (fun t => (BitVec.ofInt w t).toNat.toUInt64) := by
  unfold toIntOpt Ref.toInt?
  simp only
  by_cases hu : unsupported x.toBits
  · rw [ite_eq_left ((unsupported_iff x).2 hu), Ref.toIntRoundX?_none _ _ _ x.toBits (operand_none x.toBits hu)]; rfl
  rw [ite_eq_right (fun h => hu ((unsupported_iff x).1 h)),
    Ref.toIntRoundX?_some _ _ _ x.toBits _ _ (operand_some x.toBits hu)]
  by_cases hmx : x.toBits.dropJ.bexp = 32767
  · rw [ite_eq_left (by rw [beU_beq, hmx]; rfl), opBits_max x.toBits hmx]
    have hv := decode_dropJ x.toBits
    rw [ite_eq_left hmx] at hv
    rw [toIntRoundI?_of_decode _ _ _ _ _ hv (by split <;> rfl)]
    rfl
  rw [ite_eq_right (by rw [beU_beq]; simpa using hmx)]
  have hdec := decode_opBits_finite x.toBits hu hmx
  have hsig := sig_opBits x hu hmx
  have hq := qexp_opBits x.toBits hu hmx
  rw [hdec] at hsig hq
  rw [beU_toNat, sgnU_eq]
  exact toIntOptFin_eq signed w h1 h2 (opBits x.toBits) _ _ _ _ _ hdec hsig hq

theorem toInt?_range {lo hi t : Int} {x : F80} (h : Ref.toInt? lo hi x = some t) :
    lo ≤ t ∧ t ≤ hi := by
  unfold Ref.toInt? at h
  cases ho : x.operand with
  | none => rw [Ref.toIntRoundX?_none _ _ _ x ho] at h; cases h
  | some p =>
    obtain ⟨b, d⟩ := p
    rw [Ref.toIntRoundX?_some _ _ _ x b d ho, IEEEFloat.Ref.toIntRoundI?_eq,
      Spec.toIntRound?_towardZero] at h
    exact IEEEFloat.Fast.toInt?_range h

theorem pat_int16 (t : Int) : (BitVec.ofInt 16 t).toNat.toUInt64.toUInt16.toInt16 = Int16.ofInt t := by
  apply Int16.toBitVec_inj.1
  simp [Int16.toBitVec_ofInt]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt]
  exact Int.emod_lt_of_pos _ (by decide)

theorem pat_uint16 (t : Int) (h : 0 ≤ t) :
    (BitVec.ofInt 16 t).toNat.toUInt64.toUInt16 = t.toNat.toUInt16 := by
  apply UInt16.toBitVec_inj.1
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  apply BitVec.eq_of_toNat_eq
  simp

@[inline] def toInt16? (x : Ext) : Option Int16 := (toIntOpt true 16 x).map (fun u => u.toUInt16.toInt16)
@[inline] def toInt32? (x : Ext) : Option Int32 :=
  (toIntOpt true 32 x).map (fun u => u.toUInt32.toInt32)
@[inline] def toInt64? (x : Ext) : Option Int64 := (toIntOpt true 64 x).map (fun u => u.toInt64)
@[inline] def toUInt16? (x : Ext) : Option UInt16 := (toIntOpt false 16 x).map (fun u => u.toUInt16)
@[inline] def toUInt32? (x : Ext) : Option UInt32 := (toIntOpt false 32 x).map (fun u => u.toUInt32)
@[inline] def toUInt64? (x : Ext) : Option UInt64 := toIntOpt false 64 x

theorem toInt16?_eq_ref (x : Ext) : toInt16? x = Ref.toInt16? x.toBits := by
  unfold toInt16? Ref.toInt16?
  rw [toIntOpt_eq_ref true 16 (by decide) (by decide), Option.map_map]
  congr 1; funext t; exact pat_int16 t
theorem toInt32?_eq_ref (x : Ext) : toInt32? x = Ref.toInt32? x.toBits := by
  unfold toInt32? Ref.toInt32?
  rw [toIntOpt_eq_ref true 32 (by decide) (by decide), Option.map_map]
  congr 1; funext t; exact pat_int32 t
theorem toInt64?_eq_ref (x : Ext) : toInt64? x = Ref.toInt64? x.toBits := by
  unfold toInt64? Ref.toInt64?
  rw [toIntOpt_eq_ref true 64 (by decide) (by decide), Option.map_map]
  congr 1; funext t; exact pat_int64 t
theorem toUInt16?_eq_ref (x : Ext) : toUInt16? x = Ref.toUInt16? x.toBits := by
  unfold toUInt16? Ref.toUInt16?
  rw [toIntOpt_eq_ref false 16 (by decide) (by decide), Option.map_map]
  simp only [Bool.cond_false]
  cases h : Ref.toInt? 0 (2 ^ 16 - 1) x.toBits with
  | none => rfl
  | some t => exact congrArg some (pat_uint16 t (toInt?_range h).1)
theorem toUInt32?_eq_ref (x : Ext) : toUInt32? x = Ref.toUInt32? x.toBits := by
  unfold toUInt32? Ref.toUInt32?
  rw [toIntOpt_eq_ref false 32 (by decide) (by decide), Option.map_map]
  simp only [Bool.cond_false]
  cases h : Ref.toInt? 0 (2 ^ 32 - 1) x.toBits with
  | none => rfl
  | some t => exact congrArg some (pat_uint32 t (toInt?_range h).1)
theorem toUInt64?_eq_ref (x : Ext) : toUInt64? x = Ref.toUInt64? x.toBits := by
  unfold toUInt64? Ref.toUInt64?
  rw [toIntOpt_eq_ref false 64 (by decide) (by decide)]
  simp only [Bool.cond_false]
  cases h : Ref.toInt? 0 (2 ^ 64 - 1) x.toBits with
  | none => rfl
  | some t => exact congrArg some (pat_uint64 t (toInt?_range h).1)

/-! ## The 128-bit specification forms `toInt128?`, `toUInt128?` -/

/-- Truncation of `c · 2^q` to an integer: a shift of a natural number. -/
@[inline] def magTZ (c : Nat) (q : Int) : Nat :=
  if 0 ≤ q then c <<< q.toNat else c >>> (-q).toNat

private theorem magTZ_eq (neg : Bool) (c : Nat) (q : Int) : magTZ c q = magRef .towardZero neg c q := by
  unfold magTZ magRef scale
  by_cases hq : 0 ≤ q
  · rw [ite_eq_left hq, ite_eq_left hq, roundDiv_one, Nat.shiftLeft_eq]
  · rw [ite_eq_right hq, ite_eq_right hq, Nat.shiftRight_eq_div_pow, Nat.one_mul]
    rfl

/-- Truncation of a supported finite operand `(-1)^neg · lo · 2^q` to an
integer in `[l, h]`; at `q ≥ 128` a nonzero operand is out of every range
inside `(-2^128, 2^128)`, so no shift is wider than 192 bits. -/
@[inline] def toIntBigFin (l h : Int) (neg : Bool) (lo : UInt64) (q : Int) : Option Int :=
  if lo == 0 then (if l ≤ 0 ∧ 0 ≤ h then some 0 else none)
  else if 128 ≤ q then none
  else
    let m := magTZ lo.toNat q
    let t : Int := if neg then -(m : Int) else m
    if l ≤ t ∧ t ≤ h then some t else none

/-- `toInt?` on the words, for bounds inside `(-2^128, 2^128)`. -/
@[inline] def toIntBig (l h : Int) (x : Ext) : Option Int :=
  let hi := x.se
  let lo := x.sig
  let be := beU hi
  if be != 0 && !jU lo then none
  else if be == 0x7FFF then none
  else toIntBigFin l h (sgnU hi) lo (((max be.toNat 1 : Nat) : Int) - 16446)

private theorem toIntBigFin_eq (l h : Int) (hl : -2 ^ 128 < l) (hh : h < 2 ^ 128) (b : Bits fmt)
    (s : Bool) (be fr : Nat) (lo : UInt64) (q : Int) (hd : decode b = .finite s be fr)
    (hsig : (Value.finite s be fr : Value fmt).sig = lo.toNat)
    (hq : (Value.finite s be fr : Value fmt).qexp = q) :
    toIntBigFin l h s lo q = toIntRoundI? fmt .towardZero l h b := by
  unfold toIntRoundI? toIntBigFin
  rw [hd]
  simp only
  rw [roundIntI_fin, hsig, hq, ← magTZ_eq]
  by_cases h0 : lo.toNat = 0
  · rw [ite_eq_left (by rw [beq_zero, h0]; rfl), h0]
    have e0 : magTZ 0 q = 0 := by unfold magTZ; split <;> simp
    rw [e0]
    cases s <;> simp
  rw [ite_eq_right (by rw [beq_zero]; simpa using h0)]
  by_cases hq128 : 128 ≤ q
  · rw [ite_eq_left hq128]
    have hm : 2 ^ 128 ≤ magTZ lo.toNat q := by
      unfold magTZ
      rw [ite_eq_left (by lia), Nat.shiftLeft_eq]
      have : 2 ^ 128 ≤ 2 ^ q.toNat := Nat.pow_le_pow_right (by decide) (by lia)
      have := Nat.mul_le_mul_right (2 ^ q.toNat) (Nat.one_le_iff_ne_zero.2 h0)
      lia
    have hm' : (2 ^ 128 : Int) ≤ (magTZ lo.toNat q : Int) := by exact_mod_cast hm
    rw [ite_eq_right]
    cases s <;> simp <;> lia
  · rw [ite_eq_right hq128]

theorem toIntBig_eq_ref (l h : Int) (hl : -2 ^ 128 < l) (hh : h < 2 ^ 128) (x : Ext) :
    toIntBig l h x = Ref.toInt? l h x.toBits := by
  unfold toIntBig Ref.toInt?
  simp only
  by_cases hu : unsupported x.toBits
  · rw [ite_eq_left ((unsupported_iff x).2 hu), Ref.toIntRoundX?_none _ _ _ x.toBits (operand_none x.toBits hu)]
  rw [ite_eq_right (fun h => hu ((unsupported_iff x).1 h)),
    Ref.toIntRoundX?_some _ _ _ x.toBits _ _ (operand_some x.toBits hu)]
  by_cases hmx : x.toBits.dropJ.bexp = 32767
  · rw [ite_eq_left (by rw [beU_beq, hmx]; rfl), opBits_max x.toBits hmx]
    have hv := decode_dropJ x.toBits
    rw [ite_eq_left hmx] at hv
    rw [toIntRoundI?_of_decode _ _ _ _ _ hv (by split <;> rfl)]
  rw [ite_eq_right (by rw [beU_beq]; simpa using hmx)]
  have hdec := decode_opBits_finite x.toBits hu hmx
  have hsig := sig_opBits x hu hmx
  have hq := qexp_opBits x.toBits hu hmx
  rw [hdec] at hsig hq
  rw [beU_toNat, sgnU_eq]
  exact toIntBigFin_eq l h hl hh (opBits x.toBits) _ _ _ _ _ hdec hsig hq

/-- The 128-bit pattern of the truncated magnitude `m` of sign `neg`, if it
is in range (`signed` or not), built without `Int` arithmetic. -/
@[inline] def toI128Mag (signed neg : Bool) (m : Nat) : Option (BitVec 128) :=
  if hm : m = 0 then some 0
  else if neg then
    if h : signed = true ∧ m ≤ 2 ^ 127 then some (BitVec.ofNatLT (2 ^ 128 - m) (by lia))
    else none
  else if h : m ≤ (if signed then 2 ^ 127 - 1 else 2 ^ 128 - 1) then
    some (BitVec.ofNatLT m (Nat.lt_of_le_of_lt h (by cases signed <;> decide)))
  else none

/-- `toInt128?` (`signed`) or `toUInt128?` of a supported finite operand. -/
@[inline] def toI128Fin (signed neg : Bool) (lo : UInt64) (q : Int) : Option (BitVec 128) :=
  if lo == 0 then some 0
  else if 128 ≤ q then none
  else toI128Mag signed neg (magTZ lo.toNat q)

@[inline] def toI128 (signed : Bool) (x : Ext) : Option (BitVec 128) :=
  let hi := x.se
  let lo := x.sig
  let be := beU hi
  if be != 0 && !jU lo then none
  else if be == 0x7FFF then none
  else toI128Fin signed (sgnU hi) lo (((max be.toNat 1 : Nat) : Int) - 16446)

private theorem toI128Fin_eq (signed neg : Bool) (lo : UInt64) (q : Int) :
    toI128Fin signed neg lo q =
      (toIntBigFin (bif signed then -2 ^ 127 else 0) (bif signed then 2 ^ 127 - 1 else 2 ^ 128 - 1)
        neg lo q).map (BitVec.ofInt 128) := by
  unfold toI128Fin toIntBigFin
  by_cases h0 : lo == 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    cases signed <;> rfl
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases hq : 128 ≤ q
  · rw [ite_eq_left hq, ite_eq_left hq]; rfl
  rw [ite_eq_right hq, ite_eq_right hq]
  simp only
  generalize magTZ lo.toNat q = m
  unfold toI128Mag
  by_cases hm : m = 0
  · subst hm
    rw [dite_eq_left rfl]
    cases signed <;> cases neg <;> rfl
  rw [dite_eq_right hm]
  cases neg with
  | true =>
    simp only [ite_true]
    by_cases hs : signed = true ∧ m ≤ 2 ^ 127
    · rw [dite_eq_left hs]
      obtain ⟨rfl, hle⟩ := hs
      simp only [Bool.cond_true]
      rw [ite_eq_left (by lia)]
      simp only [Option.map_some, Option.some.injEq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNatLT, BitVec.toNat_ofInt]
      lia
    · rw [dite_eq_right hs]
      rw [ite_eq_right]
      · rfl
      cases signed <;> simp at hs ⊢ <;> lia
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    by_cases hs : m ≤ (if signed then 2 ^ 127 - 1 else 2 ^ 128 - 1)
    · rw [dite_eq_left hs, ite_eq_left (by cases signed <;> simp at hs ⊢ <;> lia)]
      simp only [Option.map_some, Option.some.injEq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNatLT, BitVec.toNat_ofInt]
      cases signed <;> simp at hs <;> lia
    · rw [dite_eq_right hs, ite_eq_right]
      · rfl
      cases signed <;> simp at hs ⊢ <;> lia

private theorem toI128_eq (signed : Bool) (x : Ext) :
    toI128 signed x =
      (toIntBig (bif signed then -2 ^ 127 else 0) (bif signed then 2 ^ 127 - 1 else 2 ^ 128 - 1) x).map (BitVec.ofInt 128) := by
  unfold toI128 toIntBig
  simp only
  split
  · rfl
  split
  · rfl
  exact toI128Fin_eq _ _ _ _

@[inline] def toInt128? (x : Ext) : Option (BitVec 128) := toI128 true x
@[inline] def toUInt128? (x : Ext) : Option (BitVec 128) := toI128 false x

theorem toInt128?_eq_ref (x : Ext) : toInt128? x = Ref.toInt128? x.toBits := by
  unfold toInt128? Ref.toInt128?
  rw [toI128_eq, toIntBig_eq_ref _ _ (by decide) (by decide)]; rfl
theorem toUInt128?_eq_ref (x : Ext) : toUInt128? x = Ref.toUInt128? x.toBits := by
  unfold toUInt128? Ref.toUInt128?
  rw [toI128_eq, toIntBig_eq_ref _ _ (by decide) (by decide)]; rfl

end Fast
end X87
end X86Float
