/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.C.LibmTheory
public import IEEEFloat.Fast.NatRound
public import IEEEFloat.Fast.Cmp
public import IEEEFloat.Ref.Generic

@[expose] public section

/-!
# The exactly specified C library functions: integer implementations

Each function of `IEEEFloat/C/LibmSpec.lean` computed in `Nat`/`Int`
arithmetic, for every format, and proved equal to its specification
(`Libm.fmod_eq_spec` and the others).

* **Rounding.**  `rndN t` rounds `(-1)^neg · c · 2^j` for any `c > 0` with
  the tininess rule `t`: the `Nat` rounding core `Fast.N.round` (tininess
  before rounding), with the underflow flag recomputed after rounding for
  `t = .afterRounding` (`tinyAfterN`).  `rndN_eq` proves it equal to the
  reference `Ref.roundBitsP P` for every policy without output flushing whose
  underflow is raised only for inexact results; this covers every policy at
  the C views' default environment.  `finN` adds the sign of a zero result.
* **Operands.**  A finite operand is read as its sign, integer significand
  and exponent (`Value.sig`, `Value.qexp` of `decode`, integer fields), so
  its value is `±sig · 2^qexp`.
* **NaN rules.**  The implementations take the policy's NaN processing as
  arguments (`nan1`, `nan2`, the default NaN `dnan`), so that a C view can
  pass the architecture's own integer functions; the theorems assume they
  are the policy's.
* **Remainders.**  With `e = min(qexp x, qexp y)`, `|x| = X · 2^e` and
  `|y| = Y · 2^e` for natural numbers `X` and `Y`, and `fmod` and
  `remainder` are `X / Y`, `X % Y` (`remN`).
* **Comparisons** use the sign-magnitude key of the encodings
  (`Fast.cmpKeyB`, equal to `Spec.cmp` in every format with at least two
  exponent bits).
-/

namespace IEEEFloat
namespace Fast
namespace Libm

open Ref

/-! ## Rounding -/

/-- Tininess after rounding of `(-1)^neg · c · 2^j` (`c > 0`): rounded to `p`
bits with an unbounded exponent, its magnitude is below `2^emin`. -/
@[inline] def tinyAfterN (C : N.NC) (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int) : Bool :=
  let Qu : Int := (Nat.log2 c : Int) + j - C.fb
  if Qu < C.emin then decide ((N.shrInt rm neg c (Qu - j)).1 < 2 ^ (C.emin - Qu).toNat) else false

/-- Round `(-1)^neg · c · 2^j` (`c > 0`) with the tininess rule `t`: the
encoding as a natural number, and the flags. -/
@[inline] def rndN (t : Tininess) (C : N.NC) (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int) :
    Nat × Flags :=
  let r := N.round C rm neg c j
  match t with
  | .beforeRounding => r
  | .afterRounding =>
    (r.1, { r.2 with underflow := r.2.precision && !r.2.overflow && tinyAfterN C rm neg c j })

private theorem roundDiv_one (rm : RoundingMode) (neg : Bool) (N : Nat) :
    roundDiv rm neg N 1 = (N, false) := by
  unfold roundDiv; cases rm <;> simp [Nat.mod_one]

private theorem shift_eq (rm : RoundingMode) (neg : Bool) (c : Nat) (s : Int) :
    roundDiv rm neg (scale c 1 s).1 (scale c 1 s).2 = N.shrInt rm neg c (-s) := by
  rw [scale_eq]; unfold N.shrInt
  split
  · rename_i h
    have : (-s).toNat = 0 := by lia
    simp only [this, Nat.pow_zero, Nat.mul_one, Nat.shiftLeft_eq, Int.neg_neg]
    exact roundDiv_one rm neg _
  · rename_i h
    rw [N.shr_eq rm neg c _ (by lia)]
    have : s.toNat = 0 := by lia
    simp [this]

theorem tinyAfterN_eq (f : Format) (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int) (hc : 0 < c) :
    tinyAfterN (N.NC.of f) rm neg c j = Ref.tinyWith .afterRounding f rm neg c 1 j := by
  unfold tinyAfterN Ref.tinyWith
  simp only [N.NC.of_fb, N.NC.of_emin, log2_c c j hc, shift_eq]
  by_cases h : (Nat.log2 c : Int) + j - f.fracBits < f.emin
  · simp only [h, ite_true]
    congr 4; lia
  · simp only [h, ite_false]

/-- **The rounder is the reference rounding** for every policy without output
flushing whose underflow is raised only for inexact results. -/
theorem rndN_eq (P : Policy) (f : Format) (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int)
    (hc : 0 < c) (hfl : P.flushOutput f = none) (het : P.exactTinyUnderflow = false) :
    (BitVec.ofNat f.width (rndN P.tininess (N.NC.of f) rm neg c j).1,
      (rndN P.tininess (N.NC.of f) rm neg c j).2) = Ref.roundBitsP P f rm neg c 1 j := by
  have h0 := N.round_eq { P with tininess := .beforeRounding } f rm neg c j hc rfl hfl het
  rw [roundBitsP_eq _ f rm neg c 1 j Nat.one_pos,
    _root_.IEEEFloat.Libm.policy_roundBits { P with tininess := .beforeRounding } f rm _ hfl het] at h0
  rw [roundBitsP_eq P f rm neg c 1 j Nat.one_pos, _root_.IEEEFloat.Libm.policy_roundBits P f rm _ hfl het]
  generalize hq : Value.signRat neg * ((c : Rat) / (1 : Nat)) * 2 ^ j = q at h0 ⊢
  simp only at h0
  unfold rndN
  cases ht : P.tininess
  · exact h0
  · have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    simp only at h1 h2 ⊢
    rw [h1, h2, tinyAfterN_eq f rm neg c j hc, Ref.tinyWith_eq .afterRounding f rm neg c 1 j Nat.one_pos hc, hq]
    rw [roundBitsWith_eq .beforeRounding, roundBitsWith_eq .afterRounding]

/-- A finite exact result `(-1)^neg · c · 2^j`, rounded in mode `rm`, with sign
`zs` when it is zero. -/
@[inline] def finN {f : Format} (t : Tininess) (rm : RoundingMode) (zs neg : Bool) (c : Nat) (j : Int) :
    Bits f × Flags :=
  if c = 0 then (encode (Value.zero zs), {}) else
  let r := rndN t (N.NC.of f) rm neg c j
  (BitVec.ofNat f.width r.1, r.2)

/-- `finN` is the policy's `finite` of the exact value. -/
theorem finN_eq (P : Policy) (f : Format) (rm : RoundingMode) (zs neg : Bool) (c : Nat) (j : Int)
    (hfl : P.flushOutput f = none) (het : P.exactTinyUnderflow = false) :
    finN (f := f) P.tininess rm zs neg c j =
      P.finite f rm (Value.signRat neg * (c : Rat) * 2 ^ j) zs := by
  unfold finN Policy.finite
  by_cases hc : c = 0
  · subst hc; simp
  · have hk := RatPow.two_zpow_pos j
    have hq : Value.signRat neg * (c : Rat) * 2 ^ j ≠ 0 := by
      have : (0 : Rat) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
      have := Rat.mul_lt_mul_of_pos_right this hk
      cases neg <;> simp [Value.signRat] <;> grind
    simp only [hc, hq, ite_false]
    have := rndN_eq P f rm neg c j (Nat.pos_of_ne_zero hc) hfl het
    rw [this, roundBitsP_eq P f rm neg c 1 j Nat.one_pos]
    congr 2
    grind

/-! ## Arithmetic facts -/

open RatPow

/-- A value is `±sig · 2^qexp` (zero for infinities and NaNs, whose `sig` is 0). -/
theorem rat_sig {f : Format} (v : Value f) : v.rat = Value.signRat v.sign * (v.sig : Rat) * 2 ^ v.qexp :=
  Ref.rat_eq v

theorem scaled_eq (m : Nat) (ex e : Int) (h : e ≤ ex) :
    ((m * 2 ^ (ex - e).toNat : Nat) : Rat) * 2 ^ e = (m : Rat) * 2 ^ ex := by
  rw [Rat.natCast_mul, two_zpow_toNat (by lia), Rat.mul_assoc, ← two_zpow_add]
  congr 2; lia

theorem signRat_mul_signRat (s : Bool) : Value.signRat s * Value.signRat s = 1 := by
  cases s <;> simp [Value.signRat] <;> grind

theorem signRat_xor (s t : Bool) : Value.signRat (s != t) = Value.signRat s * Value.signRat t := by
  cases s <;> cases t <;> simp [Value.signRat] <;> grind

/-- `⌊X / Y⌋` of natural numbers is the natural division. -/
theorem floor_natDiv (X Y : Nat) (hY : 0 < Y) : ((X : Rat) / Y).floor = ((X / Y : Nat) : Int) := by
  have hY' : (0 : Rat) < Y := by exact_mod_cast hY
  have c1 : ((((X / Y : Nat) : Int) + 1 : Int) : Rat) = (((X / Y + 1 : Nat)) : Rat) := by
    rw [Rat.intCast_add, Rat.intCast_natCast, Rat.natCast_add]; rfl
  apply Int.le_antisymm
  · have h : (X : Rat) / Y < ((((X / Y : Nat) : Int) + 1 : Int) : Rat) := by
      rw [Rat.div_lt_iff hY', c1, ← Rat.natCast_mul]
      have : X < (X / Y + 1) * Y := by
        have := Nat.div_add_mod X Y; have := Nat.mod_lt X hY
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; lia
      exact Rat.natCast_lt_natCast.mpr this
    have := Rat.floor_lt_iff.mpr h; lia
  · apply Rat.le_floor_iff.mpr
    apply Rat.not_lt.mp
    rw [Rat.div_lt_iff hY', Rat.intCast_natCast, ← Rat.natCast_mul]
    intro h3
    exact absurd (Rat.natCast_lt_natCast.mp h3) (Nat.not_lt.mpr (Nat.div_mul_le_self X Y))

/-! ## Remainders -/

/-- The magnitude of the integral quotient of `X / Y`, truncated (`near =
false`) or to nearest with ties to even. -/
@[inline] def quoN (near : Bool) (X Y : Nat) : Nat :=
  let t := X / Y
  let R := X % Y
  if near && (decide (Y < 2 * R) || (decide (2 * R = Y) && t % 2 == 1)) then t + 1 else t

/-- The remainder `X − quoN · Y` as a sign flip and a magnitude. -/
@[inline] def remN (near : Bool) (X Y : Nat) : Bool × Nat :=
  let t := X / Y
  let R := X % Y
  if near && (decide (Y < 2 * R) || (decide (2 * R = Y) && t % 2 == 1)) then (true, Y - R) else (false, R)

theorem frac_natDiv (X Y : Nat) (hY : 0 < Y) :
    (X : Rat) / Y - (((X / Y : Nat) : Int) : Rat) = ((X % Y : Nat) : Rat) / Y := by
  have hY' : (Y : Rat) ≠ 0 := by have : (0 : Rat) < Y := by exact_mod_cast hY
                                 exact Rat.ne_of_gt this
  have hX : (X : Rat) = ((X / Y : Nat) : Rat) * Y + ((X % Y : Nat) : Rat) := by
    have h := Nat.div_add_mod X Y
    rw [← Rat.natCast_mul, ← Rat.natCast_add, Nat.mul_comm]; exact_mod_cast h.symm
  rw [Rat.intCast_natCast, hX]
  have : (((X / Y : Nat) : Rat) * Y + ((X % Y : Nat) : Rat)) / Y =
      ((X / Y : Nat) : Rat) + ((X % Y : Nat) : Rat) / Y := by
    rw [Rat.div_def, Rat.div_def, Rat.add_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ hY', Rat.mul_one]
  rw [this]; grind

theorem half_lt_iff (R Y : Nat) (hY : 0 < Y) : ((R : Rat) / Y < 1 / 2) ↔ 2 * R < Y := by
  have hY' : (0 : Rat) < Y := by exact_mod_cast hY
  rw [Rat.div_lt_iff hY']
  constructor
  · intro h
    have : ((2 * R : Nat) : Rat) < (Y : Rat) := by rw [Rat.natCast_mul]; grind
    exact Rat.natCast_lt_natCast.mp this
  · intro h
    have : ((2 * R : Nat) : Rat) < (Y : Rat) := Rat.natCast_lt_natCast.mpr h
    rw [Rat.natCast_mul] at this; grind

theorem lt_half_iff (R Y : Nat) (hY : 0 < Y) : (1 / 2 < (R : Rat) / Y) ↔ Y < 2 * R := by
  have hY' : (0 : Rat) < Y := by exact_mod_cast hY
  rw [Rat.lt_div_iff hY']
  constructor
  · intro h
    have : (Y : Rat) < ((2 * R : Nat) : Rat) := by rw [Rat.natCast_mul]; grind
    exact Rat.natCast_lt_natCast.mp this
  · intro h
    have : (Y : Rat) < ((2 * R : Nat) : Rat) := Rat.natCast_lt_natCast.mpr h
    rw [Rat.natCast_mul] at this; grind

theorem remQuot_eq (near : Bool) (s : Bool) (X Y : Nat) (hY : 0 < Y) :
    ((IEEEFloat.C.remQuot near (Value.signRat s * ((X : Rat) / Y)) : Int) : Rat) =
      Value.signRat s * ((quoN near X Y : Nat) : Rat) := by
  have hY' : (0 : Rat) < Y := by exact_mod_cast hY
  have hq0 : (0 : Rat) ≤ (X : Rat) / Y := by
    rw [Rat.div_def]; exact Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt (Rat.inv_pos.mpr hY'))
  -- the magnitude
  have ha : (if Value.signRat s * ((X : Rat) / Y) < 0 then -(Value.signRat s * ((X : Rat) / Y))
      else Value.signRat s * ((X : Rat) / Y)) = (X : Rat) / Y := by
    cases s <;> simp only [Value.signRat] <;> split <;> grind
  have hfl := floor_natDiv X Y hY
  have hfr := frac_natDiv X Y hY
  have h1 := half_lt_iff (X % Y) Y hY
  have h2 := lt_half_iff (X % Y) Y hY
  unfold IEEEFloat.C.remQuot quoN
  simp only [ha, hfl, hfr, h1, h2]
  have hpar : ((((X / Y : Nat) : Int)) % 2 = 0) ↔ ¬ ((X / Y) % 2 == 1) = true := by
    simp only [beq_iff_eq]; lia
  have hsign : (Value.signRat s * ((X : Rat) / Y) < 0) → s = true := by
    cases s <;> simp [Value.signRat] <;> grind
  have hzero : (Value.signRat s * ((X : Rat) / Y) < 0) ∨ s = false ∨ X / Y = 0 ∧ X % Y = 0 := by
    cases s
    · right; left; rfl
    · by_cases hx : X = 0
      · right; right; subst hx; simp
      · left
        have : (0 : Rat) < (X : Rat) / Y := by
          rw [Rat.lt_div_iff hY', Rat.zero_mul]; exact_mod_cast Nat.pos_of_ne_zero hx
        simp [Value.signRat]; grind
  have hn : (if near = true then
        (if 2 * (X % Y) < Y then ((X / Y : Nat) : Int)
          else if Y < 2 * (X % Y) then ((X / Y : Nat) : Int) + 1
          else if ((X / Y : Nat) : Int) % 2 = 0 then ((X / Y : Nat) : Int) else ((X / Y : Nat) : Int) + 1)
        else ((X / Y : Nat) : Int)) =
      ((if near && (decide (Y < 2 * (X % Y)) || (decide (2 * (X % Y) = Y) && X / Y % 2 == 1))
        then X / Y + 1 else X / Y : Nat) : Int) := by
    generalize X / Y = T
    generalize X % Y = R
    cases near
    · simp
    · by_cases c1 : 2 * R < Y
      · have : ¬ Y < 2 * R := by lia
        have : ¬ 2 * R = Y := by lia
        simp [*]
      · by_cases c2 : Y < 2 * R
        · simp [c1, c2]
        · have c3 : 2 * R = Y := by lia
          by_cases c4 : T % 2 = 1
          · have : ¬ (T : Int) % 2 = 0 := by lia
            simp [c3, c4, this]
          · have : (T : Int) % 2 = 0 := by lia
            simp [c3, c4, this]
  rw [hn]
  obtain ⟨N, hN⟩ : ∃ N, (if near && (decide (Y < 2 * (X % Y)) || (decide (2 * (X % Y) = Y) && X / Y % 2 == 1))
        then X / Y + 1 else X / Y) = N := ⟨_, rfl⟩
  rw [hN]
  rcases hzero with h | h | ⟨hq, hr⟩
  · have hs := hsign h; subst hs
    rw [ite_eq_left h, Rat.intCast_neg, Rat.intCast_natCast]; simp only [Value.signRat]; grind
  · subst h
    have : ¬ (Value.signRat false * ((X : Rat) / Y) < 0) := by simp [Value.signRat]; grind
    rw [ite_eq_right this, Rat.intCast_natCast]; simp only [Value.signRat]; grind
  · have hx : X = 0 := by have := Nat.div_add_mod X Y; rw [hq, hr] at this; simpa using this.symm
    subst hx
    have : ¬ (Value.signRat s * (((0 : Nat) : Rat) / Y) < 0) := by
      cases s <;> simp [Value.signRat, Rat.div_def]
    have hN0 : N = 0 := by
      have hY0 : ¬ 0 = Y := by lia
      rw [← hN]; simp [hY0]
    subst hN0
    rw [ite_eq_right this]; simp

/-- **The remainder in integers**: with `e = min ex ey`, `|x| = X · 2^e` and
`|y| = Y · 2^e`, `x − n·y` is `remN`'s signed magnitude times `2^e`. -/
theorem rem_value (near : Bool) (sx sy : Bool) (mx my : Nat) (ex ey : Int) (hmy : 0 < my) :
    let e := min ex ey
    let X := mx * 2 ^ (ex - e).toNat
    let Y := my * 2 ^ (ey - e).toNat
    let x := Value.signRat sx * (mx : Rat) * 2 ^ ex
    let y := Value.signRat sy * (my : Rat) * 2 ^ ey
    x - ((IEEEFloat.C.remQuot near (x / y) : Int) : Rat) * y =
      Value.signRat (sx != (remN near X Y).1) * ((remN near X Y).2 : Rat) * 2 ^ e := by
  intro e X Y x y
  have hY : 0 < Y := Nat.mul_pos hmy (Nat.two_pow_pos _)
  have hY' : (Y : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast hY)
  have hP := two_zpow_ne_zero e
  have hx : x = Value.signRat sx * (X : Rat) * 2 ^ e := by
    simp only [x, X]; rw [Rat.mul_assoc _ _ (2 ^ e), scaled_eq mx ex e (by lia), Rat.mul_assoc]
  have hy : y = Value.signRat sy * (Y : Rat) * 2 ^ e := by
    simp only [y, Y]; rw [Rat.mul_assoc _ _ (2 ^ e), scaled_eq my ey e (by lia), Rat.mul_assoc]
  have hq : x / y = Value.signRat (sx != sy) * ((X : Rat) / Y) := by
    rw [hx, hy]
    cases sx <;> cases sy <;> simp only [Value.signRat, Bool.bne_false, Bool.bne_true, Bool.not_false,
      bne_self_eq_false, ite_true, ite_false, Bool.false_eq_true] <;>
      rw [Rat.div_def, Rat.div_def] <;> grind
  rw [hq, remQuot_eq near (sx != sy) X Y hY, hx, hy]
  have hXR : (X : Rat) = ((X / Y : Nat) : Rat) * Y + ((X % Y : Nat) : Rat) := by
    have h := Nat.div_add_mod X Y
    rw [← Rat.natCast_mul, ← Rat.natCast_add, Nat.mul_comm]; exact_mod_cast h.symm
  have hRY : X % Y < Y := Nat.mod_lt X hY
  unfold quoN remN
  generalize X / Y = T at hXR ⊢
  generalize X % Y = R at hXR hRY ⊢
  rw [hXR]
  dsimp only
  by_cases hc : (near && (decide (Y < 2 * R) || decide (2 * R = Y) && T % 2 == 1)) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    have h3 : ((Y - R : Nat) : Rat) + R = Y := by rw [← Rat.natCast_add, Nat.sub_add_cancel (by lia)]
    have : ((Y - R : Nat) : Rat) = (Y : Rat) - R := by grind
    simp only [this, Rat.natCast_add]
    cases sx <;> cases sy <;> simp [Value.signRat] <;> grind
  · rw [ite_eq_right hc, ite_eq_right hc]
    cases sx <;> cases sy <;> simp [Value.signRat] <;> grind

/-- `remN`, with a zero divisor giving the dividend (the value `x − 0·y`). -/
@[inline] def remNz (near : Bool) (X Y : Nat) : Bool × Nat :=
  if Y = 0 then (false, X) else remN near X Y

/-- The finite branch of the remainders: `x − n·y` for any decoded `x`, `y`. -/
@[inline] def remFin {f : Format} (t : Tininess) (near : Bool) (x y : Value f) : Bits f × Flags :=
  let e := min x.qexp y.qexp
  let r := remNz near (x.sig * 2 ^ (x.qexp - e).toNat) (y.sig * 2 ^ (y.qexp - e).toNat)
  finN t .nearestEven x.sign (x.sign != r.1) r.2 e

theorem remFin_eq (P : Policy) (f : Format) (hfl : P.flushOutput f = none)
    (het : P.exactTinyUnderflow = false) (near : Bool) (x y : Value f) :
    remFin P.tininess near x y =
      P.finite f .nearestEven (x.rat - (IEEEFloat.C.remQuot near (x.rat / y.rat) : Rat) * y.rat) x.sign := by
  unfold remFin
  rw [finN_eq P f _ _ _ _ _ hfl het]
  congr 1
  rw [rat_sig x, rat_sig y]
  unfold remNz
  by_cases hy : y.sig * 2 ^ (y.qexp - min x.qexp y.qexp).toNat = 0
  · have hy0 : y.sig = 0 := by
      rcases Nat.mul_eq_zero.mp hy with h | h
      · exact h
      · exact absurd h (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
    rw [ite_eq_left hy]
    simp only [hy0, Bool.bne_false]
    have hs := scaled_eq x.sig x.qexp (min x.qexp y.qexp) (by lia)
    rw [show ((0 : Nat) : Rat) = 0 from rfl]
    grind
  · rw [ite_eq_right hy]
    have hmy : 0 < y.sig := by
      rcases Nat.eq_zero_or_pos y.sig with h | h
      · simp [h] at hy
      · exact h
    exact (rem_value near x.sign y.sign x.sig y.sig x.qexp y.qexp hmy).symm

/-- `fmod` (`near = false`) and `remainder` (`near = true`) in integers. -/
@[inline] def remGen {f : Format} (t : Tininess) (nan2 : Bits f → Bits f → Option (Bits f × Flags))
    (dnan : Bits f) (near : Bool) (a b : Bits f) : Bits f × Flags :=
  match nan2 a b with
  | some r => r
  | none =>
    match decode a, decode b with
    | .inf _, _ => (dnan, { invalid := true })
    | _, .inf _ => (a, {})
    | x, y => if y.isZero then (dnan, { invalid := true }) else remFin t near x y

theorem remGen_eq (P : Policy) (f : Format) (hfl : P.flushOutput f = none)
    (het : P.exactTinyUnderflow = false) (near : Bool) (a b : Bits f) :
    remGen P.tininess P.nan.nan2 (P.nan.defaultNaN f) near a b = IEEEFloat.C.remGen P near a b := by
  unfold remGen IEEEFloat.C.remGen
  cases P.nan.nan2 a b with
  | some r => rfl
  | none =>
    simp only
    generalize decode a = x
    generalize decode b = y
    rcases x with ⟨_, _, _⟩ | _ | ⟨_, _⟩ <;> rcases y with ⟨_, _, _⟩ | _ | ⟨_, _⟩ <;>
      simp only [remFin_eq P f hfl het, Policy.invalid]

/-! ## `remquo`'s quotient -/

/-- The quotient of two values in integers (`rem_value`'s scaling). -/
theorem div_value (sx sy : Bool) (mx my : Nat) (ex ey : Int) :
    let e := min ex ey
    (Value.signRat sx * (mx : Rat) * 2 ^ ex) / (Value.signRat sy * (my : Rat) * 2 ^ ey) =
      Value.signRat (sx != sy) * (((mx * 2 ^ (ex - e).toNat : Nat) : Rat) / ((my * 2 ^ (ey - e).toNat : Nat) : Rat)) := by
  intro e
  have hP := two_zpow_ne_zero e
  rw [← Rat.mul_div_cancel hP (a := (((mx * 2 ^ (ex - e).toNat : Nat) : Rat))),
    ← Rat.mul_div_cancel hP (a := (((my * 2 ^ (ey - e).toNat : Nat) : Rat)))]
  rw [scaled_eq mx ex e (by lia), scaled_eq my ey e (by lia)]
  cases sx <;> cases sy <;> simp only [Value.signRat, Bool.bne_false, Bool.bne_true, Bool.not_false,
    bne_self_eq_false, ite_true, ite_false, Bool.false_eq_true] <;>
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def] <;> grind

/-- The signed integral quotient as an `Int`. -/
theorem remQuot_int (near s : Bool) (X Y : Nat) (hY : 0 < Y) :
    IEEEFloat.C.remQuot near (Value.signRat s * ((X : Rat) / Y)) =
      if s then -((quoN near X Y : Nat) : Int) else ((quoN near X Y : Nat) : Int) := by
  have h := remQuot_eq near s X Y hY
  cases s
  · simp only [Value.signRat, Bool.false_eq_true, ite_false, Rat.one_mul] at h ⊢
    exact_mod_cast h
  · simp only [Value.signRat, ite_true] at h ⊢
    have : ((IEEEFloat.C.remQuot near (-1 * ((X : Rat) / Y)) : Int) : Rat) = ((-((quoN near X Y : Nat) : Int) : Int) : Rat) := by
      rw [h, Rat.intCast_neg, Rat.intCast_natCast]; grind
    exact_mod_cast this

/-- `remquo`'s quotient bits in integers. -/
@[inline] def remquoQuot {f : Format} (k : Nat) (a b : Bits f) : Int :=
  match decode a, decode b with
  | x@(.finite ..), y@(.finite ..) =>
    if y.isZero then 0 else
    let e := min x.qexp y.qexp
    let n := quoN true (x.sig * 2 ^ (x.qexp - e).toNat) (y.sig * 2 ^ (y.qexp - e).toNat) % 2 ^ k
    if x.sign != y.sign then -(n : Int) else (n : Int)
  | _, _ => 0

theorem remquoQuot_eq {f : Format} (k : Nat) (a b : Bits f) :
    remquoQuot k a b = IEEEFloat.C.remquoQuot k a b := by
  unfold remquoQuot IEEEFloat.C.remquoQuot
  generalize decode a = x
  generalize decode b = y
  rcases x with ⟨sx, bx, mx⟩ | _ | ⟨_, _⟩ <;> rcases y with ⟨sy, by_, my⟩ | _ | ⟨_, _⟩ <;> try rfl
  simp only
  cases hz : (Value.finite sy by_ my : Value f).isZero
  · simp only [Bool.false_eq_true, ite_false]
    have hs := IEEEFloat.Libm.sig_pos hz
    rw [rat_sig, rat_sig (Value.finite sy by_ my), div_value,
      remQuot_int true _ _ _ (Nat.mul_pos hs (Nat.two_pow_pos _))]
    generalize quoN true _ _ = Q
    simp only [Value.sign]
    cases sx <;> cases sy <;> simp only [Bool.bne_false, Bool.bne_true, Bool.not_false,
      bne_self_eq_false, ite_true, ite_false, Bool.false_eq_true] <;>
      (try simp only [Int.natAbs_neg, Int.natAbs_natCast])
    all_goals
      rcases Nat.eq_zero_or_pos Q with hQ | hQ
      · subst hQ; simp
      · split <;> lia
  · rfl

/-! ## Exponents -/

/-- `frexp` in integers: `e = log₂ sig + qexp + 1`, and the fraction is
`±sig · 2^(qexp − e)`. -/
@[inline] def frexp {f : Format} (t : Tininess) (nan1 : Bits f → Option (Bits f × Flags))
    (a : Bits f) : (Bits f × Flags) × Int :=
  match nan1 a with
  | some r => (r, 0)
  | none =>
    match decode a with
    | x@(.finite ..) =>
      if x.isZero then ((a, {}), 0) else
      let e : Int := (Nat.log2 x.sig : Int) + x.qexp + 1
      (finN t .nearestEven x.sign x.sign x.sig (x.qexp - e), e)
    | _ => ((a, {}), 0)

theorem frexp_eq (P : Policy) (f : Format) (hfl : P.flushOutput f = none)
    (het : P.exactTinyUnderflow = false) (a : Bits f) :
    frexp P.tininess P.nan.nan1 a = IEEEFloat.C.frexp P a := by
  unfold frexp IEEEFloat.C.frexp
  cases P.nan.nan1 a with
  | some r => rfl
  | none =>
    simp only
    generalize decode a = x
    rcases x with ⟨s, be, m⟩ | _ | ⟨_, _⟩ <;> try rfl
    simp only
    cases hz : (Value.finite s be m : Value f).isZero
    · simp only [Bool.false_eq_true, ite_false]
      have hs := IEEEFloat.Libm.sig_pos hz
      rw [IEEEFloat.Libm.floorLog2_abs _ hs, finN_eq P f _ _ _ _ _ hfl het]
      rw [rat_sig, two_zpow_sub, Rat.div_def, Rat.div_def]
      simp only [Rat.mul_assoc]
    · rfl

/-- `scalbn`, `scalbln` and `ldexp` in integers: `±sig · 2^(qexp + n)`, with
`n` clamped (`Libm.scalbn_clamp`). -/
@[inline] def scalbn {f : Format} (t : Tininess) (nan1 : Bits f → Option (Bits f × Flags))
    (rm : RoundingMode) (a : Bits f) (n : Int) : Bits f × Flags :=
  match nan1 a with
  | some r => r
  | none =>
    match decode a with
    | x@(.finite ..) =>
      if x.isZero then (a, {}) else finN t rm x.sign x.sign x.sig (x.qexp + f.clampScale n)
    | _ => (a, {})

theorem scalbn_eq (P : Policy) (f : Format) (hf : f.WF) (hfl : P.flushOutput f = none)
    (het : P.exactTinyUnderflow = false) (rm : RoundingMode) (a : Bits f) (n : Int) :
    scalbn P.tininess P.nan.nan1 rm a n = IEEEFloat.C.scalbn P rm a n := by
  rw [IEEEFloat.Libm.scalbn_clamp P hf hfl het]
  unfold scalbn IEEEFloat.C.scalbn
  cases P.nan.nan1 a with
  | some r => rfl
  | none =>
    simp only
    generalize decode a = x
    rcases x with ⟨s, be, m⟩ | _ | ⟨_, _⟩ <;> try rfl
    simp only
    cases hz : (Value.finite s be m : Value f).isZero
    · simp only [Bool.false_eq_true, ite_false]
      rw [finN_eq P f _ _ _ _ _ hfl het, rat_sig, two_zpow_add]
      simp only [Rat.mul_assoc]
    · rfl

/-- An integer as a sign, a magnitude and the exponent `0`. -/
theorem int_rat (E : Int) :
    (E : Rat) = Value.signRat (decide (E < 0)) * (E.natAbs : Rat) * 2 ^ (0 : Int) := by
  have h2 : (2 : Rat) ^ (0 : Int) = 1 := rfl
  rw [h2, Rat.mul_one, ← Rat.intCast_natCast]
  by_cases h : E < 0
  · rw [Int.ofNat_natAbs_of_nonpos (by lia)]
    simp only [h, decide_true, Value.signRat, ite_true, Rat.intCast_neg]; grind
  · rw [Int.natAbs_of_nonneg (by lia)]
    simp only [h, decide_false, Value.signRat, Bool.false_eq_true, ite_false, Rat.one_mul]

/-- `logb` in integers: `log₂ sig + qexp`. -/
@[inline] def logb {f : Format} (t : Tininess) (nan1 : Bits f → Option (Bits f × Flags))
    (a : Bits f) : Bits f × Flags :=
  match nan1 a with
  | some r => r
  | none =>
    match decode a with
    | x@(.finite ..) =>
      if x.isZero then (encode (Value.inf true), { divByZero := true }) else
      let E : Int := (Nat.log2 x.sig : Int) + x.qexp
      finN t .nearestEven false (decide (E < 0)) E.natAbs 0
    | _ => (encode (Value.inf false), {})

theorem logb_eq (P : Policy) (f : Format) (hfl : P.flushOutput f = none)
    (het : P.exactTinyUnderflow = false) (a : Bits f) :
    logb P.tininess P.nan.nan1 a = IEEEFloat.C.logb P a := by
  unfold logb IEEEFloat.C.logb
  cases P.nan.nan1 a with
  | some r => rfl
  | none =>
    simp only
    generalize decode a = x
    rcases x with ⟨s, be, m⟩ | _ | ⟨_, _⟩ <;> try rfl
    simp only
    cases hz : (Value.finite s be m : Value f).isZero
    · simp only [Bool.false_eq_true, ite_false]
      have hs := IEEEFloat.Libm.sig_pos hz
      rw [finN_eq P f _ _ _ _ _ hfl het, IEEEFloat.C.logbInt, IEEEFloat.Libm.floorLog2_abs _ hs, ← int_rat]
    · rfl

/-- `ilogb` in integers. -/
@[inline] def ilogb {f : Format} (K : ILogbConsts) (a : Bits f) : Int × Flags :=
  match decode a with
  | x@(.finite ..) =>
    if x.isZero then (K.ilogb0, { invalid := true }) else ((Nat.log2 x.sig : Int) + x.qexp, {})
  | .inf _ => (2 ^ 31 - 1, { invalid := true })
  | .nan .. => (K.ilogbNaN, { invalid := true })

theorem ilogb_eq {f : Format} (K : ILogbConsts) (a : Bits f) : ilogb K a = IEEEFloat.C.ilogb K a := by
  unfold ilogb IEEEFloat.C.ilogb
  generalize decode a = x
  rcases x with ⟨s, be, m⟩ | _ | ⟨_, _⟩ <;> try rfl
  simp only
  cases hz : (Value.finite s be m : Value f).isZero
  · simp only [Bool.false_eq_true, ite_false, IEEEFloat.C.logbInt,
      IEEEFloat.Libm.floorLog2_abs _ (IEEEFloat.Libm.sig_pos hz)]
  · rfl

/-! ## `nextafter`, `nexttoward` and `fdim` -/

/-- `nextafter` with the comparison `cmpF`. -/
@[inline] def nextafter {f : Format} (nan2 : Bits f → Bits f → Option (Bits f × Flags))
    (cmpF : Bits f → Bits f → Spec.Cmp) (a b : Bits f) : Bits f × Flags :=
  match nan2 a b with
  | some r => r
  | none =>
    match cmpF a b with
    | .eq => (b, {})
    | c =>
      let r := Bits.next (c == .lt) a
      (r, Bits.stepFlags a r)

theorem nextafter_eq (P : Policy) {f : Format} (cmpF : Bits f → Bits f → Spec.Cmp)
    (hcmp : ∀ a b, cmpF a b = Spec.cmp f a b) (a b : Bits f) :
    nextafter P.nan.nan2 cmpF a b = IEEEFloat.C.nextafter P a b := by
  unfold nextafter IEEEFloat.C.nextafter; rw [hcmp]
  cases P.nan.nan2 a b <;> simp only <;> cases Spec.cmp f a b <;> rfl

/-- The signed significand. -/
@[inline] def sintV {f : Format} (v : Value f) : Int := if v.sign then -(v.sig : Int) else v.sig

theorem rat_shift {f : Format} (v : Value f) (k : Int) (h : k ≤ v.qexp) :
    v.rat = ((sintV v * 2 ^ (v.qexp - k).toNat : Int) : Rat) * 2 ^ k := by
  rw [Rat.intCast_mul, Rat.mul_assoc, Ref.pow_shift _ _ h, rat_sig]
  unfold sintV
  cases v.sign <;> simp only [Value.signRat, ite_true, Bool.false_eq_true, ite_false,
    Rat.intCast_neg, Rat.intCast_natCast] <;> grind

theorem rat_lt_shift {f g : Format} (x : Value f) (y : Value g) :
    x.rat < y.rat ↔
      sintV x * 2 ^ (x.qexp - min x.qexp y.qexp).toNat <
        sintV y * 2 ^ (y.qexp - min x.qexp y.qexp).toNat := by
  rw [rat_shift x _ (Int.min_le_left _ _), rat_shift y _ (Int.min_le_right _ _),
    Rat.mul_lt_mul_right (two_zpow_pos _), Rat.intCast_lt_intCast]

theorem rat_lt_shift' {f g : Format} (x : Value f) (y : Value g) :
    y.rat < x.rat ↔
      sintV y * 2 ^ (y.qexp - min x.qexp y.qexp).toNat <
        sintV x * 2 ^ (x.qexp - min x.qexp y.qexp).toNat := by
  rw [rat_shift x _ (Int.min_le_left _ _), rat_shift y _ (Int.min_le_right _ _),
    Rat.mul_lt_mul_right (two_zpow_pos _), Rat.intCast_lt_intCast]

/-- The comparison across formats in integers. -/
@[inline] def cmpAcross {f g : Format} (a : Bits f) (b : Bits g) : Spec.Cmp :=
  let x := decode a
  let y := decode b
  if x.isNaN || y.isNaN then .unordered else
  let kx : Int := match x with | .inf s => if s then -1 else 1 | _ => 0
  let ky : Int := match y with | .inf s => if s then -1 else 1 | _ => 0
  if kx < ky then .lt else if ky < kx then .gt
  else if x.isInf then .eq else
  let k := min x.qexp y.qexp
  let sx := sintV x * 2 ^ (x.qexp - k).toNat
  let sy := sintV y * 2 ^ (y.qexp - k).toNat
  if sx < sy then .lt else if sy < sx then .gt else .eq

theorem cmpAcross_eq {f g : Format} (a : Bits f) (b : Bits g) :
    cmpAcross a b = IEEEFloat.C.cmpAcross a b := by
  unfold cmpAcross IEEEFloat.C.cmpAcross
  generalize decode a = x
  generalize decode b = y
  rcases x with ⟨s, be, m⟩ | (_ | _) | ⟨s, m⟩ <;> rcases y with ⟨s', be', m'⟩ | (_ | _) | ⟨s', m'⟩ <;>
    simp only [Value.isNaN, Value.isInf, ← rat_lt_shift, ← rat_lt_shift'] <;> simp

/-- `nexttoward` in integers, with the NaN conversion `conv`. -/
@[inline] def nexttoward {f g : Format} (nan1 : Bits f → Option (Bits f × Flags))
    (nan2 : Bits f → Bits f → Option (Bits f × Flags)) (conv : Bits g → Bits f × Flags)
    (a : Bits f) (b : Bits g) : Bits f × Flags :=
  if b.isNaN then
    let n := conv b
    match nan2 a n.1 with
    | some r => (r.1, n.2 ||| r.2)
    | none => n
  else
  match nan1 a with
  | some r => r
  | none =>
    match cmpAcross a b with
    | .eq => (if a.isZero then encode (Value.zero b.sign) else a, {})
    | c =>
      let r := Bits.next (c == .lt) a
      (r, Bits.stepFlags a r)

theorem nexttoward_eq (P : Policy) {f g : Format} (conv : Bits g → Bits f × Flags)
    (a : Bits f) (b : Bits g) :
    nexttoward P.nan.nan1 P.nan.nan2 conv a b = IEEEFloat.C.nexttoward P conv a b := by
  unfold nexttoward IEEEFloat.C.nexttoward; rw [cmpAcross_eq]
  by_cases hb : b.isNaN = true <;> simp only [hb, ite_true, ite_false, Bool.false_eq_true]
  · cases P.nan.nan2 a (conv b).1 <;> rfl
  · cases P.nan.nan1 a <;> simp only <;> cases IEEEFloat.C.cmpAcross a b <;> rfl

/-- `fdim` with the comparison `cmpF` and the subtraction `sub`. -/
@[inline] def fdim {f : Format} (nan2 : Bits f → Bits f → Option (Bits f × Flags))
    (cmpF : Bits f → Bits f → Spec.Cmp) (sub : Bits f → Bits f → Bits f × Flags) (a b : Bits f) :
    Bits f × Flags :=
  match nan2 a b with
  | some r => r
  | none => if cmpF a b == .gt then sub a b else (encode (Value.zero false), {})

theorem fdim_eq (P : Policy) {f : Format} (cmpF : Bits f → Bits f → Spec.Cmp)
    (hcmp : ∀ a b, cmpF a b = Spec.cmp f a b) (sub sub' : Bits f → Bits f → Bits f × Flags)
    (hsub : ∀ a b, sub a b = sub' a b) (a b : Bits f) :
    fdim P.nan.nan2 cmpF sub a b = IEEEFloat.C.fdim P sub' a b := by
  unfold fdim IEEEFloat.C.fdim; rw [hcmp, hsub]; rfl

end Libm
end Fast
end IEEEFloat
