/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Mul
public import X86Float.X87.Spec.Scale

open IEEEFloat

@[expose] public section

/-!
# Fast x87 `fscale`, `fxtract`, `fprem` and `fprem1`

The fast forms keep the case splits of the specification (`fscaleCase`,
`fxtractCase`, `premCase`, which use only the integer fields) and replace
the finite branches by integer computations rounded with `rndX`:

* `fscale`: the significand of `ST(0)` at exponent `qexp + n`, where `n` is
  the truncation of `ST(1)` clamped to `±2^16` (`scaleOf`); a huge `ST(1)`
  is never expanded.  `fscaleFin_clamp` proves that the clamp does not
  change the result: beyond `±2^16` every result is the overflow result or
  the rounding of a value below a quarter of the smallest denormal.
* `fxtract`: the significand at exponent `-log₂ sig` and the exponent as an
  integer.
* `fprem`/`fprem1`: both operands brought to the smaller quantum (the
  modulus first multiplied by `2^(D - N)` in the partial case), one natural
  division, the quotient rounded to nearest even for `fprem1`; the
  remainder is below `2^65`.

`finK_eq` is the common step: `finK` (the rounding of `±n · 2^k` by
`rndX`, `n < 2^128`) is the specification's finite rounding with `C1`.
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref RatPow

/-! ## Rounding an integer times a power of two -/

/-- A natural number below `2^128` as a `U128`. -/
@[inline] def u128 (n : Nat) : U128 := ⟨(n / 2 ^ 64).toUInt64, n.toUInt64⟩

theorem u128_toNat (n : Nat) (h : n < 2 ^ 128) : (u128 n).toNat = n := by
  unfold u128
  rw [U128.toNat_mk]
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  have : n / 2 ^ 64 < 2 ^ 64 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by lia)
  rw [Nat.mod_eq_of_lt this]
  have := Nat.div_add_mod n (2 ^ 64)
  lia

/-- The rounding of `(-1)^neg · n · 2^k` in `rm`, a zero of sign `zs` when
`n = 0`, with `C1`. -/
@[inline] def finK (rm : RoundingMode) (neg zs : Bool) (n : Nat) (k : Int) : F80 × Status :=
  if n = 0 then (ofCanon (encode (Value.zero zs)), {})
  else match rndX rm neg (u128 n) k with
    | some r => (r.1.toBits, r.2)
    | none => (ofCanon (encode (Value.zero zs)), {})

theorem rndX_isSome (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) (hc : 0 < c.toNat) :
    ∃ r, rndX rm neg c j = some r := by
  unfold rndX
  split
  · exact ⟨_, rfl⟩
  · have := U128.isZero_eq c
    rw [ite_eq_right (by rw [this]; simp; lia)]
    exact ⟨_, rfl⟩

/-- **`finK` is the finite rounding of the specification**, with `C1`. -/
theorem finK_eq (rm : RoundingMode) (neg zs : Bool) (n : Nat) (k : Int) (hn : n < 2 ^ 128) :
    finK rm neg zs n k =
      (ofCanon (x87Policy.finite fmt rm (Value.signRat neg * n * 2 ^ k) zs).1,
        { flags := (x87Policy.finite fmt rm (Value.signRat neg * n * 2 ^ k) zs).2,
          c1 := roundedUp (Value.signRat neg * n * 2 ^ k)
            (decode (x87Policy.finite fmt rm (Value.signRat neg * n * 2 ^ k) zs).1)
            (x87Policy.finite fmt rm (Value.signRat neg * n * 2 ^ k) zs).2 }) := by
  unfold finK Policy.finite
  by_cases h0 : n = 0
  · subst h0
    have h : Value.signRat neg * ((0 : Nat) : Rat) * 2 ^ k = 0 := by simp
    rw [ite_eq_left rfl, h, ite_eq_left rfl]
    rfl
  have hq : Value.signRat neg * (n : Rat) * 2 ^ k ≠ 0 := by
    have : (n : Rat) ≠ 0 := by simp [h0]
    have : (2 : Rat) ^ k ≠ 0 := two_zpow_ne_zero k
    cases neg <;> simp [Value.signRat] <;> grind
  rw [ite_eq_right h0, ite_eq_right hq]
  have hc : (u128 n).toNat = n := u128_toNat n hn
  obtain ⟨⟨F, st⟩, hr⟩ := rndX_isSome rm neg (u128 n) k (by lia)
  rw [hr]
  have := rndX_correct rm neg (u128 n) k n 1 k (by decide) (by rw [hc, rtoAt_one_zero])
    (Or.inr (exact_one_zero n k)) F st hr
  rw [roundBitsP_eq (hd := by decide), signRat_div_one] at this
  simp only [Prod.mk.injEq] at this
  obtain ⟨h1, h2⟩ := this
  simp only [h1, Ext.toBits_ofBits, h2]

/-! ## Bounds of the fields -/

theorem sig_lt (a : Bits fmt) : (decode a).sig < 2 ^ 64 := by
  have hv := decode_valid a
  generalize decode a = v at hv
  cases v with
  | finite s be m =>
    have hm : m < 2 ^ 63 := hv.2
    show (if be = 0 then m else 2 ^ fmt.fracBits + m) < 2 ^ 64
    rw [fracBits_eq]; split <;> lia
  | _ => show 0 < 2 ^ 64; decide

theorem qexp_bounds (a : Bits fmt) : -16445 ≤ (decode a).qexp ∧ (decode a).qexp ≤ 16321 := by
  have hv := decode_valid a
  generalize decode a = v at hv
  cases v with
  | finite s be m =>
    have hb : be < 32767 := hv.1
    show -16445 ≤ ((max be 1 : Nat) : Int) - (fmt.bias : Int) - (fmt.fracBits : Int) ∧
      ((max be 1 : Nat) : Int) - (fmt.bias : Int) - (fmt.fracBits : Int) ≤ 16321
    rw [bias_eq, fracBits_eq]; lia
  | _ => simp [Value.qexp]

end Fast
end X87
end X86Float

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref RatPow

/-! ## `fscale` -/

/-- `rnd` declines a result exponent outside `[emin, emax]`. -/
theorem rnd_none (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int)
    (h : (Nat.log2 c.toNat : Int) + j < -16382 ∨ 16383 < (Nat.log2 c.toNat : Int) + j) :
    rnd rm neg c j = none := by
  cases hr : rnd rm neg c j with
  | none => rfl
  | some r =>
    have := rnd_some rm neg c j r.1 r.2 hr
    lia

/-- Far outside the normal range `rndW` does not depend on the exponent:
every result is the overflow result, or the rounding of a value below a
quarter of the smallest denormal. -/
theorem rndW_far (rm : RoundingMode) (neg : Bool) (c : U128) (j1 j2 : Int) (hc : 0 < c.toNat)
    (hlt : c.toNat < 2 ^ 64)
    (h : (16384 ≤ (Nat.log2 c.toNat : Int) + j1 ∧ 16384 ≤ (Nat.log2 c.toNat : Int) + j2) ∨
      (j1 ≤ -16573 ∧ j2 ≤ -16573)) :
    rndW rm neg c j1 = rndW rm neg c j2 := by
  have hL : Nat.log2 c.toNat < 64 := (Nat.log2_lt (by lia)).2 hlt
  unfold rndW rndTiny
  simp only [U128.log2_eq]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1, ite_eq_left h2]
  · have ha : (if 63 ≤ Nat.log2 c.toNat then Nat.log2 c.toNat - 62 else 0) ≤ 1 := by split <;> lia
    generalize (if 63 ≤ Nat.log2 c.toNat then Nat.log2 c.toNat - 62 else 0) = a at ha ⊢
    simp only [shiftRoundInt, shiftRound]
    simp (disch := lia) only [ite_eq_right, ite_eq_left]

theorem rndX_far (rm : RoundingMode) (neg : Bool) (c : U128) (j1 j2 : Int) (hc : 0 < c.toNat)
    (hlt : c.toNat < 2 ^ 64)
    (h : (16384 ≤ (Nat.log2 c.toNat : Int) + j1 ∧ 16384 ≤ (Nat.log2 c.toNat : Int) + j2) ∨
      (j1 ≤ -16573 ∧ j2 ≤ -16573)) :
    rndX rm neg c j1 = rndX rm neg c j2 := by
  have hL : Nat.log2 c.toNat < 64 := (Nat.log2_lt (by lia)).2 hlt
  unfold rndX
  rw [rnd_none rm neg c j1 (by lia), rnd_none rm neg c j2 (by lia), rndW_far rm neg c j1 j2 hc hlt h]

/-- Truncation toward zero of a value, from its integer fields (`Ref.truncate`). -/
@[inline] def truncI (w : Value fmt) : Int :=
  let t : Nat := if 0 ≤ w.qexp then w.sig * 2 ^ w.qexp.toNat else w.sig / 2 ^ (-w.qexp).toNat
  if w.sign then -(t : Int) else t

/-- The truncation of `w` clamped to `±2^16`, without expanding a value of
quantum above `2^16`. -/
@[inline] def scaleOf (w : Value fmt) : Int :=
  if 16 < w.qexp then
    (if w.sig = 0 then 0 else if w.sign then -scaleBound else scaleBound)
  else clampScale (truncI w)

theorem scaleOf_eq (w : Value fmt) : scaleOf w = clampScale (Spec.truncate fmt w) := by
  rw [← truncate_eq_spec]
  have ht : truncI w = Ref.truncate fmt w := rfl
  unfold scaleOf
  rw [ht]
  split
  · rename_i hq
    unfold Ref.truncate clampScale scaleBound
    simp only [ite_eq_left (show 0 ≤ w.qexp by lia)]
    by_cases h0 : w.sig = 0
    · simp [h0] <;> decide
    · have : 2 ^ 17 ≤ w.sig * 2 ^ w.qexp.toNat :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia))
          (Nat.le_mul_of_pos_left _ (by lia))
      rw [ite_eq_right h0]
      cases w.sign <;> simp <;> lia
  · rfl

/-- The finite branch of `fscale`, with the clamped scale. -/
@[inline] def fscaleFinF (rm : RoundingMode) (a b : Bits fmt) : F80 × Status :=
  finK rm (decode a).sign (decode a).sign (decode a).sig ((decode a).qexp + scaleOf (decode b))

theorem fscaleFinWith_eq (sc : Int → Int) (rm : RoundingMode) (a b : Bits fmt) :
    fscaleFinWith sc rm a b =
      finK rm (decode a).sign (decode a).sign (decode a).sig
        ((decode a).qexp + sc (Spec.truncate fmt (decode b))) := by
  rw [finK_eq _ _ _ _ _ (Nat.lt_trans (sig_lt a) (by decide))]
  unfold fscaleFinWith
  have hq : (decode a).rat * 2 ^ sc (Spec.truncate fmt (decode b)) =
      Value.signRat (decode a).sign * ((decode a).sig : Rat) *
        2 ^ ((decode a).qexp + sc (Spec.truncate fmt (decode b))) := by
    rw [rat_eq, two_zpow_add, Rat.mul_assoc]
  simp only [hq]

/-- **The clamp does not change `fscale`.** -/
theorem fscaleFin_clamp (rm : RoundingMode) (a b : Bits fmt) :
    fscaleFinWith clampScale rm a b = fscaleFin rm a b := by
  unfold fscaleFin
  rw [fscaleFinWith_eq, fscaleFinWith_eq]
  generalize Spec.truncate fmt (decode b) = t
  unfold finK
  split
  · rfl
  rename_i h0
  have hlt := sig_lt a
  have hc : (u128 (decode a).sig).toNat = (decode a).sig := u128_toNat _ (Nat.lt_trans hlt (by decide))
  have hq := qexp_bounds a
  have hL : Nat.log2 (decode a).sig < 64 := (Nat.log2_lt h0).2 hlt
  by_cases hm : -scaleBound ≤ t ∧ t ≤ scaleBound
  · have : clampScale t = t := by unfold clampScale; lia
    rw [this]; rfl
  rw [rndX_far rm _ _ _ ((decode a).qexp + id t) (by lia) (by lia) (by
    rw [hc]; unfold clampScale scaleBound at *; simp only [id]
    by_cases ht : 0 < t
    · left; lia
    · right; lia)]

/-- The fast `fscale`. -/
@[inline] def fscaleF (rm : RoundingMode) (x y : F80) : F80 × Status := fscaleCase fscaleFinF rm x y

theorem fscaleF_eq_spec (rm : RoundingMode) (x y : F80) : fscaleF rm x y = fscale rm x y := by
  have : fscaleFinF = fscaleFin := by
    funext rm a b
    rw [← fscaleFin_clamp, fscaleFinWith_eq]
    unfold fscaleFinF
    rw [scaleOf_eq]
  unfold fscaleF fscale
  rw [this]

/-! ## `fxtract` -/

theorem mul_zpow_div (X : Rat) (M E : Int) : X * 2 ^ (M + E) / 2 ^ E = X * 2 ^ M := by
  rw [two_zpow_add, Rat.div_def, ← Rat.mul_assoc, Rat.mul_assoc _ (2 ^ E),
    Rat.mul_inv_cancel _ (two_zpow_ne_zero _), Rat.mul_one]

theorem log2_sig_lt (a : Bits fmt) : Nat.log2 (decode a).sig < 64 := by
  by_cases h0 : (decode a).sig = 0
  · rw [h0, Nat.log2_zero]; decide
  · exact (Nat.log2_lt h0).2 (sig_lt a)

/-- The finite branch of `fxtract`: the significand `sig · 2^-log₂ sig`
and the exponent `log₂ sig + qexp`. -/
@[inline] def fxtractFinF (a : Bits fmt) : (F80 × F80) × Status :=
  let v := decode a
  let L := Nat.log2 v.sig
  let e : Int := (L : Int) + v.qexp
  let s := finK .nearestEven v.sign v.sign v.sig (-(L : Int))
  let x := finK .nearestEven (decide (e < 0)) false e.natAbs 0
  ((s.1, x.1), { flags := s.2.flags ||| x.2.flags })

theorem fxtractFinF_eq (a : Bits fmt) : fxtractFinF a = fxtractFin a := by
  have hL := log2_sig_lt a
  have hq := qexp_bounds a
  unfold fxtractFinF fxtractFin expOf
  simp only []
  rw [finK_eq _ _ _ _ _ (Nat.lt_trans (sig_lt a) (by decide)), finK_eq _ _ _ _ _ (by lia)]
  have h1 : (decode a).rat / 2 ^ ((Nat.log2 (decode a).sig : Int) + (decode a).qexp) =
      Value.signRat (decode a).sign * ((decode a).sig : Rat) * 2 ^ (-(Nat.log2 (decode a).sig : Int)) := by
    rw [rat_eq, show (2 : Rat) ^ (decode a).qexp = 2 ^ (-(Nat.log2 (decode a).sig : Int) +
        ((Nat.log2 (decode a).sig : Int) + (decode a).qexp)) by congr 1; lia]
    exact mul_zpow_div _ _ _
  generalize (Nat.log2 (decode a).sig : Int) + (decode a).qexp = e at h1 ⊢
  have h2 : ((e : Int) : Rat) = Value.signRat (decide (e < 0)) * ((e.natAbs : Nat) : Rat) * 2 ^ (0 : Int) := by
    have : ((e.natAbs : Nat) : Int) = if e < 0 then -e else e := by split <;> lia
    rw [show (2 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one, ← Rat.intCast_natCast, this]
    by_cases h : e < 0 <;> simp [h, Value.signRat] <;> grind
  simp only [h1, ← h2]

/-! ## `fprem` and `fprem1` -/

/-- The remainder kernel: the magnitudes `sa · 2^qa` and `sb · 2^qb` at the
smaller quantum `2^m`, `NA` and `NB`; the quotient `NA / NB`, rounded up
(to nearest even) if `nearest`; the remainder's magnitude; whether the
quotient was rounded up (the remainder then has the opposite sign); `m`. -/
@[inline] def remCore (nearest : Bool) (sa : Nat) (qa : Int) (sb : Nat) (qb : Int) :
    Nat × Nat × Bool × Int :=
  let m := min qa qb
  let NA := sa * 2 ^ (qa - m).toNat
  let NB := sb * 2 ^ (qb - m).toNat
  let t := NA / NB
  let r := NA % NB
  let up := nearest && (decide (NB < 2 * r) || (2 * r == NB && t % 2 == 1))
  (if up then t + 1 else t, if up then NB - r else r, up, m)

theorem div_cancel_zpow (x y : Rat) (m : Int) : x * 2 ^ m / (y * 2 ^ m) = x / y := by
  have := two_zpow_ne_zero m
  grind

theorem nat_zpow_shift (s : Nat) (q m : Int) (h : m ≤ q) :
    (s : Rat) * 2 ^ q = ((s * 2 ^ (q - m).toNat : Nat) : Rat) * 2 ^ m := by
  rw [Rat.natCast_mul, two_zpow_toNat (by lia), Rat.mul_assoc, ← two_zpow_add]
  congr 2; lia

/-- **The remainder kernel is the specification's quotient and remainder.** -/
theorem remCore_spec (nearest : Bool) (sa : Nat) (qa : Int) (sb : Nat) (qb : Int) (hb : 0 < sb) :
    roundToInt (if nearest then .nearestEven else .towardZero) false
        (((sa : Rat) * 2 ^ qa) / ((sb : Rat) * 2 ^ qb)) = (remCore nearest sa qa sb qb).1 ∧
      (sa : Rat) * 2 ^ qa - ((remCore nearest sa qa sb qb).1 : Rat) * ((sb : Rat) * 2 ^ qb) =
        Value.signRat (remCore nearest sa qa sb qb).2.2.1 * ((remCore nearest sa qa sb qb).2.1 : Rat) *
          2 ^ (remCore nearest sa qa sb qb).2.2.2 := by
  unfold remCore
  simp only []
  rw [nat_zpow_shift sa qa (min qa qb) (by lia), nat_zpow_shift sb qb (min qa qb) (by lia),
    div_cancel_zpow]
  generalize sa * 2 ^ (qa - min qa qb).toNat = NA
  have hNB : 0 < sb * 2 ^ (qb - min qa qb).toNat := Nat.mul_pos hb (Nat.two_pow_pos _)
  generalize sb * 2 ^ (qb - min qa qb).toNat = NB at hNB ⊢
  generalize min qa qb = m
  rw [← roundDiv_fst _ _ _ _ hNB]
  have hround : (roundDiv (if nearest then .nearestEven else .towardZero) false NA NB).1 =
      if (nearest && (decide (NB < 2 * (NA % NB)) || (2 * (NA % NB) == NB && NA / NB % 2 == 1)))
      then NA / NB + 1 else NA / NB := by
    cases nearest <;> simp only [roundDiv, ite_true, ite_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true] <;> (repeat' split) <;> simp_all <;> lia
  rw [hround]
  refine ⟨rfl, ?_⟩
  have hdm := Nat.div_add_mod NA NB
  have hlt := Nat.mod_lt NA hNB
  generalize NA / NB = t at hdm ⊢
  generalize NA % NB = r at hdm hlt ⊢
  generalize (nearest && (decide (NB < 2 * r) || (2 * r == NB && t % 2 == 1))) = up
  cases up
  · simp only [Bool.false_eq_true, ite_false, Value.signRat]
    have h' : (NA : Rat) = (NB : Rat) * t + r := by exact_mod_cast hdm.symm
    grind
  · simp only [ite_true, Value.signRat]
    have h : NA + (NB - r) = (t + 1) * NB := by
      rw [Nat.add_mul, ← hdm]; lia
    have h' : (NA : Rat) + ((NB - r : Nat) : Rat) = ((t + 1 : Nat) : Rat) * NB := by exact_mod_cast h
    grind

theorem remCore_lt (nearest : Bool) (sa : Nat) (qa : Int) (sb : Nat) (qb : Int) (ha : sa < 2 ^ 64)
    (hb0 : 0 < sb) (hb : sb < 2 ^ 64) : (remCore nearest sa qa sb qb).2.1 < 2 ^ 65 := by
  unfold remCore
  simp only []
  have hNB : 0 < sb * 2 ^ (qb - min qa qb).toNat := Nat.mul_pos hb0 (Nat.two_pow_pos _)
  have hlt := Nat.mod_lt (sa * 2 ^ (qa - min qa qb).toNat) hNB
  have hle := Nat.mod_le (sa * 2 ^ (qa - min qa qb).toNat) (sb * 2 ^ (qb - min qa qb).toNat)
  by_cases hq : qb ≤ qa
  · have : (qb - min qa qb).toNat = 0 := by lia
    rw [this, Nat.pow_zero, Nat.mul_one] at hlt hle hNB ⊢
    split <;> lia
  · have : (qa - min qa qb).toNat = 0 := by lia
    rw [this, Nat.pow_zero, Nat.mul_one] at hlt hle ⊢
    split
    · rename_i hu
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hu
      lia
    · lia

theorem signRat_mul_assoc (a b : Bool) (R : Rat) (z : Rat) :
    Value.signRat a * (Value.signRat b * R * z) = Value.signRat (a != b) * R * z := by
  cases a <;> cases b <;> simp [Value.signRat] <;> grind

/-- The finite nonzero branch of `fprem`/`fprem1`. -/
@[inline] def premFinF (nOf : PartialN) (nearest : Bool) (a b : Bits fmt) : F80 × RemCodes :=
  let va := decode a
  let vb := decode b
  let D := expOf va - expOf vb
  if D < 64 then
    let c := remCore nearest va.sig va.qexp vb.sig vb.qexp
    let r := finK .nearestEven (va.sign != c.2.2.1) va.sign c.2.1 c.2.2.2
    let st : Status := { flags := r.2.flags, c1 := c.1 % 2 == 1 }
    (r.1, { status := st, c2 := false, c3c0 := some (c.1 / 2 % 2 == 1, c.1 / 4 % 2 == 1) })
  else
    let c := remCore false va.sig va.qexp vb.sig (vb.qexp + (D - nOf D))
    let r := finK .nearestEven (va.sign != c.2.2.1) va.sign c.2.1 c.2.2.2
    (r.1, { status := { flags := r.2.flags }, c2 := true, c3c0 := some (false, false) })

theorem premFinF_eq (nOf : PartialN) (nearest : Bool) (a b : Bits fmt) (hb : 0 < (decode b).sig) :
    premFinF nOf nearest a b = premFin nOf nearest a b := by
  have hsa := sig_lt a
  have hsb := sig_lt b
  unfold premFinF premFin magRat
  simp only []
  by_cases hD : expOf (decode a) - expOf (decode b) < 64
  · simp only [hD, ite_true]
    obtain ⟨hQ, hR⟩ := remCore_spec nearest (decode a).sig (decode a).qexp (decode b).sig (decode b).qexp hb
    rw [hQ, hR, signRat_mul_assoc,
      finK_eq _ _ _ _ _ (Nat.lt_trans (remCore_lt _ _ _ _ _ hsa hb hsb) (by decide))]
  · simp only [hD, ite_false]
    have hS : ((decode b).sig : Rat) * 2 ^ (decode b).qexp *
        2 ^ (expOf (decode a) - expOf (decode b) - (nOf (expOf (decode a) - expOf (decode b)) : Int)) =
        ((decode b).sig : Rat) * 2 ^ ((decode b).qexp + (expOf (decode a) - expOf (decode b) -
          (nOf (expOf (decode a) - expOf (decode b)) : Int))) := by
      rw [two_zpow_add, Rat.mul_assoc]
    have hdiv (A B S : Rat) : A / B / S = A / (B * S) := by grind
    have hmul (A Q B S : Rat) : A - Q * B * S = A - Q * (B * S) := by grind
    obtain ⟨hQ, hR⟩ := remCore_spec false (decode a).sig (decode a).qexp (decode b).sig
      ((decode b).qexp + (expOf (decode a) - expOf (decode b) -
        (nOf (expOf (decode a) - expOf (decode b)) : Int))) hb
    simp only [Bool.false_eq_true, ite_false] at hQ
    rw [hdiv, hS, hQ, hmul, hS, hR, signRat_mul_assoc,
      finK_eq _ _ _ _ _ (Nat.lt_trans (remCore_lt _ _ _ _ _ hsa hb hsb) (by decide))]

theorem propagate2_b {a b : Bits fmt} (h : propagate [a, b] = none) : (decode b).isNaN = false := by
  unfold propagate at h
  change b.isNaN = false
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp_all [List.filter]

theorem sig_pos (v : Value fmt) (hn : v.isNaN = false) (hi : v.isInf = false) (hz : v.isZero = false) :
    0 < v.sig := by
  cases v with
  | finite s be m =>
    simp only [Value.isZero, Value.cls] at hz
    show 0 < (if be = 0 then m else 2 ^ fmt.fracBits + m)
    by_cases hb : be = 0
    · by_cases hm : m = 0
      · simp [hb, hm] at hz
      · rw [ite_eq_left hb]; lia
    · rw [ite_eq_right hb]; exact Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_add_right _ _)
  | inf => simp [Value.isInf] at hi
  | nan => simp [Value.isNaN] at hn

theorem premOp_congr (fin1 fin2 : Bits fmt → Bits fmt → F80 × RemCodes)
    (h : ∀ a b, 0 < (decode b).sig → fin1 a b = fin2 a b) (ox oy : Operand) :
    premOp fin1 ox oy = premOp fin2 ox oy := by
  rcases ox with _ | ⟨a, da⟩ <;> rcases oy with _ | ⟨b, db⟩
  · rfl
  · rfl
  · rfl
  unfold premOp
  simp only []
  split
  · rfl
  rename_i hp
  split
  · rfl
  rename_i h1
  split
  · rfl
  rename_i h2
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h1 h2
  rw [h a b (sig_pos _ (propagate2_b hp) h2.1 h1.2)]

theorem premCase_congr (fin1 fin2 : Bits fmt → Bits fmt → F80 × RemCodes)
    (h : ∀ a b, 0 < (decode b).sig → fin1 a b = fin2 a b) (x y : F80) :
    premCase fin1 x y = premCase fin2 x y :=
  premOp_congr fin1 fin2 h (reg x) (reg y)

/-- The fast `fprem` with the partial-reduction choice `nOf`. -/
@[inline] def fpremNF (nOf : PartialN) (x y : F80) : F80 × RemCodes := premCase (premFinF nOf false) x y

/-- The fast `fprem1` with the partial-reduction choice `nOf`. -/
@[inline] def fprem1NF (nOf : PartialN) (x y : F80) : F80 × RemCodes := premCase (premFinF nOf true) x y

theorem fpremNF_eq_spec (nOf : PartialN) (x y : F80) : fpremNF nOf x y = fpremN nOf x y :=
  premCase_congr _ _ (fun a b hb => premFinF_eq nOf false a b hb) x y

theorem fprem1NF_eq_spec (nOf : PartialN) (x y : F80) : fprem1NF nOf x y = fprem1N nOf x y :=
  premCase_congr _ _ (fun a b hb => premFinF_eq nOf true a b hb) x y

/-- The fast `fxtract`. -/
@[inline] def fxtractF (x : F80) : (F80 × F80) × Status := fxtractCase fxtractFinF x

theorem fxtractF_eq_spec (x : F80) : fxtractF x = fxtract x := by
  unfold fxtractF fxtract
  rw [show fxtractFinF = fxtractFin from funext fxtractFinF_eq]

end Fast
end X87
end X86Float
