/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.FastPC

open IEEEFloat

@[expose] public section

/-!
# Fast x87 square root under precision control

At single and double the kernel `sqrtWP` starts as the extended-precision
`sqrtW`: the radicand `N = m · 2^63` or `m · 2^64` (by the parity of the
exponent), `t = ⌊√N⌋` with 64 bits and `R = N - t²` by `isqrt128`.  The
root at `p` bits is `tt = ⌊t / 2^s⌋` (`s = 64 - p`), and the
specification's choice (`sqrtChooseTie`, which compares `x` with the
square of the midpoint and breaks an exact tie) is read off the discarded
bits `rem = t mod 2^s` and `R`:

* exact iff `rem = 0` and `R = 0`;
* below the midpoint iff `rem < 2^(s-1)`;
* above it iff `rem > 2^(s-1)`, or `rem = 2^(s-1)` and `R ≠ 0`;
* otherwise an exact tie, which the core's `pick` breaks to even.

A root that rounds up to `2^p` (a carry into the next binade) is
declined.  The root is never tiny and never overflows.
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref RatPow

/-! ## The specification's choice on integers -/

/-- `sqrtChooseTie` for the value `N / D · 4^Q`, on integers. -/
def tieChoose (rm : RoundingMode) (N D : Nat) : Nat × Bool :=
  let m := Nat.sqrt (N / D)
  let exact := m * m * D = N
  let r := if exact then m else
    match rm with
    | .nearestEven =>
      if 4 * N < (2 * m + 1) * (2 * m + 1) * D then m
      else if (2 * m + 1) * (2 * m + 1) * D < 4 * N then m + 1
      else if m % 2 = 0 then m else m + 1
    | .nearestAway => if 4 * N < (2 * m + 1) * (2 * m + 1) * D then m else m + 1
    | .towardZero | .down => m
    | .up => m + 1
    | .odd => if m % 2 = 1 then m else m + 1
  (r, exact)

theorem sqrtChooseTie_nd (rm : RoundingMode) (x : Rat) (Q : Int) (N D : Nat) (hD : 0 < D)
    (hxv : x = (N : Rat) / D * (2 ^ Q * 2 ^ Q)) :
    sqrtChooseTie rm x Q = (((tieChoose rm N D).1 : Rat) * 2 ^ Q, (tieChoose rm N D).2) := by
  have hQ := two_zpow_pos Q
  have h2Q : (2 : Rat) ^ (2 * Q) = 2 ^ Q * 2 ^ Q := by
    rw [← two_zpow_add]; congr 1; lia
  have hP : (0 : Rat) < 2 ^ Q * 2 ^ Q := by
    have := Rat.mul_lt_mul_of_pos_right hQ hQ; grind
  have hx : x / 2 ^ (2 * Q) = (N : Rat) / D := by
    rw [hxv, h2Q, Rat.mul_div_cancel (by grind)]
  unfold sqrtChooseTie Spec.sqrtCandidates tieChoose
  simp only
  rw [hx, floor_natDiv _ _ hD, Int.toNat_natCast, hxv]
  generalize Nat.sqrt (N / D) = m
  have hD' : (0 : Rat) < D := by exact_mod_cast hD
  have hex : ((m : Rat) * 2 ^ Q * ((m : Rat) * 2 ^ Q) = (N : Rat) / D * (2 ^ Q * 2 ^ Q)) ↔
      m * m * D = N := by
    have e : (m : Rat) * 2 ^ Q * ((m : Rat) * 2 ^ Q) = ((m * m : Nat) : Rat) * (2 ^ Q * 2 ^ Q) := by
      rw [Rat.natCast_mul]; grind
    rw [e]
    constructor
    · intro h
      have h' : ((m * m : Nat) : Rat) = (N : Rat) / D := by
        have := congrArg (· / (2 ^ Q * 2 ^ Q)) h
        rwa [Rat.mul_div_cancel (by grind), Rat.mul_div_cancel (by grind)] at this
      have : ((m * m * D : Nat) : Rat) = (N : Rat) := by
        rw [Rat.natCast_mul, h', Rat.div_mul_cancel (by grind)]
      exact_mod_cast this
    · intro h
      have : ((m * m : Nat) : Rat) = (N : Rat) / D := by
        rw [← h, Rat.natCast_mul (m * m), Rat.mul_div_cancel (by grind)]
      rw [this]
  have e : ((m : Rat) * 2 ^ Q + ((m : Rat) + 1) * 2 ^ Q) / 2 *
      (((m : Rat) * 2 ^ Q + ((m : Rat) + 1) * 2 ^ Q) / 2) =
      (((2 * m + 1) * (2 * m + 1) : Nat) : Rat) / 4 * (2 ^ Q * 2 ^ Q) := by
    simp only [Rat.natCast_mul, Rat.natCast_add]
    grind
  have e1 : ((4 * N : Nat) : Rat) = 4 * (N : Rat) := by rw [Rat.natCast_mul]; rfl
  have hnear : ((N : Rat) / D * (2 ^ Q * 2 ^ Q) <
      ((m : Rat) * 2 ^ Q + ((m : Rat) + 1) * 2 ^ Q) / 2 *
        (((m : Rat) * 2 ^ Q + ((m : Rat) + 1) * 2 ^ Q) / 2)) ↔
      4 * N < (2 * m + 1) * (2 * m + 1) * D := by
    rw [e, Rat.mul_lt_mul_right hP, Rat.div_lt_iff hD']
    generalize (2 * m + 1) * (2 * m + 1) = c
    rw [← Rat.natCast_lt_natCast (a := 4 * N)]
    have e2 : ((c * D : Nat) : Rat) = (c : Rat) * (D : Rat) := Rat.natCast_mul _ _
    rw [e1, e2]
    grind
  have hfar : (((m : Rat) * 2 ^ Q + ((m : Rat) + 1) * 2 ^ Q) / 2 *
        (((m : Rat) * 2 ^ Q + ((m : Rat) + 1) * 2 ^ Q) / 2) <
      (N : Rat) / D * (2 ^ Q * 2 ^ Q)) ↔
      (2 * m + 1) * (2 * m + 1) * D < 4 * N := by
    rw [e, Rat.mul_lt_mul_right hP, Rat.lt_div_iff hD']
    generalize (2 * m + 1) * (2 * m + 1) = c
    rw [← Rat.natCast_lt_natCast (b := 4 * N)]
    have e2 : ((c * D : Nat) : Rat) = (c : Rat) * (D : Rat) := Rat.natCast_mul _ _
    rw [e1, e2]
    grind
  simp only [hex, hnear, hfar]
  cases rm <;> simp only <;> (repeat' split) <;> simp_all [Rat.natCast_add]

/-! ## The choice from the 64-bit root -/

theorem sq_lt_iff (N t M : Nat) (h1 : t * t ≤ N) (h2 : N < (t + 1) * (t + 1)) :
    N < M * M ↔ t < M := by
  constructor
  · intro h; false_or_by_contra; rename_i hc
    have := Nat.mul_self_le_mul_self (show M ≤ t by lia); lia
  · intro h
    have := Nat.mul_self_le_mul_self (show t + 1 ≤ M by lia); lia

theorem lt_sq_iff (N t M : Nat) (h1 : t * t ≤ N) (h2 : N < (t + 1) * (t + 1)) :
    M * M < N ↔ M < t ∨ (M = t ∧ t * t < N) := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy M t with hl | hl | hl
    · exact Or.inl hl
    · exact Or.inr ⟨hl, hl ▸ h⟩
    · have := Nat.mul_self_le_mul_self (show t + 1 ≤ M by lia); lia
  · rintro (h | ⟨rfl, h⟩)
    · have := Nat.mul_self_lt_mul_self h; lia
    · exact h

/-- The specification's comparisons at `N / 4^s`, by the discarded bits
`rem = t mod 2^s` of the root `t = ⌊√N⌋` and the remainder `R = N - t²`. -/
theorem tie_bits (N s t R tt rem : Nat) (hs : 1 ≤ s) (hsq : Nat.sqrt N = t) (hNR : N = t * t + R)
    (htt : tt = t / 2 ^ s) (hrem : rem = t % 2 ^ s) :
    Nat.sqrt (N / 2 ^ (2 * s)) = tt ∧ (tt * tt * 2 ^ (2 * s) = N ↔ rem = 0 ∧ R = 0) ∧
    (4 * N < (2 * tt + 1) * (2 * tt + 1) * 2 ^ (2 * s) ↔ rem < 2 ^ (s - 1)) ∧
    ((2 * tt + 1) * (2 * tt + 1) * 2 ^ (2 * s) < 4 * N ↔
      2 ^ (s - 1) < rem ∨ (rem = 2 ^ (s - 1) ∧ R ≠ 0)) := by
  have h1 : t * t ≤ N := by lia
  have h2 : N < (t + 1) * (t + 1) := by have := Nat.lt_succ_sqrt N; rw [hsq] at this; exact this
  generalize hP : 2 ^ s = P at htt hrem
  generalize hH : 2 ^ (s - 1) = H
  have hPH : P = 2 * H := by
    rw [← hP, ← hH, show s = (s - 1) + 1 by lia, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; lia
  have hPP : 2 ^ (2 * s) = P * P := by rw [← hP, ← Nat.pow_add]; congr 1; lia
  rw [hPP]
  have hP0 : 0 < P := by rw [← hP]; exact Nat.two_pow_pos _
  have ht : t = tt * P + rem := by have := Nat.div_add_mod t P; rw [htt, hrem]; grind
  have hremP : rem < P := by rw [hrem]; exact Nat.mod_lt _ hP0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hl : tt * tt * (P * P) ≤ N := by
      have := Nat.mul_self_le_mul_self (show tt * P ≤ t by lia)
      have e : tt * P * (tt * P) = tt * tt * (P * P) := by grind
      lia
    have hr : N < (tt + 1) * (tt + 1) * (P * P) := by
      have := Nat.mul_self_le_mul_self (show t + 1 ≤ (tt + 1) * P by grind)
      have e : (tt + 1) * P * ((tt + 1) * P) = (tt + 1) * (tt + 1) * (P * P) := by grind
      lia
    have hPP0 : 0 < P * P := Nat.mul_pos hP0 hP0
    have a1 : tt * tt ≤ N / (P * P) := (Nat.le_div_iff_mul_le hPP0).2 hl
    have a2 : N / (P * P) < (tt + 1) * (tt + 1) := (Nat.div_lt_iff_lt_mul hPP0).2 hr
    exact sqrt_of_inv (r := N / (P * P) - tt * tt) ⟨a1, a2, by lia⟩
  · have e : tt * tt * (P * P) = tt * P * (tt * P) := by grind
    rw [e]
    constructor
    · intro h
      have hle : t ≤ tt * P := by
        false_or_by_contra; rename_i hc
        have := Nat.mul_self_le_mul_self (show tt * P + 1 ≤ t by lia)
        have : tt * P * (tt * P) < (tt * P + 1) * (tt * P + 1) := Nat.mul_self_lt_mul_self (by lia)
        lia
      have hr0 : rem = 0 := by lia
      refine ⟨hr0, ?_⟩
      rw [hr0, Nat.add_zero] at ht
      rw [← ht] at h; lia
    · rintro ⟨hr0, hR0⟩
      rw [hr0, Nat.add_zero] at ht
      rw [← ht]; lia
  · have e : (2 * tt + 1) * (2 * tt + 1) * (P * P) = 4 * ((tt * P + H) * (tt * P + H)) := by
      rw [hPH]; grind
    rw [e, show (4 * N < 4 * ((tt * P + H) * (tt * P + H))) ↔ N < (tt * P + H) * (tt * P + H) by lia,
      sq_lt_iff N t _ h1 h2]
    lia
  · have e : (2 * tt + 1) * (2 * tt + 1) * (P * P) = 4 * ((tt * P + H) * (tt * P + H)) := by
      rw [hPH]; grind
    rw [e, show (4 * ((tt * P + H) * (tt * P + H)) < 4 * N) ↔ (tt * P + H) * (tt * P + H) < N by lia,
      lt_sq_iff N t _ h1 h2]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · left; lia
      · right; constructor
        · lia
        · lia
    · rintro (h | ⟨h, h'⟩)
      · left; lia
      · right; constructor
        · lia
        · lia

theorem tieChoose_range (rm : RoundingMode) (N D : Nat) :
    Nat.sqrt (N / D) ≤ (tieChoose rm N D).1 ∧ (tieChoose rm N D).1 ≤ Nat.sqrt (N / D) + 1 := by
  unfold tieChoose
  simp only
  split
  · lia
  · cases rm <;> simp only <;> (repeat' split) <;> lia

/-- `C1`: an inexact root is rounded up iff it is the upper candidate. -/
theorem tieChoose_up (rm : RoundingMode) (N D : Nat) (hD : 0 < D) :
    (tieChoose rm N D).1 ≠ Nat.sqrt (N / D) ↔
      N < (tieChoose rm N D).1 * (tieChoose rm N D).1 * D := by
  have hr := tieChoose_range rm N D
  generalize (tieChoose rm N D).1 = r at hr ⊢
  have h1 := Nat.sqrt_le (N / D)
  have h2 := Nat.lt_succ_sqrt (N / D)
  generalize Nat.sqrt (N / D) = q at hr h1 h2 ⊢
  rcases Nat.lt_or_ge q r with hl | hl
  · have : r = q + 1 := by lia
    subst this
    simp only [ne_eq, Nat.succ_ne_self, not_false_eq_true, true_iff]
    exact (Nat.div_lt_iff_lt_mul hD).1 h2
  · have : r = q := by lia
    subst this
    simp only [ne_eq, not_true_eq_false, false_iff, Nat.not_lt]
    exact (Nat.le_div_iff_mul_le hD).1 h1

/-! ## The kernel -/

/-- The square root of the positive normal `m · 2^(e - 16446)` rounded to
`pc.bits` bits (precision control single or double). -/
@[noinline] def sqrtWP (pc : Precision) (rm : RoundingMode) (e : Nat) (m : UInt64) :
    Option (F80 × Status) :=
  let N : U128 := if e % 2 == 1 then up63 m else ⟨m, 0⟩
  match isqrt128 N with
  | none => none
  | some (t, R) =>
    let p := pc.bits
    let s : UInt64 := (64 - p).toUInt64
    let tt := t >>> s
    let rem := t &&& ((1 <<< s) - 1)
    let half : UInt64 := 1 <<< (63 - p).toUInt64
    let rz := R.hi == 0 && R.lo == 0
    let z := rem == 0 && rz
    let mm := pick rm false tt (rem < half) (half < rem || (rem == half && !rz)) z
    if mm == (1 : UInt64) <<< p.toUInt64 then none else
    some (mk (hiWord false (Int.fdiv ((e : Int) - 16383) 2)) (mm <<< s),
      { flags := { precision := !z }, c1 := !z && mm != tt })

/-- The kernel's result, by the specification's integer choice. -/
theorem sqrtWP_some (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (e : Nat) (m : UInt64)
    (hm1 : 2 ^ 63 ≤ m.toNat) (r : F80 × Status) (h : sqrtWP pc rm e m = some r) :
    ∃ NU : Nat, NU = m.toNat * 2 ^ (if e % 2 = 1 then 63 else 64) ∧
      2 ^ (pc.bits - 1) ≤ (tieChoose rm NU (2 ^ (2 * (64 - pc.bits)))).1 ∧
      (tieChoose rm NU (2 ^ (2 * (64 - pc.bits)))).1 < 2 ^ pc.bits ∧
      r = (mk (hiWord false (Int.fdiv ((e : Int) - 16383) 2))
          ((tieChoose rm NU (2 ^ (2 * (64 - pc.bits)))).1 * 2 ^ (64 - pc.bits)).toUInt64,
        { flags := { precision := !(tieChoose rm NU (2 ^ (2 * (64 - pc.bits)))).2 },
          c1 := !(tieChoose rm NU (2 ^ (2 * (64 - pc.bits)))).2 &&
            decide ((tieChoose rm NU (2 ^ (2 * (64 - pc.bits)))).1 ≠
              Nat.sqrt (NU / 2 ^ (2 * (64 - pc.bits)))) }) := by
  have hp := pc_bits pc hpc
  unfold sqrtWP at h
  simp only at h
  split at h
  · simp at h
  rename_i t R hiq
  obtain ⟨hsq, ht1, hNR⟩ := isqrt128_spec _ _ _ hiq
  generalize hN : (if e % 2 == 1 then up63 m else (⟨m, 0⟩ : U128)) = NU at hsq hNR hiq
  have hNv : NU.toNat = m.toNat * 2 ^ (if e % 2 = 1 then 63 else 64) := by
    rw [← hN]
    by_cases ho : e % 2 = 1
    · simp [ho, up63_toNat]
    · have : (e % 2 == 1) = false := by simp; lia
      simp only [this, ho, ite_false, Bool.false_eq_true]
      rw [U128.toNat_mk]; simp
  refine ⟨NU.toNat, hNv, ?_⟩
  generalize hpb : pc.bits = p at hp h ⊢
  have hs : ((64 - p).toUInt64).toNat = 64 - p := toNat_toUInt64_of_lt (by lia)
  have htt : (t >>> (64 - p).toUInt64).toNat = t.toNat / 2 ^ (64 - p) := by
    rw [UInt64.toNat_shiftRight, hs, Nat.mod_eq_of_lt (by lia), Nat.shiftRight_eq_div_pow]
  have hrem : (t &&& ((1 <<< (64 - p).toUInt64) - 1)).toNat = t.toNat % 2 ^ (64 - p) :=
    U128.mask_toNat t (64 - p) (by lia)
  have hh : ((1 : UInt64) <<< (63 - p).toUInt64).toNat = 2 ^ (64 - p - 1) := by
    rw [two_pow_toUInt64 _ (by lia)]; congr 1; lia
  obtain ⟨hq, hex, hlt, hgt⟩ := tie_bits NU.toNat (64 - p) t.toNat R.toNat _ _ (by lia) hsq hNR htt
    hrem
  generalize t >>> (64 - p).toUInt64 = tt at htt h hq hex hlt hgt
  generalize (t &&& ((1 <<< (64 - p).toUInt64) - 1)) = rem at hrem h hex hlt hgt
  have hD : 0 < 2 ^ (64 - p) := Nat.two_pow_pos _
  have httlt : tt.toNat < 2 ^ p := by
    rw [htt, Nat.div_lt_iff_lt_mul hD, ← Nat.pow_add, show p + (64 - p) = 64 by lia]; exact t.toNat_lt
  have htt1 : tt.toNat + 1 < 2 ^ 64 := by
    have : 2 ^ p ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) (by lia); lia
  -- the kernel's pick is the specification's choice
  have hz := U128.isZero_eq R
  have hpick : (pick rm false tt (rem < 1 <<< (63 - p).toUInt64)
      (1 <<< (63 - p).toUInt64 < rem || (rem == 1 <<< (63 - p).toUInt64 && !(R.hi == 0 && R.lo == 0)))
      (rem == 0 && (R.hi == 0 && R.lo == 0))).toNat = (tieChoose rm NU.toNat (2 ^ (2 * (64 - p)))).1 := by
    have h1 : (tt + 1).toNat = tt.toNat + 1 := by
      rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; rw [Nat.mod_eq_of_lt htt1]
    have h2 : (tt % 2 = 0) = (tt.toNat % 2 = 0) := propext (by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod]; simp)
    have h3 : (tt % 2 = 1) = (tt.toNat % 2 = 1) := propext (by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod]; simp)
    have ha : (rem < 1 <<< (63 - p).toUInt64) = (rem.toNat < 2 ^ (64 - p - 1)) := by
      rw [UInt64.lt_iff_toNat_lt, hh]
    have hb : (1 <<< (63 - p).toUInt64 < rem) = (2 ^ (64 - p - 1) < rem.toNat) := by
      rw [UInt64.lt_iff_toNat_lt, hh]
    have hc : (rem == 1 <<< (63 - p).toUInt64) = decide (rem.toNat = 2 ^ (64 - p - 1)) := by
      rw [beq_toNat, hh]; rfl
    have hd : (rem == 0) = decide (rem.toNat = 0) := by rw [beq_zero]; rfl
    have hH : 1 ≤ 2 ^ (64 - p - 1) := Nat.one_le_two_pow
    unfold tieChoose pick
    simp only [hq, hex, hlt, hgt, ha, hb, hc, hd, hz]
    clear hex hlt hgt hq hrem htt hNR hsq hiq hN hNv
    generalize rem.toNat = x at *
    generalize R.toNat = y at *
    generalize 2 ^ (64 - p - 1) = H at *
    cases rm <;> simp only <;> (repeat' split) <;> simp_all <;> lia
  have hzz : (rem == 0 && (R.hi == 0 && R.lo == 0)) = (tieChoose rm NU.toNat (2 ^ (2 * (64 - p)))).2 := by
    unfold tieChoose
    rw [hz, beq_zero rem]
    simp only [hq, hex]
    by_cases h0 : rem.toNat = 0 <;> simp [h0]
  rw [hzz] at h hpick
  generalize pick rm false tt _ _ _ = mm at h hpick
  split at h
  · simp at h
  rename_i hne
  simp only [Option.some.injEq] at h
  subst h
  have hmm : mm.toNat ≠ 2 ^ p := by
    intro h'; apply hne; rw [beq_toNat, two_pow_toUInt64 _ (by lia), h']; simp
  have ht63 : 2 ^ 63 ≤ t.toNat := by
    have : 2 ^ 63 * 2 ^ 63 ≤ NU.toNat := by
      rw [hNv]; split
      · calc 2 ^ 63 * 2 ^ 63 ≤ m.toNat * 2 ^ 63 := Nat.mul_le_mul_right _ hm1
          _ = _ := rfl
      · calc 2 ^ 63 * 2 ^ 63 ≤ m.toNat * 2 ^ 64 := Nat.mul_le_mul hm1 (by decide)
          _ = _ := rfl
    rw [← hsq]; exact le_natSqrt this
  have htt0 : 2 ^ (p - 1) ≤ tt.toNat := by
    rw [htt]; apply (Nat.le_div_iff_mul_le hD).2
    rw [← Nat.pow_add, show p - 1 + (64 - p) = 63 by lia]; exact ht63
  have hr := tieChoose_range rm NU.toNat (2 ^ (2 * (64 - p)))
  rw [hq, ← hpick] at hr
  have hmlt : mm.toNat < 2 ^ p := by lia
  have hfit : mm.toNat * 2 ^ (64 - p) < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right hmlt hD
    rwa [← Nat.pow_add, show p + (64 - p) = 64 by lia] at this
  rw [← hpick, hq]
  refine ⟨by lia, hmlt, ?_⟩
  refine Prod.ext ?_ ?_
  · simp only
    congr 1
    apply UInt64.toNat_inj.1
    rw [shl_toNat _ _ (by lia) hfit, toNat_toUInt64_of_lt hfit]
  · simp only [Status.mk.injEq, true_and]
    congr 1

/-! ## Correctness -/

/-- A value with `p` significant bits in the normal range rounds to itself. -/
theorem pcRound_exact (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (mm : Nat) (E : Int)
    (h1 : 2 ^ (pc.bits - 1) ≤ mm) (h2 : mm < 2 ^ pc.bits) (hE1 : -16382 ≤ E) (hE2 : E ≤ 16383) :
    pcRoundBits pc rm ((mm : Rat) * 2 ^ (E - ((pc.bits - 1 : Nat) : Int))) =
      (encode (.finite false (E + 16383).toNat (mm * 2 ^ (64 - pc.bits) - 2 ^ 63) : Value fmt), {}) := by
  have hp := pc_bits pc hpc
  have hD : 0 < 2 ^ (64 - pc.bits) := Nat.two_pow_pos _
  have hR : roundDiv rm false (mm * 2 ^ (64 - pc.bits)) (2 ^ (64 - pc.bits)) = (mm, false) := by
    unfold roundDiv
    simp only [Nat.mul_mod_left, Nat.mul_div_cancel _ hD]
    cases rm <;> simp
  have h63 : 2 ^ (pc.bits - 1) * 2 ^ (64 - pc.bits) = 2 ^ 63 := by
    rw [← Nat.pow_add]; congr 1; lia
  have hw1 : 2 ^ 63 ≤ mm * 2 ^ (64 - pc.bits) := by rw [← h63]; exact Nat.mul_le_mul_right _ h1
  have hw2 : mm * 2 ^ (64 - pc.bits) < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right h2 hD
    rwa [← Nat.pow_add, show pc.bits + (64 - pc.bits) = 64 by lia] at this
  have hR3 := round_normalP pc hpc rm false (mm * 2 ^ (64 - pc.bits)) (E - 63) hw1 hw2 (by lia) (by lia)
    mm false hR h2
  have hq : (mm : Rat) * 2 ^ (E - ((pc.bits - 1 : Nat) : Int)) =
      Value.signRat false * (((mm * 2 ^ (64 - pc.bits) : Nat) : Rat) / ((1 : Nat) : Rat)) * 2 ^ (E - 63) := by
    have hc1 : (((mm * 2 ^ (64 - pc.bits) : Nat) : Rat) / ((1 : Nat) : Rat)) =
        ((mm * 2 ^ (64 - pc.bits) : Nat) : Rat) := by
      rw [Rat.div_def, show ((1 : Nat) : Rat)⁻¹ = 1 by decide +kernel, Rat.mul_one]
    rw [hc1, Rat.natCast_mul, ← two_zpow_natCast,
      show Value.signRat false = 1 by rfl, Rat.one_mul, Rat.mul_assoc, ← two_zpow_add]
    congr 2; lia
  unfold pcRoundBits
  rw [hq, ← Ref.round_eq _ _ _ _ _ _ Nat.one_pos, hR3]
  simp only [widenValue]
  have hfr : (mm - 2 ^ (pc.bits - 1)) * 2 ^ (64 - pc.bits) = mm * 2 ^ (64 - pc.bits) - 2 ^ 63 := by
    rw [Nat.sub_mul, h63]
  rw [hfr]
  congr 4; lia

theorem pcSqrtPos_ne (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (x : Rat) :
    pcSqrtPos pc rm x =
      ((pcRoundBits pc rm (sqrtChooseTie rm x (pc.fmt.quantumExp (Int.fdiv (floorLog2 x) 2))).1).1,
        { precision := !(sqrtChooseTie rm x (pc.fmt.quantumExp (Int.fdiv (floorLog2 x) 2))).2,
          underflow := !(sqrtChooseTie rm x (pc.fmt.quantumExp (Int.fdiv (floorLog2 x) 2))).2 &&
            decide ((sqrtChooseTie rm x (Int.fdiv (floorLog2 x) 2 - pc.fmt.fracBits)).1 <
              (2 : Rat) ^ pc.fmt.emin) }) := by
  cases pc <;> first | rfl | exact absurd rfl hpc

section
variable {a : Bits fmt} {e : Nat} {m : UInt64}

/-- **The square root of a positive normal operand under precision control.** -/
theorem sqrtWP_spec (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (ha : NormOp a false e m)
    (r : F80 × Status) (h : sqrtWP pc rm e m = some r) : r = sqrtPC pc rm (some (a, false)) := by
  have hp := pc_bits pc hpc
  obtain ⟨NU, hNU, hlo, hhi, hr⟩ := sqrtWP_some pc hpc rm e m ha.m1 r h
  subst hr
  have hm1 := ha.m1
  have hm2 := m.toNat_lt
  obtain ⟨E, hE⟩ : ∃ E, Int.fdiv ((e : Int) - 16383) 2 = E := ⟨_, rfl⟩
  have he1 := ha.e1
  have he2 := ha.e2
  have hElo : -8192 ≤ E := by rcases fdiv_cases e with h' | h' <;> rw [hE] at h' <;> lia
  have hEhi : E ≤ 8191 := by rcases fdiv_cases e with h' | h' <;> rw [hE] at h' <;> lia
  rw [hE]
  -- the operand's value
  have hx : (decode a).rat = (m.toNat : Rat) * 2 ^ ((e : Int) - 16446) := by
    rw [rat_eq, ha.sig, ha.qexp, ha.dec]; simp [Value.sign, Value.signRat]
  have hlog : floorLog2 (decode a).rat = (e : Int) - 16383 := by
    have := log2_eq m.toNat 1 ((e : Int) - 16446) (by lia) Nat.one_pos
    rw [hx, ← show ((m.toNat : Rat) / ((1 : Nat) : Rat)) = (m.toNat : Rat) by
      rw [Rat.div_def, show ((1 : Nat) : Rat)⁻¹ = 1 by decide +kernel, Rat.mul_one], ← this]
    rw [log2_c _ _ (by lia)]
    have : Nat.log2 m.toNat = 63 := by
      apply Nat.le_antisymm
      · exact Nat.lt_succ_iff.1 ((Nat.log2_lt (by lia)).2 hm2)
      · exact (Nat.le_log2 (by lia)).2 hm1
    rw [this]; lia
  -- the specification side
  unfold sqrtPC
  simp only [markDE_false]
  rw [sqrtBitsPC_ne pc hpc]
  have hden : x87Policy.denormalFlag fmt [a] = {} := by
    simp [Policy.denormalFlag, Spec.denormalFlag, ha.isSubnormal]
  have hB : sqrtBitsP pc rm a = pcSqrtPos pc rm (decode a).rat := by
    unfold sqrtBitsP
    rw [unpack1_keep _ _ a (Or.inl rfl), propagate_none1' ha.isNaN]
    have hz := ha.isZero
    rw [ha.dec] at hz
    simp only [ha.dec, hz, Bool.false_eq_true, ite_false]
    rw [← ha.dec, hden, Flags.or_empty]
    have hs : (decode a).sign = false := by rw [ha.dec]; rfl
    simp only [hs, Bool.false_eq_true, ite_false]
  rw [hB, pcSqrtPos_ne pc hpc, hlog, hE]
  generalize hpb : pc.bits = p at hp hlo hhi ⊢
  have hQ : pc.fmt.quantumExp E = E - ((p - 1 : Nat) : Int) := by
    unfold Format.quantumExp; rw [pc_emin, Int.max_eq_left (by lia), pc_fracBits, hpb]
  have hQ' : E - (pc.fmt.fracBits : Int) = E - ((p - 1 : Nat) : Int) := by rw [pc_fracBits, hpb]
  rw [hQ, hQ']
  have hD : 0 < 2 ^ (2 * (64 - p)) := Nat.two_pow_pos _
  have hxv : (decode a).rat = (NU : Rat) / ((2 ^ (2 * (64 - p)) : Nat) : Rat) *
      (2 ^ (E - ((p - 1 : Nat) : Int)) * 2 ^ (E - ((p - 1 : Nat) : Int))) := by
    obtain ⟨c, hc1, hc2⟩ : ∃ c : Nat, NU = m.toNat * 2 ^ c ∧
        (e : Int) - 16446 = (c : Int) + 2 * (E - 63) :=
      ⟨if e % 2 = 1 then 63 else 64, hNU, by
        rcases fdiv_cases e with h' | h' <;> rw [hE] at h' <;> simp [h'.1] <;> lia⟩
    rw [hx, hc1, Rat.natCast_mul, ← two_zpow_natCast, ← two_zpow_natCast, ← two_zpow_add, Rat.div_def,
      ← Rat.zpow_neg, Rat.mul_assoc, Rat.mul_assoc, ← two_zpow_add, ← two_zpow_add]
    congr 2; lia
  rw [sqrtChooseTie_nd rm _ _ _ _ hD hxv]
  generalize hT : tieChoose rm NU (2 ^ (2 * (64 - p))) = T at hlo hhi ⊢
  obtain ⟨mm, ex⟩ := T
  simp only at hlo hhi ⊢
  have hpc' : pc.bits = p := hpb
  rw [← hpc'] at hlo hhi
  rw [show ((p - 1 : Nat) : Int) = ((pc.bits - 1 : Nat) : Int) by rw [hpc'],
    pcRound_exact pc hpc rm mm E hlo hhi (by lia) (by lia)]
  rw [hpc'] at hlo hhi ⊢
  have hDs : 0 < 2 ^ (64 - p) := Nat.two_pow_pos _
  have h63 : 2 ^ (p - 1) * 2 ^ (64 - p) = 2 ^ 63 := by rw [← Nat.pow_add]; congr 1; lia
  have hw1 : 2 ^ 63 ≤ mm * 2 ^ (64 - p) := by rw [← h63]; exact Nat.mul_le_mul_right _ hlo
  have hw2 : mm * 2 ^ (64 - p) < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right hhi hDs
    rwa [← Nat.pow_add, show p + (64 - p) = 64 by lia] at this
  have hvalid : (Value.finite false (E + 16383).toNat (mm * 2 ^ (64 - p) - 2 ^ 63) : Value fmt).Valid := by
    show _ < fmt.maxBExp ∧ _ < 2 ^ fmt.fracBits
    rw [maxBExp_eq, fracBits_eq]; constructor <;> lia
  simp only [decode_encode hvalid]
  have hv : (Value.finite false (E + 16383).toNat (mm * 2 ^ (64 - p) - 2 ^ 63) : Value fmt).rat =
      (mm : Rat) * 2 ^ (E - ((p - 1 : Nat) : Int)) := by
    rw [rat_eq, vsig false _ _ (by lia) hw1, vqexp false _ _ (by lia)]
    simp only [Value.sign, Value.signRat, Bool.false_eq_true, ite_false, Rat.one_mul]
    rw [Rat.natCast_mul, ← two_zpow_natCast, Rat.mul_assoc, ← two_zpow_add]
    congr 2; lia
  have htiny : decide ((mm : Rat) * 2 ^ (E - ((p - 1 : Nat) : Int)) < 2 ^ pc.fmt.emin) = false := by
    rw [pc_emin]
    simp only [decide_eq_false_iff_not, Rat.not_lt]
    have h1 : (1 : Rat) ≤ (mm : Rat) := by
      have : 1 ≤ mm := Nat.le_trans Nat.one_le_two_pow hlo
      exact_mod_cast this
    have h2 : (2 : Rat) ^ (-16382 : Int) ≤ 2 ^ (E - ((p - 1 : Nat) : Int)) := two_zpow_le (by lia)
    have h3 := two_zpow_pos (E - ((p - 1 : Nat) : Int))
    calc (2 : Rat) ^ (-16382 : Int) ≤ 2 ^ (E - ((p - 1 : Nat) : Int)) := h2
      _ = 1 * 2 ^ (E - ((p - 1 : Nat) : Int)) := (Rat.one_mul _).symm
      _ ≤ (mm : Rat) * 2 ^ (E - ((p - 1 : Nat) : Int)) := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt h3)
  rw [htiny, hv, hxv]
  have hup := tieChoose_up rm NU (2 ^ (2 * (64 - p))) hD
  rw [hT] at hup
  simp only at hup
  have hcmp : ((NU : Rat) / ((2 ^ (2 * (64 - p)) : Nat) : Rat) *
      (2 ^ (E - ((p - 1 : Nat) : Int)) * 2 ^ (E - ((p - 1 : Nat) : Int))) <
      (mm : Rat) * 2 ^ (E - ((p - 1 : Nat) : Int)) * ((mm : Rat) * 2 ^ (E - ((p - 1 : Nat) : Int)))) ↔
      NU < mm * mm * 2 ^ (2 * (64 - p)) := by
    have hQ0 := two_zpow_pos (E - ((p - 1 : Nat) : Int))
    have hP : (0 : Rat) < 2 ^ (E - ((p - 1 : Nat) : Int)) * 2 ^ (E - ((p - 1 : Nat) : Int)) := by
      have := Rat.mul_lt_mul_of_pos_right hQ0 hQ0; grind
    have e : (mm : Rat) * 2 ^ (E - ((p - 1 : Nat) : Int)) * ((mm : Rat) * 2 ^ (E - ((p - 1 : Nat) : Int))) =
        ((mm * mm : Nat) : Rat) * (2 ^ (E - ((p - 1 : Nat) : Int)) * 2 ^ (E - ((p - 1 : Nat) : Int))) := by
      rw [Rat.natCast_mul]; grind
    have hD' : (0 : Rat) < ((2 ^ (2 * (64 - p)) : Nat) : Rat) := by exact_mod_cast hD
    rw [e, Rat.mul_lt_mul_right hP, Rat.div_lt_iff hD', ← Rat.natCast_mul, Rat.natCast_lt_natCast]
  simp only [hcmp, ← hup]
  refine Prod.ext ?_ ?_
  · simp only
    rw [mk_hiWord false E _ (by lia) (by lia) hw1 hw2]
  · simp only [Bool.and_false]


theorem sqrtPC_mark (pc : Precision) (rm : RoundingMode) (a : Bits fmt) (d : Bool) (ha : a.isNaN = false) :
    X87.sqrtPC pc rm (some (a, d)) = markR d (X87.sqrtPC pc rm (some (a, false))) := by
  unfold X87.sqrtPC markR
  have hn : [a].any Bits.isNaN = false := by simp [ha]
  simp only [markDE_eq _ _ hn]
  cases d
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, markF_precision]

/-- The square root of a negative normal or pseudo-denormal is the
indefinite with invalid. -/
theorem sqrtPC_neg (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (ha : NormOp a true e m) :
    X87.sqrtPC pc rm (some (a, false)) = unsupportedResult := by
  unfold X87.sqrtPC
  simp only [markDE_false]
  rw [sqrtBitsPC_ne pc hpc]
  unfold sqrtBitsP
  rw [unpack1_keep _ _ a (Or.inl rfl), propagate_none1' ha.isNaN]
  have hz := ha.isZero
  rw [ha.dec] at hz
  simp only [ha.dec, hz, Bool.false_eq_true, ite_false, Value.sign, ite_true]
  rfl

end

/-- The square root of a normal or pseudo-denormal register at single or
double (the indefinite for a negative one), else `slow`. -/
@[inline] def oneWP (pc : Precision) (rm : RoundingMode) (x : F80) (slow : Unit → F80 × Status) :
    F80 × Status :=
  match markW x with
  | some (false, e, m, d) =>
    match sqrtWP pc rm e m with
    | some r => markR d r
    | none => slow ()
  | some (true, _, _, d) => markR d unsupportedResult
  | _ => slow ()

theorem oneWP_eq (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (x : F80)
    (slow : Unit → F80 × Status) (h : slow () = X87.sqrtPC pc rm (reg x)) :
    oneWP pc rm x slow = slow () := by
  unfold oneWP
  split
  · rename_i e m d hx
    split
    · rename_i r hr
      rw [h]
      obtain ⟨a, ra, na⟩ := markW_spec x hx
      rw [ra, sqrtPC_mark pc rm a d na.isNaN, sqrtWP_spec pc hpc rm na r hr]
    · rfl
  · rename_i e m d hx
    rw [h]
    obtain ⟨a, ra, na⟩ := markW_spec x hx
    rw [ra, sqrtPC_mark pc rm a d na.isNaN, sqrtPC_neg pc hpc rm na]
  · rfl

/-- The square root under precision control by the specification: the
fallback of the fast path at single and double. -/
@[noinline] def sqrtRefP (pc : Precision) (rm : RoundingMode) (x : Operand) : F80 × Status :=
  X87.sqrtPC pc rm x

/-- The square root of an operand at single or double. -/
@[inline] def sqrtBP (pc : Precision) (rm : RoundingMode) (x : Operand) : F80 × Status :=
  match x with
  | some (a, false) => oneWP pc rm (ofCanon a) (fun _ => sqrtRefP pc rm x)
  | _ => sqrtRefP pc rm x

theorem sqrtBP_eq (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (x : Operand) :
    sqrtBP pc rm x = X87.sqrtPC pc rm x := by
  unfold sqrtBP
  split
  · rw [oneWP_eq pc hpc _ _ _ (by rw [reg_ofCanon]; rfl)]; rfl
  · rfl

/-- `fsqrt` of an operand under precision control: at extended the
extended-precision fast path. -/
def sqrtPC (pc : Precision) (rm : RoundingMode) (x : Operand) : F80 × Status :=
  match pc with
  | .extended => Fast.sqrt rm x
  | .single => sqrtBP .single rm x
  | .double => sqrtBP .double rm x

theorem sqrtPC_eq (pc : Precision) (rm : RoundingMode) (x : Operand) :
    sqrtPC pc rm x = X87.sqrtPC pc rm x := by
  cases pc
  · exact sqrtBP_eq _ (by decide) rm x
  · exact sqrtBP_eq _ (by decide) rm x
  · rw [X87.sqrtPC_extended]; exact Fast.sqrt_eq rm x

/-- `fsqrt` of a register at single or double. -/
@[inline] def fsqrtP (pc : Precision) (rm : RoundingMode) (x : F80) : F80 × Status :=
  oneWP pc rm x (fun _ => sqrtRefP pc rm (reg x))

/-- `fsqrt` under precision control. -/
def fsqrtPC (pc : Precision) (rm : RoundingMode) (x : F80) : F80 × Status :=
  match pc with
  | .extended => Fast.fsqrt rm x
  | .single => fsqrtP .single rm x
  | .double => fsqrtP .double rm x

theorem fsqrtP_eq (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (x : F80) :
    fsqrtP pc rm x = X87.fsqrtPC pc rm x := by
  unfold fsqrtP
  rw [oneWP_eq pc hpc _ _ _ rfl]; rfl

theorem fsqrtPC_eq (pc : Precision) (rm : RoundingMode) (x : F80) :
    fsqrtPC pc rm x = X87.fsqrtPC pc rm x := by
  cases pc
  · exact fsqrtP_eq _ (by decide) rm x
  · exact fsqrtP_eq _ (by decide) rm x
  · rw [X87.fsqrtPC_extended]; exact Fast.fsqrt_eq rm x


/-! ## The operations on encodings

The encoding forms (`addBitsPC` … `sqrtBitsPC`) are the instructions on
two unmarked registers, with the `J` bit dropped from the result. -/

def addBitsPC (pc : Precision) (rm : RoundingMode) (a b : Bits fmt) : Bits fmt × Flags :=
  let r := Fast.arithPC .add pc rm (some (a, false)) (some (b, false)); (r.1.dropJ, r.2.flags)
def subBitsPC (pc : Precision) (rm : RoundingMode) (a b : Bits fmt) : Bits fmt × Flags :=
  let r := Fast.arithPC .sub pc rm (some (a, false)) (some (b, false)); (r.1.dropJ, r.2.flags)
def mulBitsPC (pc : Precision) (rm : RoundingMode) (a b : Bits fmt) : Bits fmt × Flags :=
  let r := Fast.arithPC .mul pc rm (some (a, false)) (some (b, false)); (r.1.dropJ, r.2.flags)
def divBitsPC (pc : Precision) (rm : RoundingMode) (a b : Bits fmt) : Bits fmt × Flags :=
  let r := Fast.arithPC .div pc rm (some (a, false)) (some (b, false)); (r.1.dropJ, r.2.flags)
def sqrtBitsPC (pc : Precision) (rm : RoundingMode) (a : Bits fmt) : Bits fmt × Flags :=
  let r := Fast.sqrtPC pc rm (some (a, false)); (r.1.dropJ, r.2.flags)

theorem arith2_bits (f : Bits fmt → Bits fmt → Bits fmt × Flags) (ex : Rat → Rat → Rat) (a b : Bits fmt) :
    ((arith2 f ex (some (a, false)) (some (b, false))).1.dropJ,
      (arith2 f ex (some (a, false)) (some (b, false))).2.flags) = f a b := by
  unfold arith2
  simp only
  rw [show ofCanon (f a b).1 = XBits.ofCanon (f a b).1 from rfl, XBits.ofCanon_dropJ, Bool.or_false,
    markDE_false]

theorem addBitsPC_eq (pc : Precision) (rm : RoundingMode) (a b : Bits fmt) :
    addBitsPC pc rm a b = X87.addBitsPC pc rm a b := by
  unfold addBitsPC; rw [arithPC_eq]; exact arith2_bits _ _ a b
theorem subBitsPC_eq (pc : Precision) (rm : RoundingMode) (a b : Bits fmt) :
    subBitsPC pc rm a b = X87.subBitsPC pc rm a b := by
  unfold subBitsPC; rw [arithPC_eq]; exact arith2_bits _ _ a b
theorem mulBitsPC_eq (pc : Precision) (rm : RoundingMode) (a b : Bits fmt) :
    mulBitsPC pc rm a b = X87.mulBitsPC pc rm a b := by
  unfold mulBitsPC; rw [arithPC_eq]; exact arith2_bits _ _ a b
theorem divBitsPC_eq (pc : Precision) (rm : RoundingMode) (a b : Bits fmt) :
    divBitsPC pc rm a b = X87.divBitsPC pc rm a b := by
  unfold divBitsPC; rw [arithPC_eq]; exact arith2_bits _ _ a b
theorem sqrtBitsPC_eq (pc : Precision) (rm : RoundingMode) (a : Bits fmt) :
    sqrtBitsPC pc rm a = X87.sqrtBitsPC pc rm a := by
  unfold sqrtBitsPC; rw [sqrtPC_eq]
  unfold X87.sqrtPC
  simp only [markDE_false]
  rw [show ofCanon (X87.sqrtBitsPC pc rm a).1 = XBits.ofCanon (X87.sqrtBitsPC pc rm a).1 from rfl,
    XBits.ofCanon_dropJ]

end Fast
end X87
end X86Float
