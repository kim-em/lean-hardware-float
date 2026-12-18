/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Div
public import IEEEFloat.Fast.Sqrt

open IEEEFloat

@[expose] public section

/-!
# Fast x87 square root

A positive normal operand `m · 2^(e - 16446)` is `N · 4^Q` with
`N = m · 2^63` or `m · 2^64` (by the parity of `e`), `N ∈ [2^126, 2^128)`
and `Q` the quantum of the root, whose integer square root `t = ⌊√N⌋` then
has exactly 64 bits.  `t` is estimated from the 32-bit root of the upper
word (the core's digit loop `sqrtLoop`) and one Newton step (one 64-bit
division), corrected by up to four unit steps, and **checked**:
`t² ≤ N < (t + 1)²` in 128-bit arithmetic determines `⌊√N⌋`; otherwise the
operation takes its reference.  The rounding is chosen by direction from
the remainder `R = N - t²` as the reference `sqrtChoose` does: exact iff
`R = 0`, the nearest root is `t` iff `R ≤ t`.  A root of all ones that
would round up is declined.  The root is never tiny, and never overflows.
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref

/-! ## The integer square root of a 128-bit word -/

/-- `t²` against `N`, then `(t + 1)²` against `N`: one correction step. -/
@[inline] def sqrtFix (N : U128) : Nat → UInt64 → UInt64
  | 0, t => t
  | k + 1, t =>
    if !U128.ble (U128.mul64 t t) N then sqrtFix N k (t - 1)
    else if t != 0xFFFFFFFFFFFFFFFF && U128.ble (U128.mul64 (t + 1) (t + 1)) N then sqrtFix N k (t + 1)
    else t

/-- An estimate of `⌊√N⌋` for `N ≥ 2^126`: the root of the upper word, one
Newton step, four corrections.  Only the check in `isqrt128` is relied on. -/
@[inline] def isqrtEst (N : U128) : UInt64 :=
  let sr := sqrtLoop N.hi 0 32 0 0
  let s := sr.1
  let t := (s <<< 32) + ((sr.2 <<< 31) + (N.lo >>> 33)) / s
  sqrtFix N 4 t

/-- `⌊√N⌋` (below `2^64 - 1`) and `N - ⌊√N⌋²`, checked. -/
@[inline] def isqrt128 (N : U128) : Option (UInt64 × U128) :=
  let t := isqrtEst N
  let sq := U128.mul64 t t
  if t != 0xFFFFFFFFFFFFFFFF && U128.ble sq N && !U128.ble (U128.mul64 (t + 1) (t + 1)) N then
    some (t, U128.sub N sq)
  else none

theorem isqrt128_spec (N : U128) (t : UInt64) (R : U128) (h : isqrt128 N = some (t, R)) :
    Nat.sqrt N.toNat = t.toNat ∧ t.toNat + 1 < 2 ^ 64 ∧ N.toNat = t.toNat * t.toNat + R.toNat := by
  unfold isqrt128 at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨hmax, hle⟩, hlt⟩ := hc
    generalize isqrtEst N = t at hmax hle hlt ⊢
    have hmax' : t.toNat ≠ 2 ^ 64 - 1 := fun h' => hmax (UInt64.toNat_inj.1 (by rw [h']; rfl))
    have ht := t.toNat_lt
    have ht1 : (t + 1).toNat = t.toNat + 1 := by
      rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; rw [Nat.mod_eq_of_lt (by lia)]
    rw [U128.ble_eq, U128.mul64_toNat] at hle
    rw [U128.ble_eq, U128.mul64_toNat, ht1] at hlt
    simp only [decide_eq_true_eq] at hle
    simp only [decide_eq_false_iff_not, Nat.not_le] at hlt
    have hsub := U128.sub_toNat N (U128.mul64 t t) (by rw [U128.mul64_toNat]; exact hle)
    rw [U128.mul64_toNat] at hsub
    refine ⟨sqrt_of_inv (r := N.toNat - t.toNat * t.toNat) ⟨hle, hlt, by lia⟩, by lia, by lia⟩
  · simp at h

/-! ## The kernel -/

/-- The rounded root from `t = ⌊√N⌋` and `R = N - t²`: the reference's choice
by direction (`sqrtChoose`). -/
@[inline] def sqrtPickR (rm : RoundingMode) (t : UInt64) (R : U128) : UInt64 :=
  if R.hi == 0 && R.lo == 0 then t else
  match rm with
  | .nearestEven | .nearestAway => if U128.ble R ⟨0, t⟩ then t else t + 1
  | .towardZero | .down => t
  | .up => t + 1
  | .odd => if t % 2 = 1 then t else t + 1

/-- The square root of the positive normal `m · 2^(e - 16446)`. -/
@[noinline] def sqrtW (rm : RoundingMode) (e : Nat) (m : UInt64) : Option (Ext × Status) :=
  let N : U128 := if e % 2 == 1 then up63 m else ⟨m, 0⟩
  match isqrt128 N with
  | none => none
  | some (t, R) =>
    let r := sqrtPickR rm t R
    let ex := R.hi == 0 && R.lo == 0
    some ((⟨r, hiWord false (Int.fdiv ((e : Int) - 16383) 2)⟩ : Ext),
      { flags := { precision := !ex }, c1 := !ex && r != t })

/-! ## Correctness -/

theorem propagate_none1 {a : Bits fmt} (h : x87Policy.nan.nan1 a = none) : a.isNaN = false := by
  change propagate [a] = none at h
  unfold propagate at h
  cases ha : a.isNaN <;> simp_all [List.filter]

theorem propagate_none1' {a : Bits fmt} (ha : a.isNaN = false) : x87Policy.nan.nan1 a = none := by
  show propagate [a] = none
  unfold propagate
  simp [List.filter, ha]

/-- The reference's root choice, from `t = ⌊√N⌋` and `R = N - t²`. -/
private theorem sqrtPickR_eq (rm : RoundingMode) (t : UInt64) (R : U128) (N : Nat)
    (hN : N = t.toNat * t.toNat + R.toNat) (ht : t.toNat + 1 < 2 ^ 64) :
    (sqrtPickR rm t R).toNat =
      (if t.toNat * t.toNat = N then t.toNat else
        match rm with
        | .nearestEven | .nearestAway =>
          if 4 * N < (2 * t.toNat + 1) * (2 * t.toNat + 1) then t.toNat else t.toNat + 1
        | .towardZero | .down => t.toNat
        | .up => t.toNat + 1
        | .odd => if t.toNat % 2 = 1 then t.toNat else t.toNat + 1) := by
  subst hN
  have h1 : (t + 1).toNat = t.toNat + 1 := by
    rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; rw [Nat.mod_eq_of_lt ht]
  have hz := U128.isZero_eq R
  have hsq : (2 * t.toNat + 1) * (2 * t.toNat + 1) = 4 * (t.toNat * t.toNat) + 4 * t.toNat + 1 := by
    grind
  have hle : (4 * (t.toNat * t.toNat + R.toNat) < (2 * t.toNat + 1) * (2 * t.toNat + 1)) ↔
      R.toNat ≤ t.toNat := by rw [hsq]; lia
  have hble : U128.ble R ⟨0, t⟩ = decide (R.toNat ≤ t.toNat) := by
    rw [U128.ble_eq]; exact decide_eq_decide.2 (by simp [U128.toNat])
  have hodd : (t % 2 = 1) ↔ t.toNat % 2 = 1 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod]; simp
  unfold sqrtPickR
  by_cases h0 : R.toNat = 0
  · have : (R.hi == 0 && R.lo == 0) = true := by rw [hz]; simp [h0]
    rw [ite_eq_left this, ite_eq_left (by rw [h0]; lia)]
  · have : (R.hi == 0 && R.lo == 0) = false := by rw [hz]; simp [h0]
    simp only [this, Bool.false_eq_true, ite_false]
    rw [ite_eq_right (show ¬ (t.toNat * t.toNat = t.toNat * t.toNat + R.toNat) by lia)]
    have hodd' : (t % 2 = 1) = (t.toNat % 2 = 1) := propext hodd
    by_cases hRt : R.toNat ≤ t.toNat <;> by_cases ho : t.toNat % 2 = 1 <;> cases rm <;>
      simp [hble, h1, hle, hRt, hodd', ho]

/-- The reference's choice for the radicand `N` itself, from `t = ⌊√N⌋` and
`R = N - t²`. -/
private theorem sqrtChoose_pick (rm : RoundingMode) (t : UInt64) (R : U128) (N : Nat)
    (hN : N = t.toNat * t.toNat + R.toNat) (ht : t.toNat + 1 < 2 ^ 64) (hs : Nat.sqrt N = t.toNat) :
    sqrtChoose rm N 0 0 = ((sqrtPickR rm t R).toNat, decide (R.toNat = 0)) := by
  have hp := sqrtPickR_eq rm t R N hN ht
  unfold sqrtChoose
  simp only [show (0 : Int) - 2 * 0 = 0 by rfl, scale_eq, Int.neg_zero, Int.toNat_zero, Nat.pow_zero,
    Nat.mul_one, Nat.div_one, hs]
  refine Prod.ext ?_ ?_
  · rw [hp]; cases rm <;> simp
  · simp only; rw [decide_eq_decide]; lia

theorem fdiv_cases (e : Nat) :
    (e % 2 = 1 ∧ 2 * Int.fdiv ((e : Int) - 16383) 2 = (e : Int) - 16383) ∨
    (e % 2 = 0 ∧ 2 * Int.fdiv ((e : Int) - 16383) 2 = (e : Int) - 16384) := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  lia

section
variable {a : Bits fmt} {e : Nat} {m : UInt64}

/-- **The square root of a positive normal operand.** -/
theorem sqrtW_spec (rm : RoundingMode) (ha : NormOp a false e m) (r : Ext × Status)
    (h : sqrtW rm e m = some r) : r = Ext.lift (sqrt rm (some (a, false))) := by
  unfold sqrtW at h
  simp only at h
  split at h
  · simp at h
  rename_i t R hiq
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨hsq, ht1, hNR⟩ := isqrt128_spec _ _ _ hiq
  generalize hN : (if e % 2 == 1 then up63 m else (⟨m, 0⟩ : U128)) = NU at hsq hNR hiq
  have hm1 := ha.m1
  have hm2 := m.toNat_lt
  -- the root's exponent and the radicand
  obtain ⟨E, hE⟩ : ∃ E, Int.fdiv ((e : Int) - 16383) 2 = E := ⟨_, rfl⟩
  have he1 := ha.e1
  have he2 := ha.e2
  have hEr : ((e : Int) - 16446) - 2 * (E - 63) = if e % 2 = 1 then 63 else 64 := by
    rcases fdiv_cases e with h' | h' <;> rw [hE] at h' <;> simp [h'.1] <;> lia
  have hNv : NU.toNat = m.toNat * 2 ^ (if e % 2 = 1 then 63 else 64) := by
    rw [← hN]
    by_cases ho : e % 2 = 1
    · simp [ho, up63_toNat]
    · have : (e % 2 == 1) = false := by simp; lia
      simp only [this, ho, ite_false, Bool.false_eq_true]
      rw [U128.toNat_mk]; simp
  have hElo : -8192 ≤ E := by rcases fdiv_cases e with h' | h' <;> rw [hE] at h' <;> lia
  have hEhi : E ≤ 8191 := by rcases fdiv_cases e with h' | h' <;> rw [hE] at h' <;> lia
  -- the specification side
  unfold sqrt
  simp only [markDE_false]
  rw [← Ref.sqrt_eq_spec _ _ _ (fun _ h => propagate_none1 h)]
  unfold Ref.sqrt
  rw [unpack1_keep _ _ a (Or.inl rfl), propagate_none1' ha.isNaN]
  have hz := ha.isZero
  rw [ha.dec] at hz
  simp only [ha.dec, hz, Bool.false_eq_true, ite_false]
  simp only [Value.sign, Bool.false_eq_true, ite_false, ha.sig', ha.qexp']
  have hlog : log2 m.toNat 1 ((e : Int) - 16446) = (e : Int) - 16383 := by
    rw [log2_c _ _ (by lia)]
    have : Nat.log2 m.toNat = 63 := by
      apply Nat.le_antisymm
      · exact Nat.lt_succ_iff.1 ((Nat.log2_lt (by lia)).2 hm2)
      · exact (Nat.le_log2 (by lia)).2 hm1
    rw [this]; lia
  rw [sqrtPosP_of_normal _ _ _ _ _ (by lia) (by rw [hlog, hE, emin_eq]; lia)]
  have hden : x87Policy.denormalFlag fmt [a] = {} := by
    simp [Policy.denormalFlag, Spec.denormalFlag, ha.isSubnormal]
  rw [hden, Flags.or_empty]
  unfold Ref.sqrtPos
  simp only [hlog, hE]
  have hQ : fmt.quantumExp E = E - 63 := by
    unfold Format.quantumExp; rw [emin_eq, Int.max_eq_left (by lia)]; rfl
  rw [hQ]
  have hu : decide (E - (fmt.fracBits : Int) < fmt.emin) = false := by
    rw [fracBits_eq, emin_eq]; simp; lia
  simp only [hu, Bool.and_false, Bool.false_and]
  have hsc : sqrtChoose rm m.toNat ((e : Int) - 16446) (E - 63) = sqrtChoose rm NU.toNat 0 0 := by
    unfold sqrtChoose
    rw [hEr, scale_eq, scale_eq]
    have hNt : m.toNat * 2 ^ (if e % 2 = 1 then (63 : Int) else 64).toNat = NU.toNat := by
      rw [hNv]; split <;> rfl
    simp only [show (-(if e % 2 = 1 then (63 : Int) else 64)).toNat = 0 by split <;> rfl,
      show (0 : Int) - 2 * 0 = 0 by rfl, Int.neg_zero, Int.toNat_zero, Nat.pow_zero, Nat.mul_one, hNt]
  rw [hsc, sqrtChoose_pick rm t R NU.toNat hNR ht1 hsq]
  have hpick := sqrtPickR_eq rm t R NU.toNat hNR ht1
  -- the rounded root, exact at quantum `2^(E - 63)`
  have hr1 : t.toNat ≤ (sqrtPickR rm t R).toNat ∧ (sqrtPickR rm t R).toNat ≤ t.toNat + 1 := by
    rw [hpick]; split
    · lia
    · cases rm <;> simp only <;> (try split) <;> lia
  have ht63 : 2 ^ 63 ≤ t.toNat := by
    have : 2 ^ 63 * 2 ^ 63 ≤ NU.toNat := by
      rw [hNv]; split
      · calc 2 ^ 63 * 2 ^ 63 ≤ m.toNat * 2 ^ 63 := Nat.mul_le_mul_right _ hm1
          _ = _ := rfl
      · calc 2 ^ 63 * 2 ^ 63 ≤ m.toNat * 2 ^ 64 := Nat.mul_le_mul hm1 (by decide)
          _ = _ := rfl
    rw [← hsq]; exact le_natSqrt this
  generalize hRP : sqrtPickR rm t R = rP at hpick hr1
  have hrb : Ref.roundBits fmt rm false rP.toNat 1 (E - 63) =
      (encode (.finite false ((63 : Int) + (E - 63) + 16383).toNat (rP.toNat - 2 ^ 63)), {}) := by
    have hl : Nat.log2 rP.toNat = 63 := by
      apply Nat.le_antisymm
      · exact Nat.lt_succ_iff.1 ((Nat.log2_lt (by lia)).2 (by lia))
      · exact (Nat.le_log2 (by lia)).2 (by lia)
    have := roundBits_normal rm false rP.toNat (E - 63) (by lia) (by rw [hl]; lia) (by rw [hl]; lia)
      rP.toNat false (by rw [hl, scale_eq]; simp [roundDiv_one]) (by lia)
    rw [hl] at this; exact this
  rw [hrb]
  have hvalid : (Value.finite false ((63 : Int) + (E - 63) + 16383).toNat (rP.toNat - 2 ^ 63) :
      Value fmt).Valid := by
    show _ < fmt.maxBExp ∧ _ < 2 ^ fmt.fracBits
    rw [maxBExp_eq, fracBits_eq]; constructor <;> lia
  rw [decode_encode hvalid]
  refine Prod.ext ?_ ?_
  · simp only
    have := mk_hiWord false E rP.toNat (by lia) (by lia) (by lia) (by lia)
    rw [show rP.toNat.toUInt64 = rP from UInt64.toNat_inj.1 (toNat_toUInt64_of_lt rP.toNat_lt)] at this
    rw [this]
    congr 4; lia
  · simp only
    rw [U128.isZero_eq]
    obtain ⟨c, hc1, hc2⟩ : ∃ c : Nat, NU.toNat = m.toNat * 2 ^ c ∧
        (e : Int) - 16446 = (c : Int) + 2 * (E - 63) :=
      ⟨if e % 2 = 1 then 63 else 64, hNv, by split <;> simp_all <;> lia⟩
    have hx : ((((63 : Int) + (E - 63) + 16383).toNat : Nat) : Int) - 16446 = E - 63 := by lia
    have hlt : (Value.finite false e (m.toNat - 2 ^ 63) : Value fmt).rat <
        (Value.finite false ((63 : Int) + (E - 63) + 16383).toNat (rP.toNat - 2 ^ 63) : Value fmt).rat *
        (Value.finite false ((63 : Int) + (E - 63) + 16383).toNat (rP.toNat - 2 ^ 63) : Value fmt).rat
        ↔ NU.toNat < rP.toNat * rP.toNat := by
      rw [rat_eq, rat_eq, ha.sig', ha.qexp', vsig false _ _ (by lia) (by lia), vqexp false _ _ (by lia),
        hx]
      simp only [Value.sign, Value.signRat, Bool.false_eq_true, ite_false, Rat.one_mul]
      have h1 : (m.toNat : Rat) * 2 ^ ((e : Int) - 16446) = (NU.toNat : Rat) * 2 ^ (2 * (E - 63)) := by
        rw [hc2, Rat.zpow_add (by decide), hc1, Rat.natCast_mul, Rat.natCast_pow, Rat.zpow_natCast, Rat.mul_assoc]
        rfl
      have h2 : (rP.toNat : Rat) * 2 ^ (E - 63) * ((rP.toNat : Rat) * 2 ^ (E - 63)) =
          ((rP.toNat * rP.toNat : Nat) : Rat) * 2 ^ (2 * (E - 63)) := by
        rw [show 2 * (E - 63) = (E - 63) + (E - 63) by lia, Rat.zpow_add (by decide), Rat.natCast_mul]; grind
      rw [h1, h2, mul_zpow_lt_iff, Rat.natCast_lt_natCast]
    simp only [hlt]
    have hs1 := Nat.lt_succ_sqrt NU.toNat
    rw [hsq] at hs1
    by_cases hR0 : R.toNat = 0
    · simp [hR0]
    · have hd : (rP != t) = decide (NU.toNat < rP.toNat * rP.toNat) := by
        rcases Nat.lt_or_ge rP.toNat (t.toNat + 1) with hl | hl
        · have : rP = t := UInt64.toNat_inj.1 (by lia)
          subst this
          simp only [bne_self_eq_false]
          symm; simp only [decide_eq_false_iff_not]; lia
        · have hne : rP ≠ t := by intro h'; subst h'; lia
          have : rP.toNat = t.toNat + 1 := by lia
          have hb : (rP != t) = true := bne_iff_ne.2 hne
          rw [hb, this]; symm; simp only [decide_eq_true_eq]; exact hs1
      rw [hd]; rfl

end

end Fast
end X87
end X86Float
