/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Ref.Correct
public import X86Float.Spec.Bijection

@[expose] public section

/-!
# The square root never meets a tie

`Spec.sqrtChoose` decides between the candidates `lo = m · 2^Q` and
`hi = (m+1) · 2^Q` in the nearest modes by comparing `x` with the square of
the midpoint, `(2m+1)² · 2^(2Q-2)`, and treats an exact tie as impossible.
This file proves that claim (`sqrtNoTie`) for every positive value of the
format, at both quanta `Spec.sqrtPos` uses, by a 2-adic argument:

* if `x = s · 2^qexp` equals `c · 2^(2Q-2)` with `c = (2m+1)²` odd, then
  `qexp ≤ 2Q - 2` and `c ≤ s` (`sqrtNoTie_two_adic`);
* at the unbounded quantum `Q = E - (p-1)` (and the normal-range result
  quantum), `x ≥ 4^E` forces `c ≥ 4^p > s`;
* at the subnormal quantum `Q = emin - (p-1)`, `qexp ≥ emin - (p-1)` makes
  `qexp ≤ 2Q - 2` impossible, since `emin ≤ 1`.

As a corollary, square root is the same function in ties-to-even and
ties-to-away (`sqrt_nearestEven_eq_nearestAway`): beyond the choice, the final
`roundBits` of the chosen root is exact or, at the top of a binade, rounds a
power of two, so it never meets a tie either.
-/

namespace X86Float
namespace Spec
open RatPow

/-- Cancel a common power of two: `s * 2^a = M * 2^b` with `a ≤ b` gives `s = M * 2^(b-a)`. -/
theorem sqrtNoTie_cancel {s M : Nat} {a b : Int} (hab : a ≤ b)
    (h : (s : Rat) * 2 ^ a = (M : Rat) * 2 ^ b) : s = M * 2 ^ (b - a).toNat := by
  have e : (2 : Rat) ^ b = ((2 ^ (b - a).toNat : Nat) : Rat) * 2 ^ a := by
    rw [two_zpow_toNat (by omega), ← two_zpow_add]; congr 1; omega
  rw [e, ← Rat.mul_assoc, ← Rat.natCast_mul] at h
  have h' : (s : Rat) = ((M * 2 ^ (b - a).toNat : Nat) : Rat) := by
    have h2 := congrArg (· / (2 : Rat) ^ a) h
    rwa [Rat.mul_div_cancel (two_zpow_ne_zero a), Rat.mul_div_cancel (two_zpow_ne_zero a)] at h2
  exact_mod_cast h'

/-- The 2-adic core of the no-tie argument: if `s · 2^a = M · 2^b` with `M`
odd, then `a ≤ b` and `M ≤ s`. -/
theorem sqrtNoTie_two_adic {s M : Nat} {a b : Int} (hM : M % 2 = 1)
    (h : (s : Rat) * 2 ^ a = (M : Rat) * 2 ^ b) : a ≤ b ∧ M ≤ s := by
  by_cases hab : a ≤ b
  · refine ⟨hab, ?_⟩
    rw [sqrtNoTie_cancel hab h]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  · exfalso
    have h' := sqrtNoTie_cancel (s := M) (M := s) (a := b) (b := a) (by omega) h.symm
    have e : 2 ^ (a - b).toNat = 2 * 2 ^ ((a - b).toNat - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [e, ← Nat.mul_assoc, Nat.mul_comm s 2, Nat.mul_assoc] at h'
    omega

/-- The square of the midpoint of `k · 2^Q` and `(k+1) · 2^Q` is `(2k+1)² · 2^(2Q-2)`. -/
theorem sqrtNoTie_midpoint (k : Nat) (Q : Int) :
    ((k : Rat) * 2 ^ Q + ((k : Rat) + 1) * 2 ^ Q) / 2 *
        (((k : Rat) * 2 ^ Q + ((k : Rat) + 1) * 2 ^ Q) / 2) =
      (((2 * k + 1) * (2 * k + 1) : Nat) : Rat) * 2 ^ (2 * Q - 2) := by
  have e : (2 : Rat) ^ (2 * Q - 2) = 2 ^ Q * 2 ^ Q / 4 := by
    rw [two_zpow_sub, ← two_zpow_add]; congr 1; congr 1; omega
  rw [e]
  simp only [Rat.natCast_mul, Rat.natCast_add]
  grind

/-- Bounds on `E = ⌊⌊log₂ x⌋ / 2⌋`: `4^E ≤ x < 4^(E+1)`. -/
theorem sqrtNoTie_E_bounds {x : Rat} (hx : 0 < x) :
    (2 : Rat) ^ (2 * Int.fdiv (Rat'.log2 x) 2) ≤ x ∧
      x < (2 : Rat) ^ (2 * Int.fdiv (Rat'.log2 x) 2 + 2) := by
  have hL := Rat'.log2_spec hx
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  constructor
  · exact Rat.le_trans (two_zpow_le (by omega)) hL.1
  · have := two_zpow_le (a := Rat'.log2 x / 2 * 2 + 2) (b := 2 * (Rat'.log2 x / 2) + 2) (by omega)
    have := two_zpow_le (a := Rat'.log2 x + 1) (b := 2 * (Rat'.log2 x / 2) + 2) (by omega)
    grind

/-- **No tie in the square root.**  Let `x = s · 2^qexp` be a positive value
of format `f` (`0 < s < 2^p`, `qexp ≥ emin - (p - 1)`), and let
`E = ⌊⌊log₂ x⌋ / 2⌋`.  At either quantum `Q` used by `Spec.sqrtPos` (the
quantum `f.quantumExp E` of the result's binade, or the unbounded quantum
`E - (p - 1)` used for tininess), `x` is never the square of a midpoint
`(k + 1/2) · 2^Q`.  This holds for every format. -/
theorem sqrtNoTie_core (f : Format) {s : Nat} {qexp : Int} (hs : 0 < s)
    (hsig : s < 2 ^ (f.fracBits + 1)) (hq : f.emin - f.fracBits ≤ qexp) (Q : Int)
    (hQ : Q = f.quantumExp (Int.fdiv (Rat'.log2 ((s : Rat) * 2 ^ qexp)) 2) ∨
      Q = Int.fdiv (Rat'.log2 ((s : Rat) * 2 ^ qexp)) 2 - f.fracBits) (k : Nat) :
    (s : Rat) * 2 ^ qexp ≠
      ((k : Rat) * 2 ^ Q + ((k : Rat) + 1) * 2 ^ Q) / 2 *
        (((k : Rat) * 2 ^ Q + ((k : Rat) + 1) * 2 ^ Q) / 2) := by
  intro h
  have hx : (0 : Rat) < (s : Rat) * 2 ^ qexp :=
    Rat.mul_pos (by exact_mod_cast hs) (two_zpow_pos _)
  have hE := sqrtNoTie_E_bounds hx
  generalize Int.fdiv (Rat'.log2 ((s : Rat) * 2 ^ qexp)) 2 = E at hQ hE
  rw [sqrtNoTie_midpoint] at h
  generalize hc : (2 * k + 1) * (2 * k + 1) = c at h
  have hodd : c % 2 = 1 := by
    subst hc; rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega]
  obtain ⟨hab, hle⟩ := sqrtNoTie_two_adic hodd h
  have hemin : f.emin ≤ 1 := by unfold Format.emin; omega
  have case1 : Q ≤ E - f.fracBits → False := by
    intro hQE
    have hc4 : c < 2 ^ (2 * f.fracBits + 2) :=
      Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le hsig (Nat.pow_le_pow_right (by decide) (by omega)))
    have h1 : (c : Rat) * 2 ^ (2 * Q - 2) < ((2 ^ (2 * f.fracBits + 2) : Nat) : Rat) * 2 ^ (2 * Q - 2) :=
      Rat.mul_lt_mul_of_pos_right (by exact_mod_cast hc4) (two_zpow_pos _)
    rw [← two_zpow_natCast, ← two_zpow_add] at h1
    have h2 : (2 : Rat) ^ (((2 * f.fracBits + 2 : Nat) : Int) + (2 * Q - 2)) ≤ 2 ^ (2 * E) :=
      two_zpow_le (by omega)
    have := hE.1
    rw [h] at this
    grind
  rcases hQ with hQ | hQ
  · unfold Format.quantumExp at hQ
    by_cases hEm : f.emin ≤ E
    · exact case1 (by omega)
    · omega
  · exact case1 (by omega)

variable {f : Format}

/-- The exponent of a positive finite value's square root, as `sqrtPos` computes it. -/
abbrev sqrtNoTieExp (x : Rat) : Int := Int.fdiv (Rat'.log2 x) 2

/-- **No tie in `Spec.sqrtChoose`**, for a positive finite value `v`
(nonzero, sign bit clear, valid fields): at either quantum `Q` used by
`Spec.sqrtPos` — the result quantum `f.quantumExp E` or the unbounded
quantum `E - (p - 1)`, where `E = ⌊⌊log₂ x⌋ / 2⌋` — the value `x = v.rat` is
not the square of the midpoint of the two candidates `lo, hi` of
`Spec.sqrtCandidates x Q` (indeed of any two consecutive multiples of
`2^Q`).  So the nearest branch of `Spec.sqrtChoose` never meets an exact
tie, which justifies sharing that branch between ties-to-even and
ties-to-away. -/
theorem sqrtNoTie_value {be m : Nat} (hv : (Value.finite false be m : Value f).Valid)
    (hz : (Value.finite false be m : Value f).isZero = false) (Q : Int)
    (hQ : Q = f.quantumExp (sqrtNoTieExp (Value.finite false be m : Value f).rat) ∨
      Q = sqrtNoTieExp (Value.finite false be m : Value f).rat - f.fracBits) :
    let x := (Value.finite false be m : Value f).rat
    let c := sqrtCandidates x Q
    x ≠ (c.1 + c.2.1) / 2 * ((c.1 + c.2.1) / 2) := by
  intro x c
  have hx : x = ((Value.finite false be m : Value f).sig : Rat) *
      2 ^ (Value.finite false be m : Value f).qexp := by
    show Value.rat _ = _
    rw [Ref.rat_eq]; simp [Value.sign, Value.signRat]
  have hs := Ref.sig_ne_zero_of_not_isZero hz
  have hsig : (Value.finite false be m : Value f).sig < 2 ^ (f.fracBits + 1) := by
    have := hv.2
    rw [Nat.pow_succ]
    unfold Value.sig; split <;> omega
  have hq : f.emin - f.fracBits ≤ (Value.finite false be m : Value f).qexp := by
    unfold Value.qexp Format.emin; omega
  show x ≠ ((Nat.sqrt (x / (2 : Rat) ^ (2 * Q)).floor.toNat : Rat) * 2 ^ Q +
      ((Nat.sqrt (x / (2 : Rat) ^ (2 * Q)).floor.toNat : Rat) + 1) * 2 ^ Q) / 2 *
      (((Nat.sqrt (x / (2 : Rat) ^ (2 * Q)).floor.toNat : Rat) * 2 ^ Q +
      ((Nat.sqrt (x / (2 : Rat) ^ (2 * Q)).floor.toNat : Rat) + 1) * 2 ^ Q) / 2)
  generalize Nat.sqrt (x / (2 : Rat) ^ (2 * Q)).floor.toNat = k
  have hQ' := hQ
  simp only [x] at hx ⊢
  rw [hx] at hQ' ⊢
  exact sqrtNoTie_core f (Nat.pos_of_ne_zero hs) hsig hq Q hQ' k

/-- **No tie**, stated on encodings: for a finite, positive, nonzero encoding
`a` with `x = (decode a).rat`, the nearest comparison in `Spec.sqrtChoose`
at either quantum used by `Spec.sqrtPos` is never an exact tie. -/
theorem sqrtNoTie (a : Bits f) (hfin : a.isFinite = true) (hs : a.sign = false)
    (hz : a.isZero = false) (Q : Int)
    (hQ : Q = f.quantumExp (sqrtNoTieExp (decode a).rat) ∨
      Q = sqrtNoTieExp (decode a).rat - f.fracBits) :
    let x := (decode a).rat
    let c := sqrtCandidates x Q
    x ≠ (c.1 + c.2.1) / 2 * ((c.1 + c.2.1) / 2) := by
  have hv := decode_valid a
  have hz' : (decode a).isZero = false := hz
  have hd : decode a = .finite false a.bexp a.frac := by
    have := (Bits.isFinite_iff a).1 hfin
    unfold decode; rw [ite_eq_right this, hs]
  rw [hd] at hv hz' hQ ⊢
  exact sqrtNoTie_value hv hz' Q hQ

end Spec
end X86Float

namespace X86Float
namespace Spec
open RatPow

theorem sqrt_nearest_roundToInt (neg : Bool) (y : Rat) (h : y - (y.floor.toNat : Rat) ≠ 1 / 2) :
    roundToInt .nearestEven neg y = roundToInt .nearestAway neg y := by
  unfold roundToInt
  simp only
  split
  · rfl
  · rename_i h1
    split
    · rfl
    · rename_i h2; exfalso; apply h; grind

theorem sqrt_nearest_round (f : Format) {q : Rat} (hq : 0 < q)
    (h : q / 2 ^ f.quantumExp (Rat'.log2 q) -
      ((q / 2 ^ f.quantumExp (Rat'.log2 q)).floor.toNat : Rat) ≠ 1 / 2) :
    (round f .nearestEven q).1 = (round f .nearestAway q).1 := by
  have hq0 : q ≠ 0 := by grind
  have hn : decide (q < 0) = false := by simp; grind
  unfold round
  simp only [hq0, hn, ite_false, Bool.false_eq_true]
  rw [sqrt_nearest_roundToInt false _ h]
  generalize roundToInt _ _ _ = k
  (repeat' split) <;> rfl

theorem sqrt_nearest_choose_cases (rm : RoundingMode) (x : Rat) (Q : Int) :
    (sqrtChoose rm x Q).1 = (sqrtCandidates x Q).1 ∨
      (sqrtChoose rm x Q).1 = (sqrtCandidates x Q).2.1 := by
  unfold sqrtChoose
  cases rm <;> simp only <;> (repeat' split) <;> simp

/-- The lower candidate is below `2^(E+1)`. -/
theorem sqrt_nearest_lo_lt {x : Rat} (hx : 0 < x) (Q : Int) :
    (sqrtCandidates x Q).1 < (2 : Rat) ^ (Int.fdiv (Rat'.log2 x) 2 + 1) := by
  have hE := (sqrtNoTie_E_bounds hx).2
  generalize Int.fdiv (Rat'.log2 x) 2 = E at hE
  unfold sqrtCandidates
  simp only
  have hfl : 0 ≤ (x / (2 : Rat) ^ (2 * Q)).floor :=
    Rat.le_floor_iff.2 (by have := two_zpow_pos (2 * Q); simp; exact RatPow.div_nonneg' (Rat.le_of_lt hx) this)
  have hfl2 := Rat.floor_le (x / (2 : Rat) ^ (2 * Q))
  generalize hn : (x / (2 : Rat) ^ (2 * Q)).floor = n at hfl hfl2
  have hm := Nat.sqrt_le n.toNat
  generalize Nat.sqrt n.toNat = m at hm
  have hmR : (m : Rat) * m ≤ x / 2 ^ (2 * Q) := by
    have : ((m * m : Nat) : Rat) ≤ ((n.toNat : Nat) : Rat) := by exact_mod_cast hm
    rw [← Rat.intCast_natCast n.toNat, Int.toNat_of_nonneg hfl, Rat.natCast_mul] at this
    exact Rat.le_trans this hfl2
  have h2Q : (2 : Rat) ^ (2 * Q) = 2 ^ Q * 2 ^ Q := by rw [← two_zpow_add]; congr 1; omega
  have h2E : (2 : Rat) ^ (2 * E + 2) = 2 ^ (E + 1) * 2 ^ (E + 1) := by
    rw [← two_zpow_add]; congr 1; omega
  have hQp := two_zpow_pos Q
  have hlo : (m : Rat) * 2 ^ Q * ((m : Rat) * 2 ^ Q) ≤ x := by
    have := Rat.mul_le_mul_of_nonneg_right hmR (Rat.le_of_lt (two_zpow_pos (2 * Q)))
    rw [Rat.div_mul_cancel (two_zpow_ne_zero _), h2Q] at this
    grind
  false_or_by_contra
  rename_i hc
  have hc : (2 : Rat) ^ (E + 1) ≤ (m : Rat) * 2 ^ Q := by grind
  have hp := two_zpow_pos (E + 1)
  have h1 := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt hp)
  have h2 := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_trans (Rat.le_of_lt hp) hc)
  grind

/-- A multiple `r = k · 2^Q` of the result quantum with `2^(E+1) ≤ r < 2^(E+1) + 2^Q`
(so in particular `r` is the upper candidate at the top of the binade) is not a
rounding tie of format `f`: `r / 2^Q'` is not a half-integer, where `Q'` is the
quantum of `r`'s own binade. -/
theorem sqrt_nearest_noHalf (f : Format) {E Q : Int} (k : Nat)
    (hQ : Q = f.quantumExp E) (hlt : (k : Rat) * 2 ^ Q < 2 ^ (E + 1) + 2 ^ Q)
    (hr0 : 0 < (k : Rat) * 2 ^ Q) :
    (k : Rat) * 2 ^ Q / 2 ^ f.quantumExp (Rat'.log2 ((k : Rat) * 2 ^ Q)) -
      (((k : Rat) * 2 ^ Q / 2 ^ f.quantumExp (Rat'.log2 ((k : Rat) * 2 ^ Q))).floor.toNat : Rat)
      ≠ 1 / 2 := by
  intro hh
  have hL := Rat'.log2_spec hr0
  generalize hr : (k : Rat) * 2 ^ Q = r at hh hL hr0 hlt
  generalize hLd : Rat'.log2 r = L at hh hL
  generalize hQ'd : f.quantumExp L = Q' at hh
  generalize ht : (r / 2 ^ Q').floor.toNat = t at hh
  have e2 : (2 : Rat) ^ Q' = 2 * 2 ^ (Q' - 1) := by
    rw [show Q' = 1 + (Q' - 1) by omega, two_zpow_add]
    simp only [show 1 + (Q' - 1) - 1 = Q' - 1 by omega]; rfl
  have hrt : r = ((2 * t + 1 : Nat) : Rat) * 2 ^ (Q' - 1) := by
    have h1 : r = r / 2 ^ Q' * 2 ^ Q' := (Rat.div_mul_cancel (two_zpow_ne_zero _)).symm
    have h2 : r / 2 ^ Q' = (t : Rat) + 1 / 2 := by grind
    rw [h1, h2, e2]; simp only [Rat.natCast_add, Rat.natCast_mul]; grind
  have hodd : (2 * t + 1) % 2 = 1 := by omega
  obtain ⟨hQQ, -⟩ := sqrtNoTie_two_adic hodd (hr.trans hrt)
  unfold Format.quantumExp at hQ hQ'd
  have hLE : E + 1 ≤ L := by omega
  have hQ'L : Q' = L - f.fracBits := by omega
  have hrE : (2 : Rat) ^ (E + 1) ≤ r := Rat.le_trans (two_zpow_le hLE) hL.1
  -- `r` is a power of two
  have hpow : ∃ c : Int, r = ((1 : Nat) : Rat) * 2 ^ c := by
    have hQp := two_zpow_pos Q
    by_cases hQE : Q ≤ E + 1
    · refine ⟨E + 1, ?_⟩
      have e : (2 : Rat) ^ (E + 1) = ((2 ^ (E + 1 - Q).toNat : Nat) : Rat) * 2 ^ Q := by
        rw [two_zpow_toNat (by omega), ← two_zpow_add]; congr 1; omega
      rw [e, ← hr] at hrE
      rw [e, ← hr] at hlt
      have hk1 : 2 ^ (E + 1 - Q).toNat ≤ k := by
        false_or_by_contra; rename_i hc
        have : (k : Rat) < ((2 ^ (E + 1 - Q).toNat : Nat) : Rat) := by exact_mod_cast (by omega : k < _)
        have := Rat.mul_lt_mul_of_pos_right this hQp
        grind
      have hk2 : k < 2 ^ (E + 1 - Q).toNat + 1 := by
        have : (k : Rat) * 2 ^ Q < ((2 ^ (E + 1 - Q).toNat + 1 : Nat) : Rat) * 2 ^ Q := by
          rw [Rat.natCast_add]; grind
        exact_mod_cast (Rat.mul_lt_mul_right hQp).1 this
      have hk : k = 2 ^ (E + 1 - Q).toNat := by omega
      rw [← hr, hk, ← e]; simp
    · refine ⟨Q, ?_⟩
      have h1 : (2 : Rat) ^ (E + 1) < 2 ^ Q := two_zpow_lt (by omega)
      have hk2 : k < 2 := by
        have : (k : Rat) * 2 ^ Q < ((2 : Nat) : Rat) * 2 ^ Q := by
          rw [← hr] at hlt; simp only [Rat.natCast_ofNat]; grind
        exact_mod_cast (Rat.mul_lt_mul_right hQp).1 this
      have hk0 : k ≠ 0 := by
        rintro rfl; rw [← hr] at hr0; simp at hr0
      have hk : k = 1 := by omega
      rw [← hr, hk]
  obtain ⟨c, hc⟩ := hpow
  obtain ⟨-, h1⟩ := sqrtNoTie_two_adic hodd (hc.symm.trans hrt)
  have ht0 : t = 0 := by omega
  rw [ht0, hQ'L] at hrt
  have : (2 : Rat) ^ (L - f.fracBits - 1) < 2 ^ L := two_zpow_lt (by omega)
  simp at hrt
  grind

/-- Rounding a nonnegative multiple `k · 2^Q` with `k · 2^Q < 2^(E+1) + 2^Q`
gives the same bits in both nearest modes. -/
theorem sqrt_nearest_roundBits (f : Format) {E Q : Int} (k : Nat)
    (hQ : Q = f.quantumExp E) (hlt : (k : Rat) * 2 ^ Q < 2 ^ (E + 1) + 2 ^ Q) :
    (roundBits f .nearestEven ((k : Rat) * 2 ^ Q)).1 =
      (roundBits f .nearestAway ((k : Rat) * 2 ^ Q)).1 := by
  unfold roundBits
  simp only
  by_cases hk : k = 0
  · subst hk; simp [round]
  · have hr0 : 0 < (k : Rat) * 2 ^ Q :=
      Rat.mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) (two_zpow_pos _)
    rw [sqrt_nearest_round f hr0 (sqrt_nearest_noHalf f k hQ hlt hr0)]

/-- Ties-to-even and ties-to-away give the same square root of a positive
rational (bits and flags). -/
theorem sqrt_nearest_sqrtPos (f : Format) {x : Rat} (hx : 0 < x) :
    sqrtPos f .nearestEven x = sqrtPos f .nearestAway x := by
  have hch : sqrtChoose .nearestEven = sqrtChoose .nearestAway := by
    funext x Q; rfl
  unfold sqrtPos
  simp only [hch]
  have hlo := sqrt_nearest_lo_lt hx (f.quantumExp (Int.fdiv (Rat'.log2 x) 2))
  generalize Int.fdiv (Rat'.log2 x) 2 = E at hlo
  have hc := sqrt_nearest_choose_cases .nearestAway x (f.quantumExp E)
  generalize (sqrtChoose .nearestAway x (f.quantumExp E)) = rc at hc
  obtain ⟨r, ex⟩ := rc
  simp only at hc ⊢
  congr 1
  unfold sqrtCandidates at hc hlo
  simp only at hc hlo
  generalize Nat.sqrt (x / 2 ^ (2 * f.quantumExp E)).floor.toNat = m at hc hlo
  have hQp := two_zpow_pos (f.quantumExp E)
  rcases hc with rfl | rfl
  · exact sqrt_nearest_roundBits f m rfl (by grind)
  · have e : ((m : Rat) + 1) = ((m + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; rfl
    rw [e]
    exact sqrt_nearest_roundBits f (m + 1) rfl (by rw [← e]; grind)

/-- **Square root does not depend on the tie rule**: `sqrt` in ties-to-even
and in ties-to-away agree on every encoding, bits and flags.  (The nearest
branch of `Spec.sqrtChoose` never meets an exact tie by `sqrtNoTie`, and the
final rounding of the chosen root is never a tie either.) -/
theorem sqrt_nearestEven_eq_nearestAway (f : Format) (a : Bits f) :
    sqrt f .nearestEven a = sqrt f .nearestAway a := by
  unfold sqrt
  cases hp : NaN.propagate [a] with
  | some r => rfl
  | none =>
    have ha : (decode a).isNaN = false := Ref.propagate_none hp a (by simp)
    simp only
    generalize decode a = x at *
    rcases x with ⟨s, be, m⟩ | (_ | _) | ⟨s, m⟩
    · simp only
      split
      · rfl
      · rename_i hz
        cases s
        · simp only [Value.sign, Bool.false_eq_true, ite_false]
          have hsig := Ref.sig_ne_zero_of_not_isZero (f := f) (s := false) (be := be) (m := m)
            (by simpa using hz)
          have hpos : 0 < (Value.finite false be m : Value f).rat := by
            rw [Ref.rat_eq]
            simp only [Value.sign, Value.signRat]
            have : (0 : Rat) < (Value.finite false be m : Value f).sig := by
              exact_mod_cast Nat.pos_of_ne_zero hsig
            have := Rat.mul_pos this (two_zpow_pos (Value.finite false be m : Value f).qexp)
            grind
          rw [sqrt_nearest_sqrtPos f hpos]
        · rfl
    · rfl
    · rfl
    · simp [Value.isNaN] at ha
