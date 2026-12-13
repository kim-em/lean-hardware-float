/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Round
public import IEEEFloat.Spec.Bijection
public import IEEEFloat.Spec.Basic

@[expose] public section

/-!
# The rounding interval of a finite value

For a positive, nonzero, finite value `v = M · 2^Q` (`M = v.sig`,
`Q = v.qexp`) the rationals that round to `v` under round-to-nearest-even
form an interval:

* the upper end is the midpoint `(M + 1/2) · 2^Q` with the next value up.
  For the largest finite value this is the overflow threshold;
* the lower end is the midpoint `(M - 1/2) · 2^Q` with the next value down,
  except at the bottom of a normal binade above the smallest one
  (`be ≥ 2`, `m = 0`), where the next value down is only half an ulp away
  and the lower end is `(M - 1/4) · 2^Q`;
* both ends belong to the interval iff `M` is even.

The main result is `roundBits_ne_eq_iff`.  Along the way we prove the
specification of `Rat'.log2`, of `roundToInt .nearestEven`, that `round`
always produces a valid value, and that nearest-even rounding commutes with
negation.
-/

namespace IEEEFloat
namespace RoundInterval

/-! ## Integer powers of a rational base -/

theorem pow_nat_ge_one {c : Rat} (hc : 1 ≤ c) (n : Nat) : 1 ≤ c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_trans (by decide) ih)
    grind

theorem zpow_pos' {c : Rat} (hc : 0 < c) (z : Int) : 0 < c ^ z := Rat.zpow_pos hc

theorem zpow_add' {c : Rat} (hc : 0 < c) (a b : Int) : c ^ (a + b) = c ^ a * c ^ b :=
  Rat.zpow_add (Rat.ne_of_gt hc) a b

theorem zpow_sub' {c : Rat} (hc : 0 < c) (a b : Int) : c ^ (a - b) = c ^ a / c ^ b := by
  have h := zpow_add' hc (a - b) b
  rw [Int.sub_add_cancel] at h
  have hp := zpow_pos' hc b
  rw [h, Rat.mul_div_cancel (Rat.ne_of_gt hp)]

theorem zpow_le_zpow {c : Rat} (hc : 1 ≤ c) {a b : Int} (h : a ≤ b) : c ^ a ≤ c ^ b := by
  have hc0 : 0 < c := by grind
  obtain ⟨n, hn⟩ : ∃ n : Nat, b = a + n := ⟨(b - a).toNat, by omega⟩
  rw [hn, zpow_add' hc0, Rat.zpow_natCast]
  have h1 := pow_nat_ge_one hc n
  have h2 := zpow_pos' hc0 a
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt h2)
  grind

theorem zpow_lt_zpow {c : Rat} (hc : 1 < c) {a b : Int} (h : a < b) : c ^ a < c ^ b := by
  have hc0 : 0 < c := by grind
  have h1 : c ^ a < c ^ (a + 1) := by
    rw [zpow_add' hc0, Rat.zpow_one]
    have h2 := zpow_pos' hc0 a
    have := Rat.mul_lt_mul_of_pos_left hc h2
    grind
  have := zpow_le_zpow (Rat.le_of_lt hc) (show a + 1 ≤ b by omega)
  grind

theorem zpow_le_zpow_iff {c : Rat} (hc : 1 < c) {a b : Int} : c ^ a ≤ c ^ b ↔ a ≤ b := by
  constructor
  · intro h
    refine Int.not_lt.mp fun hlt => ?_
    have := zpow_lt_zpow hc hlt
    exact absurd h (Rat.not_le.mpr this)
  · exact zpow_le_zpow (Rat.le_of_lt hc)

theorem zpow_lt_zpow_iff {c : Rat} (hc : 1 < c) {a b : Int} : c ^ a < c ^ b ↔ a < b := by
  constructor
  · intro h
    refine Int.not_le.mp fun hle => ?_
    have := zpow_le_zpow (Rat.le_of_lt hc) hle
    exact absurd h (Rat.not_lt.mpr this)
  · exact zpow_lt_zpow hc

theorem zpow_natCast' (c : Nat) (n : Nat) : ((c : Rat)) ^ (n : Int) = ((c ^ n : Nat) : Rat) := by
  rw [Rat.zpow_natCast, Rat.natCast_pow]

theorem zpow_neg_natCast (c : Nat) (n : Nat) :
    ((c : Rat)) ^ (-(n : Int)) = 1 / ((c ^ n : Nat) : Rat) := by
  rw [Rat.zpow_neg, zpow_natCast', Rat.div_def, Rat.one_mul]

/-- `2^z` for an integer `z`, as a quotient of naturals. -/
theorem two_zpow_eq (z : Int) :
    (2 : Rat) ^ z = ((2 ^ z.toNat : Nat) : Rat) / ((2 ^ (-z).toNat : Nat) : Rat) := by
  rcases Int.le_total 0 z with h | h
  · have : (-z).toNat = 0 := by omega
    rw [this, Nat.pow_zero, Rat.natCast_ofNat, Rat.div_def]
    have : z = (z.toNat : Int) := by omega
    conv => lhs; rw [this]
    rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, zpow_natCast']
    have h1 : (1 : Rat)⁻¹ = 1 := Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1)
    simp [h1]
  · have : z.toNat = 0 := by omega
    rw [this, Nat.pow_zero]
    have : z = -((-z).toNat : Int) := by omega
    conv => lhs; rw [this]
    rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, zpow_neg_natCast]
    simp

theorem natCast_div_lt_iff {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    (a : Rat) / b < (c : Rat) / d ↔ a * d < c * b := by
  have hb' : (0 : Rat) < b := Rat.natCast_pos.mpr hb
  have hd' : (0 : Rat) < d := Rat.natCast_pos.mpr hd
  have hbd : (0 : Rat) < b * d := Rat.mul_pos hb' hd'
  rw [← Rat.mul_lt_mul_right hbd]
  have e1 : (a : Rat) / b * (b * d) = ((a * d : Nat) : Rat) := by
    rw [Rat.natCast_mul]; have := Rat.ne_of_gt hb'; grind
  have e2 : (c : Rat) / d * (b * d) = ((c * b : Nat) : Rat) := by
    rw [Rat.natCast_mul]; have := Rat.ne_of_gt hd'; grind
  rw [e1, e2, Rat.natCast_lt_natCast]

theorem natCast_div_le_iff {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    (a : Rat) / b ≤ (c : Rat) / d ↔ a * d ≤ c * b := by
  rw [← Rat.not_lt, natCast_div_lt_iff hd hb]; omega

theorem eq_num_div_den (a : Rat) : a = (a.num : Rat) / (a.den : Rat) := by
  conv => lhs; rw [← Rat.num_divInt_den a]
  rw [Rat.divInt_eq_div, Rat.intCast_natCast]

theorem eq_natNum_div_den {a : Rat} (ha : 0 ≤ a) : a = (a.num.toNat : Rat) / (a.den : Rat) := by
  have h := Rat.num_nonneg.mpr ha
  conv => lhs; rw [eq_num_div_den a]
  congr 1
  rw [← Rat.intCast_natCast, Int.toNat_of_nonneg h]

theorem num_toNat_pos {a : Rat} (ha : 0 < a) : 0 < a.num.toNat := by
  have h := Rat.num_nonneg.mpr (Rat.le_of_lt ha)
  have h2 : a.num ≠ 0 := fun h0 => Rat.ne_of_gt ha (Rat.num_eq_zero.mp h0)
  omega

theorem two_zpow_sub_nat (u v : Nat) :
    (2 : Rat) ^ ((u : Int) - v) = ((2 ^ u : Nat) : Rat) / ((2 ^ v : Nat) : Rat) := by
  rw [zpow_sub' (by decide), show (2 : Rat) = ((2 : Nat) : Rat) from rfl, zpow_natCast',
    zpow_natCast']

/-- Specification of `⌊log₂ a⌋`. -/
theorem log2_spec {a : Rat} (ha : 0 < a) :
    (2 : Rat) ^ Rat'.log2 a ≤ a ∧ a < (2 : Rat) ^ (Rat'.log2 a + 1) := by
  have hn := num_toNat_pos ha
  have hd := a.den_pos
  have ea := eq_natNum_div_den (Rat.le_of_lt ha)
  have hn1 := Nat.log2_self_le (Nat.ne_of_gt hn)
  have hn2 := @Nat.lt_log2_self a.num.toNat
  have hd1 := Nat.log2_self_le (Nat.ne_of_gt hd)
  have hd2 := @Nat.lt_log2_self a.den
  have hp : ∀ k, 0 < 2 ^ k := Nat.two_pow_pos
  have hup : a < (2 : Rat) ^ ((Nat.log2 a.num.toNat : Int) - Nat.log2 a.den + 1) := by
    rw [show (Nat.log2 a.num.toNat : Int) - Nat.log2 a.den + 1 =
      ((Nat.log2 a.num.toNat + 1 : Nat) : Int) - (Nat.log2 a.den : Nat) by omega,
      two_zpow_sub_nat]
    conv => lhs; rw [ea]
    rw [natCast_div_lt_iff hd (hp _)]
    exact Nat.mul_lt_mul_of_lt_of_le hn2 hd1 hd
  have hlo : (2 : Rat) ^ ((Nat.log2 a.num.toNat : Int) - Nat.log2 a.den - 1) < a := by
    rw [show (Nat.log2 a.num.toNat : Int) - Nat.log2 a.den - 1 =
      ((Nat.log2 a.num.toNat : Nat) : Int) - (Nat.log2 a.den + 1 : Nat) by omega,
      two_zpow_sub_nat]
    conv => rhs; rw [ea]
    rw [natCast_div_lt_iff (hp _) hd]
    exact Nat.mul_lt_mul_of_le_of_lt hn1 hd2 hn
  unfold Rat'.log2
  simp only
  split
  · exact ⟨by assumption, hup⟩
  · rename_i h
    refine ⟨Rat.le_of_lt hlo, ?_⟩
    rw [Int.sub_add_cancel]
    exact Rat.not_le.mp h

/-- `Rat'.log2` is the unique `E` with `2^E ≤ a < 2^(E+1)`. -/
theorem log2_eq {a : Rat} {E : Int} (h1 : (2 : Rat) ^ E ≤ a) (h2 : a < (2 : Rat) ^ (E + 1)) :
    Rat'.log2 a = E := by
  have ha : 0 < a := by have := zpow_pos' (c := 2) (by decide) E; grind
  obtain ⟨l1, l2⟩ := log2_spec ha
  have a1 := (zpow_lt_zpow_iff (c := 2) (by decide)).mp (Std.lt_of_le_of_lt l1 h2)
  have a2 := (zpow_lt_zpow_iff (c := 2) (by decide)).mp (Std.lt_of_le_of_lt h1 l2)
  omega

theorem natCast_le_of_lt_add_one {a b : Nat} (h : (a : Rat) < (b : Rat) + 1) : a ≤ b := by
  have : (a : Rat) < ((b + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; exact h
  have := Rat.natCast_lt_natCast.mp this
  omega

theorem floor_toNat_le {x : Rat} (hx : 0 ≤ x) : (x.floor.toNat : Rat) ≤ x := by
  have h0 : 0 ≤ x.floor := Rat.le_floor_iff.mpr (by simpa using hx)
  have := Rat.floor_le x
  rw [← Rat.intCast_natCast, Int.toNat_of_nonneg h0]; exact this

theorem lt_floor_toNat_add_one {x : Rat} (hx : 0 ≤ x) : x < (x.floor.toNat : Rat) + 1 := by
  have h0 : 0 ≤ x.floor := Rat.le_floor_iff.mpr (by simpa using hx)
  have := Rat.lt_floor_add_one x
  rw [← Rat.intCast_natCast, Int.toNat_of_nonneg h0]
  simpa [Rat.intCast_add] using this

/-- The nearest-even condition: `n` is a nearest integer to `x`, and an even
one in case of a tie. -/
def NearEven (x : Rat) (n : Nat) : Prop :=
  ((n : Rat) - 1/2 < x ∧ x < n + 1/2) ∨ ((x = n - 1/2 ∨ x = n + 1/2) ∧ n % 2 = 0)

theorem NearEven.unique {x : Rat} {n n' : Nat} (h : NearEven x n) (h' : NearEven x n') :
    n = n' := by
  unfold NearEven at h h'
  have le_of {a b : Nat} (hab : (a : Rat) ≤ (b : Rat) + 1) : a ≤ b + 1 := by
    have : (a : Rat) ≤ ((b + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; exact hab
    exact Rat.natCast_le_natCast.mp this
  have a1 := le_of (a := n) (b := n') (by grind)
  have a2 := le_of (a := n') (b := n) (by grind)
  rcases (by omega : n = n' ∨ n = n' + 1 ∨ n' = n + 1) with e | e | e
  · exact e
  · subst e; rw [Rat.natCast_add] at h; exfalso
    have : n' % 2 = 0 ∧ (n' + 1) % 2 = 0 := by grind
    omega
  · subst e; rw [Rat.natCast_add] at h'; exfalso
    have : n % 2 = 0 ∧ (n + 1) % 2 = 0 := by grind
    omega

theorem nearEven_roundToInt {x : Rat} (hx : 0 ≤ x) (neg : Bool) :
    NearEven x (roundToInt .nearestEven neg x) := by
  have h1 := floor_toNat_le hx
  have h2 := lt_floor_toNat_add_one hx
  unfold roundToInt NearEven
  generalize x.floor.toNat = t at h1 h2
  simp only
  split
  · left; constructor <;> grind
  · split
    · left; rw [Rat.natCast_add]; constructor <;> grind
    · split
      · right; constructor
        · right; grind
        · assumption
      · right; constructor
        · left; rw [Rat.natCast_add]; grind
        · omega

theorem roundToInt_ne_eq_iff {x : Rat} (hx : 0 ≤ x) (neg : Bool) (n : Nat) :
    roundToInt .nearestEven neg x = n ↔ NearEven x n :=
  ⟨fun h => h ▸ nearEven_roundToInt hx neg, fun h => (nearEven_roundToInt hx neg).unique h⟩

/-- The quantum exponent `round` uses for a nonzero `q`. -/
def qOf (f : Format) (q : Rat) : Int := f.quantumExp (Rat'.log2 q)

theorem round_pos_eq (f : Format) {q : Rat} (hq : 0 < q) :
    (round f .nearestEven q).1 =
      let Q := qOf f q
      let n := roundToInt .nearestEven false (q / (2 : Rat) ^ Q)
      if n = 2 ^ f.p then
        (if f.maxQuantumExp < Q + 1 then .inf false
         else .finite false (Q + 1 - (f.emin - f.fracBits) + 1).toNat 0)
      else if f.maxQuantumExp < Q then .inf false
      else if n < 2 ^ f.fracBits then .finite false 0 n
      else .finite false (Q - (f.emin - f.fracBits) + 1).toNat (n - 2 ^ f.fracBits) := by
  have h0 : q ≠ 0 := Rat.ne_of_gt hq
  have h1 : ¬ q < 0 := Rat.not_lt.mpr (Rat.le_of_lt hq)
  have h2 : decide (q < 0) = false := by simp [h1]
  unfold round
  rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
  simp only [h2, Bool.false_eq_true, ite_false, qOf, overflowValue]
  have hF := Nat.two_pow_pos f.fracBits
  by_cases hn : roundToInt RoundingMode.nearestEven false (q / 2 ^ f.quantumExp (Rat'.log2 q)) = 2 ^ f.p
  · simp only [hn, ite_true]
    by_cases ho : f.maxQuantumExp < f.quantumExp (Rat'.log2 q) + 1
    · simp [ho]
    · simp [ho]
  · simp only [hn, ite_false]
    by_cases ho : f.maxQuantumExp < f.quantumExp (Rat'.log2 q)
    · simp [ho]
    · simp only [ho, ite_false]
      split
      · simp_all
      · rename_i h; simp only [h, ite_false]

theorem two_zpow_pos (z : Int) : 0 < (2 : Rat) ^ z := zpow_pos' (by decide) z

theorem mul_two_zpow_lt_iff {a b : Rat} (z : Int) : a * 2 ^ z < b * 2 ^ z ↔ a < b :=
  Rat.mul_lt_mul_right (two_zpow_pos z)

theorem mul_two_zpow_le_iff {a b : Rat} (z : Int) : a * 2 ^ z ≤ b * 2 ^ z ↔ a ≤ b := by
  rw [← Rat.not_lt, ← Rat.not_lt, mul_two_zpow_lt_iff]

theorem two_zpow_add_nat (z : Int) (n : Nat) :
    (2 : Rat) ^ (z + n) = ((2 ^ n : Nat) : Rat) * 2 ^ z := by
  rw [zpow_add' (by decide), show (2 : Rat) = ((2 : Nat) : Rat) from rfl, zpow_natCast',
    Rat.mul_comm]

theorem two_zpow_lt_iff {a b : Int} : (2 : Rat) ^ a < 2 ^ b ↔ a < b := zpow_lt_zpow_iff (by decide)
theorem two_zpow_le_iff {a b : Int} : (2 : Rat) ^ a ≤ 2 ^ b ↔ a ≤ b := zpow_le_zpow_iff (by decide)

namespace Fmt
variable {f : Format} (hf : f.WF)
include hf
theorem p_eq : f.p = f.fracBits + 1 := by unfold Format.fracBits; have := hf.2; omega
theorem pow_p : 2 ^ f.p = 2 * 2 ^ f.fracBits := by rw [p_eq hf, Nat.pow_succ, Nat.mul_comm]
theorem maxBExp_eq : f.maxBExp = 2 * f.bias + 1 := by
  unfold Format.maxBExp Format.bias
  have h1 : 2 ^ f.e = 2 * 2 ^ (f.e - 1) := by
    rw [← Nat.pow_succ']; congr 1; have := hf.1; omega
  have := Nat.two_pow_pos (f.e - 1)
  omega
end Fmt

/-- The binade condition, in units of `2^Z`: `round` uses quantum exponent
`Z` for `t · 2^Z` iff `t < 2^p`, and either `Z` is the subnormal quantum
exponent or `t ≥ 2^(p-1)`. -/
theorem qOf_eq_iff {f : Format} (hf : f.WF) {t : Rat} (ht : 0 < t) (Z : Int) :
    qOf f (t * 2 ^ Z) = Z ↔
      t < ((2 ^ f.p : Nat) : Rat) ∧
        (Z = f.emin - f.fracBits ∨ (f.emin - f.fracBits < Z ∧ ((2 ^ f.fracBits : Nat) : Rat) ≤ t)) := by
  have hq : 0 < t * 2 ^ Z := Rat.mul_pos ht (two_zpow_pos Z)
  obtain ⟨l1, l2⟩ := log2_spec hq
  have hp := Fmt.p_eq hf
  unfold qOf Format.quantumExp
  generalize Rat'.log2 (t * 2 ^ Z) = E at l1 l2 ⊢
  -- 2^(Z + p) = 2^p * 2^Z, etc.
  have eP := two_zpow_add_nat Z f.p
  have eF := two_zpow_add_nat Z f.fracBits
  constructor
  · intro h
    rcases Int.le_total E f.emin with hE | hE
    · have hZ : Z = f.emin - f.fracBits := by omega
      refine ⟨?_, Or.inl hZ⟩
      have : (2 : Rat) ^ (E + 1) ≤ 2 ^ (Z + (f.p : Nat)) := two_zpow_le_iff.mpr (by omega)
      rw [eP] at this
      exact (mul_two_zpow_lt_iff Z).mp (Std.lt_of_lt_of_le l2 this)
    · have hZ : Z = E - f.fracBits := by omega
      by_cases hE' : E = f.emin
      · refine ⟨?_, Or.inl (by omega)⟩
        have : (2 : Rat) ^ (E + 1) ≤ 2 ^ (Z + (f.p : Nat)) := two_zpow_le_iff.mpr (by omega)
        rw [eP] at this
        exact (mul_two_zpow_lt_iff Z).mp (Std.lt_of_lt_of_le l2 this)
      · refine ⟨?_, Or.inr ⟨by omega, ?_⟩⟩
        · have : (2 : Rat) ^ (E + 1) = 2 ^ (Z + (f.p : Nat)) := by congr 1; omega
          rw [this, eP] at l2
          exact (mul_two_zpow_lt_iff Z).mp l2
        · have : (2 : Rat) ^ E = 2 ^ (Z + (f.fracBits : Nat)) := by congr 1; omega
          rw [this, eF] at l1
          exact (mul_two_zpow_le_iff Z).mp l1
  · rintro ⟨h1, h2 | ⟨h2, h3⟩⟩
    · have : t * 2 ^ Z < 2 ^ (Z + (f.p : Nat)) := by
        rw [eP]; exact (mul_two_zpow_lt_iff Z).mpr h1
      have := two_zpow_lt_iff.mp (Std.lt_of_le_of_lt l1 this)
      omega
    · have a1 : (2 : Rat) ^ (Z + (f.fracBits : Nat)) ≤ t * 2 ^ Z := by
        rw [eF]; exact (mul_two_zpow_le_iff Z).mpr h3
      have a2 : t * 2 ^ Z < 2 ^ (Z + (f.fracBits : Nat) + 1) := by
        rw [show Z + (f.fracBits : Nat) + 1 = Z + (f.p : Nat) by omega, eP]
        exact (mul_two_zpow_lt_iff Z).mpr h1
      have b1 := two_zpow_lt_iff.mp (Std.lt_of_le_of_lt l1 a2)
      have b2 := two_zpow_lt_iff.mp (Std.lt_of_le_of_lt a1 l2)
      omega

theorem natCast_le_of_le_add_half {a : Nat} {x : Rat} {b : Nat} (h1 : (a : Rat) - 1/2 ≤ x)
    (h2 : x < b) : a ≤ b := by
  apply natCast_le_of_lt_add_one; grind

theorem le_natCast_of_add_half {a : Nat} {x : Rat} {b : Nat} (h1 : x ≤ (a : Rat) + 1/2)
    (h2 : (b : Rat) ≤ x) : b ≤ a := by
  apply natCast_le_of_lt_add_one; grind

theorem NearEven.le_add_half {x : Rat} {n : Nat} (h : NearEven x n) : x ≤ n + 1/2 := by
  unfold NearEven at h; grind

theorem NearEven.sub_half_le {x : Rat} {n : Nat} (h : NearEven x n) : (n : Rat) - 1/2 ≤ x := by
  unfold NearEven at h; grind

/-- When does nearest-even rounding of `q > 0` give the positive nonzero
finite value with fields `be`, `m`?  Either `q` is in the binade of the value
and its significand rounds to the value's significand, or the value is the
bottom of a normal binade above the smallest one and `q` is just below it,
rounding up to `2^p` in the binade below. -/
theorem round_pos_eq_finite_iff {f : Format} (hf : f.WF) {q : Rat} (hq : 0 < q) {be m : Nat}
    (hbe : be < f.maxBExp) (hm : m < 2 ^ f.fracBits) (hnz : be ≠ 0 ∨ m ≠ 0) :
    (round f .nearestEven q).1 = .finite false be m ↔
      ((qOf f q = (Value.finite false be m : Value f).qexp ∧
          NearEven (q / 2 ^ (Value.finite false be m : Value f).qexp)
            (Value.finite false be m : Value f).sig) ∨
        (2 ≤ be ∧ m = 0 ∧ qOf f q = (Value.finite false be m : Value f).qexp - 1 ∧
          NearEven (q / 2 ^ ((Value.finite false be m : Value f).qexp - 1)) (2 ^ f.p))) := by
  rw [round_pos_eq f hq]
  simp only
  generalize hQv : (Value.finite false be m : Value f).qexp = Qv
  generalize hS : (Value.finite false be m : Value f).sig = S
  generalize hQ : qOf f q = Q
  generalize hn : roundToInt .nearestEven false (q / (2 : Rat) ^ Q) = n
  have ht0 : 0 < q / (2 : Rat) ^ Q := by rw [Rat.div_def]; exact Rat.mul_pos hq (Rat.inv_pos.mpr (two_zpow_pos Q))
  have hne : NearEven (q / 2 ^ Q) n := hn ▸ nearEven_roundToInt (Rat.le_of_lt ht0) false
  have hqt : q = q / 2 ^ Q * 2 ^ Q := (Rat.div_mul_cancel (Rat.ne_of_gt (two_zpow_pos Q))).symm
  have hbin := (qOf_eq_iff hf ht0 Q).mp (by rw [← hqt]; exact hQ)
  have hnp : n ≤ 2 ^ f.p := natCast_le_of_le_add_half hne.sub_half_le hbin.1
  have hnF : f.emin - f.fracBits < Q → 2 ^ f.fracBits ≤ n := by
    intro h
    rcases hbin.2 with h' | ⟨_, h'⟩
    · omega
    · exact le_natCast_of_add_half hne.le_add_half h'
  have hQmin : f.emin - f.fracBits ≤ Q := by rcases hbin.2 with h | ⟨h, _⟩ <;> omega
  -- the nearest-even conditions on the right are conditions on `n`
  have key : ∀ (Z : Int) (k : Nat), Q = Z → (NearEven (q / 2 ^ Z) k ↔ n = k) := by
    rintro Z k rfl
    exact ⟨fun h => hne.unique h, fun h => h ▸ hne⟩
  have rhs : ((Q = Qv ∧ NearEven (q / 2 ^ Qv) S) ∨
      (2 ≤ be ∧ m = 0 ∧ Q = Qv - 1 ∧ NearEven (q / 2 ^ (Qv - 1)) (2 ^ f.p))) ↔
      ((Q = Qv ∧ n = S) ∨ (2 ≤ be ∧ m = 0 ∧ Q = Qv - 1 ∧ n = 2 ^ f.p)) := by
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
      · exact Or.inl ⟨h1, (key _ _ h1).mp h2⟩
      · exact Or.inr ⟨h1, h2, h3, (key _ _ h3).mp h4⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
      · exact Or.inl ⟨h1, (key _ _ h1).mpr h2⟩
      · exact Or.inr ⟨h1, h2, h3, (key _ _ h3).mpr h4⟩
  rw [rhs]
  clear rhs key hqt hne hn hbin
  simp only [Value.qexp, Value.sig] at hQv hS
  have hpP := Fmt.pow_p hf
  have hmax := Fmt.maxBExp_eq hf
  have hP := Nat.two_pow_pos f.fracBits
  rw [hpP] at hnp ⊢
  generalize hP' : 2 ^ f.fracBits = P at *
  have e1 : f.maxQuantumExp = (f.bias : Int) - f.fracBits := rfl
  have e2 : f.emin = 1 - (f.bias : Int) := rfl
  have hb1 : 1 ≤ f.bias := by
    unfold Format.bias
    have : 2 ^ 1 ≤ 2 ^ (f.e - 1) := Nat.pow_le_pow_right (by decide) (by have := hf.1; omega)
    omega
  have hmx : (max be 1 : Nat) = if be = 0 then 1 else be := by
    split <;> omega
  rw [hmx] at hQv
  by_cases hb0 : be = 0
  · subst hb0
    simp only [ite_true] at hQv hS
    subst hQv hS
    repeat' split
    all_goals (simp only [Value.finite.injEq, reduceCtorEq, false_iff, true_and]; omega)
  · simp only [hb0, ite_false] at hQv hS
    subst hQv hS
    repeat' split
    all_goals (simp only [Value.finite.injEq, reduceCtorEq, false_iff, true_and]; omega)

end RoundInterval
end IEEEFloat
namespace IEEEFloat
namespace RoundInterval

theorem round_sign_of_neg (f : Format) (rm : RoundingMode) {q : Rat} (hq : q < 0) :
    (round f rm q).1.sign = true := by
  have h0 : q ≠ 0 := Rat.ne_of_lt hq
  have h2 : decide (q < 0) = true := by simp [hq]
  unfold round
  rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
  simp only [h2, ite_true]
  repeat' split
  all_goals first
    | rfl
    | (unfold overflowValue; cases rm <;> rfl)

end RoundInterval
end IEEEFloat

namespace IEEEFloat

/-- Membership in an interval with both ends included (`closed`) or both
excluded. -/
def inInterval (lo hi : Rat) (closed : Bool) (q : Rat) : Bool :=
  if closed then decide (lo ≤ q) && decide (q ≤ hi) else decide (lo < q) && decide (q < hi)

namespace Value
variable {f : Format}

/-- The next value down is half an ulp away: the bottom of a normal binade
other than the lowest. -/
def lowerGapHalf : Value f → Bool
  | finite _ be m => decide (2 ≤ be) && m == 0
  | _ => false

/-- The lower end of the nearest-even rounding interval of a positive value. -/
def roundLo (v : Value f) : Rat :=
  ((v.sig : Rat) - (if v.lowerGapHalf then 1/4 else 1/2)) * 2 ^ v.qexp

/-- The upper end of the nearest-even rounding interval of a positive value. -/
def roundHi (v : Value f) : Rat := ((v.sig : Rat) + 1/2) * 2 ^ v.qexp

/-- Whether the interval contains its ends: iff the significand is even. -/
def roundClosed (v : Value f) : Bool := v.sig % 2 == 0

end Value

namespace RoundInterval

theorem inInterval_scale (lo hi t : Rat) (c : Bool) (z : Int) :
    inInterval (lo * 2 ^ z) (hi * 2 ^ z) c (t * 2 ^ z) = inInterval lo hi c t := by
  unfold inInterval
  simp only [mul_two_zpow_le_iff, mul_two_zpow_lt_iff]

theorem two_zpow_sub_one (z : Int) : (2 : Rat) ^ (z - 1) = 2 ^ z / 2 := by
  rw [zpow_sub' (by decide), Rat.zpow_one]

/-- **The rounding interval.** A rational rounds (nearest-even) to the
positive nonzero finite value `v` iff it lies in
`[v.roundLo, v.roundHi]` (ends included iff `v.sig` is even). -/
theorem round_ne_eq_iff {f : Format} (hf : f.WF) {be m : Nat} (hbe : be < f.maxBExp)
    (hm : m < 2 ^ f.fracBits) (hnz : be ≠ 0 ∨ m ≠ 0) (q : Rat) :
    (round f .nearestEven q).1 = .finite false be m ↔
      inInterval (Value.finite false be m : Value f).roundLo
        (Value.finite false be m : Value f).roundHi
        (Value.finite false be m : Value f).roundClosed q = true := by
  have hP := Nat.two_pow_pos f.fracBits
  have hmax := Fmt.maxBExp_eq hf
  have hpP := Fmt.pow_p hf
  have hF2 : 2 ^ f.fracBits % 2 = 0 := by
    have : f.fracBits = (f.fracBits - 1) + 1 := by have := hf.2; unfold Format.fracBits; omega
    rw [this, Nat.pow_succ]; omega
  have e2 : f.emin = 1 - (f.bias : Int) := rfl
  have hb1 : 1 ≤ f.bias := by
    unfold Format.bias
    have : 2 ^ 1 ≤ 2 ^ (f.e - 1) := Nat.pow_le_pow_right (by decide) (by have := hf.1; omega)
    omega
  -- the significand and exponent of the value
  have hS : (Value.finite false be m : Value f).sig = if be = 0 then m else 2 ^ f.fracBits + m := rfl
  have hQv : (Value.finite false be m : Value f).qexp = (max be 1 : Nat) - (f.bias : Int) - f.fracBits := rfl
  have hS1 : 1 ≤ (Value.finite false be m : Value f).sig := by rw [hS]; split <;> omega
  simp only [Value.roundLo, Value.roundHi, Value.roundClosed, Value.lowerGapHalf]
  by_cases hq : 0 < q
  · rw [round_pos_eq_finite_iff hf hq hbe hm hnz]
    generalize (Value.finite false be m : Value f).sig = S at hS hS1 ⊢
    generalize (Value.finite false be m : Value f).qexp = Qv at hQv ⊢
    have hpos := two_zpow_pos Qv
    have hne := Rat.ne_of_gt hpos
    generalize ht : q / 2 ^ Qv = t
    have hqt : q = t * 2 ^ Qv := by rw [← ht, Rat.div_mul_cancel hne]
    have ht0 : 0 < t := by
      rw [← ht, Rat.div_def]; exact Rat.mul_pos hq (Rat.inv_pos.mpr hpos)
    have hqt2 : q = (2 * t) * 2 ^ (Qv - 1) := by
      rw [hqt, two_zpow_sub_one]; grind
    have hA := qOf_eq_iff hf ht0 Qv
    rw [← hqt] at hA
    have hB := qOf_eq_iff hf (by grind : (0 : Rat) < 2 * t) (Qv - 1)
    rw [← hqt2] at hB
    have hC : q / 2 ^ (Qv - 1) = 2 * t := by
      rw [hqt2, Rat.mul_div_cancel (Rat.ne_of_gt (two_zpow_pos _))]
    rw [hA, hB, hC, hqt, inInterval_scale]
    clear hA hB hC hqt hqt2 ht
    rw [hpP] at ⊢
    have c1 : ((2 * 2 ^ f.fracBits : Nat) : Rat) = 2 * ((2 ^ f.fracBits : Nat) : Rat) := by
      rw [Rat.natCast_mul]; rfl
    rw [c1]
    generalize hP' : 2 ^ f.fracBits = P at *
    have hPr : (1 : Rat) ≤ P := by
      have := Rat.natCast_le_natCast.mpr (show 1 ≤ P by omega); simpa using this
    unfold NearEven inInterval
    by_cases hb0 : be = 0
    · subst hb0
      simp only [ite_true] at hS
      subst hS
      have : Qv = f.emin - f.fracBits := by omega
      simp only [show ¬ (2 ≤ 0) by omega, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
      have hmP : (S : Rat) + 1 ≤ P := by
        have := Rat.natCast_le_natCast.mpr (show S + 1 ≤ P by omega); simpa using this
      by_cases hev : S % 2 = 0
      · simp [hev, Rat.natCast_mul]
        constructor <;> intro h <;> grind
      · simp [hev, Rat.natCast_mul]
        intro h1 h2; grind
    · simp only [hb0, ite_false] at hS
      subst hS
      have hmP : (m : Rat) + 1 ≤ P := by
        have := Rat.natCast_le_natCast.mpr (show m + 1 ≤ P by omega); simpa using this
      have hQv' : Qv = f.emin - f.fracBits + (be - 1 : Nat) := by omega
      by_cases hb1 : be = 1
      · subst hb1
        have : Qv = f.emin - f.fracBits := by omega
        simp only [show ¬ (2 ≤ 1) by omega, decide_false, Bool.false_and, Bool.false_eq_true,
          ite_false]
        by_cases hev : (P + m) % 2 = 0
        · simp [hev, Rat.natCast_mul, Rat.natCast_add]
          constructor <;> intro h <;> grind
        · simp [hev, Rat.natCast_mul, Rat.natCast_add]
          intro h1 h2; grind
      · have hlt : f.emin - f.fracBits < Qv := by omega
        by_cases hm0 : m = 0
        · subst hm0
          simp [show 2 ≤ be by omega, hF2, Rat.natCast_mul]
          have hQ1 : Qv - 1 = f.emin - f.fracBits ∨ f.emin - f.fracBits < Qv - 1 := by omega
          constructor
          · intro h; grind
          · intro h
            by_cases htP : (P : Rat) ≤ t
            · left; grind
            · right; grind
        · simp only [hm0, false_and, and_false, or_false]
          have hm1 : (1 : Rat) ≤ m := by
            have := Rat.natCast_le_natCast.mpr (show 1 ≤ m by omega); simpa using this
          by_cases hev : (P + m) % 2 = 0
          · simp [hev, hm0, Rat.natCast_add]
            constructor <;> intro h <;> grind
          · simp [hev, hm0, Rat.natCast_add]
            intro h1 h2; grind
  · -- `q ≤ 0` rounds to `+0` or to a negative value; and `roundLo > 0`
    have hq' : q ≤ 0 := Rat.not_lt.mp hq
    have lhs : (round f .nearestEven q).1 ≠ .finite false be m := by
      intro h
      by_cases h0 : q = 0
      · subst h0
        simp [round, Value.zero] at h
        omega
      · have := round_sign_of_neg f .nearestEven (Rat.lt_of_le_of_ne hq' h0)
        rw [h] at this
        simp [Value.sign] at this
    have hS1' : (1 : Rat) ≤ ((Value.finite false be m : Value f).sig : Rat) := by
      have := Rat.natCast_le_natCast.mpr hS1; simpa using this
    have hlo : 0 < ((Value.finite false be m : Value f).sig - (if (decide (2 ≤ be) && m == 0) = true
        then (1 : Rat) / 4 else 1 / 2)) * 2 ^ (Value.finite false be m : Value f).qexp := by
      apply Rat.mul_pos _ (two_zpow_pos _)
      split <;> grind
    simp only [lhs, false_iff]
    unfold inInterval
    split <;> simp <;> intro h <;> grind

end RoundInterval
end IEEEFloat
namespace IEEEFloat

/-- Flip the sign of a value. -/
def Value.negate {f : Format} : Value f → Value f
  | .finite s be m => .finite (!s) be m
  | .inf s => .inf (!s)
  | .nan s m => .nan (!s) m

namespace RoundInterval

theorem testBit_eq_div_mod (x k : Nat) : (x / 2 ^ k % 2 == 1) = x.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; by_cases h : x / 2 ^ k % 2 = 1 <;> simp [h]

theorem signMask_toNat (f : Format) : (Bits.signMask f).toNat = 2 ^ (f.e + f.fracBits) := by
  unfold Bits.signMask
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  unfold Format.width
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem neg_toNat {f : Format} (b : Bits f) :
    (Spec.neg f b).toNat = b.toNat ^^^ 2 ^ (f.e + f.fracBits) := by
  unfold Spec.neg; rw [BitVec.toNat_xor, signMask_toNat]

theorem sign_neg {f : Format} (b : Bits f) : (Spec.neg f b).sign = !b.sign := by
  unfold Bits.sign
  rw [neg_toNat, testBit_eq_div_mod, testBit_eq_div_mod, Nat.testBit_xor, Nat.testBit_two_pow]
  simp

theorem bexp_neg {f : Format} (b : Bits f) : (Spec.neg f b).bexp = b.bexp := by
  unfold Bits.bexp
  rw [neg_toNat]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : i < f.e
  · have : ¬ (f.e = i) := by omega
    simp [h, this]
  · simp [h]

theorem frac_neg {f : Format} (b : Bits f) : (Spec.neg f b).frac = b.frac := by
  unfold Bits.frac
  rw [neg_toNat, Nat.xor_mod_two_pow]
  have : 2 ^ (f.e + f.fracBits) % 2 ^ f.fracBits = 0 := by
    rw [Nat.pow_add]; exact Nat.mul_mod_left _ _
  rw [this, Nat.xor_zero]

theorem decode_neg {f : Format} (b : Bits f) : decode (Spec.neg f b) = (decode b).negate := by
  unfold decode
  rw [sign_neg, bexp_neg, frac_neg]
  split <;> (try split) <;> rfl

theorem negate_valid {f : Format} {v : Value f} (h : v.Valid) : v.negate.Valid := by
  cases v <;> exact h

theorem negate_negate {f : Format} (v : Value f) : v.negate.negate = v := by
  cases v <;> simp [Value.negate]

theorem encode_negate {f : Format} {v : Value f} (h : v.Valid) :
    encode v.negate = Spec.neg f (encode v) := by
  apply decode_injective
  rw [decode_neg, decode_encode h, decode_encode (negate_valid h)]

theorem neg_neg {f : Format} (b : Bits f) : Spec.neg f (Spec.neg f b) = b := by
  apply decode_injective
  rw [decode_neg, decode_neg, negate_negate]

end RoundInterval
end IEEEFloat

namespace IEEEFloat
namespace RoundInterval

theorem round_neg_eq (f : Format) {q : Rat} (hq : 0 < q) :
    (round f .nearestEven (-q)).1 =
      let Q := qOf f q
      let n := roundToInt .nearestEven false (q / (2 : Rat) ^ Q)
      if n = 2 ^ f.p then
        (if f.maxQuantumExp < Q + 1 then .inf true
         else .finite true (Q + 1 - (f.emin - f.fracBits) + 1).toNat 0)
      else if f.maxQuantumExp < Q then .inf true
      else if n < 2 ^ f.fracBits then .finite true 0 n
      else .finite true (Q - (f.emin - f.fracBits) + 1).toNat (n - 2 ^ f.fracBits) := by
  have h0 : -q ≠ 0 := by intro h; have : q = 0 := by grind
                         exact Rat.ne_of_gt hq this
  have h1 : -q < 0 := by grind
  have h2 : decide (-q < 0) = true := by simp [h1]
  have h3 : -(-q) = q := Rat.neg_neg q
  unfold round
  rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
  simp only [h2, ite_true, h3, qOf, overflowValue]
  have hF := Nat.two_pow_pos f.fracBits
  by_cases hn : roundToInt RoundingMode.nearestEven true (q / 2 ^ f.quantumExp (Rat'.log2 q)) = 2 ^ f.p
  · have hn' : roundToInt RoundingMode.nearestEven false (q / 2 ^ f.quantumExp (Rat'.log2 q)) = 2 ^ f.p := hn
    simp only [hn, hn', ite_true]
    by_cases ho : f.maxQuantumExp < f.quantumExp (Rat'.log2 q) + 1
    · simp [ho]
    · simp [ho]
  · have hn' : ¬ roundToInt RoundingMode.nearestEven false (q / 2 ^ f.quantumExp (Rat'.log2 q)) = 2 ^ f.p := hn
    simp only [hn, hn', ite_false]
    by_cases ho : f.maxQuantumExp < f.quantumExp (Rat'.log2 q)
    · simp [ho]
    · simp only [ho, ite_false]
      split
      · rename_i h
        have h' : roundToInt RoundingMode.nearestEven false (q / 2 ^ f.quantumExp (Rat'.log2 q)) < 2 ^ f.fracBits := h
        simp only [h', ite_true]; rfl
      · rename_i h
        have h' : ¬ roundToInt RoundingMode.nearestEven false (q / 2 ^ f.quantumExp (Rat'.log2 q)) < 2 ^ f.fracBits := h
        simp only [h', ite_false]; rfl

/-- Nearest-even rounding commutes with negation (for `q ≠ 0`; `round 0`
is `+0`). -/
theorem round_ne_neg (f : Format) {q : Rat} (hq : q ≠ 0) :
    (round f .nearestEven (-q)).1 = (round f .nearestEven q).1.negate := by
  have key : ∀ r : Rat, 0 < r →
      (round f .nearestEven (-r)).1 = (round f .nearestEven r).1.negate := by
    intro r hr
    rw [round_neg_eq f hr, round_pos_eq f hr]
    simp only [apply_ite Value.negate]
    simp only [Value.negate, Bool.not_false]
  by_cases h : q < 0
  · have hr : 0 < -q := by grind
    have := key (-q) hr
    rw [Rat.neg_neg] at this
    rw [this, negate_negate]
  · exact key q (Rat.lt_of_le_of_ne (Rat.not_lt.mp h) (Ne.symm hq))

end RoundInterval
end IEEEFloat

namespace IEEEFloat
namespace RoundInterval

theorem round_pos_facts {f : Format} (hf : f.WF) {q : Rat} (hq : 0 < q) :
    roundToInt .nearestEven false (q / (2 : Rat) ^ qOf f q) ≤ 2 ^ f.p ∧
      f.emin - f.fracBits ≤ qOf f q := by
  generalize hQ : qOf f q = Q
  have ht0 : 0 < q / (2 : Rat) ^ Q := by
    rw [Rat.div_def]; exact Rat.mul_pos hq (Rat.inv_pos.mpr (two_zpow_pos Q))
  have hne := nearEven_roundToInt (Rat.le_of_lt ht0) false
  have hqt : q = q / 2 ^ Q * 2 ^ Q := (Rat.div_mul_cancel (Rat.ne_of_gt (two_zpow_pos Q))).symm
  have hbin := (qOf_eq_iff hf ht0 Q).mp (by rw [← hqt]; exact hQ)
  exact ⟨natCast_le_of_le_add_half hne.sub_half_le hbin.1,
    by rcases hbin.2 with h | ⟨h, _⟩ <;> omega⟩

/-- Nearest-even rounding always produces a valid value. -/
theorem round_ne_valid {f : Format} (hf : f.WF) (q : Rat) : (round f .nearestEven q).1.Valid := by
  have hmax := Fmt.maxBExp_eq hf
  have hpP := Fmt.pow_p hf
  have hP := Nat.two_pow_pos f.fracBits
  have e1 : f.maxQuantumExp = (f.bias : Int) - f.fracBits := rfl
  have e2 : f.emin = 1 - (f.bias : Int) := rfl
  have pos : ∀ r : Rat, 0 < r → (round f .nearestEven r).1.Valid := by
    intro r hr
    obtain ⟨h1, h2⟩ := round_pos_facts hf hr
    rw [round_pos_eq f hr]
    simp only
    generalize roundToInt .nearestEven false (r / (2 : Rat) ^ qOf f r) = n at h1 ⊢
    generalize qOf f r = Q at h2 ⊢
    repeat' split
    all_goals first
      | trivial
      | (simp only [Value.Valid]; omega)
  by_cases h0 : q = 0
  · subst h0
    simp only [round, ite_true, Value.zero, Value.Valid]
    omega
  by_cases hn : q < 0
  · have hr : 0 < -q := by grind
    have := round_ne_neg f (show -q ≠ 0 by grind)
    rw [Rat.neg_neg] at this
    rw [this]
    exact negate_valid (pos _ hr)
  · exact pos q (Rat.lt_of_le_of_ne (Rat.not_lt.mp hn) (Ne.symm h0))

theorem roundBits_fst (f : Format) (rm : RoundingMode) (q : Rat) :
    (roundBits f rm q).1 = encode (round f rm q).1 := by
  unfold roundBits; cases round f rm q; rfl

theorem roundBits_eq_iff_round_eq {f : Format} (hf : f.WF) (q : Rat) (b : Bits f) :
    (roundBits f .nearestEven q).1 = b ↔ (round f .nearestEven q).1 = decode b := by
  rw [roundBits_fst]
  constructor
  · intro h; rw [← h, decode_encode (round_ne_valid hf q)]
  · intro h; rw [h, encode_decode]

/-- **The rounding interval, on bits.** For a positive nonzero finite `b`,
`q` rounds (nearest-even) to `b` iff `q` lies in the rounding interval of
`b`. -/
theorem roundBits_ne_eq_iff {f : Format} (hf : f.WF) {b : Bits f} {be m : Nat}
    (hb : decode b = .finite false be m) (hnz : be ≠ 0 ∨ m ≠ 0) (q : Rat) :
    (roundBits f .nearestEven q).1 = b ↔
      inInterval (decode b).roundLo (decode b).roundHi (decode b).roundClosed q = true := by
  have hv := decode_valid b
  rw [hb] at hv
  rw [roundBits_eq_iff_round_eq hf, hb]
  exact round_ne_eq_iff hf hv.1 hv.2 hnz q

/-- Nearest-even rounding of bits commutes with negation (`q ≠ 0`). -/
theorem roundBits_ne_neg {f : Format} (hf : f.WF) {q : Rat} (hq : q ≠ 0) :
    (roundBits f .nearestEven (-q)).1 = Spec.neg f (roundBits f .nearestEven q).1 := by
  rw [roundBits_fst, roundBits_fst, round_ne_neg f hq, encode_negate (round_ne_valid hf q)]

theorem roundBits_zero (f : Format) (rm : RoundingMode) :
    (roundBits f rm 0).1 = encode (Value.zero false : Value f) := by
  rw [roundBits_fst]; simp [round]

theorem inInterval_self {f : Format} {be m : Nat} :
    inInterval (Value.finite false be m : Value f).roundLo (Value.finite false be m : Value f).roundHi
      (Value.finite false be m : Value f).roundClosed
      ((Value.finite false be m : Value f).sig * 2 ^ (Value.finite false be m : Value f).qexp) = true := by
  unfold inInterval Value.roundLo Value.roundHi
  have h1 := mul_two_zpow_lt_iff (a := ((Value.finite false be m : Value f).sig : Rat) -
    (if (Value.finite false be m : Value f).lowerGapHalf then 1/4 else 1/2))
    (b := (Value.finite false be m : Value f).sig) (Value.finite false be m : Value f).qexp
  have h2 := mul_two_zpow_lt_iff (a := ((Value.finite false be m : Value f).sig : Rat))
    (b := (Value.finite false be m : Value f).sig + 1/2) (Value.finite false be m : Value f).qexp
  have h3 : ((Value.finite false be m : Value f).sig : Rat) -
      (if (Value.finite false be m : Value f).lowerGapHalf then 1/4 else 1/2) <
      (Value.finite false be m : Value f).sig := by split <;> grind
  have h4 : ((Value.finite false be m : Value f).sig : Rat) < (Value.finite false be m : Value f).sig + 1/2 := by grind
  split <;> simp [Rat.le_of_lt (h1.mpr h3), Rat.le_of_lt (h2.mpr h4), h1.mpr h3, h2.mpr h4]

/-- A representable value rounds to itself (both zeros give `+0`). -/
theorem roundBits_exact {f : Format} (hf : f.WF) {be m : Nat} (hbe : be < f.maxBExp)
    (hm : m < 2 ^ f.fracBits) :
    (roundBits f .nearestEven ((Value.finite false be m : Value f).sig *
      2 ^ (Value.finite false be m : Value f).qexp)).1 = encode (Value.finite false be m : Value f) := by
  by_cases hz : be = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := hz
    have : ((Value.finite false 0 0 : Value f).sig : Rat) = 0 := by simp [Value.sig]
    rw [this, Rat.zero_mul, roundBits_zero]; rfl
  · have hnz : be ≠ 0 ∨ m ≠ 0 := by omega
    rw [roundBits_eq_iff_round_eq hf, decode_encode (v := (Value.finite false be m : Value f)) ⟨hbe, hm⟩, round_ne_eq_iff hf hbe hm hnz]
    exact inInterval_self

end RoundInterval
end IEEEFloat
