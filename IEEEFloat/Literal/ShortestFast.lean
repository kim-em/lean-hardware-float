/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Shortest
public import IEEEFloat.Literal.RoundNatCorrect

@[expose] public section

/-!
# The shortest-decimal search on natural numbers

`shortestCore` (`IEEEFloat/Literal/Shortest.lean`) runs its search with
exact rationals.  Each normalisation takes a gcd, and at the x87 format,
whose values reach `2^±16445`, that makes a call take several
milliseconds.  `shortestCoreFast` computes the same pair with natural
numbers only (`shortestCoreFast_eq`):

* the number of decimal digits (`numDigits10Fast`) is estimated from the
  binary logarithm and checked against powers of ten, so `decExp` does not
  divide by 10 once per digit (`numDigits10Fast_eq`);
* at each grid `10^n`, the value, the ends of the rounding interval and
  the grid step are multiplied by the positive rational
  `4 · 2^max(0,-Q) · 10^max(0,-n)`, which makes all four natural numbers;
  `candAt` is invariant under this scaling (`candAtG_scale`), and on
  natural numbers it is `candAtN`, one division and a few products
  (`candAtG_nat`).

Nothing about the printed result changes: the printers that use it state
their output with `toShortestDec` and prove the compiled form equal.  The
binary64 and binary32 printer `toShortestDecimal` is compiled as
`toShortestDecimalImpl` (`toShortestDecimal_eq_impl`).
-/

namespace IEEEFloat
namespace Literal
open RoundInterval

/-! ## Digit counts -/

theorem numDigits_eq_of_bounds {n k : Nat} (hk : 1 ≤ k) (h1 : 10 ^ (k - 1) ≤ n) (h2 : n < 10 ^ k) :
    numDigits 10 n = k := by
  have a := (lt_pow_iff_numDigits_le (b := 10) (by decide) n hk).1 h2
  refine Nat.le_antisymm a (Nat.not_lt.mp fun hlt => ?_)
  by_cases hk1 : k = 1
  · have := numDigits_pos (b := 10) (by decide) n; lia
  · have := (lt_pow_iff_numDigits_le (b := 10) (by decide) n (k := k - 1) (by lia)).2 (by lia)
    lia

/-- `numDigits 10 n` from an estimate `⌊log₂ n · 0.30103⌋ + 1`, checked
against powers of ten (with `numDigits` as the fallback, never taken). -/
def numDigits10Fast (n : Nat) : Nat :=
  let k := n.log2 * 78913 / 262144 + 1
  if 10 ^ (k - 1) ≤ n ∧ n < 10 ^ k then k
  else if 10 ^ k ≤ n ∧ n < 10 ^ (k + 1) then k + 1
  else if 10 ^ (k + 1) ≤ n ∧ n < 10 ^ (k + 2) then k + 2
  else numDigits 10 n

theorem numDigits10Fast_eq (n : Nat) : numDigits10Fast n = numDigits 10 n := by
  unfold numDigits10Fast
  simp only
  split
  · rename_i h; exact (numDigits_eq_of_bounds (by lia) h.1 h.2).symm
  · split
    · rename_i h; exact (numDigits_eq_of_bounds (by lia) h.1 h.2).symm
    · split
      · rename_i h; exact (numDigits_eq_of_bounds (by lia) h.1 h.2).symm
      · rfl

/-! ## The candidate at a grid, on natural numbers -/

/-- `candAt` with the grid step `g` given directly. -/
private def candAtG (x lo hi : Rat) (closed : Bool) (g : Rat) : Option Nat :=
  let d := (x / g).floor.toNat
  let in1 := inInterval lo hi closed ((d : Rat) * g)
  let in2 := inInterval lo hi closed (((d + 1 : Nat) : Rat) * g)
  if in1 && in2 then
    if x - (d : Rat) * g < ((d + 1 : Nat) : Rat) * g - x then some d
    else if ((d + 1 : Nat) : Rat) * g - x < x - (d : Rat) * g then some (d + 1)
    else if d % 2 = 0 then some d else some (d + 1)
  else if in1 then some d
  else if in2 then some (d + 1)
  else none

private theorem candAt_eq_candAtG (x lo hi : Rat) (closed : Bool) (n : Int) :
    candAt x lo hi closed n = candAtG x lo hi closed (10 ^ n) := rfl

/-- `inInterval` on natural numbers. -/
def inIntervalN (lo hi : Nat) (closed : Bool) (q : Nat) : Bool :=
  if closed then decide (lo ≤ q) && decide (q ≤ hi) else decide (lo < q) && decide (q < hi)

/-- `candAtG` on natural numbers: `x - d·g < (d+1)·g - x` is
`2x < (2d+1)·g`. -/
def candAtN (x lo hi g : Nat) (closed : Bool) : Option Nat :=
  let d := x / g
  let in1 := inIntervalN lo hi closed (d * g)
  let in2 := inIntervalN lo hi closed ((d + 1) * g)
  if in1 && in2 then
    if 2 * x < (2 * d + 1) * g then some d
    else if (2 * d + 1) * g < 2 * x then some (d + 1)
    else if d % 2 = 0 then some d else some (d + 1)
  else if in1 then some d
  else if in2 then some (d + 1)
  else none

theorem inInterval_mul {c : Rat} (hc : 0 < c) (lo hi q : Rat) (cl : Bool) :
    inInterval (c * lo) (c * hi) cl (c * q) = inInterval lo hi cl q := by
  have hle : ∀ a b : Rat, c * a ≤ c * b ↔ a ≤ b := fun a b => by
    rw [← Rat.not_lt, ← Rat.not_lt, Rat.mul_lt_mul_left hc]
  unfold inInterval
  simp only [hle, Rat.mul_lt_mul_left hc]

theorem mul_div_mul_left' {c : Rat} (hc : c ≠ 0) (x g : Rat) : c * x / (c * g) = x / g := by
  by_cases hg : g = 0
  · subst hg; simp [Rat.div_def]
  · rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    have : c * c⁻¹ = 1 := Rat.mul_inv_cancel c hc
    grind

/-- `candAtG` is invariant under scaling by a positive rational. -/
private theorem candAtG_scale {c : Rat} (hc : 0 < c) (x lo hi g : Rat) (cl : Bool) :
    candAtG (c * x) (c * lo) (c * hi) cl (c * g) = candAtG x lo hi cl g := by
  unfold candAtG
  dsimp only
  rw [mul_div_mul_left' (Rat.ne_of_gt hc)]
  generalize (x / g).floor.toNat = d
  have e1 : ((d : Nat) : Rat) * (c * g) = c * ((d : Rat) * g) := by grind
  have e2 : ((d + 1 : Nat) : Rat) * (c * g) = c * (((d + 1 : Nat) : Rat) * g) := by grind
  rw [e1, e2, inInterval_mul hc, inInterval_mul hc]
  have l1 : c * x - c * ((d : Rat) * g) < c * (((d + 1 : Nat) : Rat) * g) - c * x ↔
      x - (d : Rat) * g < ((d + 1 : Nat) : Rat) * g - x := by
    rw [show c * x - c * ((d : Rat) * g) = c * (x - (d : Rat) * g) by grind,
      show c * (((d + 1 : Nat) : Rat) * g) - c * x = c * (((d + 1 : Nat) : Rat) * g - x) by grind,
      Rat.mul_lt_mul_left hc]
  have l2 : c * (((d + 1 : Nat) : Rat) * g) - c * x < c * x - c * ((d : Rat) * g) ↔
      ((d + 1 : Nat) : Rat) * g - x < x - (d : Rat) * g := by
    rw [show c * x - c * ((d : Rat) * g) = c * (x - (d : Rat) * g) by grind,
      show c * (((d + 1 : Nat) : Rat) * g) - c * x = c * (((d + 1 : Nat) : Rat) * g - x) by grind,
      Rat.mul_lt_mul_left hc]
  simp only [l1, l2]

theorem inInterval_natCast (lo hi q : Nat) (cl : Bool) :
    inInterval (lo : Rat) (hi : Rat) cl (q : Rat) = inIntervalN lo hi cl q := by
  unfold inInterval inIntervalN
  simp only [Rat.natCast_le_natCast, Rat.natCast_lt_natCast]

/-- On natural numbers, `candAtG` is `candAtN`. -/
private theorem candAtG_nat (x lo hi g : Nat) (hg : 0 < g) (cl : Bool) :
    candAtG (x : Rat) (lo : Rat) (hi : Rat) cl (g : Rat) = candAtN x lo hi g cl := by
  unfold candAtG candAtN
  dsimp only
  rw [LitConv.floor_toNat_natDiv hg]
  generalize x / g = d
  rw [← Rat.natCast_mul, ← Rat.natCast_mul, inInterval_natCast, inInterval_natCast]
  have l1 : (x : Rat) - ((d * g : Nat) : Rat) < (((d + 1) * g : Nat) : Rat) - x ↔
      2 * x < (2 * d + 1) * g := by
    rw [← Rat.natCast_lt_natCast (a := 2 * x)]
    simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat]
    constructor <;> intro h <;> grind
  have l2 : (((d + 1) * g : Nat) : Rat) - x < (x : Rat) - ((d * g : Nat) : Rat) ↔
      (2 * d + 1) * g < 2 * x := by
    rw [← Rat.natCast_lt_natCast (b := 2 * x)]
    simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat]
    constructor <;> intro h <;> grind
  simp only [l1, l2]

/-! ## The scaled search -/

/-- `b^z` for an integer `z`, as a quotient of naturals. -/
theorem zpow_eq_natDiv (b : Nat) (z : Int) :
    ((b : Nat) : Rat) ^ z = ((b ^ z.toNat : Nat) : Rat) / ((b ^ (-z).toNat : Nat) : Rat) := by
  rcases Int.le_total 0 z with h | h
  · have h0 : (-z).toNat = 0 := by lia
    have hz : z = (z.toNat : Int) := by lia
    rw [h0, Nat.pow_zero]
    conv => lhs; rw [hz]
    rw [zpow_natCast', Rat.div_def]
    have h1 : ((1 : Nat) : Rat)⁻¹ = 1 := Rat.inv_eq_of_mul_eq_one (by simp)
    rw [h1, Rat.mul_one]
  · have h0 : z.toNat = 0 := by lia
    have hz : z = -((-z).toNat : Int) := by lia
    rw [h0, Nat.pow_zero]
    conv => lhs; rw [hz]
    rw [zpow_neg_natCast]
    simp

/-- The candidate at the grid `10^n`, on the values scaled by
`4 · 2^max(0,-Q) · 10^max(0,-n)`: `X`, `LO`, `HI` are `4·M`, `4·M - L`,
`4·M + 2` times `2^max(0,Q)`, and `P'` is `2^max(0,-Q)`. -/
def candScaled (X LO HI P' : Nat) (closed : Bool) (n : Int) : Option Nat :=
  let T' := 10 ^ (-n).toNat
  candAtN (X * T') (LO * T') (HI * T') (4 * 10 ^ n.toNat * P') closed

theorem natCast_pos_pow {b : Nat} (hb : 0 < b) (k : Nat) : (0 : Rat) < ((b ^ k : Nat) : Rat) :=
  Rat.natCast_pos.mpr (Nat.pow_pos hb)

/-- `candAt` on a value `M · 2^Q` with the interval `[(M - L/4)·2^Q, (M + 1/2)·2^Q]`
is `candScaled`. -/
theorem candAt_eq_candScaled (M L : Nat) (Q n : Int) (hL : L ≤ 4 * M) (closed : Bool) :
    candAt ((M : Rat) * 2 ^ Q) (((M : Rat) - (L : Rat) / 4) * 2 ^ Q) (((M : Rat) + 1 / 2) * 2 ^ Q)
        closed n =
      candScaled (4 * M * 2 ^ Q.toNat) ((4 * M - L) * 2 ^ Q.toNat) ((4 * M + 2) * 2 ^ Q.toNat)
        (2 ^ (-Q).toNat) closed n := by
  rw [candAt_eq_candAtG]
  unfold candScaled
  dsimp only
  obtain ⟨k, hk⟩ : ∃ k, 4 * M = k + L := ⟨4 * M - L, by lia⟩
  rw [show 4 * M - L = k by lia]
  have hg : 0 < 4 * 10 ^ n.toNat * 2 ^ (-Q).toNat :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  rw [← candAtG_nat _ _ _ _ hg]
  have hP' := natCast_pos_pow (b := 2) (by decide) (-Q).toNat
  have hT' := natCast_pos_pow (b := 10) (by decide) (-n).toNat
  have hc : (0 : Rat) < 4 * ((2 ^ (-Q).toNat : Nat) : Rat) * ((10 ^ (-n).toNat : Nat) : Rat) :=
    Rat.mul_pos (Rat.mul_pos (by decide) hP') hT'
  rw [← candAtG_scale hc]
  have e2 : (2 : Rat) ^ Q = ((2 ^ Q.toNat : Nat) : Rat) / ((2 ^ (-Q).toNat : Nat) : Rat) :=
    zpow_eq_natDiv 2 Q
  have e10 : (10 : Rat) ^ n = ((10 ^ n.toNat : Nat) : Rat) / ((10 ^ (-n).toNat : Nat) : Rat) :=
    zpow_eq_natDiv 10 n
  rw [e2, e10]
  have hM : (M : Rat) * 4 = (k : Rat) + (L : Rat) := by
    rw [← Rat.natCast_ofNat, ← Rat.natCast_mul, ← Rat.natCast_add]; congr 1; lia
  simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat]
  generalize ((2 ^ Q.toNat : Nat) : Rat) = P at *
  generalize ((2 ^ (-Q).toNat : Nat) : Rat) = P' at *
  generalize ((10 ^ n.toNat : Nat) : Rat) = T at *
  generalize ((10 ^ (-n).toNat : Nat) : Rat) = T' at *
  have i1 : P' * P'⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hP')
  have i2 : T' * T'⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hT')
  have i4 : (4 : Rat) * 4⁻¹ = 1 := Rat.mul_inv_cancel 4 (by decide)
  simp only [Rat.div_def]
  congr 1 <;> grind

/-- `searchK` with `candScaled`. -/
def searchKN (X LO HI P' : Nat) (closed : Bool) (j : Int) : Nat → Nat → Option (Nat × Nat)
  | k, 0 => (candScaled X LO HI P' closed (j - k + 1)).map (·, k)
  | k, fuel + 1 =>
    match candScaled X LO HI P' closed (j - k + 1) with
    | some c => some (c, k)
    | none => searchKN X LO HI P' closed j (k + 1) fuel

theorem searchK_eq_searchKN {x lo hi : Rat} {X LO HI P' : Nat} {closed : Bool}
    (h : ∀ n, candAt x lo hi closed n = candScaled X LO HI P' closed n) (j : Int) (k fuel : Nat) :
    searchK x lo hi closed j k fuel = searchKN X LO HI P' closed j k fuel := by
  induction fuel generalizing k with
  | zero => simp only [searchK, searchKN, h]
  | succ fuel ih =>
    simp only [searchK, searchKN, h]
    cases candScaled X LO HI P' closed (j - k + 1) with
    | some c => rfl
    | none => exact ih (k + 1)

/-! ## The decimal exponent of a quotient, on natural numbers -/

/-- `10^k ≤ n / d`, on natural numbers. -/
@[inline] def tenPowLe (k : Int) (n d : Nat) : Bool :=
  if 0 ≤ k then decide (10 ^ k.toNat * d ≤ n) else decide (d ≤ n * 10 ^ (-k).toNat)

theorem tenPowLe_iff (k : Int) {n d : Nat} (hd : 0 < d) :
    tenPowLe k n d = true ↔ (10 : Rat) ^ k ≤ (n : Rat) / d := by
  rw [show (10 : Rat) = ((10 : Nat) : Rat) from rfl, zpow_eq_natDiv,
    natCast_div_le_iff (Nat.pow_pos (by decide)) hd]
  unfold tenPowLe
  split
  · have : (-k).toNat = 0 := by lia
    rw [this, Nat.pow_zero, Nat.mul_one]; simp
  · have : k.toNat = 0 := by lia
    rw [this, Nat.pow_zero, Nat.one_mul]; simp

/-- `⌊log₁₀ (n / d)⌋` for `n, d > 0` (`decExp`), on natural numbers: no
rational is formed. -/
def decExpN (n d : Nat) : Int :=
  let k : Int := ((numDigits10Fast n - 1 : Nat) : Int) - ((numDigits10Fast d - 1 : Nat) : Int)
  if tenPowLe k n d then k else k - 1

theorem decExpN_spec {n d : Nat} (hn : 0 < n) (hd : 0 < d) :
    (10 : Rat) ^ decExpN n d ≤ (n : Rat) / d ∧ (n : Rat) / d < (10 : Rat) ^ (decExpN n d + 1) := by
  have hn1 := numDigits_lower hn
  have hn2 := lt_pow_numDigits (b := 10) (by decide) n
  have hd1 := numDigits_lower hd
  have hd2 := lt_pow_numDigits (b := 10) (by decide) d
  have pn := numDigits_pos (b := 10) (by decide) n
  have pd := numDigits_pos (b := 10) (by decide) d
  unfold decExpN
  simp only [numDigits10Fast_eq]
  generalize ha : numDigits 10 n = a at hn1 hn2 pn ⊢
  generalize hc : numDigits 10 d = c at hd1 hd2 pd ⊢
  have hp : ∀ k, 0 < 10 ^ k := fun k => Nat.pow_pos (by decide)
  have hup : (n : Rat) / d < (10 : Rat) ^ (((a - 1 : Nat) : Int) - ((c - 1 : Nat) : Int) + 1) := by
    rw [show ((a - 1 : Nat) : Int) - ((c - 1 : Nat) : Int) + 1 = ((a : Nat) : Int) - ((c - 1 : Nat) : Int)
      by lia, ten_zpow_sub_nat, natCast_div_lt_iff hd (hp _)]
    exact Nat.mul_lt_mul_of_lt_of_le hn2 hd1 hd
  have hlo : (10 : Rat) ^ (((a - 1 : Nat) : Int) - ((c - 1 : Nat) : Int) - 1) < (n : Rat) / d := by
    rw [show ((a - 1 : Nat) : Int) - ((c - 1 : Nat) : Int) - 1 = ((a - 1 : Nat) : Int) - ((c : Nat) : Int)
      by lia, ten_zpow_sub_nat, natCast_div_lt_iff (hp _) hd]
    exact Nat.mul_lt_mul_of_le_of_lt hn1 hd2 hn
  split
  · rename_i h; exact ⟨(tenPowLe_iff _ hd).1 h, hup⟩
  · rename_i h
    refine ⟨Rat.le_of_lt hlo, ?_⟩
    rw [Int.sub_add_cancel]
    exact Rat.not_le.mp (fun h' => h ((tenPowLe_iff _ hd).2 h'))

theorem decExp_unique {x : Rat} {a b : Int} (ha : (10 : Rat) ^ a ≤ x ∧ x < 10 ^ (a + 1))
    (hb : (10 : Rat) ^ b ≤ x ∧ x < 10 ^ (b + 1)) : a = b := by
  rcases Int.lt_trichotomy a b with h | h | h
  · have := ten_zpow_le_iff.2 (show a + 1 ≤ b by lia)
    exact absurd (Rat.le_trans this hb.1) (Rat.not_le.mpr ha.2)
  · exact h
  · have := ten_zpow_le_iff.2 (show b + 1 ≤ a by lia)
    exact absurd (Rat.le_trans this ha.1) (Rat.not_le.mpr hb.2)

theorem decExpN_eq {n d : Nat} (hn : 0 < n) (hd : 0 < d) : decExpN n d = decExp ((n : Rat) / d) := by
  have hx : (0 : Rat) < (n : Rat) / d := by
    rw [Rat.lt_div_iff (Rat.natCast_pos.mpr hd), Rat.zero_mul]; exact Rat.natCast_pos.mpr hn
  exact decExp_unique (decExpN_spec hn hd) (decExp_spec hx)

/-- The decimal exponent of `magnitude b`, on natural numbers. -/
theorem decExpN_magnitude {f : Format} (b : Bits f) (h : ¬(absValue b).sig = 0) :
    decExpN ((absValue b).sig * 2 ^ (absValue b).qexp.toNat) (2 ^ (-(absValue b).qexp).toNat) =
      decExp (magnitude b) := by
  rw [decExpN_eq (Nat.mul_pos (by lia) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))]
  congr 1
  unfold magnitude
  rw [two_zpow_eq, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.mul_assoc]

/-- `shortestCore` on natural numbers. -/
def shortestCoreFast {f : Format} (b : Bits f) : Nat × Int :=
  let v := absValue b
  if v.sig = 0 then (0, 0) else
  let j := decExpN (v.sig * 2 ^ v.qexp.toNat) (2 ^ (-v.qexp).toNat)
  let K := (j - min v.qexp 0 + 1).toNat
  let M := v.sig
  let L := if v.lowerGapHalf then 1 else 2
  let P := 2 ^ v.qexp.toNat
  match searchKN (4 * M * P) ((4 * M - L) * P) ((4 * M + 2) * P) (2 ^ (-v.qexp).toNat)
      v.roundClosed j 1 (K - 1) with
  | some (c, k) => strip10 c c (j - k + 1)
  | none => (0, 0)

theorem shortestCoreFast_eq {f : Format} (b : Bits f) : shortestCoreFast b = shortestCore b := by
  unfold shortestCoreFast shortestCore
  dsimp only
  split
  · rfl
  · rename_i hnz
    rw [decExpN_magnitude b hnz]
    have hlo : (absValue b).roundLo =
        (((absValue b).sig : Rat) - (((if (absValue b).lowerGapHalf then 1 else 2 : Nat)) : Rat) / 4) *
          2 ^ (absValue b).qexp := by
      unfold Value.roundLo; congr 2; split <;> grind
    rw [searchK_eq_searchKN (X := 4 * (absValue b).sig * 2 ^ (absValue b).qexp.toNat)
      (LO := (4 * (absValue b).sig - if (absValue b).lowerGapHalf then 1 else 2) *
        2 ^ (absValue b).qexp.toNat)
      (HI := (4 * (absValue b).sig + 2) * 2 ^ (absValue b).qexp.toNat)
      (P' := 2 ^ (-(absValue b).qexp).toNat) (fun n => by
        rw [hlo]
        exact candAt_eq_candScaled _ _ _ _ (by split <;> lia) _)]
    generalize searchKN _ _ _ _ _ _ _ _ = r
    rcases r with _ | ⟨c, k⟩ <;> rfl

/-! ## The compiled binary64 and binary32 printer -/

/-- `toShortestDecimal` with the search on natural numbers. -/
def toShortestDecimalImpl (f : Format) (b : Bits f) (suffix : Bool := false) : String :=
  if b.bexp = f.maxBExp then String.ofList (toHexChars b) else
  let r := shortestCoreFast b
  String.ofList ((⟨b.sign, r.1, r.2⟩ : Decimal).render suffix)

/-- Compiled code runs the search on natural numbers: the rational search
normalises every product and quotient by a gcd, and from Lean v4.38.0 the
runtime's big-number gcd is Euclid's algorithm in Lean, slow at the sizes of
binary64. -/
-- rc1 workaround: core Nat.gcd/div are slow without GMP (lean4#16240). Once core has a fast
-- gcd (lean4#17322 / lean4#17339) and faster division, re-measure litbench and delete
-- `toShortestDecimalImpl` and this lemma (and their entry in
-- tests/HardwareFloatTest/LiteralCsimpCheck.lean) if the plain definition is within budget.
@[csimp] theorem toShortestDecimal_eq_impl : @toShortestDecimal = @toShortestDecimalImpl := by
  funext f b suffix
  unfold toShortestDecimal toShortestDecimalImpl toShortestDec
  rw [shortestCoreFast_eq]
  split <;> rfl

end Literal
end IEEEFloat
