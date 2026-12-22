/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.ShortestFast

@[expose] public section

/-!
# The natural-number shortest search without a power of ten per grid

`shortestCoreFast` (`IEEEFloat/Literal/ShortestFast.lean`) builds
`10^|n|` at every grid `10^n` it tries, and its decimal exponent builds up
to five more powers of ten.  At the x87 and binary128 formats these have
about 16 000 bits.  `shortestCoreInc` computes the same pair
(`shortestCoreInc_eq`) with two powers of ten for the decimal exponent
(`decExpPow`, one each for the digits of the numerator `M · 2^max(0,Q)` and
the denominator `2^max(0,-Q)`; one of the two is at most the significand
`M`, so its power is small) and none in the search (`searchKS`):

* the candidate at a grid is unchanged when the value, the ends of the
  interval and the grid step are all multiplied by the same positive
  integer (`candAtN_scale`), so every grid `10^n` with `n ≤ j` is scaled to
  the step `4 · 10^max(0,j) · 2^max(0,-Q)` of the first one, and going one
  grid finer multiplies the scale by ten (`searchKN_eq_searchKS`);
* `decExpPow` returns `10^|j|` with the exponent `j`, from the powers
  `10^(digits - 1)` that count the digits of the numerator and the
  denominator (`digitsPow`, `decExpPow_eq`).

rc1 workaround: core `Nat.pow` and big-number multiplication are slow
without GMP (lean4#16240), and these powers of ten made the x87 and
binary128 shortest printers 2.5 to 4 times slower than on v4.37.0.  Once
core big-number arithmetic is fast again, re-measure litbench and delete
this module (and its imports in `X86Float/X87/Literal/Print.lean`,
`AArch64Float/F128/Literal/Print.lean`, `IEEEFloat/Types.lean` (back to
`ShortestFast`) and `IEEEFloat.lean`, and its entries in
`tests/HardwareFloatTest/LiteralCsimpCheck.lean`, where the generic
printer goes back to `toShortestDecimalImpl`) if `shortestCoreFast` is
within budget.
-/

namespace IEEEFloat
namespace Literal

/-! ## Digit counts with their power of ten -/

/-- `(numDigits 10 n, 10 ^ (numDigits 10 n - 1))`, with one power of ten
(`numDigits10Fast` with the power kept). -/
def digitsPow (n : Nat) : Nat × Nat :=
  let k := n.log2 * 78913 / 262144 + 1
  let p := 10 ^ (k - 1)
  if p ≤ n ∧ n < 10 * p then (k, p)
  else if 10 * p ≤ n ∧ n < 100 * p then (k + 1, 10 * p)
  else (numDigits 10 n, 10 ^ (numDigits 10 n - 1))

theorem digitsPow_eq (n : Nat) : digitsPow n = (numDigits 10 n, 10 ^ (numDigits 10 n - 1)) := by
  unfold digitsPow
  dsimp only
  generalize hk0 : n.log2 * 78913 / 262144 + 1 = k
  have hk : 1 ≤ k := by lia
  split
  · rename_i h
    have e1 : 10 * 10 ^ (k - 1) = 10 ^ k := by
      rw [← Nat.pow_succ']; congr 1; lia
    rw [numDigits_eq_of_bounds (by lia) h.1 (e1 ▸ h.2)]
  · split
    · rename_i _ h
      have e1 : 10 * 10 ^ (k - 1) = 10 ^ (k + 1 - 1) := by
        rw [← Nat.pow_succ']; congr 1; lia
      have e2 : 100 * 10 ^ (k - 1) = 10 ^ (k + 1) := by
        rw [show (100 : Nat) = 10 ^ 2 from rfl, ← Nat.pow_add]; congr 1; lia
      rw [numDigits_eq_of_bounds (k := k + 1) (by lia) (e1 ▸ h.1) (e2 ▸ h.2), e1]
    · rfl

/-! ## The decimal exponent with its power of ten -/

/-- `tenPowLe` on the exponent `x - y`, from `10^x` and `10^y`. -/
theorem tenPowLe_sub (x y n d : Nat) :
    tenPowLe ((x : Int) - (y : Int)) n d = decide (10 ^ x * d ≤ n * 10 ^ y) := by
  unfold tenPowLe
  have h10 : ∀ k, 0 < 10 ^ k := fun k => Nat.pow_pos (by decide)
  split
  · rename_i h
    rw [show ((x : Int) - (y : Int)).toNat = x - y by lia]
    have e : 10 ^ x = 10 ^ (x - y) * 10 ^ y := by rw [← Nat.pow_add]; congr 1; lia
    rw [e, Nat.mul_right_comm]
    exact decide_eq_decide.mpr (Nat.mul_le_mul_right_iff (h10 y)).symm
  · rename_i h
    rw [show (-((x : Int) - (y : Int))).toNat = y - x by lia]
    have e : 10 ^ y = 10 ^ (y - x) * 10 ^ x := by rw [← Nat.pow_add]; congr 1; lia
    rw [e, ← Nat.mul_assoc, Nat.mul_comm (10 ^ x) d]
    exact decide_eq_decide.mpr (Nat.mul_le_mul_right_iff (h10 x)).symm

/-- `decExpN n d` and `10 ^ |decExpN n d|`, from the powers of ten that
count the digits of `n` and `d`. -/
def decExpPow (n d : Nat) : Int × Nat :=
  let (a, pn) := digitsPow n
  let (c, pd) := digitsPow d
  let k : Int := ((a - 1 : Nat) : Int) - ((c - 1 : Nat) : Int)
  if pn * d ≤ n * pd then (k, if 0 ≤ k then pn / pd else pd / pn)
  else (k - 1, if 0 < k then pn / (10 * pd) else 10 * pd / pn)

theorem decExpPow_eq (n d : Nat) : decExpPow n d = (decExpN n d, 10 ^ (decExpN n d).natAbs) := by
  unfold decExpPow decExpN
  rw [digitsPow_eq, digitsPow_eq, numDigits10Fast_eq, numDigits10Fast_eq]
  dsimp only
  generalize numDigits 10 n - 1 = x
  generalize numDigits 10 d - 1 = y
  rw [tenPowLe_sub]
  by_cases h : 10 ^ x * d ≤ n * 10 ^ y
  · simp only [h, decide_true, ↓reduceIte]
    split
    · rename_i hk
      rw [Nat.pow_div (by lia) (by decide)]
      congr 2; lia
    · rename_i hk
      rw [Nat.pow_div (by lia) (by decide)]
      congr 2; lia
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hk
      rw [← Nat.pow_succ', Nat.pow_div (by lia) (by decide)]
      congr 2; lia
    · rename_i hk
      rw [← Nat.pow_succ', Nat.pow_div (by lia) (by decide)]
      congr 2; lia

/-! ## The search with the scale carried -/

/-- `candAtN` is unchanged when all four numbers are multiplied by `c > 0`. -/
theorem candAtN_scale {c : Nat} (hc : 0 < c) (x lo hi g : Nat) (cl : Bool) :
    candAtN (c * x) (c * lo) (c * hi) (c * g) cl = candAtN x lo hi g cl := by
  unfold candAtN inIntervalN
  rw [Nat.mul_div_mul_left x g hc]
  generalize x / g = d
  have e1 : d * (c * g) = c * (d * g) := Nat.mul_left_comm d c g
  have e2 : (d + 1) * (c * g) = c * ((d + 1) * g) := Nat.mul_left_comm (d + 1) c g
  have e3 : (2 * d + 1) * (c * g) = c * ((2 * d + 1) * g) := Nat.mul_left_comm (2 * d + 1) c g
  have e4 : 2 * (c * x) = c * (2 * x) := Nat.mul_left_comm 2 c x
  simp only [e1, e2, e3, e4, Nat.mul_le_mul_left_iff hc, Nat.mul_lt_mul_left hc]

/-- `searchKN` with every grid scaled to the step of the first one: at the
`k`-th grid, `10^(j - k + 1)`, the value and the interval are multiplied
by `A`, which starts at `10^max(0,-j)` and is multiplied by ten per grid. -/
def searchKS (X LO HI G : Nat) (closed : Bool) : Nat → Nat → Nat → Option (Nat × Nat)
  | A, k, 0 => (candAtN (X * A) (LO * A) (HI * A) G closed).map (·, k)
  | A, k, fuel + 1 =>
    match candAtN (X * A) (LO * A) (HI * A) G closed with
    | some c => some (c, k)
    | none => searchKS X LO HI G closed (10 * A) (k + 1) fuel

/-- The candidate at a grid `10^n` with `n ≤ j`, scaled to the step of the
grid `10^j`. -/
theorem candScaled_eq_scaled (X LO HI P' : Nat) (closed : Bool) {j n : Int} (hn : n ≤ j) :
    candScaled X LO HI P' closed n =
      candAtN (X * 10 ^ ((j.toNat : Int) - n).toNat) (LO * 10 ^ ((j.toNat : Int) - n).toNat)
        (HI * 10 ^ ((j.toNat : Int) - n).toNat) (4 * 10 ^ j.toNat * P') closed := by
  unfold candScaled
  dsimp only
  have hc : 0 < 10 ^ (j.toNat - n.toNat) := Nat.pow_pos (by decide)
  rw [← candAtN_scale hc]
  have eA : 10 ^ ((j.toNat : Int) - n).toNat = 10 ^ (j.toNat - n.toNat) * 10 ^ (-n).toNat := by
    rw [← Nat.pow_add]; congr 1; lia
  have eG : 10 ^ j.toNat = 10 ^ (j.toNat - n.toNat) * 10 ^ n.toNat := by
    rw [← Nat.pow_add]; congr 1; lia
  rw [eA, eG]
  simp only [Nat.mul_left_comm, Nat.mul_assoc]

theorem searchKN_eq_searchKS (X LO HI P' : Nat) (closed : Bool) (j : Int) (fuel k : Nat)
    (hk : 1 ≤ k) :
    searchKN X LO HI P' closed j k fuel =
      searchKS X LO HI (4 * 10 ^ j.toNat * P') closed (10 ^ ((j.toNat : Int) - (j - k + 1)).toNat)
        k fuel := by
  induction fuel generalizing k with
  | zero =>
    simp only [searchKN, searchKS, candScaled_eq_scaled X LO HI P' closed (show j - k + 1 ≤ j by lia)]
  | succ fuel ih =>
    simp only [searchKN, searchKS, candScaled_eq_scaled X LO HI P' closed (show j - k + 1 ≤ j by lia)]
    generalize candAtN _ _ _ _ closed = r
    cases r with
    | some c => rfl
    | none =>
      dsimp only
      rw [ih (k + 1) (by lia)]
      congr 1
      rw [← Nat.pow_succ']
      congr 1; lia

/-! ## The search -/

/-- `shortestCoreFast` without a power of ten per grid. -/
def shortestCoreInc {f : Format} (b : Bits f) : Nat × Int :=
  let v := absValue b
  if v.sig = 0 then (0, 0) else
  let M := v.sig
  let P := 2 ^ v.qexp.toNat
  let P' := 2 ^ (-v.qexp).toNat
  let jT := decExpPow (M * P) P'
  let j := jT.1
  let K := (j - min v.qexp 0 + 1).toNat
  let L := if v.lowerGapHalf then 1 else 2
  match searchKS (4 * M * P) ((4 * M - L) * P) ((4 * M + 2) * P)
      (4 * (if 0 ≤ j then jT.2 else 1) * P') v.roundClosed (if 0 ≤ j then 1 else jT.2) 1 (K - 1) with
  | some (c, k) => strip10 c c (j - k + 1)
  | none => (0, 0)

theorem shortestCoreInc_eq {f : Format} (b : Bits f) : shortestCoreInc b = shortestCoreFast b := by
  unfold shortestCoreInc shortestCoreFast
  dsimp only
  split
  · rfl
  · rw [decExpPow_eq]
    dsimp only
    rw [searchKN_eq_searchKS _ _ _ _ _ _ _ 1 (Nat.le_refl 1)]
    generalize decExpN _ _ = j
    have h1 : (if 0 ≤ j then 10 ^ j.natAbs else 1) = 10 ^ j.toNat := by
      split
      · congr 1; lia
      · rw [show j.toNat = 0 by lia, Nat.pow_zero]
    have h2 : (if 0 ≤ j then 1 else 10 ^ j.natAbs) = 10 ^ ((j.toNat : Int) - (j - (1 : Nat) + 1)).toNat := by
      split
      · rw [show ((j.toNat : Int) - (j - (1 : Nat) + 1)).toNat = 0 by lia, Nat.pow_zero]
      · congr 1; lia
    rw [h1, h2]
    rfl

/-- Compiled code runs `shortestCoreInc`. -/
@[csimp] theorem shortestCoreFast_eq_inc : @shortestCoreFast = @shortestCoreInc := by
  funext f b
  exact (shortestCoreInc_eq b).symm

/-! ## The generic printer

`toShortestDecimalImpl` was compiled before `shortestCoreFast_eq_inc` and
runs `shortestCoreFast`; at the wide formats (`toShortestDecimal
Format.binary128`, `Format.x87`) that is the slow search.  Code compiled
after this module runs `toShortestDecimal` as `toShortestDecimalInc`
instead (this hook replaces `toShortestDecimal_eq_impl` there). -/

/-- `toShortestDecimal` with the search compiled as `shortestCoreInc`. -/
def toShortestDecimalInc (f : Format) (b : Bits f) (suffix : Bool := false) : String :=
  if b.bexp = f.maxBExp then String.ofList (toHexChars b) else
  let r := shortestCoreFast b
  String.ofList ((⟨b.sign, r.1, r.2⟩ : Decimal).render suffix)

@[csimp] theorem toShortestDecimal_eq_inc : @toShortestDecimal = @toShortestDecimalInc := by
  funext f b suffix
  rw [toShortestDecimal_eq_impl]
  rfl

end Literal
end IEEEFloat
