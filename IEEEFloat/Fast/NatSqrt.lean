/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.Sqrt

@[expose] public section

/-!
# Square root of wide significands in `Nat`

The square-root kernel for formats whose significands do not fit the
`UInt64` kernel of `IEEEFloat/Fast/Sqrt.lean` (binary128).  For a positive
value `sig · 2^qexp` whose root has exponent `E = ⌊(⌊log₂ sig⌋ + qexp) / 2⌋`
with `emin ≤ E < emax` (`sqrtOk`), the root is never tiny and never
overflows, so the policy's tininess rule, exact-tiny underflow and output
flushing do not matter (`sqrtPosP_of_normal`).  At the quantum
`Q = E - fracBits` the radicand `N = sig · 2^(qexp - 2Q)` is an integer, its
integer square root `m = ⌊√N⌋` (`Nat.sqrt`) has exactly `p` bits, and the
remainder `N - m²` decides the direction (`sqrtPickN`, as the `UInt64`
`sqrtPick`): exact iff it is zero, nearest root `m` iff it is at most `m`.
The rounded root `r ∈ [2^fracBits, 2^p]` at `2^Q` needs no further rounding;
its encoding is `(E + bias - 1) · 2^fracBits + r`, the carry `r = 2^p`
moving into the exponent field by itself (`roundBits_normal`).

`sqrtPosCoreN_eq` proves the kernel `sqrtPosCoreN f rm sig qexp` equal to
`Ref.sqrtPosP P f rm sig qexp` for every policy where `sqrtOk` holds;
`sqrtPosN_eq` proves `sqrtPosN P f rm sig qexp = Ref.sqrtPosP P f rm sig qexp`
for every policy, format, mode and operand (outside `sqrtOk` the kernel is
the reference); `sqrtOk_of` shows the kernel path is taken for every finite
nonzero value of binary16 … binary128.
-/

namespace IEEEFloat
namespace Fast
namespace N

open Ref

/-- The reference rounding of a positive `r · 2^(E - fracBits)` with
`2^fracBits ≤ r ≤ 2^p` and `emin ≤ E < emax` is exact: the encoding
`(E + bias - 1) · 2^fracBits + r` (the carry `r = 2^p` moves to the next
binade by itself). -/
theorem roundBits_normal (f : Format) (rm : RoundingMode) (r : Nat) (E : Int) (hp : 1 ≤ f.p)
    (hr1 : 2 ^ f.fracBits ≤ r) (hr2 : r ≤ 2 ^ f.p) (hE1 : f.emin ≤ E) (hE2 : E < f.emax) :
    (Ref.roundBits f rm false r 1 (E - f.fracBits)).1 =
      BitVec.ofNat f.width ((E + f.bias - 1).toNat * 2 ^ f.fracBits + r) := by
  have hpf : f.p = f.fracBits + 1 := by unfold Format.fracBits; lia
  have hr0 : r ≠ 0 := by have := Nat.two_pow_pos f.fracBits; lia
  have hemin : f.emin = 1 - (f.bias : Int) := rfl
  have hemax : f.emax = (f.bias : Int) := rfl
  unfold Ref.roundBits Ref.round
  rw [log2_c r _ (Nat.pos_of_ne_zero hr0)]
  simp only [hr0, ite_false, encode_eq_encodeFields]
  rcases Nat.lt_or_eq_of_le hr2 with h | h
  · have hL : Nat.log2 r = f.fracBits := by
      apply Nat.le_antisymm
      · have := (Nat.log2_lt hr0).2 h; lia
      · exact (Nat.le_log2 hr0).2 hr1
    have hQ : f.quantumExp ((f.fracBits : Int) + (E - f.fracBits)) = E - f.fracBits := by
      unfold Format.quantumExp; lia
    have hsc : scale r 1 (E - f.fracBits - (E - f.fracBits)) = (r, 1) := by
      rw [scale_eq]; simp
    have hrd : roundDiv rm false r 1 = (r, false) := by
      unfold roundDiv; cases rm <;> simp [Nat.mod_one]
    have hne : r ≠ 2 ^ f.p := by lia
    have hmq : ¬ f.maxQuantumExp < E - f.fracBits := by unfold Format.maxQuantumExp; lia
    have hlt : ¬ r < 2 ^ f.fracBits := by lia
    simp only [hL, hQ, hsc, hrd, hne, hmq, hlt, ite_false]
    simp only [encodeFields, Bits.ofFields]
    congr 1
    have e : (E - f.fracBits - (f.emin - f.fracBits) + 1).toNat = (E + f.bias - 1).toNat + 1 := by lia
    rw [e, Nat.add_mul, Nat.one_mul]; lia
  · subst h
    have hL : Nat.log2 (2 ^ f.p) = f.p := Nat.log2_two_pow
    have hQ : f.quantumExp ((f.p : Int) + (E - f.fracBits)) = E - f.fracBits + 1 := by
      unfold Format.quantumExp; lia
    have hsc : scale (2 ^ f.p) 1 (E - f.fracBits - (E - f.fracBits + 1)) = (2 ^ f.p, 2) := by
      rw [show E - (f.fracBits : Int) - (E - f.fracBits + 1) = -1 by lia]; simp [scale]
    have hd : 2 ^ f.p / 2 = 2 ^ f.fracBits := by rw [hpf, Nat.pow_succ]; simp
    have hm : 2 ^ f.p % 2 = 0 := by rw [hpf, Nat.pow_succ]; simp
    have hrd : roundDiv rm false (2 ^ f.p) 2 = (2 ^ f.fracBits, false) := by
      unfold roundDiv; cases rm <;> simp [hd, hm]
    have hne : 2 ^ f.fracBits ≠ 2 ^ f.p := by
      rw [hpf, Nat.pow_succ]; have := Nat.two_pow_pos f.fracBits; lia
    have hmq : ¬ f.maxQuantumExp < E - f.fracBits + 1 := by unfold Format.maxQuantumExp; lia
    simp only [hL, hQ, hsc, hrd, hne, hmq, Nat.lt_irrefl, ite_false]
    simp only [encodeFields, Bits.ofFields, Nat.sub_self, Nat.add_zero]
    congr 1
    have e : (E - f.fracBits + 1 - (f.emin - f.fracBits) + 1).toNat = (E + f.bias - 1).toNat + 2 := by lia
    rw [e, hpf, Nat.pow_succ]; grind

/-- The root chosen by direction from `m = ⌊√N⌋` and `rem = N - m²`
(as the `UInt64` `sqrtPick`): exact iff `rem = 0`, and the nearest root is
`m` iff `rem ≤ m` (equivalently `4N < (2m+1)²`). -/
@[inline] def sqrtPickN (rm : RoundingMode) (m rem : Nat) : Nat :=
  if rem = 0 then m else
  match rm with
  | .nearestEven | .nearestAway => if rem ≤ m then m else m + 1
  | .towardZero | .down => m
  | .up => m + 1
  | .odd => if m % 2 = 1 then m else m + 1

private theorem sqrtPickN_le (rm : RoundingMode) (m rem : Nat) : sqrtPickN rm m rem ≤ m + 1 := by
  unfold sqrtPickN; split
  · lia
  · cases rm <;> simp only <;> (try split) <;> lia

private theorem sqrtPickN_ge (rm : RoundingMode) (m rem : Nat) : m ≤ sqrtPickN rm m rem := by
  unfold sqrtPickN; split
  · lia
  · cases rm <;> simp only <;> (try split) <;> lia

/-- The reference root choice at a quantum where the radicand is an integer
`N`, in terms of `m = ⌊√N⌋` and the remainder `N - m²`. -/
private theorem sqrtChoose_of_int (rm : RoundingMode) (sig : Nat) (qexp Q : Int) (N : Nat)
    (hs : scale sig 1 (qexp - 2 * Q) = (N, 1)) :
    sqrtChoose rm sig qexp Q =
      (sqrtPickN rm (Nat.sqrt N) (N - Nat.sqrt N * Nat.sqrt N),
        decide (N - Nat.sqrt N * Nat.sqrt N = 0)) := by
  have h1 := Nat.sqrt_le N
  have h2 := Nat.lt_succ_sqrt N
  unfold sqrtChoose sqrtPickN
  rw [hs]
  simp only [Nat.div_one, Nat.mul_one]
  generalize Nat.sqrt N = m at h1 h2
  obtain ⟨r, rfl⟩ : ∃ r, N = m * m + r := ⟨N - m * m, by lia⟩
  have e : m * m + r - m * m = r := by lia
  rw [e]
  have hex : (m * m = m * m + r) ↔ r = 0 := by lia
  have hnear : 4 * (m * m + r) < (2 * m + 1) * (2 * m + 1) ↔ r ≤ m := by
    constructor <;> intro h <;> grind
  by_cases h0 : r = 0
  · simp [h0]
  · simp only [hex, h0, decide_false, ite_false]
    cases rm <;> simp only [hnear]

/-- The fast square-root path applies: a positive significand of at most
`2 · fracBits + 1` bits whose root has exponent `E = ⌊(⌊log₂ sig⌋ + qexp) / 2⌋`
with `emin ≤ E < emax` (so the root is never tiny and never overflows, even
after rounding up). -/
@[inline] def sqrtOk (f : Format) (sig : Nat) (qexp : Int) : Bool :=
  let L := Nat.log2 sig
  let E := ((L : Int) + qexp) / 2
  decide (0 < sig) && decide (1 ≤ f.p) && decide (L ≤ 2 * f.fracBits) && decide (f.emin ≤ E) &&
    decide (E < f.emax)

/-- **The square root of a positive finite value `sig · 2^qexp`**, where
`sqrtOk` holds (always, for the finite nonzero values of binary16 …
binary128: `sqrtOk_of`): with `E = ⌊(⌊log₂ sig⌋ + qexp) / 2⌋` and
`Q = E - fracBits`, the radicand `N = sig · 2^(qexp - 2Q)` is an integer of
`2 · fracBits + 1` or `2 · fracBits + 2` bits, `m = ⌊√N⌋` (`Nat.sqrt`) has
`p` bits, the root is chosen by direction from `m` and the remainder
`N - m²`, and the result `r · 2^Q` is encoded directly
(`roundBits_normal`), inexact iff the remainder is nonzero.  It equals
`Ref.sqrtPosP P f rm sig qexp` for every policy `P` where `sqrtOk` holds
(`sqrtPosCoreN_eq`).  It has no fallback, so compiled code that calls it
never reaches the reference. -/
@[inline] def sqrtPosCoreN (f : Format) (rm : RoundingMode) (sig : Nat) (qexp : Int) :
    Bits f × Flags :=
  let E := ((Nat.log2 sig : Int) + qexp) / 2
  let N := sig <<< (qexp - 2 * (E - f.fracBits)).toNat
  let m := Nat.sqrt N
  let rem := N - m * m
  let r := sqrtPickN rm m rem
  (BitVec.ofNat f.width ((E + f.bias - 1).toNat * 2 ^ f.fracBits + r), { precision := rem != 0 })

/-- The square root of a positive finite value under the policy `P`:
`sqrtPosCoreN` where `sqrtOk` holds, the reference `Ref.sqrtPosP P`
otherwise (`sqrtPosN_eq`). -/
@[inline] def sqrtPosN (P : Policy) (f : Format) (rm : RoundingMode) (sig : Nat) (qexp : Int) :
    Bits f × Flags :=
  if sqrtOk f sig qexp then sqrtPosCoreN f rm sig qexp else sqrtPosP P f rm sig qexp

/-- **The square-root kernel is the reference** where `sqrtOk` holds, for
every policy. -/
theorem sqrtPosCoreN_eq (P : Policy) (f : Format) (rm : RoundingMode) (sig : Nat) (qexp : Int)
    (hok : sqrtOk f sig qexp = true) :
    sqrtPosCoreN f rm sig qexp = sqrtPosP P f rm sig qexp := by
  unfold sqrtPosCoreN
  · simp only [sqrtOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hs, hp⟩, hL⟩, hE1⟩, hE2⟩ := hok
    have hfd : Int.fdiv (log2 sig 1 qexp) 2 = ((Nat.log2 sig : Int) + qexp) / 2 := by
      rw [log2_c _ _ hs, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
    rw [sqrtPosP_of_normal P f rm sig qexp hs (by rw [hfd]; exact hE1)]
    unfold sqrtPos
    rw [hfd]
    have hL1 := Nat.log2_self_le (Nat.ne_of_gt hs)
    have hL2 := @Nat.lt_log2_self sig
    generalize Nat.log2 sig = L at hL hE1 hE2 hL1 hL2
    generalize hEd : ((L : Int) + qexp) / 2 = E at hE1 hE2
    have hE3 : 2 * E ≤ (L : Int) + qexp ∧ (L : Int) + qexp ≤ 2 * E + 1 := by lia
    have hpf : f.p = f.fracBits + 1 := by unfold Format.fracBits; lia
    have hQ : f.quantumExp E = E - f.fracBits := by
      unfold Format.quantumExp; rw [Int.max_eq_left hE1]
    simp only [hQ]
    generalize hsd : (qexp - 2 * (E - (f.fracBits : Int))).toNat = s
    have hs1 : (s : Int) = qexp - 2 * (E - f.fracBits) := by lia
    have hslo : 2 * f.fracBits ≤ L + s := by lia
    have hshi : L + s ≤ 2 * f.fracBits + 1 := by lia
    have hscale : scale sig 1 (qexp - 2 * (E - f.fracBits)) = (sig * 2 ^ s, 1) := by
      rw [scale_eq]
      have : (-(qexp - 2 * (E - (f.fracBits : Int)))).toNat = 0 := by lia
      rw [hsd, this]
    rw [sqrtChoose_of_int rm sig qexp _ _ hscale, Nat.shiftLeft_eq]
    have hNge : 2 ^ f.fracBits * 2 ^ f.fracBits ≤ sig * 2 ^ s := by
      rw [← Nat.pow_add]
      have := Nat.mul_le_mul_right (2 ^ s) hL1
      rw [← Nat.pow_add] at this
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) this
    have hNlt : sig * 2 ^ s < 2 ^ f.p * 2 ^ f.p := by
      have := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos s)
      rw [← Nat.pow_add] at this
      rw [← Nat.pow_add]
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by lia))
    generalize sig * 2 ^ s = N at hNge hNlt ⊢
    have hm1 : 2 ^ f.fracBits ≤ Nat.sqrt N := le_natSqrt hNge
    have hm2 : Nat.sqrt N < 2 ^ f.p := by
      false_or_by_contra; rename_i hc
      have := Nat.mul_le_mul (Nat.le_of_not_lt hc) (Nat.le_of_not_lt hc)
      have := Nat.sqrt_le N
      lia
    generalize Nat.sqrt N = m at hm1 hm2
    have hr1 := sqrtPickN_ge rm m (N - m * m)
    have hr2 := sqrtPickN_le rm m (N - m * m)
    generalize sqrtPickN rm m (N - m * m) = r at hr1 hr2
    have hr3 : 2 ^ f.fracBits ≤ r := Nat.le_trans hm1 hr1
    have hr4 : r ≤ 2 ^ f.p := Nat.le_trans hr2 hm2
    simp only
    rw [roundBits_normal f rm r E hp hr3 hr4 hE1 hE2]
    have htiny : decide (r < 2 ^ (f.emin - (E - f.fracBits)).toNat) = false := by
      simp only [decide_eq_false_iff_not, Nat.not_lt]
      exact Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide)
        (show (f.emin - (E - f.fracBits)).toNat ≤ f.fracBits by lia)) hr3
    simp only [htiny, Bool.and_false]
    congr 2

/-- **The square-root operation is the reference**, for every policy, format,
rounding mode and operand. -/
theorem sqrtPosN_eq (P : Policy) (f : Format) (rm : RoundingMode) (sig : Nat) (qexp : Int) :
    sqrtPosN P f rm sig qexp = sqrtPosP P f rm sig qexp := by
  unfold sqrtPosN
  split
  · exact sqrtPosCoreN_eq P f rm sig qexp (by assumption)
  · rfl

/-- **The fast path always applies** to the finite nonzero values of a
well-formed format whose fraction is at most `-emin` bits wide (binary16,
binary32, binary64, binary128, x87): the smallest one,
`2^(emin - fracBits)`, has its root at or above `2^emin`, and the largest
root is far below `2^emax`. -/
theorem sqrtOk_of (f : Format) (hwf : f.WF) (hr : (f.fracBits : Int) ≤ -f.emin) (s : Bool)
    (be m : Nat) (hbe : be < f.maxBExp) (hm : m < 2 ^ f.fracBits) (hz : be ≠ 0 ∨ m ≠ 0) :
    sqrtOk f (Value.finite s be m : Value f).sig (Value.finite s be m : Value f).qexp = true := by
  obtain ⟨he, hp⟩ := hwf
  have hpf : f.p = f.fracBits + 1 := by unfold Format.fracBits; lia
  have hb : 1 ≤ f.bias := by
    unfold Format.bias
    have : 2 ≤ 2 ^ (f.e - 1) := Nat.le_trans (by decide) (Nat.pow_le_pow_right (n := 2) (by decide)
      (show 1 ≤ f.e - 1 by lia))
    lia
  have hmx : f.maxBExp = 2 * f.bias + 1 := by
    unfold Format.maxBExp Format.bias
    have : 2 ^ f.e = 2 * 2 ^ (f.e - 1) := by rw [← Nat.pow_succ']; congr 1; lia
    have : 1 ≤ 2 ^ (f.e - 1) := Nat.one_le_two_pow
    lia
  have hemin : f.emin = 1 - (f.bias : Int) := rfl
  have hemax : f.emax = (f.bias : Int) := rfl
  unfold sqrtOk
  simp only [Value.sig, Value.qexp, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h0 : be = 0
  · subst h0
    have hm0 : m ≠ 0 := by lia
    have hL : Nat.log2 m < f.fracBits := (Nat.log2_lt hm0).2 hm
    simp only [ite_true, show max 0 1 = 1 from rfl]
    refine ⟨⟨⟨⟨by lia, by lia⟩, by lia⟩, by lia⟩, by lia⟩
  · have hL : Nat.log2 (2 ^ f.fracBits + m) = f.fracBits := by
      have hne : 2 ^ f.fracBits + m ≠ 0 := by have := Nat.two_pow_pos f.fracBits; lia
      apply Nat.le_antisymm
      · have := (Nat.log2_lt hne).2 (show 2 ^ f.fracBits + m < 2 ^ (f.fracBits + 1) by
          rw [Nat.pow_succ]; lia)
        lia
      · exact (Nat.le_log2 hne).2 (by lia)
    simp only [h0, ite_false, hL, show max be 1 = be by lia]
    refine ⟨⟨⟨⟨by have := Nat.two_pow_pos f.fracBits; lia, by lia⟩, by lia⟩, by lia⟩, by lia⟩

/-- binary128 satisfies the hypothesis of `sqrtOk_of`. -/
theorem binary128_sqrtOk (s : Bool) (be m : Nat) (hbe : be < Format.binary128.maxBExp)
    (hm : m < 2 ^ Format.binary128.fracBits) (hz : be ≠ 0 ∨ m ≠ 0) :
    sqrtOk Format.binary128 (Value.finite s be m : Value Format.binary128).sig
      (Value.finite s be m : Value Format.binary128).qexp = true :=
  sqrtOk_of _ Format.binary128_wf (by decide) s be m hbe hm hz

end N
end Fast
end IEEEFloat
