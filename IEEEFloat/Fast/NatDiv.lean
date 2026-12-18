/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.RoundP

@[expose] public section

/-!
# Division of wide significands in `Nat`

The quotient kernel for formats whose significands do not fit the `UInt64`
kernel of `IEEEFloat/Fast/Div.lean` (binary128).  For significands `mx`
and `my > 0` (not necessarily normalised), `divCompress p mx my k` shifts
the dividend left by `sh = p + 2 + ⌊log₂ my⌋ - ⌊log₂ mx⌋` bits (truncated at
zero), so that the integer quotient `q = ⌊mx · 2^sh / my⌋` is at least
`2^(p+1)`, and returns `q` with its last bit set when the remainder is
nonzero and `q` is even, at exponent `k - sh`.  The shift is at most
`p + 2 + ⌊log₂ my⌋`, so no power of two larger than the operands' own size
is ever built.

**Sticky bit.**  That value is the round-to-odd `rto` of the exact quotient
`mx · 2^sh / my`, as in the `UInt64` kernel: the remainder being nonzero is
exactly the information "strictly between two multiples of the last kept
bit" that every rounding mode needs.  With at least `p + 2` bits (or an
exact zero quotient), the compression theorem `roundBitsP_of_rto` gives
`divCompress_spec`: rounding `c · 2^j` under any policy is rounding
`mx / my · 2^k`, for every format with at most `p` significand bits.
-/

namespace IEEEFloat
namespace Fast
namespace N

open Ref

/-- The left shift of the dividend: `p + 2 + ⌊log₂ my⌋ - ⌊log₂ mx⌋`,
truncated at zero. -/
@[inline] def divShift (p mx my : Nat) : Nat := p + 2 + Nat.log2 my - Nat.log2 mx

/-- The round-to-odd compression `(c, j)` of `mx / my · 2^k` with at least
`p + 2` bits (`my > 0`; an exact zero when `mx = 0`): `c` is
`⌊mx · 2^sh / my⌋` with its last bit set when the division is inexact,
`j = k - sh`. -/
@[inline] def divCompress (p mx my : Nat) (k : Int) : Nat × Int :=
  let sh := divShift p mx my
  let N := mx <<< sh
  let q := N / my
  let c := if N % my != 0 && q % 2 == 0 then q + 1 else q
  (c, k - sh)

theorem divCompress_fst (p mx my : Nat) (k : Int) :
    (divCompress p mx my k).1 = rto (mx * 2 ^ divShift p mx my) my := by
  unfold divCompress
  simp only [Nat.shiftLeft_eq]
  rw [rto_eq]
  generalize mx * 2 ^ divShift p mx my = N
  by_cases hr : N % my = 0
  · simp [hr]
  · by_cases hq : N / my % 2 = 1
    · simp [hr, hq]
    · have : (N / my % 2 == 0) = true := by simp; lia
      simp [hr, hq, this]

private theorem divCompress_snd (p mx my : Nat) (k : Int) :
    (divCompress p mx my k).2 = k - divShift p mx my := rfl

/-- The quotient has at least `p + 2` bits when `mx > 0`. -/
theorem divCompress_ge (p mx my : Nat) (k : Int) (hx : 0 < mx) (hy : 0 < my) :
    2 ^ (p + 1) ≤ (divCompress p mx my k).1 := by
  rw [divCompress_fst]
  have hq : 2 ^ (p + 1) ≤ mx * 2 ^ divShift p mx my / my := by
    rw [Nat.le_div_iff_mul_le hy]
    have hL := Nat.log2_self_le (Nat.ne_of_gt hx)
    have hM := @Nat.lt_log2_self my
    have hs : p + 2 + Nat.log2 my ≤ Nat.log2 mx + divShift p mx my := by
      unfold divShift; lia
    calc 2 ^ (p + 1) * my ≤ 2 ^ (p + 1) * 2 ^ (Nat.log2 my + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hM)
      _ = 2 ^ (p + 2 + Nat.log2 my) := by rw [← Nat.pow_add]; congr 1; lia
      _ ≤ 2 ^ (Nat.log2 mx + divShift p mx my) := Nat.pow_le_pow_right (by decide) hs
      _ = 2 ^ Nat.log2 mx * 2 ^ divShift p mx my := Nat.pow_add _ _ _
      _ ≤ mx * 2 ^ divShift p mx my := Nat.mul_le_mul_right _ hL
  rw [rto_eq]; split <;> lia

/-- **The division compression**: rounding `mx / my · 2^k` under any policy,
in any format with `1 ≤ f.p ≤ p`, is rounding `divCompress p mx my k`. -/
theorem divCompress_spec (P : Policy) (f : Format) (rm : RoundingMode) (neg : Bool)
    (p mx my : Nat) (k : Int) (hy : 0 < my) (hp : 1 ≤ f.p) (hfp : f.p ≤ p) :
    roundBitsP P f rm neg mx my k =
      roundBitsP P f rm neg (divCompress p mx my k).1 1 (divCompress p mx my k).2 := by
  have hk : k - (divCompress p mx my k).2 = (divShift p mx my : Int) := by
    rw [divCompress_snd]; lia
  have hsc : scale mx my (k - (divCompress p mx my k).2) = (mx * 2 ^ divShift p mx my, my) := by
    rw [hk, scale_eq]; simp
  apply roundBitsP_of_rto P f rm neg _ _ _ _ _ hy hp
  · unfold rtoAt; rw [hsc, divCompress_fst]
  · rw [hsc]
    rcases Nat.eq_zero_or_pos mx with h0 | h0
    · right; simp [h0]
    · left
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) (divCompress_ge p mx my k h0 hy)

end N
end Fast
end IEEEFloat
