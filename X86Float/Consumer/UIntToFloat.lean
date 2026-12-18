/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Consumer.Basic

open IEEEFloat

@[expose] public section

/-!
# Unsigned integer to floating point

x86-64 before AVX-512 has only *signed* integer sources for `cvtsi2sd`/`cvtsi2ss`.

**`uint64 → double` and `uint64 → float`** (`u64ToF64With`, `u64ToF32With`), the sequence
compilers emit (GCC and Clang, `-O2`):

```
        test     rdi, rdi
        js       .Lbig            ; top bit set?
        cvtsi2sd xmm0, rdi        ; no: the value is a nonnegative int64
        ret
.Lbig:  mov      rax, rdi
        shr      rax              ; n >> 1
        and      edi, 1           ; n & 1, the discarded bit
        or       rax, rdi         ; h = (n >> 1) | (n & 1)
        cvtsi2sd xmm0, rax        ; round h (now below 2^63)
        addsd    xmm0, xmm0       ; double it
```

(`cvtsi2ss`/`addss` for `float`.)  Halving with the discarded bit ORed back in is a
round-to-odd step at 63 bits (`round_odd_nat_shift1`), so by the double-rounding theorem
(`round_round_odd`) rounding `h` and doubling is rounding `n` once; the doubling is exact
(`round_mul_two_pow`).  `u64ToF64With_eq`/`u64ToF32With_eq` prove the sequence equal to
`F64.ofUInt64With`/`F32.ofUInt64With` — result bits *and* accumulated flags — in every
rounding mode (the MXCSR mode is used by both conversions and the addition).

**`uint32 → double` and `uint32 → float`** (`u32ToF64With`, `u32ToF32With`): `mov eax, edi`
zero-extends, then `cvtsi2sd/ss xmm0, rax` converts from int64.  This equals
`ofUInt32With` in every mode; for `double` it is exact (no flags, the value is `n`,
`u32ToF64With_exact`), for `float` it is the single rounding `ofUInt32With`.
-/

namespace X86Float

open RatPow Grid

namespace Consumer

/-! ## The sequences -/

/-- `uint64 → double`, instruction by instruction (see the module doc). -/
def u64ToF64With (rm : RoundingMode) (n : UInt64) : F64 × Flags :=
  if 0x8000000000000000 ≤ n then
    let h := (n >>> 1) ||| (n &&& 1)
    let r1 := F64.ofInt64With rm h.toInt64  -- cvtsi2s* xmm0, rax
    let r2 := F64.addWith rm r1.1 r1.1      -- adds* xmm0, xmm0
    (r2.1, r1.2 ||| r2.2)
  else F64.ofInt64With rm n.toInt64

/-- `uint64 → float`. -/
def u64ToF32With (rm : RoundingMode) (n : UInt64) : F32 × Flags :=
  if 0x8000000000000000 ≤ n then
    let h := (n >>> 1) ||| (n &&& 1)
    let r1 := F32.ofInt64With rm h.toInt64  -- cvtsi2s* xmm0, rax
    let r2 := F32.addWith rm r1.1 r1.1      -- adds* xmm0, xmm0
    (r2.1, r1.2 ||| r2.2)
  else F32.ofInt64With rm n.toInt64

/-- `uint32 → double`: zero-extend, convert from int64. -/
def u32ToF64With (rm : RoundingMode) (n : UInt32) : F64 × Flags :=
  F64.ofInt64With rm n.toUInt64.toInt64

/-- `uint32 → float`: zero-extend, convert from int64. -/
def u32ToF32With (rm : RoundingMode) (n : UInt32) : F32 × Flags :=
  F32.ofInt64With rm n.toUInt64.toInt64

/-! ## The halving step, generically -/

variable {f : Format}

/-- **The halving sequence, generically.**  For a format `f` with `f.p + 2 ≤ 63`, whose range
holds `[2^62, 2^64]` in its normal range, and `n ∈ [2^63, 2^64)`: converting
`h = (n >> 1) | (n & 1)` and adding the result to itself gives `ofInt n`, with the same
accumulated flags, in every rounding mode. -/
theorem halving_seq (hf : f.WF) (hp : f.p + 2 ≤ 63) (hlo : wide63.emin + f.p ≤ f.emin)
    (hhi : f.emax + 1 ≤ wide63.emax) (hemin : f.emin ≤ 62) (hemax : 64 ≤ f.emax)
    (rm : RoundingMode) {n : Nat} (hn1 : 2 ^ 63 ≤ n) (hn2 : n < 2 ^ 64) :
    ((Spec.add x86Policy f rm (Spec.ofInt x86Policy f rm ((n / 2 ||| n % 2 : Nat) : Int)).1
        (Spec.ofInt x86Policy f rm ((n / 2 ||| n % 2 : Nat) : Int)).1).1,
      (Spec.ofInt x86Policy f rm ((n / 2 ||| n % 2 : Nat) : Int)).2 |||
        (Spec.add x86Policy f rm (Spec.ofInt x86Policy f rm ((n / 2 ||| n % 2 : Nat) : Int)).1
          (Spec.ofInt x86Policy f rm ((n / 2 ||| n % 2 : Nat) : Int)).1).2) =
      Spec.ofInt x86Policy f rm (n : Int) := by
  generalize hH : n / 2 ||| n % 2 = H
  have hH1 : 2 ^ 62 ≤ H := by
    have := Nat.left_le_or (n := n / 2) (m := n % 2); lia
  have hH2 : H < 2 ^ 63 := by
    rw [← hH]; exact Nat.or_lt_two_pow (by lia) (by have := Nat.mod_lt n (show 2 > 0 by lia); lia)
  have hHpos : (0 : Rat) < (H : Rat) := by exact_mod_cast (show 0 < H by lia)
  have hH0 : (H : Rat) ≠ 0 := Rat.ne_of_gt hHpos
  have hn0 : (n : Rat) ≠ 0 := by
    have : 0 < n := by lia
    exact Rat.ne_of_gt (by exact_mod_cast this)
  have hneg : decide ((H : Rat) < 0) = false := signRat_of_pos hHpos
  have habs : (H : Rat).abs = H := Rat.abs_of_nonneg (Rat.le_of_lt hHpos)
  -- the double rounding: `round n = round (2h)`
  have hodd := round_odd_nat_shift1 wide63_wf (n := n) hn1 hn2 (by decide) (by decide)
  rw [hH] at hodd
  have hdr := round_round_odd (rm := rm) hf wide63_wf hp hlo hhi (n : Rat)
  rw [hodd] at hdr
  -- unfold the conversions
  have hconv : ∀ m : Nat, (m : Rat) ≠ 0 →
      Spec.ofInt x86Policy f rm (m : Int) = (encode (round f rm m).1, (round f rm m).2) := by
    intro m hm
    simp only [SSE.ofInt_eq_finite]; unfold Spec.finite; rw [roundBits_def]
    rw [Rat.intCast_natCast]; simp [hm]
  rw [hconv H hH0, hconv n hn0, ← hdr]
  -- the rounding of `h`
  have hpow62 : (2 : Rat) ^ f.emin ≤ 2 ^ (62 : Int) := RatPow.two_zpow_le_iff.mpr hemin
  have h62 : (2 : Rat) ^ (62 : Int) ≤ H := by
    rw [show (2 : Rat) ^ (62 : Int) = ((2 ^ 62 : Nat) : Rat) from two_zpow_natCast 62]
    exact_mod_cast hH1
  have hmax64 : (2 : Rat) ^ (64 : Int) ≤ f.maxFiniteRat :=
    Rat.le_trans (RatPow.two_zpow_le_iff.mpr hemax) (pow_emax_le_maxFiniteRat hf)
  have hhiH : hi f (H : Rat) ≤ 2 ^ (63 : Int) :=
    hi_le hf hHpos (pow_onGrid hf (by lia)) (by
      rw [show (2 : Rat) ^ (63 : Int) = ((2 ^ 63 : Nat) : Rat) from two_zpow_natCast 63]
      exact_mod_cast hH2)
  have hr1 : rmag f rm false (H : Rat) ≤ 2 ^ (63 : Int) := Rat.le_trans (rmag_le_hi rm false) hhiH
  have hr0 : (2 : Rat) ^ (62 : Int) ≤ rmag f rm false (H : Rat) := by
    refine Rat.le_trans ?_ (lo_le_rmag rm false)
    exact le_lo hf hHpos (pow_onGrid hf (by lia)) h62
  have e64 : (2 : Rat) ^ (63 : Int) * 2 ^ (1 : Int) = 2 ^ (64 : Int) := by rw [← two_zpow_add]; rfl
  have ho1 : rmag f rm false (H : Rat) ≤ f.maxFiniteRat :=
    Rat.le_trans hr1 (Rat.le_trans (RatPow.two_zpow_le_iff.mpr (by lia)) hmax64)
  have ho2 : rmag f rm false (H : Rat) * 2 ^ (1 : Int) ≤ f.maxFiniteRat := by
    refine Rat.le_trans ?_ hmax64
    rw [← e64]; exact (mul_pow_le_iff 1).mpr hr1
  obtain ⟨be, m, a1, a2, a3, -⟩ := (round_cases hf rm hH0).2 (by rw [hneg, habs]; exact ho1)
  rw [hneg, habs, signRat_false_mul] at a3
  rw [hneg] at a1 a2
  have hW := round_mul_two_pow hf rm (q := (H : Rat)) 1 hH0 (by rw [habs]; exact Rat.le_trans hpow62 h62)
    (by rw [habs]; exact Rat.le_trans hpow62 (Rat.le_trans h62
      (by have := (mul_pow_le_iff (x := (H : Rat)) (y := (H : Rat) * 2 ^ (1 : Int)) 0); grind)))
    (by rw [hneg, habs]; exact ho1) (by rw [hneg, habs]; exact ho2)
  have e2H : ((2 * H : Nat) : Rat) = (H : Rat) * 2 ^ (1 : Int) := by
    rw [Rat.natCast_mul, show (2 : Rat) ^ (1 : Int) = 2 from rfl]; grind
  rw [e2H]
  -- the addition is `scaleB x 1`, exact
  rw [SSE.add_self, SSE.scaleB_finite 1 (by unfold Bits.isFinite; rw [decode_encode (round_valid hf rm _), a1]; rfl)]
  have hdx : decode (encode (round f rm (H : Rat)).1) = (round f rm (H : Rat)).1 :=
    decode_encode (round_valid hf rm _)
  have hxrat : (decode (encode (round f rm (H : Rat)).1)).rat = rmag f rm false (H : Rat) := by
    rw [hdx]; unfold Value.rat; rw [a3]; rfl
  have hxs : (encode (round f rm (H : Rat)).1).sign = false := by
    rw [← Ref.decode_sign, hdx, a1]; rfl
  rw [hxrat, hxs]
  have hrep : Representable f (rmag f rm false (H : Rat) * 2 ^ (1 : Int)) := by
    refine ⟨_, round_valid hf rm ((H : Rat) * 2 ^ (1 : Int)), ?_⟩
    rw [hW.2.1]; unfold Value.rat; rw [a3]; rfl
  have hsub : Spec.denormalFlag f [encode (round f rm (H : Rat)).1] = {} := by
    rw [SSE.denormalFlag_one]
    unfold Bits.isSubnormal
    rw [hdx, isSubnormal_false_of_le (round_valid hf rm _) a3 (by
      rw [Rat.abs_of_nonneg (Rat.le_trans (Rat.le_of_lt (RatPow.two_zpow_pos _)) hr0)]
      exact Rat.le_trans hpow62 hr0)]
  rw [hsub, Flags.or_empty]
  have hnz : rmag f rm false (H : Rat) * 2 ^ (1 : Int) ≠ 0 := by
    have := Rat.mul_pos (Std.lt_of_lt_of_le (RatPow.two_zpow_pos _) hr0) (RatPow.two_zpow_pos (1 : Int))
    exact Rat.ne_of_gt this
  unfold Spec.finite
  simp only [hnz, ↓reduceIte, roundBits_def]
  obtain ⟨be', m', b1, b2, b3, b4⟩ := round_of_representable hf rm hrep hnz
  rw [b4, Flags.or_empty, hW.1]
  congr 2
  apply Value.eq_of_toRat?_eq hf (round_valid hf rm _) (round_valid hf rm _) b3
  · rw [hW.2.1]; unfold Value.rat; rw [a3]; rfl
  · rw [b1, hW.2.2, a1]
    simp only [Value.sign, decide_eq_false_iff_not]
    exact Rat.not_lt.mpr (Rat.le_of_lt (Rat.mul_pos (Std.lt_of_lt_of_le (RatPow.two_zpow_pos _) hr0) (RatPow.two_zpow_pos _)))

/-! ## `uint64 → double/float` -/

theorem halve_toNat (n : UInt64) :
    ((n >>> 1) ||| (n &&& 1)).toNat = n.toNat / 2 ||| n.toNat % 2 := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_and, Nat.shiftRight_eq_div_pow]
  show n.toNat / 2 ^ (1 % 64) ||| n.toNat &&& 1 = _
  rw [Nat.and_one_is_mod]

theorem halve_toInt (n : UInt64) :
    ((n >>> 1) ||| (n &&& 1)).toInt64.toInt = ((n.toNat / 2 ||| n.toNat % 2 : Nat) : Int) := by
  change ((n >>> 1) ||| (n &&& 1)).toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_of_lt, UInt64.toNat_toBitVec, halve_toNat]
  rw [UInt64.toNat_toBitVec, halve_toNat]
  have := n.toNat_lt
  have : n.toNat / 2 ||| n.toNat % 2 < 2 ^ 63 :=
    Nat.or_lt_two_pow (by lia) (by have := Nat.mod_lt n.toNat (show 2 > 0 by lia); lia)
  lia

theorem toInt_of_not_msb {n : UInt64} (h : ¬(0x8000000000000000 : UInt64) ≤ n) :
    n.toBitVec.toInt = (n.toNat : Int) := by
  rw [UInt64.le_iff_toNat_le] at h
  have : n.toNat < 2 ^ 63 := by simp only [UInt64.reduceToNat] at h; lia
  exact BitVec.toInt_eq_toNat_of_lt (by simp only [UInt64.toNat_toBitVec]; lia)

theorem msb_bounds {n : UInt64} (h : (0x8000000000000000 : UInt64) ≤ n) :
    2 ^ 63 ≤ n.toNat ∧ n.toNat < 2 ^ 64 := by
  rw [UInt64.le_iff_toNat_le] at h
  exact ⟨by simpa using h, n.toNat_lt⟩

/-- **`uint64 → double`**: the sequence is `F64.ofUInt64With`, bits and flags, in every
rounding mode. -/
theorem u64ToF64With_eq (rm : RoundingMode) (n : UInt64) :
    u64ToF64With rm n = F64.ofUInt64With rm n := by
  by_cases hm : (0x8000000000000000 : UInt64) ≤ n
  · simp only [u64ToF64With, hm, ↓reduceIte]
    obtain ⟨h1, h2⟩ := msb_bounds hm
    have := halving_seq (f := Format.binary64) Format.binary64_wf (by decide) (by decide) (by decide)
      (by decide) (by decide) rm (n := n.toNat) h1 h2
    rw [← halve_toInt] at this
    exact congrArg F64.lift this
  · simp only [u64ToF64With, hm, ↓reduceIte]
    show F64.lift (Spec.ofInt x86Policy Format.binary64 rm n.toBitVec.toInt) = F64.lift (Spec.ofInt x86Policy Format.binary64 rm n.toNat)
    rw [toInt_of_not_msb hm]

/-- **`uint64 → float`**: the sequence is `F32.ofUInt64With`, bits and flags, in every
rounding mode. -/
theorem u64ToF32With_eq (rm : RoundingMode) (n : UInt64) :
    u64ToF32With rm n = F32.ofUInt64With rm n := by
  by_cases hm : (0x8000000000000000 : UInt64) ≤ n
  · simp only [u64ToF32With, hm, ↓reduceIte]
    obtain ⟨h1, h2⟩ := msb_bounds hm
    have := halving_seq (f := Format.binary32) Format.binary32_wf (by decide) (by decide) (by decide)
      (by decide) (by decide) rm (n := n.toNat) h1 h2
    rw [← halve_toInt] at this
    exact congrArg F32.lift this
  · simp only [u64ToF32With, hm, ↓reduceIte]
    show F32.lift (Spec.ofInt x86Policy Format.binary32 rm n.toBitVec.toInt) = F32.lift (Spec.ofInt x86Policy Format.binary32 rm n.toNat)
    rw [toInt_of_not_msb hm]

/-- The default-environment forms. -/
theorem u64ToF64_eq (n : UInt64) : (u64ToF64With .nearestEven n).1 = F64.ofUInt64 n := by
  rw [u64ToF64With_eq]; rfl

theorem u64ToF32_eq (n : UInt64) : (u64ToF32With .nearestEven n).1 = F32.ofUInt64 n := by
  rw [u64ToF32With_eq]; rfl

/-! ## `uint32 → double/float` -/

theorem toUInt64_toInt (n : UInt32) : n.toUInt64.toInt64.toInt = (n.toNat : Int) := by
  change n.toUInt64.toBitVec.toInt = _
  have := n.toNat_lt
  rw [BitVec.toInt_eq_toNat_of_lt] <;> simp only [UInt64.toNat_toBitVec, UInt32.toNat_toUInt64]
  lia

theorem u32_representable (n : UInt32) : Representable Format.binary64 (((n.toNat : Int) : Rat)) := by
  apply representable_int_of_natAbs_le_two_pow Format.binary64_wf (by decide)
  rw [Int.natAbs_natCast]
  have := n.toNat_lt
  have : 2 ^ 32 ≤ 2 ^ Format.binary64.p := Nat.pow_le_pow_right (by lia) (by decide)
  lia

/-- **`uint32 → double`** is `F64.ofUInt32With` (exact), in every rounding mode. -/
theorem u32ToF64With_eq (rm : RoundingMode) (n : UInt32) :
    u32ToF64With rm n = F64.ofUInt32With n := by
  unfold u32ToF64With F64.ofInt64With F64.ofUInt32With
  rw [toUInt64_toInt]
  exact congrArg _ (finite_mode Format.binary64_wf rm .nearestEven false (u32_representable n))

/-- **`uint32 → float`** is `F32.ofUInt32With` (a single rounding), in every rounding mode. -/
theorem u32ToF32With_eq (rm : RoundingMode) (n : UInt32) :
    u32ToF32With rm n = F32.ofUInt32With rm n := by
  unfold u32ToF32With F32.ofInt64With F32.ofUInt32With
  rw [toUInt64_toInt]

/-- **`uint32 → double` is exact**: no flags, and the result has the value `n`. -/
theorem u32ToF64With_exact (rm : RoundingMode) (n : UInt32) :
    (u32ToF64With rm n).2 = {} ∧ (u32ToF64With rm n).1.toRat? = some (n.toNat : Rat) := by
  rw [u32ToF64With_eq]
  obtain ⟨h1, h2, -⟩ := finite_of_representable Format.binary64_wf .nearestEven false (u32_representable n)
  refine ⟨h2, ?_⟩
  unfold F64.toRat? Bits.toRat?
  rw [Rat.intCast_natCast] at h1
  exact h1

end Consumer

end X86Float
