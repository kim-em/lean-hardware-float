/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Consumer.Basic

open IEEEFloat

@[expose] public section

/-!
# Floating point to unsigned 64-bit integer

x86-64 before AVX-512 has only the signed `cvttsd2si`/`cvttss2si`.  The sequence compilers
emit for `(uint64_t) d` (GCC `-O2`; `comiss`/`subss`/`cvttss2si` for `float`):

```
        comisd   xmm0, [2^63]
        jnb      .Lbig            ; CF = 0: x ≥ 2^63 (ordered)
        cvttsd2si rax, xmm0       ; x < 2^63, or unordered (NaN)
        ret
.Lbig:  subsd    xmm0, [2^63]     ; exact
        cvttsd2si rax, xmm0
        btc      rax, 63          ; restore the top bit (xor 0x8000000000000000)
```

`f64ToU64With`/`f32ToU64With` model it (the `subsd` uses the MXCSR rounding mode `rm`; it is
exact, so `rm` only matters for the sign of a zero difference, which truncation ignores).

**What is proved** (`f64ToU64With_of_toUInt64?`, `f32ToU64With_of_toUInt64?`): whenever the
specification form `toUInt64?` returns `some u`, the sequence returns `u` and raises no
invalid flag (only precision, when the truncation is inexact, and denormal, for a subnormal
input).  The proof: for `x < 2^63` the signed conversion is already in range; for
`2^63 ≤ x < 2^64`, `x - 2^63` is representable (`representable_sub_two_pow`), so the
subtraction is exact and the truncation of the difference is the truncation of `x` minus
`2^63`.

**Otherwise** (the C conversion is undefined there): a NaN gives `0x8000000000000000` with
invalid (`f64ToU64With_nan`); inputs `≥ 2^64` and `+∞` give `0` with invalid; a negative input
in `(-2^63 - 1, -1]` gives the *two's complement* of its truncation with no invalid flag (for
example `-1.0 ↦ 0xFFFFFFFFFFFFFFFF`), see the concrete instances at the end.

**Domain of validity.**  The sequence implements the *ordinary-C* conversion
(`C.Double.toUInt64?`, undefined behaviour outside its domain), and only that.  It is not an
Annex F conversion (`C.Double.toUInt64AnnexF`), which must raise invalid for every
out-of-range operand: for `-1.0` the sequence raises nothing (`f64ToU64_not_annexF`).  A
C implementation under Annex F needs a different sequence (one that also tests for negative
operands), or AVX-512 `vcvttsd2usi`.
-/

namespace X86Float

open RatPow Grid

namespace Consumer

/-! ## The sequences -/

/-- The sequence, generically: `c` is the constant `2^63` in format `f`. -/
def toU64Seq (f : Format) (rm : RoundingMode) (c : Bits f) (x : Bits f) : BitVec 64 × Flags :=
  let r0 := Spec.compare x86Policy f true x c
  if r0.1 == .lt || r0.1 == .unordered then
    let r1 := Spec.toInt x86Policy f .towardZero true 64 x
    (r1.1, r0.2 ||| r1.2)
  else
    let r1 := Spec.sub x86Policy f rm x c
    let r2 := Spec.toInt x86Policy f .towardZero true 64 r1.1
    (r2.1 ^^^ signBit64, r0.2 ||| r1.2 ||| r2.2)

/-- `double → uint64`, instruction by instruction (see the module doc). -/
def f64ToU64With (rm : RoundingMode) (x : F64) : UInt64 × Flags :=
  let c := F64.ofBits F64two63
  let r0 := F64.comi x c                       -- comisd xmm0, [2^63]
  if r0.1 == .lt || r0.1 == .unordered then    -- jb: CF = 1
    let r1 := F64.cvtt64With x                 -- cvttsd2si rax, xmm0
    (r1.1.toUInt64, r0.2 ||| r1.2)
  else
    let r1 := F64.subWith rm x c               -- subsd xmm0, [2^63]
    let r2 := F64.cvtt64With r1.1              -- cvttsd2si rax, xmm0
    (r2.1.toUInt64 ^^^ 0x8000000000000000, r0.2 ||| r1.2 ||| r2.2)  -- btc rax, 63

/-- `float → uint64`. -/
def f32ToU64With (rm : RoundingMode) (x : F32) : UInt64 × Flags :=
  let c := F32.ofBits F32two63
  let r0 := F32.comi x c                       -- comiss xmm0, [2^63]
  if r0.1 == .lt || r0.1 == .unordered then    -- jb: CF = 1
    let r1 := F32.cvtt64With x                 -- cvttss2si rax, xmm0
    (r1.1.toUInt64, r0.2 ||| r1.2)
  else
    let r1 := F32.subWith rm x c               -- subss xmm0, [2^63]
    let r2 := F32.cvtt64With r1.1              -- cvttss2si rax, xmm0
    (r2.1.toUInt64 ^^^ 0x8000000000000000, r0.2 ||| r1.2 ||| r2.2)  -- btc rax, 63

theorem f64ToU64With_eq (rm : RoundingMode) (x : F64) :
    f64ToU64With rm x = (UInt64.ofBitVec (toU64Seq Format.binary64 rm F64two63 x.toBits).1,
      (toU64Seq Format.binary64 rm F64two63 x.toBits).2) := by
  unfold f64ToU64With toU64Seq
  dsimp only
  split <;> split <;> rename_i h1 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

theorem f32ToU64With_eq (rm : RoundingMode) (x : F32) :
    f32ToU64With rm x = (UInt64.ofBitVec (toU64Seq Format.binary32 rm F32two63 x.toBits).1,
      (toU64Seq Format.binary32 rm F32two63 x.toBits).2) := by
  unfold f32ToU64With toU64Seq
  dsimp only
  split <;> split <;> rename_i h1 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

/-! ## Exact subtraction of `2^K` in the binade `[2^K, 2^(K+1))` -/

variable {f : Format}

/-- For `x` representable in the binade `[2^K, 2^(K+1))` with `K ≥ emin`, `x - 2^K` is
representable. -/
theorem representable_sub_two_pow (hf : f.WF) {x : Rat} {K : Int} (hx : Representable f x)
    (hK : f.emin ≤ K) (h1 : 2 ^ K ≤ x) (h2 : x < 2 ^ (K + 1)) : Representable f (x - 2 ^ K) := by
  have hpos : 0 < x := Std.lt_of_lt_of_le (RatPow.two_zpow_pos K) h1
  obtain ⟨hg, hb⟩ := hx.onGrid hf
  obtain ⟨m, hm, -, hm2⟩ := OnGrid.canonical hf hg hpos
  have hL : floorLog2 x = K := (floorLog2_eq_iff hpos K).mpr ⟨h1, h2⟩
  rw [hL, quantumExp_of_le hK] at hm
  have eK : (2 : Rat) ^ K = ((2 ^ f.fracBits : Nat) : Rat) * 2 ^ (K - f.fracBits) := by
    rw [← pow_add_nat]; congr 1; lia
  have hm1 : 2 ^ f.fracBits ≤ m := by
    have : ((2 ^ f.fracBits : Nat) : Rat) * 2 ^ (K - f.fracBits) ≤ (m : Rat) * 2 ^ (K - f.fracBits) := by
      rw [← eK, ← hm]; exact h1
    exact Rat.natCast_le_natCast.mp ((mul_pow_le_iff _).mp this)
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 ^ f.fracBits + j := ⟨m - 2 ^ f.fracBits, by lia⟩
  have e : x - 2 ^ K = (j : Rat) * 2 ^ (K - f.fracBits) := by
    rw [hm, eK, Rat.natCast_add]; grind
  rw [e]
  refine representable_natMul hf (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left j _) hm2)) (by unfold Format.minQuantumExp; lia) ?_
  rw [← e]
  have := maxFiniteRat_lt hf
  have : x ≤ f.maxFiniteRat := by rwa [Rat.abs_of_nonneg (Rat.le_of_lt hpos)] at hb
  have : x - 2 ^ K ≤ x := by have := RatPow.two_zpow_pos K; grind
  grind

/-! ## Correctness on the defined inputs -/

theorem ofInt_xor_signBit {u : Int} (h0 : 0 ≤ u) (h1 : u < 2 ^ 63) :
    BitVec.ofInt 64 u ^^^ signBit64 = BitVec.ofNat 64 (u + 2 ^ 63).toNat := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, u = (k : Int) := ⟨u.toNat, (Int.toNat_of_nonneg h0).symm⟩
  have hk : k < 2 ^ 63 := by lia
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show signBit64.toNat = 2 ^ 63 from rfl, Nat.mod_eq_of_lt (show k < 2 ^ 64 by lia),
    Nat.xor_two_pow_of_lt hk]
  have e : ((k : Int) + 2 ^ 63).toNat = k + 2 ^ 63 := by lia
  rw [e, Nat.mod_eq_of_lt (show k + 2 ^ 63 < 2 ^ 64 by lia)]; lia

/-- **The sequence agrees with the specification form** on every input whose truncation is
in `[0, 2^64)`: the result is the truncation, and invalid is not raised. -/
theorem toU64Seq_of_toInt? (hf : f.WF) (hemin : f.emin ≤ 63) {c : Bits f}
    (hc : (decode c).toRat? = some (2 ^ (63 : Int))) (rm : RoundingMode) {x : Bits f} {t : Int}
    (ht : Spec.toInt? f 0 (2 ^ 64 - 1) x = some t) :
    (toU64Seq f rm c x).1 = BitVec.ofNat 64 t.toNat ∧ (toU64Seq f rm c x).2.invalid = false := by
  obtain ⟨hxfin, htr, h0, h64⟩ := (SSE.toInt?_eq_some_iff _ _ _ _).mp ht
  obtain ⟨cn, -, cfin, -, -, crat⟩ := SSE.pow2_facts hc
  have xn := Bits.isNaN_eq_false_of_isFinite hxfin
  have htr' := (Spec.truncate_eq_iff _ _).mp htr
  generalize hX : (decode x).rat = X at htr'
  have hXlt : X < (t : Rat) + 1 := by
    rcases htr' with ⟨-, -, -, h⟩ | ⟨-, -, h, -⟩
    · exact h
    · have : (t : Rat) < t + 1 := by grind
      exact Std.lt_of_le_of_lt h this
  have hXge : 0 ≤ X → (t : Rat) ≤ X := by
    intro hX0
    rcases htr' with ⟨-, -, h, -⟩ | ⟨h1, h2, -, -⟩
    · exact h
    · have hX0' : X = 0 := Rat.le_antisymm h1 hX0
      have ht0 : t = 0 := by lia
      rw [ht0, hX0']; exact Rat.le_refl
  have hinv0 : (Spec.compare x86Policy f true x c).2.invalid = false := by
    simp [SSE.compare_signaling, xn, cn]
  unfold toU64Seq
  by_cases hlt : X < 2 ^ (63 : Int)
  · have hcmp : Spec.cmp f x c = .lt := by
      rw [Spec.cmp_lt_iff_of_finite hxfin cfin, crat, hX]; exact hlt
    simp only [SSE.compare_signaling, hcmp, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    have ht63 : t < 2 ^ 63 := by
      rcases Grid.rat_lt_or_le X 0 with hn | hn
      · rcases htr' with ⟨h, -, -, -⟩ | ⟨-, h, -, -⟩
        · exact absurd h (Rat.not_le.mpr hn)
        · lia
      · have := Std.lt_of_le_of_lt (hXge hn) hlt
        have : (t : Rat) < ((2 ^ 63 : Int) : Rat) := by
          rw [show ((2 ^ 63 : Int) : Rat) = (2 : Rat) ^ (63 : Int) from by
            rw [show (2 ^ 63 : Int) = ((2 ^ 63 : Nat) : Int) from rfl, Rat.intCast_natCast]
            exact (two_zpow_natCast 63).symm]
          exact this
        exact Rat.intCast_lt_intCast.mp this
    have hs : Spec.toInt? f (SSE.cvttLo 64) (SSE.cvttHi 64) x = some t :=
      (SSE.toInt?_eq_some_iff _ _ _ _).mpr ⟨hxfin, htr, by unfold SSE.cvttLo; lia,
        by unfold SSE.cvttHi; lia⟩
    rw [SSE.cvtt_of_toInt?_some 64 hs]
    refine ⟨?_, ?_⟩
    · show BitVec.ofInt 64 t = _
      rw [← Int.toNat_of_nonneg h0, BitVec.ofInt_natCast, Int.toNat_natCast]
    · simp [xn, cn]
  · have hge : (2 : Rat) ^ (63 : Int) ≤ X := Rat.not_lt.mp hlt
    have hcmp : Spec.cmp f x c ≠ .lt := by
      rw [ne_eq, Spec.cmp_lt_iff_of_finite hxfin cfin, crat, hX]; exact hlt
    have hcmp' : Spec.cmp f x c ≠ .unordered := by
      rw [ne_eq, Spec.cmp_unordered_iff]; simp [xn, cn]
    have hb : (Spec.cmp f x c == .lt || Spec.cmp f x c == .unordered) = false := by
      simp [hcmp, hcmp']
    simp only [SSE.compare_signaling, hb, Bool.false_eq_true, ↓reduceIte]
    -- `2^63 ≤ t ≤ 2^64 - 1`
    have hX0 : 0 ≤ X := Rat.le_trans (Rat.le_of_lt (RatPow.two_zpow_pos _)) hge
    have e63 : (2 : Rat) ^ (63 : Int) = ((2 ^ 63 : Int) : Rat) := by
      rw [show (2 ^ 63 : Int) = ((2 ^ 63 : Nat) : Int) from rfl, Rat.intCast_natCast]
      exact two_zpow_natCast 63
    have e64 : (2 : Rat) ^ (63 + 1 : Int) = ((2 ^ 64 : Int) : Rat) := by
      rw [show (2 ^ 64 : Int) = ((2 ^ 64 : Nat) : Int) from rfl, Rat.intCast_natCast]
      exact two_zpow_natCast 64
    have ht63 : 2 ^ 63 ≤ t := by
      have : ((2 ^ 63 : Int) : Rat) < ((t + 1 : Int) : Rat) := by
        rw [← e63, Rat.intCast_add]; exact Std.lt_of_le_of_lt hge hXlt
      have := Rat.intCast_lt_intCast.mp this; lia
    have hXlt64 : X < 2 ^ (63 + 1 : Int) := by
      rw [e64]
      have : ((t + 1 : Int) : Rat) ≤ ((2 ^ 64 : Int) : Rat) := by
        exact_mod_cast (show t + 1 ≤ 2 ^ 64 by lia)
      rw [Rat.intCast_add] at this
      exact Std.lt_of_lt_of_le hXlt this
    -- the subtraction is exact
    have hxrep : Representable f X := by
      rw [← hX]
      refine ⟨decode x, decode_valid x, ?_⟩
      unfold Bits.isFinite at hxfin
      cases h : decode x <;> simp_all [Value.isFinite, Value.rat, Value.toRat?]
    have hyrep := representable_sub_two_pow hf hxrep hemin hge hXlt64
    rw [SSE.sub_finite hxfin cfin, crat, hX]
    obtain ⟨y1, y2, y3⟩ := finite_of_representable hf rm
      (Spec.sumZeroSign f rm (decode x) (decode (Spec.neg f c))) hyrep
    generalize hY : Spec.finite f rm (X - 2 ^ (63 : Int))
      (Spec.sumZeroSign f rm (decode x) (decode (Spec.neg f c))) = Y at y1 y2 y3
    have hyrat : (decode Y.1).rat = X - 2 ^ (63 : Int) := by unfold Value.rat; rw [y1]; rfl
    have hs : Spec.toInt? f (SSE.cvttLo 64) (SSE.cvttHi 64) Y.1 = some (t - 2 ^ 63) := by
      refine (SSE.toInt?_eq_some_iff _ _ _ _).mpr ⟨y3, ?_, by unfold SSE.cvttLo; lia,
        by unfold SSE.cvttHi; lia⟩
      rw [Spec.truncate_eq_iff, hyrat]
      left
      have htX := hXge hX0
      refine ⟨by grind, by lia, ?_, ?_⟩
      · rw [Rat.intCast_sub, ← e63]; grind
      · rw [Rat.intCast_sub, ← e63]; grind
    rw [SSE.cvtt_of_toInt?_some 64 hs]
    refine ⟨?_, ?_⟩
    · show BitVec.ofInt 64 (t - 2 ^ 63) ^^^ signBit64 = _
      rw [ofInt_xor_signBit (by lia) (by lia)]
      congr 2; lia
    · simp [xn, cn, y2, Spec.denormalFlag]

/-- **`double → uint64`**: whenever `toUInt64?` is `some u`, the sequence returns `u`
without raising invalid, in every rounding mode. -/
theorem f64ToU64With_of_toUInt64? (rm : RoundingMode) {x : F64} {u : UInt64}
    (h : F64.toUInt64? x = some u) :
    (f64ToU64With rm x).1 = u ∧ (f64ToU64With rm x).2.invalid = false := by
  unfold F64.toUInt64? at h
  cases ht : Spec.toInt? Format.binary64 0 (2 ^ 64 - 1) x.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rw [f64ToU64With_eq]
    have := toU64Seq_of_toInt? Format.binary64_wf (by decide) F64two63_toRat rm ht
    exact ⟨congrArg UInt64.ofBitVec this.1, this.2⟩

/-- **`float → uint64`**: whenever `toUInt64?` is `some u`, the sequence returns `u`
without raising invalid, in every rounding mode. -/
theorem f32ToU64With_of_toUInt64? (rm : RoundingMode) {x : F32} {u : UInt64}
    (h : F32.toUInt64? x = some u) :
    (f32ToU64With rm x).1 = u ∧ (f32ToU64With rm x).2.invalid = false := by
  unfold F32.toUInt64? at h
  cases ht : Spec.toInt? Format.binary32 0 (2 ^ 64 - 1) x.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rw [f32ToU64With_eq]
    have := toU64Seq_of_toInt? Format.binary32_wf (by decide) F32two63_toRat rm ht
    exact ⟨congrArg UInt64.ofBitVec this.1, this.2⟩

/-! ## Outside the defined range -/

/-- A NaN input gives the integer indefinite value `0x8000000000000000` with invalid. -/
theorem toU64Seq_nan (c : Bits f) (rm : RoundingMode) {x : Bits f} (hx : x.isNaN = true) :
    (toU64Seq f rm c x).1 = signBit64 ∧ (toU64Seq f rm c x).2.invalid = true := by
  have hcmp : Spec.cmp f x c = .unordered := (Spec.cmp_unordered_iff x c).mpr (.inl hx)
  unfold toU64Seq
  simp only [SSE.compare_signaling, hcmp, beq_self_eq_true, Bool.or_true, ↓reduceIte]
  rw [SSE.cvtt_of_toInt?_none 64 (SSE.toInt?_of_isNaN _ _ hx)]
  exact ⟨rfl, by simp [hx]⟩

theorem f64ToU64With_nan (rm : RoundingMode) {x : F64} (hx : x.isNaN = true) :
    (f64ToU64With rm x).1 = 0x8000000000000000 ∧ (f64ToU64With rm x).2.invalid = true := by
  rw [f64ToU64With_eq]
  have := toU64Seq_nan (f := Format.binary64) F64two63 rm (x := x.toBits) hx
  exact ⟨congrArg UInt64.ofBitVec this.1, this.2⟩

theorem f32ToU64With_nan (rm : RoundingMode) {x : F32} (hx : x.isNaN = true) :
    (f32ToU64With rm x).1 = 0x8000000000000000 ∧ (f32ToU64With rm x).2.invalid = true := by
  rw [f32ToU64With_eq]
  have := toU64Seq_nan (f := Format.binary32) F32two63 rm (x := x.toBits) hx
  exact ⟨congrArg UInt64.ofBitVec this.1, this.2⟩

/-- `-1.0 ↦ 0xFFFFFFFFFFFFFFFF` with no flags: negative inputs wrap, without invalid. -/
theorem f64ToU64_neg_one : f64ToU64With .nearestEven (.ofBits 0xBFF0000000000000#64) =
    (0xFFFFFFFFFFFFFFFF, {}) := by decide +kernel

/-- `-0.5 ↦ 0` with precision (a valid conversion: `toUInt64? (-0.5) = some 0`). -/
theorem f64ToU64_neg_half : f64ToU64With .nearestEven (.ofBits 0xBFE0000000000000#64) =
    (0, { precision := true }) := by decide +kernel

/-- `2^64 ↦ 0` with invalid. -/
theorem f64ToU64_two_pow_64 : f64ToU64With .nearestEven (.ofBits 0x43F0000000000000#64) =
    (0, { invalid := true }) := by decide +kernel

/-- `+∞ ↦ 0` with invalid. -/
theorem f64ToU64_inf : f64ToU64With .nearestEven (.ofBits 0x7FF0000000000000#64) =
    (0, { invalid := true }) := by decide +kernel

/-- `2^63 ↦ 0x8000000000000000`, no flags (the valid input on the boundary). -/
theorem f64ToU64_two_pow_63 : f64ToU64With .nearestEven (.ofBits 0x43E0000000000000#64) =
    (0x8000000000000000, {}) := by decide +kernel

/-- The largest `double` below `2^64` converts exactly. -/
theorem f64ToU64_max : f64ToU64With .nearestEven (.ofBits 0x43EFFFFFFFFFFFFF#64) =
    (0xFFFFFFFFFFFFF800, {}) := by decide +kernel

/-- `float`: `-1.0f ↦ 0xFFFFFFFFFFFFFFFF`, `2^64 ↦ 0` with invalid. -/
theorem f32ToU64_neg_one : f32ToU64With .nearestEven (.ofBits 0xBF800000#32) =
    (0xFFFFFFFFFFFFFFFF, {}) := by decide +kernel

theorem f32ToU64_two_pow_64 : f32ToU64With .nearestEven (.ofBits 0x5F800000#32) =
    (0, { invalid := true }) := by decide +kernel

/-- The sequence is not an Annex F conversion: on `-1.0` it raises no invalid flag, while the
Annex F conversion `C.Double.toUInt64AnnexF` must (and does). -/
theorem f64ToU64_not_annexF :
    (f64ToU64With .nearestEven (.ofBits 0xBFF0000000000000#64)).2.invalid = false ∧
      (C.Double.toUInt64AnnexF (.ofBits 0xBFF0000000000000#64)).2.invalid = true := by
  constructor <;> decide +kernel

/-- The same for `float`. -/
theorem f32ToU64_not_annexF :
    (f32ToU64With .nearestEven (.ofBits 0xBF800000#32)).2.invalid = false ∧
      (C.Single.toUInt64AnnexF (.ofBits 0xBF800000#32)).2.invalid = true := by
  constructor <;> decide +kernel

/-- Annex F examples: `-1.0` and `2^64` raise invalid with the unspecified value all ones;
`-0.5` truncates to `0` with inexact (it is in range: its integral part is `0`). -/
theorem annexF_u64_examples :
    C.Double.toUInt64AnnexF (.ofBits 0xBFF0000000000000#64) = (0xFFFFFFFFFFFFFFFF, { invalid := true }) ∧
    C.Double.toUInt64AnnexF (.ofBits 0x43F0000000000000#64) = (0xFFFFFFFFFFFFFFFF, { invalid := true }) ∧
    C.Double.toUInt64AnnexF (.ofBits 0xBFE0000000000000#64) = (0, { precision := true }) ∧
    C.Double.toUInt64AnnexF (.ofBits 0x43EFFFFFFFFFFFFF#64) = (0xFFFFFFFFFFFFF800, {}) ∧
    C.Single.toUInt32AnnexF (.ofBits 0x7FC00000#32) = (0xFFFFFFFF, { invalid := true }) ∧
    C.Single.toUInt32AnnexF (.ofBits 0x4F800000#32) = (0xFFFFFFFF, { invalid := true }) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Consumer

end X86Float
