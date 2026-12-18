/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C.Permitted
public import IEEEFloat.Theory.RoundBasic

@[expose] public section

/-!
# AArch64 consumer facts

The facts PLAN.md (*Consumer requirements*, AArch64) asks of the C view on
A64.  A64 has direct unsigned conversions and IEEE `minNum`/`maxNum`, so
each C operation below is a single instruction, proved to give the C
result:

* **integer to floating** (`scvtf`/`ucvtf`): the result and the flags are
  the reference conversion `IEEEFloat.Spec.ofInt refPolicy` of the
  integer, in every environment and rounding mode (`scvtf_ref`,
  `ucvtf_ref`): a nonzero integer has magnitude at least `1 ≥ 2^emin`, so
  it is never tiny and neither flushing, nor tininess before rounding, nor
  `UFE` applies (`int_isTiny`, `int_isTinyBefore`); at FPCR = 0, the C
  view's `ofInt32`, …, `ofUInt64` are the reference results in round to
  nearest even (`Double.ofUInt64_eq`, …);
* **floating to integer** (`fcvtzs`/`fcvtzu`): on the inputs where
  `toInt32?`, …, `toUInt64?` are defined, the Annex F conversion returns
  that integer and raises no invalid (`Double.toUInt64AnnexF_of_toUInt64?`,
  …); on every other input it saturates with invalid, as Annex F requires
  (`Double.toUInt64AnnexF_of_none`, …; the generic forms are
  `toFixed_of_toInt?` and `toFixed_of_toInt?_none`);
* **`fmin`/`fmax`** (`fminnm`/`fmaxnm`): equal to C `fmin`/`fmax`
  (`IEEEFloat.C.fmin`) on non-signalling operands (`fminnm_eq_fmin`,
  `fmaxnm_eq_fmax`), with exactly the C flags (`fminnm_flags`,
  `fmaxnm_flags`: invalid only for a signalling NaN, so `MinMaxFlagsOK`);
* **comparisons**: without flushing, the IEEE predicates `Spec.eq`/`lt`/`le`/
  `unordered` at the A64 policy are the reference ones, flags included (`eq_ref`, `lt_ref`, `le_ref`,
  `unordered_ref`).
-/

namespace AArch64Float
namespace Consumer

open IEEEFloat
open IEEEFloat.C (refPolicy)

variable {f : Format}

/-! ## Integer to floating -/

section
open RatPow Grid

/-- A value of magnitude at least `2^emin` is not tiny after rounding. -/
theorem isTiny_of_normal (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (h : f.emin ≤ floorLog2 q.abs) : isTiny f rm q = false := by
  have ha := abs_pos_of_ne hq
  unfold isTiny
  simp only [abs_eq_ite, decide_eq_false_iff_not, Rat.not_lt]
  obtain ⟨l1, -⟩ := floorLog2_spec ha
  generalize hE : floorLog2 q.abs = E at l1 h
  have hy : ((2 ^ f.fracBits : Nat) : Rat) ≤ q.abs / 2 ^ (E - f.fracBits) := by
    rw [← RatPow.two_zpow_natCast]
    have := two_zpow_le_div (Q := E - f.fracBits) l1
    rwa [show E - (E - (f.fracBits : Int)) = ((f.fracBits : Nat) : Int) by lia] at this
  have hfl : 2 ^ f.fracBits ≤ (q.abs / 2 ^ (E - f.fracBits)).floor.toNat := by
    have : ((2 ^ f.fracBits : Nat) : Int) ≤ (q.abs / 2 ^ (E - f.fracBits)).floor :=
      Rat.le_floor_iff.mpr (by rw [Rat.intCast_natCast]; exact hy)
    lia
  have hmu := floor_toNat_le_roundToInt rm (decide (q < 0)) (q.abs / 2 ^ (E - f.fracBits))
  have : ((2 ^ f.fracBits : Nat) : Rat) ≤
      (roundToInt rm (decide (q < 0)) (q.abs / 2 ^ (E - f.fracBits)) : Rat) := by
    exact_mod_cast (Nat.le_trans hfl hmu)
  have h3 := Rat.mul_le_mul_of_nonneg_right this (RatPow.two_zpow_nonneg (E - f.fracBits))
  rw [← RatPow.two_zpow_natCast, ← RatPow.two_zpow_add,
    show ((f.fracBits : Nat) : Int) + (E - f.fracBits) = E by lia] at h3
  exact Rat.le_trans (RatPow.two_zpow_le_iff.mpr h) h3

theorem emin_nonpos (hf : f.WF) : f.emin ≤ 0 := by
  have h := bias_eq hf
  have : 4 ≤ 2 ^ f.e := by
    have := Nat.pow_le_pow_right (n := 2) (by lia) hf.1; simpa using this
  rw [emin_eq]; lia

theorem one_le_abs_int {n : Int} (hn : n ≠ 0) : (1 : Rat) ≤ (n : Rat).abs := by
  rw [Grid.abs_intCast]
  have : 1 ≤ n.natAbs := by lia
  exact_mod_cast this

/-- A nonzero integer is not tiny after rounding (its magnitude is at least
`1 ≥ 2^emin`). -/
theorem int_isTiny (hf : f.WF) (rm : RoundingMode) {n : Int} (hn : n ≠ 0) :
    isTiny f rm (n : Rat) = false := by
  have hq : (n : Rat) ≠ 0 := by exact_mod_cast hn
  refine isTiny_of_normal rm hq ?_
  have h1 := one_le_abs_int hn
  have := le_floorLog2_of_pow_le (abs_pos_of_ne hq) (E := 0) (by simpa using h1)
  have := emin_nonpos hf
  lia

/-- A nonzero integer is not tiny before rounding. -/
theorem int_isTinyBefore (hf : f.WF) {n : Int} (hn : n ≠ 0) :
    isTinyBefore f (n : Rat) = false := by
  unfold isTinyBefore
  simp only [decide_eq_false_iff_not, Rat.not_lt]
  have h0 : (2 : Rat) ^ f.emin ≤ 1 := RatPow.two_zpow_le_iff.mpr (emin_nonpos hf)
  refine Rat.le_trans h0 ?_
  split
  · rename_i h
    have : n < 0 := by exact_mod_cast h
    have : ((n : Int) : Rat) ≤ ((-1 : Int) : Rat) := by exact_mod_cast (show n ≤ -1 by lia)
    simp only [Rat.intCast_neg, Rat.intCast_one] at this
    grind
  · rename_i h
    have : 0 ≤ n := by
      have : ¬ n < 0 := fun h' => h (by exact_mod_cast h')
      lia
    exact_mod_cast (show 1 ≤ n by lia)

end

/-- **The A64 integer conversion is the reference's**, result and flags, in
every environment and rounding mode: a nonzero integer is never tiny (in
either tininess rule), so neither flushing (`FZ`, `FZ16`), nor tininess
before rounding, nor `UFE` changes anything. -/
theorem ofInt_ref (hf : f.WF) (env : Env) (rm : RoundingMode) (n : Int) :
    IEEEFloat.Spec.ofInt (aarch64Policy env) f rm n = IEEEFloat.Spec.ofInt refPolicy f rm n := by
  unfold IEEEFloat.Spec.ofInt Policy.finite
  split
  · rfl
  rename_i hq
  have hn : n ≠ 0 := by intro h; apply hq; simp [h]
  have ht := int_isTiny hf rm hn
  have hb := int_isTinyBefore hf hn
  have he : roundWith .beforeRounding f rm n = roundWith .afterRounding f rm n := by
    rw [roundWith_eq, roundWith_eq]; simp [isTinyWith, ht, hb]
  unfold Policy.roundBits Policy.round Policy.isTiny
  cases (aarch64Policy env).flushOutput f <;> simp [refPolicy, isTinyWith, hb, he]

/-- **`scvtf`**: the reference conversion of the signed integer, result and
flags, in every environment. -/
theorem scvtf_ref (hf : f.WF) (env : Env) {w : Nat} (x : BitVec w) :
    Spec.scvtf f env x = IEEEFloat.Spec.ofInt refPolicy f env.mode x.toInt :=
  ofInt_ref hf env env.mode x.toInt

/-- **`ucvtf`**: the reference conversion of the unsigned integer, result and
flags, in every environment. -/
theorem ucvtf_ref (hf : f.WF) (env : Env) {w : Nat} (x : BitVec w) :
    Spec.ucvtf f env x = IEEEFloat.Spec.ofInt refPolicy f env.mode (x.toNat : Int) :=
  ofInt_ref hf env env.mode (x.toNat : Int)

/-! ## Floating to integer -/

theorem lo_le_of_toInt? {lo hi t : Int} {a : Bits f} (h : Spec.toInt? f lo hi a = some t) :
    lo ≤ t ∧ t ≤ hi := by
  unfold Spec.toInt? at h
  dsimp only at h
  split at h
  · split at h
    · rename_i hr; cases h; exact hr
    · cases h
  · cases h

section
variable (env : Env) (hfi : (aarch64Policy env).flushInput f = none)
include hfi

/-- Without input flushing, a truncating A64 conversion of an operand in
range returns its truncation, raising only inexact. -/
theorem toFixed_of_toInt? (signed : Bool) (w : Nat) {a : Bits f} {t : Int}
    (ht : Spec.toInt? f (bif signed then -(2 ^ (w - 1) : Int) else 0)
      (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1) a = some t) :
    Spec.toFixed f env .towardZero signed w a =
      (BitVec.ofInt w t, { precision := ((t : Rat) != (decode a).rat) }) := by
  unfold Spec.toFixed IEEEFloat.Spec.toInt Policy.unpack1
  rw [hfi]
  simp only [IEEEFloat.Spec.toIntRound?_towardZero, ht]

/-- Without input flushing, a truncating A64 conversion of a NaN, an
infinity or an out-of-range operand saturates, with invalid. -/
theorem toFixed_of_toInt?_none (signed : Bool) (w : Nat) {a : Bits f}
    (ht : Spec.toInt? f (bif signed then -(2 ^ (w - 1) : Int) else 0)
      (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1) a = none) :
    Spec.toFixed f env .towardZero signed w a = saturate signed w a := by
  unfold Spec.toFixed IEEEFloat.Spec.toInt Policy.unpack1
  rw [hfi]
  simp only [IEEEFloat.Spec.toIntRound?_towardZero, ht]
  rfl

end

theorem flushInput_binary64 (env : Env) (h : env.fz = false) :
    (aarch64Policy env).flushInput Format.binary64 = none := by
  show AArch64Float.flushInput env Format.binary64 = none
  have hne : Format.binary64 ≠ Format.binary16 := by decide
  unfold AArch64Float.flushInput; simp [h, hne]

theorem flushInput_binary32 (env : Env) (h : env.fz = false) :
    (aarch64Policy env).flushInput Format.binary32 = none := by
  show AArch64Float.flushInput env Format.binary32 = none
  have hne : Format.binary32 ≠ Format.binary16 := by decide
  unfold AArch64Float.flushInput; simp [h, hne]

theorem bitVec_ofInt_of_nonneg {w : Nat} {t : Int} (h : 0 ≤ t) :
    BitVec.ofInt w t = BitVec.ofNat w t.toNat := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  simp

/-! ## `fmin`/`fmax` -/

/-- **`fminnm` is C `fmin`** on operands that are not signalling NaNs,
without flushing and with `DN` clear, in every rounding mode. -/
theorem fminnm_eq_fmin (hf : f.WF) (env : Env) (h : env.fz = false) (h16 : env.fz16 = false)
    (hdn : env.dn = false) {a b : Bits f} (ha : a.isSNaN = false) (hb : b.isSNaN = false) :
    (Spec.fminnm f env a b).1 = IEEEFloat.C.fmin a b :=
  C.fminnm_fst hf env (flushInput_none env h h16 f) (flushOutput_none env h h16 f) hdn ha hb

/-- **`fmaxnm` is C `fmax`** on operands that are not signalling NaNs. -/
theorem fmaxnm_eq_fmax (hf : f.WF) (env : Env) (h : env.fz = false) (h16 : env.fz16 = false)
    (hdn : env.dn = false) {a b : Bits f} (ha : a.isSNaN = false) (hb : b.isSNaN = false) :
    (Spec.fmaxnm f env a b).1 = IEEEFloat.C.fmax a b :=
  C.fmaxnm_fst hf env (flushInput_none env h h16 f) (flushOutput_none env h h16 f) hdn ha hb

/-- The flags of `fminnm` without flushing and with `UFE` clear: invalid
for a signalling NaN only, so within C's `fmin` contract. -/
theorem fminnm_flags (hf : f.WF) (env : Env) (h : env.fz = false) (h16 : env.fz16 = false)
    (hu : env.ufe = false) (a b : Bits f) :
    (Spec.fminnm f env a b).2 = { invalid := a.isSNaN || b.isSNaN } ∧
      C.MinMaxFlagsOK a b (Spec.fminnm f env a b).2 = true := by
  rw [C.fminnm_snd hf env (flushInput_none env h h16 f) (flushOutput_none env h h16 f) hu]
  refine ⟨rfl, ?_⟩
  unfold C.MinMaxFlagsOK; cases a.isSNaN <;> cases b.isSNaN <;> rfl

theorem fmaxnm_flags (hf : f.WF) (env : Env) (h : env.fz = false) (h16 : env.fz16 = false)
    (hu : env.ufe = false) (a b : Bits f) :
    (Spec.fmaxnm f env a b).2 = { invalid := a.isSNaN || b.isSNaN } ∧
      C.MinMaxFlagsOK a b (Spec.fmaxnm f env a b).2 = true := by
  rw [C.fmaxnm_snd hf env (flushInput_none env h h16 f) (flushOutput_none env h h16 f) hu]
  refine ⟨rfl, ?_⟩
  unfold C.MinMaxFlagsOK; cases a.isSNaN <;> cases b.isSNaN <;> rfl

/-! ## Comparisons -/

section
variable (env : Env) (hfi : (aarch64Policy env).flushInput f = none)
include hfi

theorem compare_ref (signaling : Bool) (a b : Bits f) :
    IEEEFloat.Spec.compare (aarch64Policy env) f signaling a b =
      IEEEFloat.Spec.compare refPolicy f signaling a b := by
  unfold IEEEFloat.Spec.compare Policy.unpack2
  rw [hfi]; rfl

/-- Without input flushing, the A64 comparisons are the reference ones,
flags included (A64 has no input-denormal flag on comparisons without
flushing, nor does the reference). -/
theorem eq_ref (a b : Bits f) :
    IEEEFloat.Spec.eq (aarch64Policy env) f a b = IEEEFloat.Spec.eq refPolicy f a b := by
  unfold IEEEFloat.Spec.eq; rw [compare_ref env hfi]
theorem lt_ref (a b : Bits f) :
    IEEEFloat.Spec.lt (aarch64Policy env) f a b = IEEEFloat.Spec.lt refPolicy f a b := by
  unfold IEEEFloat.Spec.lt; rw [compare_ref env hfi]
theorem le_ref (a b : Bits f) :
    IEEEFloat.Spec.le (aarch64Policy env) f a b = IEEEFloat.Spec.le refPolicy f a b := by
  unfold IEEEFloat.Spec.le; rw [compare_ref env hfi]
theorem unordered_ref (a b : Bits f) :
    IEEEFloat.Spec.unordered (aarch64Policy env) f a b = IEEEFloat.Spec.unordered refPolicy f a b := by
  unfold IEEEFloat.Spec.unordered; rw [compare_ref env hfi]

end

/-! ## The C `double` view -/

namespace Double

open C.Double

theorem ofInt32_eq (n : Int32) :
    ofInt32 n = F64.ofBits (IEEEFloat.Spec.ofInt refPolicy Format.binary64 .nearestEven n.toInt).1 :=
  congrArg (fun r : Bits Format.binary64 × Flags => F64.ofBits r.1) (scvtf_ref (f := Format.binary64) (by decide) Env.default n.toBitVec)
theorem ofInt64_eq (n : Int64) :
    ofInt64 n = F64.ofBits (IEEEFloat.Spec.ofInt refPolicy Format.binary64 .nearestEven n.toInt).1 :=
  congrArg (fun r : Bits Format.binary64 × Flags => F64.ofBits r.1) (scvtf_ref (f := Format.binary64) (by decide) Env.default n.toBitVec)
theorem ofUInt32_eq (n : UInt32) :
    ofUInt32 n = F64.ofBits (IEEEFloat.Spec.ofInt refPolicy Format.binary64 .nearestEven (n.toNat : Int)).1 :=
  congrArg (fun r : Bits Format.binary64 × Flags => F64.ofBits r.1) (ucvtf_ref (f := Format.binary64) (by decide) Env.default n.toBitVec)
theorem ofUInt64_eq (n : UInt64) :
    ofUInt64 n = F64.ofBits (IEEEFloat.Spec.ofInt refPolicy Format.binary64 .nearestEven (n.toNat : Int)).1 :=
  congrArg (fun r : Bits Format.binary64 × Flags => F64.ofBits r.1) (ucvtf_ref (f := Format.binary64) (by decide) Env.default n.toBitVec)

theorem fmin_eq {a b : T} (ha : a.isSNaN = false) (hb : b.isSNaN = false) :
    fmin a b = F64.ofBits (IEEEFloat.C.fmin (f := Format.binary64) a.toBits b.toBits) :=
  congrArg F64.ofBits (fminnm_eq_fmin Format.binary64_wf Env.default rfl rfl rfl ha hb)
theorem fmax_eq {a b : T} (ha : a.isSNaN = false) (hb : b.isSNaN = false) :
    fmax a b = F64.ofBits (IEEEFloat.C.fmax (f := Format.binary64) a.toBits b.toBits) :=
  congrArg F64.ofBits (fmaxnm_eq_fmax Format.binary64_wf Env.default rfl rfl rfl ha hb)

theorem toInt32AnnexF_of_toInt32? {a : T} {i : Int32} (h : toInt32? a = some i) :
    (toInt32AnnexF a).1 = i ∧ (toInt32AnnexF a).2.invalid = false := by
  unfold toInt32? at h
  cases ht : Spec.toInt? Format.binary64 (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show Int32.ofBitVec (Spec.toFixed Format.binary64 Env.default .towardZero true 32 a.toBits).1 = _ ∧
      (Spec.toFixed Format.binary64 Env.default .towardZero true 32 a.toBits).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary64 _ rfl) true 32 ht]
    exact ⟨rfl, rfl⟩

theorem toInt64AnnexF_of_toInt64? {a : T} {i : Int64} (h : toInt64? a = some i) :
    (toInt64AnnexF a).1 = i ∧ (toInt64AnnexF a).2.invalid = false := by
  unfold toInt64? at h
  cases ht : Spec.toInt? Format.binary64 (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show Int64.ofBitVec (Spec.toFixed Format.binary64 Env.default .towardZero true 64 a.toBits).1 = _ ∧
      (Spec.toFixed Format.binary64 Env.default .towardZero true 64 a.toBits).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary64 _ rfl) true 64 ht]
    exact ⟨rfl, rfl⟩

theorem toUInt32AnnexF_of_toUInt32? {a : T} {u : UInt32} (h : toUInt32? a = some u) :
    (toUInt32AnnexF a).1 = u ∧ (toUInt32AnnexF a).2.invalid = false := by
  unfold toUInt32? at h
  cases ht : Spec.toInt? Format.binary64 0 (2 ^ 32 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show UInt32.ofBitVec (Spec.toFixed Format.binary64 Env.default .towardZero false 32 a.toBits).1 = _ ∧
      (Spec.toFixed Format.binary64 Env.default .towardZero false 32 a.toBits).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary64 _ rfl) false 32 ht]
    exact ⟨by rw [bitVec_ofInt_of_nonneg (lo_le_of_toInt? ht).1]; rfl, rfl⟩

theorem toUInt64AnnexF_of_toUInt64? {a : T} {u : UInt64} (h : toUInt64? a = some u) :
    (toUInt64AnnexF a).1 = u ∧ (toUInt64AnnexF a).2.invalid = false := by
  unfold toUInt64? at h
  cases ht : Spec.toInt? Format.binary64 0 (2 ^ 64 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show UInt64.ofBitVec (Spec.toFixed Format.binary64 Env.default .towardZero false 64 a.toBits).1 = _ ∧
      (Spec.toFixed Format.binary64 Env.default .towardZero false 64 a.toBits).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary64 _ rfl) false 64 ht]
    exact ⟨by rw [bitVec_ofInt_of_nonneg (lo_le_of_toInt? ht).1]; rfl, rfl⟩

/-- Outside the range of `toInt32?` (NaN, infinity, out of range), the
Annex F conversion saturates with invalid. -/
theorem toInt32AnnexF_of_none {a : T} (h : toInt32? a = none) :
    toInt32AnnexF a = (Int32.ofBitVec (saturate (f := Format.binary64) true 32 a.toBits).1,
      (saturate (f := Format.binary64) true 32 a.toBits).2) := by
  unfold toInt32? at h
  have e := toFixed_of_toInt?_none Env.default (flushInput_binary64 _ rfl) true 32
    (Option.map_eq_none_iff.1 h)
  show (Int32.ofBitVec (Spec.toFixed Format.binary64 Env.default .towardZero true 32 a.toBits).1,
    (Spec.toFixed Format.binary64 Env.default .towardZero true 32 a.toBits).2) = _
  rw [e]

theorem toInt64AnnexF_of_none {a : T} (h : toInt64? a = none) :
    toInt64AnnexF a = (Int64.ofBitVec (saturate (f := Format.binary64) true 64 a.toBits).1,
      (saturate (f := Format.binary64) true 64 a.toBits).2) := by
  unfold toInt64? at h
  have e := toFixed_of_toInt?_none Env.default (flushInput_binary64 _ rfl) true 64
    (Option.map_eq_none_iff.1 h)
  show (Int64.ofBitVec (Spec.toFixed Format.binary64 Env.default .towardZero true 64 a.toBits).1,
    (Spec.toFixed Format.binary64 Env.default .towardZero true 64 a.toBits).2) = _
  rw [e]

theorem toUInt32AnnexF_of_none {a : T} (h : toUInt32? a = none) :
    toUInt32AnnexF a = (UInt32.ofBitVec (saturate (f := Format.binary64) false 32 a.toBits).1,
      (saturate (f := Format.binary64) false 32 a.toBits).2) := by
  unfold toUInt32? at h
  have e := toFixed_of_toInt?_none Env.default (flushInput_binary64 _ rfl) false 32
    (Option.map_eq_none_iff.1 h)
  show (UInt32.ofBitVec (Spec.toFixed Format.binary64 Env.default .towardZero false 32 a.toBits).1,
    (Spec.toFixed Format.binary64 Env.default .towardZero false 32 a.toBits).2) = _
  rw [e]

theorem toUInt64AnnexF_of_none {a : T} (h : toUInt64? a = none) :
    toUInt64AnnexF a = (UInt64.ofBitVec (saturate (f := Format.binary64) false 64 a.toBits).1,
      (saturate (f := Format.binary64) false 64 a.toBits).2) := by
  unfold toUInt64? at h
  have e := toFixed_of_toInt?_none Env.default (flushInput_binary64 _ rfl) false 64
    (Option.map_eq_none_iff.1 h)
  show (UInt64.ofBitVec (Spec.toFixed Format.binary64 Env.default .towardZero false 64 a.toBits).1,
    (Spec.toFixed Format.binary64 Env.default .towardZero false 64 a.toBits).2) = _
  rw [e]


end Double

/-! ## The C `float` view -/

namespace Single

open C.Single

theorem ofInt32_eq (n : Int32) :
    ofInt32 n = F32.ofBits (IEEEFloat.Spec.ofInt refPolicy Format.binary32 .nearestEven n.toInt).1 :=
  congrArg (fun r : Bits Format.binary32 × Flags => F32.ofBits r.1) (scvtf_ref (f := Format.binary32) (by decide) Env.default n.toBitVec)
theorem ofInt64_eq (n : Int64) :
    ofInt64 n = F32.ofBits (IEEEFloat.Spec.ofInt refPolicy Format.binary32 .nearestEven n.toInt).1 :=
  congrArg (fun r : Bits Format.binary32 × Flags => F32.ofBits r.1) (scvtf_ref (f := Format.binary32) (by decide) Env.default n.toBitVec)
theorem ofUInt32_eq (n : UInt32) :
    ofUInt32 n = F32.ofBits (IEEEFloat.Spec.ofInt refPolicy Format.binary32 .nearestEven (n.toNat : Int)).1 :=
  congrArg (fun r : Bits Format.binary32 × Flags => F32.ofBits r.1) (ucvtf_ref (f := Format.binary32) (by decide) Env.default n.toBitVec)
theorem ofUInt64_eq (n : UInt64) :
    ofUInt64 n = F32.ofBits (IEEEFloat.Spec.ofInt refPolicy Format.binary32 .nearestEven (n.toNat : Int)).1 :=
  congrArg (fun r : Bits Format.binary32 × Flags => F32.ofBits r.1) (ucvtf_ref (f := Format.binary32) (by decide) Env.default n.toBitVec)

theorem fmin_eq {a b : T} (ha : a.isSNaN = false) (hb : b.isSNaN = false) :
    fmin a b = F32.ofBits (IEEEFloat.C.fmin (f := Format.binary32) a.toBits b.toBits) :=
  congrArg F32.ofBits (fminnm_eq_fmin Format.binary32_wf Env.default rfl rfl rfl ha hb)
theorem fmax_eq {a b : T} (ha : a.isSNaN = false) (hb : b.isSNaN = false) :
    fmax a b = F32.ofBits (IEEEFloat.C.fmax (f := Format.binary32) a.toBits b.toBits) :=
  congrArg F32.ofBits (fmaxnm_eq_fmax Format.binary32_wf Env.default rfl rfl rfl ha hb)

theorem toInt32AnnexF_of_toInt32? {a : T} {i : Int32} (h : toInt32? a = some i) :
    (toInt32AnnexF a).1 = i ∧ (toInt32AnnexF a).2.invalid = false := by
  unfold toInt32? at h
  cases ht : Spec.toInt? Format.binary32 (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show Int32.ofBitVec (Spec.toFixed Format.binary32 Env.default .towardZero true 32 a.toBits).1 = _ ∧
      (Spec.toFixed Format.binary32 Env.default .towardZero true 32 a.toBits).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary32 _ rfl) true 32 ht]
    exact ⟨rfl, rfl⟩

theorem toInt64AnnexF_of_toInt64? {a : T} {i : Int64} (h : toInt64? a = some i) :
    (toInt64AnnexF a).1 = i ∧ (toInt64AnnexF a).2.invalid = false := by
  unfold toInt64? at h
  cases ht : Spec.toInt? Format.binary32 (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show Int64.ofBitVec (Spec.toFixed Format.binary32 Env.default .towardZero true 64 a.toBits).1 = _ ∧
      (Spec.toFixed Format.binary32 Env.default .towardZero true 64 a.toBits).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary32 _ rfl) true 64 ht]
    exact ⟨rfl, rfl⟩

theorem toUInt32AnnexF_of_toUInt32? {a : T} {u : UInt32} (h : toUInt32? a = some u) :
    (toUInt32AnnexF a).1 = u ∧ (toUInt32AnnexF a).2.invalid = false := by
  unfold toUInt32? at h
  cases ht : Spec.toInt? Format.binary32 0 (2 ^ 32 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show UInt32.ofBitVec (Spec.toFixed Format.binary32 Env.default .towardZero false 32 a.toBits).1 = _ ∧
      (Spec.toFixed Format.binary32 Env.default .towardZero false 32 a.toBits).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary32 _ rfl) false 32 ht]
    exact ⟨by rw [bitVec_ofInt_of_nonneg (lo_le_of_toInt? ht).1]; rfl, rfl⟩

theorem toUInt64AnnexF_of_toUInt64? {a : T} {u : UInt64} (h : toUInt64? a = some u) :
    (toUInt64AnnexF a).1 = u ∧ (toUInt64AnnexF a).2.invalid = false := by
  unfold toUInt64? at h
  cases ht : Spec.toInt? Format.binary32 0 (2 ^ 64 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show UInt64.ofBitVec (Spec.toFixed Format.binary32 Env.default .towardZero false 64 a.toBits).1 = _ ∧
      (Spec.toFixed Format.binary32 Env.default .towardZero false 64 a.toBits).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary32 _ rfl) false 64 ht]
    exact ⟨by rw [bitVec_ofInt_of_nonneg (lo_le_of_toInt? ht).1]; rfl, rfl⟩

theorem toInt32AnnexF_of_none {a : T} (h : toInt32? a = none) :
    toInt32AnnexF a = (Int32.ofBitVec (saturate (f := Format.binary32) true 32 a.toBits).1,
      (saturate (f := Format.binary32) true 32 a.toBits).2) := by
  unfold toInt32? at h
  have e := toFixed_of_toInt?_none Env.default (flushInput_binary32 _ rfl) true 32
    (Option.map_eq_none_iff.1 h)
  show (Int32.ofBitVec (Spec.toFixed Format.binary32 Env.default .towardZero true 32 a.toBits).1,
    (Spec.toFixed Format.binary32 Env.default .towardZero true 32 a.toBits).2) = _
  rw [e]

theorem toInt64AnnexF_of_none {a : T} (h : toInt64? a = none) :
    toInt64AnnexF a = (Int64.ofBitVec (saturate (f := Format.binary32) true 64 a.toBits).1,
      (saturate (f := Format.binary32) true 64 a.toBits).2) := by
  unfold toInt64? at h
  have e := toFixed_of_toInt?_none Env.default (flushInput_binary32 _ rfl) true 64
    (Option.map_eq_none_iff.1 h)
  show (Int64.ofBitVec (Spec.toFixed Format.binary32 Env.default .towardZero true 64 a.toBits).1,
    (Spec.toFixed Format.binary32 Env.default .towardZero true 64 a.toBits).2) = _
  rw [e]

theorem toUInt32AnnexF_of_none {a : T} (h : toUInt32? a = none) :
    toUInt32AnnexF a = (UInt32.ofBitVec (saturate (f := Format.binary32) false 32 a.toBits).1,
      (saturate (f := Format.binary32) false 32 a.toBits).2) := by
  unfold toUInt32? at h
  have e := toFixed_of_toInt?_none Env.default (flushInput_binary32 _ rfl) false 32
    (Option.map_eq_none_iff.1 h)
  show (UInt32.ofBitVec (Spec.toFixed Format.binary32 Env.default .towardZero false 32 a.toBits).1,
    (Spec.toFixed Format.binary32 Env.default .towardZero false 32 a.toBits).2) = _
  rw [e]

theorem toUInt64AnnexF_of_none {a : T} (h : toUInt64? a = none) :
    toUInt64AnnexF a = (UInt64.ofBitVec (saturate (f := Format.binary32) false 64 a.toBits).1,
      (saturate (f := Format.binary32) false 64 a.toBits).2) := by
  unfold toUInt64? at h
  have e := toFixed_of_toInt?_none Env.default (flushInput_binary32 _ rfl) false 64
    (Option.map_eq_none_iff.1 h)
  show (UInt64.ofBitVec (Spec.toFixed Format.binary32 Env.default .towardZero false 64 a.toBits).1,
    (Spec.toFixed Format.binary32 Env.default .towardZero false 64 a.toBits).2) = _
  rw [e]


end Single

/-! ## Where the A64 view differs from x86

These are the A64 facts; `tests/HardwareFloatTest/A64CView.lean` puts them
side by side with the x86 view. -/

namespace Double
open C.Double

/-- `0.0 / 0.0` is the A64 default NaN, the *positive* quiet NaN
`0x7FF8000000000000` (x86 gives the negative `0xFFF8000000000000`); both
are permitted. -/
theorem zero_div_zero : div (.ofBits 0#64) (.ofBits 0#64) = .ofBits 0x7FF8000000000000#64 := by
  decide +kernel

/-- `(int)NaN` under Annex F: A64 saturates a NaN to `0` (x86: `INT_MIN`),
with invalid. -/
theorem toInt32AnnexF_nan :
    toInt32AnnexF (.ofBits 0x7FF8000000000000#64) = (0, { invalid := true }) := by decide +kernel

/-- `(int)1e10`: A64 saturates to `INT_MAX` (x86: `INT_MIN`), with invalid. -/
theorem toInt32AnnexF_big :
    toInt32AnnexF (.ofBits 0x4202A05F20000000#64) = (0x7FFFFFFF, { invalid := true }) := by
  decide +kernel

/-- `(uint64_t)-1.0`: A64 `fcvtzu` saturates to `0` (x86: all ones,
`UINT64_MAX`), with invalid. -/
theorem toUInt64AnnexF_neg_one :
    toUInt64AnnexF (.ofBits 0xBFF0000000000000#64) = (0, { invalid := true }) := by decide +kernel

/-- A signalling NaN operand of `fmin`: `fminnm` returns it quieted (with
invalid), where the target-neutral `IEEEFloat.C.fmin` (and the x86 view)
treats it as quiet and returns the other operand.  Both are permitted: C
leaves signalling NaNs unspecified (F.2.1). -/
theorem fmin_sNaN :
    fmin (.ofBits 0x7FF0000000000001#64) (.ofBits 0x3FF0000000000000#64) =
        .ofBits 0x7FF8000000000001#64 ∧
      IEEEFloat.C.fmin (f := Format.binary64) 0x7FF0000000000001#64 0x3FF0000000000000#64 =
        0x3FF0000000000000#64 := ⟨by decide +kernel, by rfl⟩

end Double

end Consumer
end AArch64Float
