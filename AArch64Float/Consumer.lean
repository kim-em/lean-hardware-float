/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C.Permitted

@[expose] public section

/-!
# AArch64 consumer facts

The facts PLAN.md (*Consumer requirements*, AArch64) asks of the C view on
A64.  A64 has direct unsigned conversions and IEEE `minNum`/`maxNum`, so
each C operation below is a single instruction, proved to give the C
result:

* **integer to floating** (`scvtf`/`ucvtf`): the result is the reference
  conversion `IEEEFloat.Spec.ofInt refPolicy` of the integer, in every
  rounding mode, without flushing (`scvtf_fst`, `ucvtf_fst`), and the
  inexact flag is the reference's (`scvtf_precision`, `ucvtf_precision`);
  at FPCR = 0, the C view's `ofInt32`, …, `ofUInt64` are the reference
  results in round to nearest even (`Double.ofUInt64_eq`, …);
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
* **comparisons**: without flushing, the A64 `Spec.eq`/`lt`/`le`/`unordered`
  are the reference ones, flags included (`eq_ref`, `lt_ref`, `le_ref`,
  `unordered_ref`).
-/

namespace AArch64Float
namespace Consumer

open IEEEFloat
open IEEEFloat.C (refPolicy)

variable {f : Format}

/-! ## Integer to floating -/

section
variable (env : Env) (h : env.fz = false) (h16 : env.fz16 = false)
include h h16

/-- Without flushing, the A64 integer conversion rounds as the reference
does, in every rounding mode. -/
theorem ofInt_fst (n : Int) :
    (IEEEFloat.Spec.ofInt (aarch64Policy env) f env.mode n).1 =
      (IEEEFloat.Spec.ofInt refPolicy f env.mode n).1 :=
  have hR := C.arithPolicy_sameRounding env h h16
  PolicyBits.finite_fst (hR.tininess f) hR.flushOutput n false

/-- Without flushing, the inexact flag of the A64 integer conversion is the
reference's. -/
theorem ofInt_precision (n : Int) :
    (IEEEFloat.Spec.ofInt (aarch64Policy env) f env.mode n).2.precision =
      (IEEEFloat.Spec.ofInt refPolicy f env.mode n).2.precision := by
  have hfo : (aarch64Policy env).flushOutput f = none := flushOutput_none env h h16 f
  unfold IEEEFloat.Spec.ofInt Policy.finite Policy.roundBits Policy.round
  simp only [hfo, show refPolicy.flushOutput f = none from rfl]
  split
  · rfl
  · cases (aarch64Policy env).exactTinyUnderflow && (aarch64Policy env).isTiny f env.mode n <;>
      simp [IEEEFloat.roundWith_snd, refPolicy]

/-- **`scvtf`** without flushing: the reference rounding of the signed
integer. -/
theorem scvtf_fst {w : Nat} (x : BitVec w) :
    (Spec.scvtf f env x).1 = (IEEEFloat.Spec.ofInt refPolicy f env.mode x.toInt).1 :=
  ofInt_fst env h h16 x.toInt

/-- **`ucvtf`** without flushing: the reference rounding of the unsigned
integer. -/
theorem ucvtf_fst {w : Nat} (x : BitVec w) :
    (Spec.ucvtf f env x).1 = (IEEEFloat.Spec.ofInt refPolicy f env.mode (x.toNat : Int)).1 :=
  ofInt_fst env h h16 (x.toNat : Int)

theorem scvtf_precision {w : Nat} (x : BitVec w) :
    (Spec.scvtf f env x).2.precision =
      (IEEEFloat.Spec.ofInt refPolicy f env.mode x.toInt).2.precision :=
  ofInt_precision env h h16 x.toInt

theorem ucvtf_precision {w : Nat} (x : BitVec w) :
    (Spec.ucvtf f env x).2.precision =
      (IEEEFloat.Spec.ofInt refPolicy f env.mode (x.toNat : Int)).2.precision :=
  ofInt_precision env h h16 (x.toNat : Int)

end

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
theorem eq_ref (a b : Bits f) : Spec.eq f env a b = IEEEFloat.Spec.eq refPolicy f a b := by
  unfold Spec.eq IEEEFloat.Spec.eq; rw [compare_ref env hfi]
theorem lt_ref (a b : Bits f) : Spec.lt f env a b = IEEEFloat.Spec.lt refPolicy f a b := by
  unfold Spec.lt IEEEFloat.Spec.lt; rw [compare_ref env hfi]
theorem le_ref (a b : Bits f) : Spec.le f env a b = IEEEFloat.Spec.le refPolicy f a b := by
  unfold Spec.le IEEEFloat.Spec.le; rw [compare_ref env hfi]
theorem unordered_ref (a b : Bits f) :
    Spec.unordered f env a b = IEEEFloat.Spec.unordered refPolicy f a b := by
  unfold Spec.unordered IEEEFloat.Spec.unordered; rw [compare_ref env hfi]

end

/-! ## The C `double` view -/

namespace Double

open C.Double

theorem ofInt32_eq (n : BitVec 32) :
    ofInt32 n = (IEEEFloat.Spec.ofInt refPolicy Format.binary64 .nearestEven n.toInt).1 :=
  scvtf_fst Env.default rfl rfl n
theorem ofInt64_eq (n : BitVec 64) :
    ofInt64 n = (IEEEFloat.Spec.ofInt refPolicy Format.binary64 .nearestEven n.toInt).1 :=
  scvtf_fst Env.default rfl rfl n
theorem ofUInt32_eq (n : BitVec 32) :
    ofUInt32 n = (IEEEFloat.Spec.ofInt refPolicy Format.binary64 .nearestEven (n.toNat : Int)).1 :=
  ucvtf_fst Env.default rfl rfl n
theorem ofUInt64_eq (n : BitVec 64) :
    ofUInt64 n = (IEEEFloat.Spec.ofInt refPolicy Format.binary64 .nearestEven (n.toNat : Int)).1 :=
  ucvtf_fst Env.default rfl rfl n

theorem fmin_eq {a b : T} (ha : Bits.isSNaN (f := Format.binary64) a = false)
    (hb : Bits.isSNaN (f := Format.binary64) b = false) :
    fmin a b = IEEEFloat.C.fmin (f := Format.binary64) a b :=
  fminnm_eq_fmin Format.binary64_wf Env.default rfl rfl rfl ha hb
theorem fmax_eq {a b : T} (ha : Bits.isSNaN (f := Format.binary64) a = false)
    (hb : Bits.isSNaN (f := Format.binary64) b = false) :
    fmax a b = IEEEFloat.C.fmax (f := Format.binary64) a b :=
  fmaxnm_eq_fmax Format.binary64_wf Env.default rfl rfl rfl ha hb

theorem toInt32AnnexF_of_toInt32? {a : T} {i : Int32} (h : toInt32? a = some i) :
    (toInt32AnnexF a).1 = i.toBitVec ∧ (toInt32AnnexF a).2.invalid = false := by
  unfold toInt32? at h
  cases ht : Spec.toInt? Format.binary64 (-(2 ^ 31)) (2 ^ 31 - 1) a with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show (Spec.toFixed Format.binary64 Env.default .towardZero true 32 a).1 = _ ∧ (Spec.toFixed Format.binary64 Env.default .towardZero true 32 a).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary64 _ rfl) true 32 ht]
    exact ⟨by simp, rfl⟩

theorem toInt64AnnexF_of_toInt64? {a : T} {i : Int64} (h : toInt64? a = some i) :
    (toInt64AnnexF a).1 = i.toBitVec ∧ (toInt64AnnexF a).2.invalid = false := by
  unfold toInt64? at h
  cases ht : Spec.toInt? Format.binary64 (-(2 ^ 63)) (2 ^ 63 - 1) a with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show (Spec.toFixed Format.binary64 Env.default .towardZero true 64 a).1 = _ ∧ (Spec.toFixed Format.binary64 Env.default .towardZero true 64 a).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary64 _ rfl) true 64 ht]
    exact ⟨by simp, rfl⟩

theorem toUInt32AnnexF_of_toUInt32? {a : T} {u : UInt32} (h : toUInt32? a = some u) :
    (toUInt32AnnexF a).1 = u.toBitVec ∧ (toUInt32AnnexF a).2.invalid = false := by
  unfold toUInt32? at h
  cases ht : Spec.toInt? Format.binary64 0 (2 ^ 32 - 1) a with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show (Spec.toFixed Format.binary64 Env.default .towardZero false 32 a).1 = _ ∧ (Spec.toFixed Format.binary64 Env.default .towardZero false 32 a).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary64 _ rfl) false 32 ht]
    exact ⟨by rw [bitVec_ofInt_of_nonneg (lo_le_of_toInt? ht).1]; rfl, rfl⟩

theorem toUInt64AnnexF_of_toUInt64? {a : T} {u : UInt64} (h : toUInt64? a = some u) :
    (toUInt64AnnexF a).1 = u.toBitVec ∧ (toUInt64AnnexF a).2.invalid = false := by
  unfold toUInt64? at h
  cases ht : Spec.toInt? Format.binary64 0 (2 ^ 64 - 1) a with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show (Spec.toFixed Format.binary64 Env.default .towardZero false 64 a).1 = _ ∧ (Spec.toFixed Format.binary64 Env.default .towardZero false 64 a).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary64 _ rfl) false 64 ht]
    exact ⟨by rw [bitVec_ofInt_of_nonneg (lo_le_of_toInt? ht).1]; rfl, rfl⟩

/-- Outside the range of `toInt32?` (NaN, infinity, out of range), the
Annex F conversion saturates with invalid. -/
theorem toInt32AnnexF_of_none {a : T} (h : toInt32? a = none) :
    toInt32AnnexF a = saturate (f := Format.binary64) true 32 a := by
  unfold toInt32? at h
  exact toFixed_of_toInt?_none Env.default (flushInput_binary64 _ rfl) true 32
    (Option.map_eq_none_iff.1 h)
theorem toInt64AnnexF_of_none {a : T} (h : toInt64? a = none) :
    toInt64AnnexF a = saturate (f := Format.binary64) true 64 a := by
  unfold toInt64? at h
  exact toFixed_of_toInt?_none Env.default (flushInput_binary64 _ rfl) true 64
    (Option.map_eq_none_iff.1 h)
theorem toUInt32AnnexF_of_none {a : T} (h : toUInt32? a = none) :
    toUInt32AnnexF a = saturate (f := Format.binary64) false 32 a := by
  unfold toUInt32? at h
  exact toFixed_of_toInt?_none Env.default (flushInput_binary64 _ rfl) false 32
    (Option.map_eq_none_iff.1 h)
theorem toUInt64AnnexF_of_none {a : T} (h : toUInt64? a = none) :
    toUInt64AnnexF a = saturate (f := Format.binary64) false 64 a := by
  unfold toUInt64? at h
  exact toFixed_of_toInt?_none Env.default (flushInput_binary64 _ rfl) false 64
    (Option.map_eq_none_iff.1 h)

end Double

/-! ## The C `float` view -/

namespace Single

open C.Single

theorem ofInt32_eq (n : BitVec 32) :
    ofInt32 n = (IEEEFloat.Spec.ofInt refPolicy Format.binary32 .nearestEven n.toInt).1 :=
  scvtf_fst Env.default rfl rfl n
theorem ofInt64_eq (n : BitVec 64) :
    ofInt64 n = (IEEEFloat.Spec.ofInt refPolicy Format.binary32 .nearestEven n.toInt).1 :=
  scvtf_fst Env.default rfl rfl n
theorem ofUInt32_eq (n : BitVec 32) :
    ofUInt32 n = (IEEEFloat.Spec.ofInt refPolicy Format.binary32 .nearestEven (n.toNat : Int)).1 :=
  ucvtf_fst Env.default rfl rfl n
theorem ofUInt64_eq (n : BitVec 64) :
    ofUInt64 n = (IEEEFloat.Spec.ofInt refPolicy Format.binary32 .nearestEven (n.toNat : Int)).1 :=
  ucvtf_fst Env.default rfl rfl n

theorem fmin_eq {a b : T} (ha : Bits.isSNaN (f := Format.binary32) a = false)
    (hb : Bits.isSNaN (f := Format.binary32) b = false) :
    fmin a b = IEEEFloat.C.fmin (f := Format.binary32) a b :=
  fminnm_eq_fmin Format.binary32_wf Env.default rfl rfl rfl ha hb
theorem fmax_eq {a b : T} (ha : Bits.isSNaN (f := Format.binary32) a = false)
    (hb : Bits.isSNaN (f := Format.binary32) b = false) :
    fmax a b = IEEEFloat.C.fmax (f := Format.binary32) a b :=
  fmaxnm_eq_fmax Format.binary32_wf Env.default rfl rfl rfl ha hb

theorem toInt32AnnexF_of_toInt32? {a : T} {i : Int32} (h : toInt32? a = some i) :
    (toInt32AnnexF a).1 = i.toBitVec ∧ (toInt32AnnexF a).2.invalid = false := by
  unfold toInt32? at h
  cases ht : Spec.toInt? Format.binary32 (-(2 ^ 31)) (2 ^ 31 - 1) a with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show (Spec.toFixed Format.binary32 Env.default .towardZero true 32 a).1 = _ ∧ (Spec.toFixed Format.binary32 Env.default .towardZero true 32 a).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary32 _ rfl) true 32 ht]
    exact ⟨by simp, rfl⟩

theorem toInt64AnnexF_of_toInt64? {a : T} {i : Int64} (h : toInt64? a = some i) :
    (toInt64AnnexF a).1 = i.toBitVec ∧ (toInt64AnnexF a).2.invalid = false := by
  unfold toInt64? at h
  cases ht : Spec.toInt? Format.binary32 (-(2 ^ 63)) (2 ^ 63 - 1) a with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show (Spec.toFixed Format.binary32 Env.default .towardZero true 64 a).1 = _ ∧ (Spec.toFixed Format.binary32 Env.default .towardZero true 64 a).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary32 _ rfl) true 64 ht]
    exact ⟨by simp, rfl⟩

theorem toUInt32AnnexF_of_toUInt32? {a : T} {u : UInt32} (h : toUInt32? a = some u) :
    (toUInt32AnnexF a).1 = u.toBitVec ∧ (toUInt32AnnexF a).2.invalid = false := by
  unfold toUInt32? at h
  cases ht : Spec.toInt? Format.binary32 0 (2 ^ 32 - 1) a with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show (Spec.toFixed Format.binary32 Env.default .towardZero false 32 a).1 = _ ∧ (Spec.toFixed Format.binary32 Env.default .towardZero false 32 a).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary32 _ rfl) false 32 ht]
    exact ⟨by rw [bitVec_ofInt_of_nonneg (lo_le_of_toInt? ht).1]; rfl, rfl⟩

theorem toUInt64AnnexF_of_toUInt64? {a : T} {u : UInt64} (h : toUInt64? a = some u) :
    (toUInt64AnnexF a).1 = u.toBitVec ∧ (toUInt64AnnexF a).2.invalid = false := by
  unfold toUInt64? at h
  cases ht : Spec.toInt? Format.binary32 0 (2 ^ 64 - 1) a with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show (Spec.toFixed Format.binary32 Env.default .towardZero false 64 a).1 = _ ∧ (Spec.toFixed Format.binary32 Env.default .towardZero false 64 a).2.invalid = false
    rw [toFixed_of_toInt? Env.default (flushInput_binary32 _ rfl) false 64 ht]
    exact ⟨by rw [bitVec_ofInt_of_nonneg (lo_le_of_toInt? ht).1]; rfl, rfl⟩

theorem toInt32AnnexF_of_none {a : T} (h : toInt32? a = none) :
    toInt32AnnexF a = saturate (f := Format.binary32) true 32 a := by
  unfold toInt32? at h
  exact toFixed_of_toInt?_none Env.default (flushInput_binary32 _ rfl) true 32
    (Option.map_eq_none_iff.1 h)
theorem toInt64AnnexF_of_none {a : T} (h : toInt64? a = none) :
    toInt64AnnexF a = saturate (f := Format.binary32) true 64 a := by
  unfold toInt64? at h
  exact toFixed_of_toInt?_none Env.default (flushInput_binary32 _ rfl) true 64
    (Option.map_eq_none_iff.1 h)
theorem toUInt32AnnexF_of_none {a : T} (h : toUInt32? a = none) :
    toUInt32AnnexF a = saturate (f := Format.binary32) false 32 a := by
  unfold toUInt32? at h
  exact toFixed_of_toInt?_none Env.default (flushInput_binary32 _ rfl) false 32
    (Option.map_eq_none_iff.1 h)
theorem toUInt64AnnexF_of_none {a : T} (h : toUInt64? a = none) :
    toUInt64AnnexF a = saturate (f := Format.binary32) false 64 a := by
  unfold toUInt64? at h
  exact toFixed_of_toInt?_none Env.default (flushInput_binary32 _ rfl) false 64
    (Option.map_eq_none_iff.1 h)

end Single

/-! ## Where the A64 view differs from x86

These are the A64 facts; `tests/lean/X86FloatTest/A64CView.lean` puts them
side by side with the x86 view. -/

namespace Double
open C.Double

/-- `0.0 / 0.0` is the A64 default NaN, the *positive* quiet NaN
`0x7FF8000000000000` (x86 gives the negative `0xFFF8000000000000`); both
are permitted. -/
theorem zero_div_zero : div 0#64 0#64 = 0x7FF8000000000000#64 := by decide +kernel

/-- `(int)NaN` under Annex F: A64 saturates a NaN to `0` (x86: `INT_MIN`),
with invalid. -/
theorem toInt32AnnexF_nan :
    toInt32AnnexF 0x7FF8000000000000#64 = (0#32, { invalid := true }) := by decide +kernel

/-- `(int)1e10`: A64 saturates to `INT_MAX` (x86: `INT_MIN`), with invalid. -/
theorem toInt32AnnexF_big :
    toInt32AnnexF 0x4202A05F20000000#64 = (0x7FFFFFFF#32, { invalid := true }) := by decide +kernel

/-- `(uint64_t)-1.0`: A64 `fcvtzu` saturates to `0` with invalid. -/
theorem toUInt64AnnexF_neg_one :
    toUInt64AnnexF 0xBFF0000000000000#64 = (0#64, { invalid := true }) := by decide +kernel

/-- A signalling NaN operand of `fmin`: `fminnm` returns it quieted (with
invalid), where the target-neutral `IEEEFloat.C.fmin` (and the x86 view)
treats it as quiet and returns the other operand.  Both are permitted: C
leaves signalling NaNs unspecified (F.2.1). -/
theorem fmin_sNaN :
    fmin 0x7FF0000000000001#64 0x3FF0000000000000#64 = 0x7FF8000000000001#64 ∧
      IEEEFloat.C.fmin (f := Format.binary64) 0x7FF0000000000001#64 0x3FF0000000000000#64 =
        0x3FF0000000000000#64 := ⟨by decide +kernel, by rfl⟩

end Double

end Consumer
end AArch64Float
