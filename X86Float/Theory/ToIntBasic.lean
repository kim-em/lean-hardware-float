/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.API
public import X86Float.C.Basic
public import X86Float.Fast.C

open IEEEFloat

@[expose] public section

/-!
# Float to integer: the specification and x86 forms

The part of `X86Float/Theory/ToInt.lean` that needs only the API (not the
reference implementation or its correctness proof), so that it is a light
import:

* the specification form `toInt? lo hi` returns `some t` exactly for a
  finite input whose truncation `t` lies in `[lo, hi]`, and `none`
  otherwise (`toInt?_eq_some_iff`, `toInt?_eq_none_iff`);
* the x86 form `Spec.toInt x86Policy w .towardZero true` agrees with it (as `BitVec.ofInt w t`, precision iff
  inexact) when it returns `some`, and otherwise returns the integer
  indefinite value `0x80…0` and raises invalid (`cvtt_of_toInt?_some`,
  `cvtt_of_toInt?_none`, `cvtt_invalid_iff`);
* the same per format and width for the API and the C view: whenever
  `toInt32? a = some n`, `cvtt32 a = n.toBitVec` (`F64.cvtt32_of_toInt32?`,
  `F32.cvtt64_of_toInt64?`, `C.Double.cvtt32_of_toInt32?`, …).
-/

namespace X86Float
namespace SSE
open IEEEFloat.Spec

variable {f : Format}

/-- The range bounds `cvtt` uses at width `w`. -/
abbrev cvttLo (w : Nat) : Int := -(2 ^ (w - 1) : Int)
abbrev cvttHi (w : Nat) : Int := 2 ^ (w - 1) - 1

/-! ## The specification form -/

/-- `toInt?` returns `some t` exactly for a finite input whose truncation
`t` is in range. -/
theorem toInt?_eq_some_iff (lo hi : Int) (a : Bits f) (t : Int) :
    toInt? f lo hi a = some t ↔
      a.isFinite = true ∧ truncate f (decode a) = t ∧ lo ≤ t ∧ t ≤ hi := by
  unfold toInt?
  show _ ↔ (decode a).isFinite = true ∧ _
  generalize decode a = v
  cases v with
  | finite =>
    simp only [Value.isFinite, true_and]
    split
    · constructor
      · intro h; cases h; exact ⟨rfl, ‹_ ∧ _›⟩
      · rintro ⟨rfl, _⟩; rfl
    · constructor
      · intro h; cases h
      · rintro ⟨rfl, h⟩; exact absurd h ‹_›
  | inf => simp [Value.isFinite]
  | nan => simp [Value.isFinite]

/-- `toInt?` returns `none` exactly for a NaN, an infinity, or a finite
input whose truncation is out of range. -/
theorem toInt?_eq_none_iff (lo hi : Int) (a : Bits f) :
    toInt? f lo hi a = none ↔
      a.isNaN = true ∨ a.isInf = true ∨
      (a.isFinite = true ∧ (truncate f (decode a) < lo ∨ hi < truncate f (decode a))) := by
  unfold toInt?
  show _ ↔ (decode a).isNaN = true ∨ (decode a).isInf = true ∨ ((decode a).isFinite = true ∧ _)
  generalize decode a = v
  cases v with
  | finite =>
    simp only [Value.isFinite, Value.isNaN, Value.isInf, true_and]
    split
    · simp only [reduceCtorEq, false_iff, Bool.false_eq_true, false_or]; lia
    · simp only [true_iff, Bool.false_eq_true, false_or]; lia
  | inf => simp [Value.isInf]
  | nan => simp [Value.isNaN]

theorem toInt?_of_isNaN (lo hi : Int) {a : Bits f} (h : a.isNaN = true) : toInt? f lo hi a = none :=
  (toInt?_eq_none_iff lo hi a).2 (.inl h)

theorem toInt?_of_isInf (lo hi : Int) {a : Bits f} (h : a.isInf = true) : toInt? f lo hi a = none :=
  (toInt?_eq_none_iff lo hi a).2 (.inr (.inl h))

/-! ## The x86 form -/

/-- `cvtt` agrees with `toInt?` when that returns `some t`: the result is
`t` as a `w`-bit two's-complement integer, precision is raised iff the
truncation is inexact, and nothing else. -/
theorem cvtt_of_toInt?_some (w : Nat) {a : Bits f} {t : Int}
    (h : toInt? f (cvttLo w) (cvttHi w) a = some t) :
    Spec.toInt x86Policy f .towardZero true w a = (BitVec.ofInt w t, { precision := ((t : Rat) != (decode a).rat) }) := by
  simp only [SSE.toInt_eq_toInt?]; rw [h]

/-- Otherwise `cvtt` returns the integer indefinite value and raises invalid. -/
theorem cvtt_of_toInt?_none (w : Nat) {a : Bits f} (h : toInt? f (cvttLo w) (cvttHi w) a = none) :
    Spec.toInt x86Policy f .towardZero true w a = (intIndefinite w, { invalid := true }) := by
  simp only [SSE.toInt_eq_toInt?]; rw [h]

/-- `cvtt` raises invalid exactly when the specification form is `none`. -/
theorem cvtt_invalid_iff (w : Nat) (a : Bits f) :
    (Spec.toInt x86Policy f .towardZero true w a).2.invalid = true ↔ toInt? f (cvttLo w) (cvttHi w) a = none := by
  cases h : toInt? f (cvttLo w) (cvttHi w) a with
  | none => simp [cvtt_of_toInt?_none w h]
  | some t => simp [cvtt_of_toInt?_some w h]

/-- In the valid case precision is raised exactly when the input is not an
integer. -/
theorem cvtt_precision_iff (w : Nat) {a : Bits f} {t : Int}
    (h : toInt? f (cvttLo w) (cvttHi w) a = some t) :
    (Spec.toInt x86Policy f .towardZero true w a).2.precision = true ↔ (t : Rat) ≠ (decode a).rat := by
  rw [cvtt_of_toInt?_some w h]; simp

/-- The integer indefinite value is the bit pattern of `INT_MIN = -2^(w-1)`. -/
theorem intIndefinite_eq_ofInt {w : Nat} (hw : 1 ≤ w) :
    intIndefinite w = BitVec.ofInt w (-(2 ^ (w - 1) : Int)) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by lia⟩
  apply BitVec.eq_of_toNat_eq
  rw [intIndefinite, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  simp only [Nat.add_sub_cancel]
  have hp : (2 : Nat) ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hk := Nat.two_pow_pos k
  rw [Nat.mod_eq_of_lt (by lia)]
  have e : (-(2 ^ k : Int)) = (2 ^ k : Int) + (-1) * ((2 ^ (k + 1) : Nat) : Int) := by
    rw [hp]; push_cast; lia
  rw [e, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by lia) (by rw [hp]; push_cast; lia)]
  rw [show ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) by push_cast; rfl, Int.toNat_natCast]

end SSE

/-! ## Per format and width -/

/-- `cvttsd2si r32` agrees with `toInt32?` whenever that is `some n`. -/
theorem F64.cvtt32_of_toInt32? {a : BitVec 64} {n : Int32} (h : F64.toInt32? a = some n) :
    F64.cvtt32 a = n.toBitVec := by
  unfold F64.toInt32? at h
  cases ht : Spec.toInt? Format.binary64 (-(2 ^ 31)) (2 ^ 31 - 1) a with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; cases h
    rw [F64.cvtt32, F64.cvtt32With, SSE.cvtt_of_toInt?_some 32 ht, Int32.toBitVec_ofInt]

/-- `cvttsd2si r64` agrees with `toInt64?` whenever that is `some n`. -/
theorem F64.cvtt64_of_toInt64? {a : BitVec 64} {n : Int64} (h : F64.toInt64? a = some n) :
    F64.cvtt64 a = n.toBitVec := by
  unfold F64.toInt64? at h
  cases ht : Spec.toInt? Format.binary64 (-(2 ^ 63)) (2 ^ 63 - 1) a with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; cases h
    rw [F64.cvtt64, F64.cvtt64With, SSE.cvtt_of_toInt?_some 64 ht, Int64.toBitVec_ofInt]

/-- `cvttss2si r32` agrees with `toInt32?` whenever that is `some n`. -/
theorem F32.cvtt32_of_toInt32? {a : BitVec 32} {n : Int32} (h : F32.toInt32? a = some n) :
    F32.cvtt32 a = n.toBitVec := by
  unfold F32.toInt32? at h
  cases ht : Spec.toInt? Format.binary32 (-(2 ^ 31)) (2 ^ 31 - 1) a with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; cases h
    rw [F32.cvtt32, F32.cvtt32With, SSE.cvtt_of_toInt?_some 32 ht, Int32.toBitVec_ofInt]

/-- `cvttss2si r64` agrees with `toInt64?` whenever that is `some n`. -/
theorem F32.cvtt64_of_toInt64? {a : BitVec 32} {n : Int64} (h : F32.toInt64? a = some n) :
    F32.cvtt64 a = n.toBitVec := by
  unfold F32.toInt64? at h
  cases ht : Spec.toInt? Format.binary32 (-(2 ^ 63)) (2 ^ 63 - 1) a with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; cases h
    rw [F32.cvtt64, F32.cvtt64With, SSE.cvtt_of_toInt?_some 64 ht, Int64.toBitVec_ofInt]

/-- `(int32_t) d`, when defined, is what `cvttsd2si r32` computes. -/
theorem C.Double.cvtt32_of_toInt32? {a : BitVec 64} {n : Int32} (h : C.Double.toInt32? a = some n) :
    F64.cvtt32 a = n.toBitVec := F64.cvtt32_of_toInt32? h

/-- `(int64_t) d`, when defined, is what `cvttsd2si r64` computes. -/
theorem C.Double.cvtt64_of_toInt64? {a : BitVec 64} {n : Int64} (h : C.Double.toInt64? a = some n) :
    F64.cvtt64 a = n.toBitVec := F64.cvtt64_of_toInt64? h

/-- `(int32_t) f`, when defined, is what `cvttss2si r32` computes. -/
theorem C.Single.cvtt32_of_toInt32? {a : BitVec 32} {n : Int32} (h : C.Single.toInt32? a = some n) :
    F32.cvtt32 a = n.toBitVec := F32.cvtt32_of_toInt32? h

/-- `(int64_t) f`, when defined, is what `cvttss2si r64` computes. -/
theorem C.Single.cvtt64_of_toInt64? {a : BitVec 32} {n : Int64} (h : C.Single.toInt64? a = some n) :
    F32.cvtt64 a = n.toBitVec := F32.cvtt64_of_toInt64? h

/-- The Annex F form agrees with ordinary C whenever that is defined. -/
theorem C.Double.toInt32AnnexF_of_toInt32? {a : BitVec 64} {n : Int32}
    (h : C.Double.toInt32? a = some n) : (C.Double.toInt32AnnexF a).1 = n.toBitVec :=
  F64.cvtt32_of_toInt32? h

theorem C.Double.toInt64AnnexF_of_toInt64? {a : BitVec 64} {n : Int64}
    (h : C.Double.toInt64? a = some n) : (C.Double.toInt64AnnexF a).1 = n.toBitVec :=
  F64.cvtt64_of_toInt64? h

theorem C.Single.toInt32AnnexF_of_toInt32? {a : BitVec 32} {n : Int32}
    (h : C.Single.toInt32? a = some n) : (C.Single.toInt32AnnexF a).1 = n.toBitVec :=
  F32.cvtt32_of_toInt32? h

theorem C.Single.toInt64AnnexF_of_toInt64? {a : BitVec 32} {n : Int64}
    (h : C.Single.toInt64? a = some n) : (C.Single.toInt64AnnexF a).1 = n.toBitVec :=
  F32.cvtt64_of_toInt64? h

end X86Float
