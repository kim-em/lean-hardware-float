/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.API.Basic
public import AArch64Float.Fast.Basic

@[expose] public section

/-!
# The value types at the fast implementation's boundary

The fast implementation (`AArch64Float/Fast/Basic.lean`) works on encodings
in `UInt64` words.  These are the conversions between those words and the
value types `IEEEFloat.F16`, `BF16`, `F32` and `F64` and core's fixed-width
integers, with the lemmas that carry the specification's bit patterns
across them: `toU_f64 : toU a.toBits = a.bits` for an operand,
`lift_outB64 : F64.lift (outB _ r) = out64 r` for a result.  None of them
builds a `BitVec` or a `Nat`.
-/

namespace AArch64Float.Fast

open IEEEFloat

/-! ## Operands -/

/-- The word of a binary16 value. -/
@[inline] def w16 (a : F16) : UInt64 := a.bits.toUInt64
/-- The word of a binary32 value. -/
@[inline] def w32 (a : F32) : UInt64 := a.bits.toUInt64

theorem toU_f16 (a : F16) : toU (f := Format.binary16) a.toBits = w16 a := F16.Fast.word_eq a
theorem toU_f32 (a : F32) : toU (f := Format.binary32) a.toBits = w32 a := F32.Fast.word_eq a
theorem toU_f64 (a : F64) : toU (f := Format.binary64) a.toBits = a.bits := F64.toNat_toUInt64 a

/-- The word of a negated operand (`fmsub`, `fnmadd`, `fnmsub`). -/
theorem toU_fneg16 (a : F16) : toU (Spec.fneg Format.binary16 a.toBits) = w16 a.neg := toU_f16 a.neg
theorem toU_fneg32 (a : F32) : toU (Spec.fneg Format.binary32 a.toBits) = w32 a.neg := toU_f32 a.neg
theorem toU_fneg64 (a : F64) : toU (Spec.fneg Format.binary64 a.toBits) = a.neg.bits := toU_f64 a.neg

/-! ## Results -/

/-- A word as a binary16 value (its low 16 bits). -/
@[inline] def v16 (u : UInt64) : F16 := ⟨u.toUInt16⟩
/-- A word as a bfloat16 value (its low 16 bits). -/
@[inline] def vbf (u : UInt64) : BF16 := ⟨u.toUInt16⟩
/-- A word as a binary32 value (its low 32 bits). -/
@[inline] def v32 (u : UInt64) : F32 := ⟨u.toUInt32⟩
/-- A word as a binary64 value. -/
@[inline] def v64 (u : UInt64) : F64 := ⟨u⟩

@[inline] def out16 (r : UInt64 × Flags) : F16 × Flags := (v16 r.1, r.2)
@[inline] def outbf (r : UInt64 × Flags) : BF16 × Flags := (vbf r.1, r.2)
@[inline] def out32 (r : UInt64 × Flags) : F32 × Flags := (v32 r.1, r.2)
@[inline] def out64 (r : UInt64 × Flags) : F64 × Flags := (v64 r.1, r.2)

theorem ofBits_ofU16 (u : UInt64) : F16.ofBits (ofU Format.binary16 u) = v16 u := by
  simp only [F16.ofBits, ofU, v16]; congr
theorem ofBits_ofUbf (u : UInt64) : BF16.ofBits (ofU Format.bfloat16 u) = vbf u := by
  simp only [BF16.ofBits, ofU, vbf]; congr
theorem ofBits_ofU32 (u : UInt64) : F32.ofBits (ofU Format.binary32 u) = v32 u := by
  simp only [F32.ofBits, ofU, v32]; congr
theorem ofBits_ofU64 (u : UInt64) : F64.ofBits (ofU Format.binary64 u) = v64 u := by
  simp only [F64.ofBits, ofU, v64]; congr; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt u.toNat_lt

theorem lift_outB16 (r : UInt64 × Flags) : F16.lift (outB Format.binary16 r) = out16 r := by
  simp only [F16.lift, outB, out16, ofBits_ofU16]
theorem lift_outBbf (r : UInt64 × Flags) : BF16.lift (outB Format.bfloat16 r) = outbf r := by
  simp only [BF16.lift, outB, outbf, ofBits_ofUbf]
theorem lift_outB32 (r : UInt64 × Flags) : F32.lift (outB Format.binary32 r) = out32 r := by
  simp only [F32.lift, outB, out32, ofBits_ofU32]
theorem lift_outB64 (r : UInt64 × Flags) : F64.lift (outB Format.binary64 r) = out64 r := by
  simp only [F64.lift, outB, out64, ofBits_ofU64]

/-- An `…Env` outcome as a value: the API maps the bit pattern by `ofBits`. -/
theorem map_finish16 (impl : TrapImpl) (env : Env) (fl : Bool) (r : Bits Format.binary16 × Flags) :
    (finish impl env fl r).map F16.ofBits = finish impl env fl (F16.ofBits r.1, r.2) :=
  Outcome.map_finish ..
theorem map_finishbf (impl : TrapImpl) (env : Env) (fl : Bool) (r : Bits Format.bfloat16 × Flags) :
    (finish impl env fl r).map BF16.ofBits = finish impl env fl (BF16.ofBits r.1, r.2) :=
  Outcome.map_finish ..
theorem map_finish32 (impl : TrapImpl) (env : Env) (fl : Bool) (r : Bits Format.binary32 × Flags) :
    (finish impl env fl r).map F32.ofBits = finish impl env fl (F32.ofBits r.1, r.2) :=
  Outcome.map_finish ..
theorem map_finish64 (impl : TrapImpl) (env : Env) (fl : Bool) (r : Bits Format.binary64 × Flags) :
    (finish impl env fl r).map F64.ofBits = finish impl env fl (F64.ofBits r.1, r.2) :=
  Outcome.map_finish ..

/-- An `…Env` outcome from a word result `r`, its value built by `g`: with
no trap enabled it is `ok` (`finish` would compute the empty set of enabled
exceptions), and otherwise `finish`. -/
@[inline] def finishU {α β : Type} (g : α → β) (impl : TrapImpl) (env : Env) (flushed : Bool)
    (r : α × Flags) : Outcome β :=
  bif env.ioe || env.ide || env.dze || env.ofe || env.ufe || env.ixe then (finish impl env flushed r).map g
  else .ok (g r.1) r.2

theorem finishU_eq {α β : Type} (g : α → β) (impl : TrapImpl) (env : Env) (flushed : Bool)
    (r : α × Flags) : finishU g impl env flushed r = (finish impl env flushed r).map g := by
  unfold finishU
  cases h : (env.ioe || env.ide || env.dze || env.ofe || env.ufe || env.ixe)
  · simp only [Bool.or_eq_false_iff] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have he : enabled env flushed r.2 = {} := by
      simp only [enabled, FlagSet.inter, Env.traps, h1, h2, h3, h4, h5, h6, Bool.and_false]
    simp only [Bool.cond_false, finish, he]; rfl
  · rfl

/-- An `…Env` outcome with no value conversion. -/
theorem finishU_id {α : Type} (impl : TrapImpl) (env : Env) (flushed : Bool) (r : α × Flags) :
    finishU id impl env flushed r = finish impl env flushed r := by
  rw [finishU_eq]; unfold finish; split <;> rfl

/-- Output flushing of the destination formats (`EnvOps.flushes`): `FZ16`
for binary16, `FZ` for the others, and never for an `fcvt` to binary16. -/
theorem flushes16 (env : Env) : EnvOps.flushes (aarch64Policy env) Format.binary16 = env.fz16 := by
  cases h : env.fz16 <;> simp [EnvOps.flushes, ← a64P_eq, a64P, h]
theorem flushes32 (env : Env) : EnvOps.flushes (aarch64Policy env) Format.binary32 = env.fz := by
  have hne : Format.binary32 ≠ Format.binary16 := by decide
  cases h : env.fz <;> simp [EnvOps.flushes, ← a64P_eq, a64P, hne, h]
theorem flushes64 (env : Env) : EnvOps.flushes (aarch64Policy env) Format.binary64 = env.fz := by
  have hne : Format.binary64 ≠ Format.binary16 := by decide
  cases h : env.fz <;> simp [EnvOps.flushes, ← a64P_eq, a64P, hne, h]
theorem flushesbf (env : Env) : EnvOps.flushes (aarch64Policy env) Format.bfloat16 = env.fz := by
  have hne : Format.bfloat16 ≠ Format.binary16 := by decide
  cases h : env.fz <;> simp [EnvOps.flushes, ← a64P_eq, a64P, hne, h]
theorem fcvtFlushes16 (env : Env) : EnvOps.flushes (fcvtPolicy env) Format.binary16 = false := by
  simp [EnvOps.flushes, fcvtPolicy, ← a64P_eq, a64P]
theorem fcvtFlushes32 (env : Env) : EnvOps.flushes (fcvtPolicy env) Format.binary32 = env.fz := by
  have hne : Format.binary32 ≠ Format.binary16 := by decide
  cases h : env.fz <;> simp [EnvOps.flushes, fcvtPolicy, ← a64P_eq, a64P, hne, h]
theorem fcvtFlushes64 (env : Env) : EnvOps.flushes (fcvtPolicy env) Format.binary64 = env.fz := by
  have hne : Format.binary64 ≠ Format.binary16 := by decide
  cases h : env.fz <;> simp [EnvOps.flushes, fcvtPolicy, ← a64P_eq, a64P, hne, h]

/-- A negated result (`fnmul`). -/
theorem ofBits_fneg16 (x : Bits Format.binary16) : F16.ofBits (Spec.fneg Format.binary16 x) = (F16.ofBits x).neg := rfl
theorem ofBits_fneg32 (x : Bits Format.binary32) : F32.ofBits (Spec.fneg Format.binary32 x) = (F32.ofBits x).neg := rfl
theorem ofBits_fneg64 (x : Bits Format.binary64) : F64.ofBits (Spec.fneg Format.binary64 x) = (F64.ofBits x).neg := rfl

/-! ## Integers -/

/-- The low 32 bits of a word, as a signed integer. -/
@[inline] def i32 (u : UInt64) : Int32 := u.toUInt32.toInt32

theorem i32_eq (x : BitVec 32) : i32 x.toNat.toUInt64 = Int32.ofBitVec x := by
  apply Int32.toBitVec_inj.1; apply BitVec.eq_of_toNat_eq; simp [i32]
theorem i64_eq (x : BitVec 64) : x.toNat.toUInt64.toInt64 = Int64.ofBitVec x := by
  apply Int64.toBitVec_inj.1; apply BitVec.eq_of_toNat_eq; simp
theorem u32_eq (x : BitVec 32) : x.toNat.toUInt64.toUInt32 = UInt32.ofBitVec x := by
  apply UInt32.toBitVec_inj.1; apply BitVec.eq_of_toNat_eq; simp
theorem u64_eq (x : BitVec 64) : x.toNat.toUInt64 = UInt64.ofBitVec x := by
  apply UInt64.toBitVec_inj.1; apply BitVec.eq_of_toNat_eq; simp

theorem toInt_toBitVec32 (n : Int32) : n.toBitVec.toInt = n.toInt := rfl
theorem toInt_toBitVec64 (n : Int64) : n.toBitVec.toInt = n.toInt := rfl
theorem toNat_toBitVec32 (n : UInt32) : n.toBitVec.toNat = n.toNat := rfl
theorem toNat_toBitVec64 (n : UInt64) : n.toBitVec.toNat = n.toNat := rfl

end AArch64Float.Fast
