/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.API.Basic
public import IEEEFloat.C.Types
public import IEEEFloat.C.NaNRel

open IEEEFloat

@[expose] public section

/-!
# The C view (C11 Annex F): the definitions

Import `X86Float.C` (or `X86Float`), not this module: it has the
definitions without their `@[csimp]` hooks, so code compiled against it
alone runs the specification.

The operations a C semantics needs, defined on top of the x86 operations
(`X86Float.F32`/`X86Float.F64`), on the value types: `C.Double.T` is
`IEEEFloat.F64` and `C.Single.T` is `IEEEFloat.F32`.  The target-independent
part of the view (`-x`, `fabs`, `copysign`, `signbit`, `isnan`, `isinf`,
`isfinite`, `isnormal`, `fpclassify`, the ordinary-C conversions to integers
`toInt32?`, …, `toUInt64?`) is `IEEEFloat.C.Double` and `IEEEFloat.C.Single`
(`IEEEFloat/C/Types.lean`), shared with the AArch64 view; this module has the
rest.  C `float` is binary32 and `double` is binary64; evaluation is in the
type (`FLT_EVAL_METHOD == 0`), in the default environment.

* The arithmetic operators `+ - * /` and `sqrt` are the x86 operations.
* `fmin`/`fmax` follow Annex F (F.10.9.2–3) with a stated policy for the
  cases C leaves open; they and `copysign` are the architecture-neutral
  `IEEEFloat.C.fmin`/`fmax`/`copysign` (`IEEEFloat/C/Basic.lean`).  This
  differs from `minsd`/`maxsd`, which return the second operand whenever
  either is a NaN or both are zeros; if both arguments are NaNs, `fmin`
  returns the first one quieted, what `addsd a, b` produces.
* Float-to-integer conversion has two views, kept distinct: ordinary C
  (6.3.1.4) leaves an out-of-range conversion undefined (`toInt32?`,
  `toUInt64?` etc. return `none`); Annex F (F.4) instead requires invalid
  and an unspecified value (`toInt32AnnexF`, `toInt64AnnexF`,
  `toUInt32AnnexF`, `toUInt64AnnexF`, which return a value and the flags).
  The consumer sequences `f64ToU64With`/`f32ToU64With` (`X86Float.Consumer`)
  implement the ordinary-C `toUInt64?` only: they are proved on its domain,
  and outside it they can return a value without invalid (`-1.0` gives all
  ones and no flag), so they are not Annex F conversions.
* `NaNRel` relates values that are bit-equal or both NaNs, regardless of
  sign, payload and kind.  Its soundness claim is conditional: a C
  interpreter that computes up to `NaNRel` is sound for every target *for the
  operations that respect `NaNRel`*, proved one by one in
  `X86Float/C/NaNRel.lean` (the arithmetic operations, conversions,
  `fmin`/`fmax`, `neg`/`fabs` on result bits; comparisons and float-to-integer
  conversions exactly).  It is not sound for observations of what the relation
  forgets: `signbit` and `copysign(x, y)` with a NaN `y` read the NaN's sign
  (`nanRel_signbit_counterexample`, `nanRel_copysign_counterexample`), and
  the invalid flag distinguishes a signalling from a quiet NaN
  (`nanRel_add_flags_counterexample`, `nanRel_ucomi_flags_counterexample`).
  An interpreter that forgets NaN signs or kinds must treat those as
  nondeterministic (or not model them), not evaluate them.
-/

namespace X86Float
namespace C
open IEEEFloat.C

/-! ## The Annex F unsigned conversion -/

section Generic

variable {f : Format}

/-- Annex F (F.4) conversion to a `w`-bit unsigned integer, truncating.  A NaN,
an infinity, or a value whose integral part is outside `[0, 2^w - 1]` (so any
value `≤ -1`) raises invalid, with an unspecified value; this library's value
is all ones (`2^w - 1`, the unsigned integer indefinite of AVX-512
`vcvttsd2usi`).  Otherwise the result is the integral part, and a non-integral
value raises inexact, as the signed `cvttsd2si` does (F.4 leaves this
unspecified).  This is the specification: there is no SSE instruction for it. -/
def toUIntAnnexF (w : Nat) (a : Bits f) : BitVec w × Flags :=
  match Spec.toInt? f 0 (2 ^ w - 1) a with
  | none => (BitVec.allOnes w, { invalid := true })
  | some t => (BitVec.ofNat w t.toNat, { precision := ((t : Rat) != (decode a).rat) })

/-- The Annex F unsigned conversion raises invalid exactly where the ordinary-C
conversion is undefined (`Spec.toInt?` is `none`). -/
theorem toUIntAnnexF_invalid (w : Nat) (a : Bits f) :
    (toUIntAnnexF w a).2.invalid = (Spec.toInt? f 0 (2 ^ w - 1) a).isNone := by
  unfold toUIntAnnexF; split <;> simp_all

/-- Where the ordinary-C conversion is defined, the Annex F one has the same value. -/
theorem toUIntAnnexF_of_toInt? (w : Nat) {a : Bits f} {t : Int}
    (h : Spec.toInt? f 0 (2 ^ w - 1) a = some t) :
    (toUIntAnnexF w a).1 = BitVec.ofNat w t.toNat ∧ (toUIntAnnexF w a).2.invalid = false := by
  unfold toUIntAnnexF; rw [h]; exact ⟨rfl, rfl⟩

end Generic

/-! ## `double` -/

namespace Double
export IEEEFloat.C.Double (neg fabs copysign signbit isnan isinf isfinite isnormal fpclassify
  toInt32? toInt64? toUInt32? toUInt64?)

/-- `double`: an x86 binary64 value. -/
abbrev T := F64

/-- `a + b` in the default environment. -/
def add (a b : T) : T := F64.add a b
def sub (a b : T) : T := F64.sub a b
def mul (a b : T) : T := F64.mul a b
def div (a b : T) : T := F64.div a b
def sqrt (a : T) : T := F64.sqrt a
def fma (x y z : T) : T := F64.fma x y z
def fmin (a b : T) : T := F64.ofBits (C.fmin (f := Format.binary64) a.toBits b.toBits)
def fmax (a b : T) : T := F64.ofBits (C.fmax (f := Format.binary64) a.toBits b.toBits)

/-- `==`, `!=`, `<`, `<=`, `>`, `>=` (IEEE predicates; `!=` is true for NaNs). -/
def eq (a b : T) : Bool := F64.eq a b
def ne (a b : T) : Bool := !F64.eq a b
def lt (a b : T) : Bool := F64.lt a b
def le (a b : T) : Bool := F64.le a b
def gt (a b : T) : Bool := F64.lt b a
def ge (a b : T) : Bool := F64.le b a

/-- `(float) d`. -/
def toFloat (a : T) : F32 := F64.toF32 a

/-- Integer to `double`: `(double) n` for each integer type. -/
def ofInt32 (n : Int32) : T := F64.ofInt32 n
def ofInt64 (n : Int64) : T := F64.ofInt64 n
def ofUInt32 (n : UInt32) : T := F64.ofUInt32 n
def ofUInt64 (n : UInt64) : T := F64.ofUInt64 n
/-- `(double) n` for `__int128` and `unsigned __int128`: correctly rounded
to nearest even (`F64.ofInt128`, `F64.ofUInt128`).  Every 128-bit integer
is below `DBL_MAX`, so both are finite (`Double.ofInt128_finite`,
`Double.ofUInt128_finite`) and defined under every reading of C11
6.3.1.4p2. -/
def ofInt128 (n : BitVec 128) : T := F64.ofInt128 n
@[inherit_doc ofInt128] def ofUInt128 (n : BitVec 128) : T := F64.ofUInt128 n

/-- Annex F (F.4): an out-of-range conversion raises invalid and gives an
unspecified value.  This library's unspecified value is the x86 one: the
integer indefinite value `0x80…0` for signed targets.  The result agrees with
`toInt32?` whenever that is `some`. -/
def toInt32AnnexF (a : T) : Int32 × Flags := F64.cvtt32With a
def toInt64AnnexF (a : T) : Int64 × Flags := F64.cvtt64With a

/-- Annex F (F.4) `(uint32_t) d`: invalid for NaN, infinity or an integral part
outside `[0, 2^32 - 1]`, with the unspecified value `0xFFFFFFFF`
(`C.toUIntAnnexF`).  The result agrees with `toUInt32?` whenever that is
`some` (`toUInt32AnnexF_of_toUInt32?`).  No SSE instruction implements it; in
particular the ordinary-C sequence `Consumer.f64ToU64With` is not one. -/
def toUInt32AnnexF (a : T) : UInt32 × Flags :=
  let r := C.toUIntAnnexF (f := Format.binary64) 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
/-- Annex F (F.4) `(uint64_t) d` (see `toUInt32AnnexF`). -/
def toUInt64AnnexF (a : T) : UInt64 × Flags :=
  let r := C.toUIntAnnexF (f := Format.binary64) 64 a.toBits; (UInt64.ofBitVec r.1, r.2)

theorem toUInt32AnnexF_of_toUInt32? {a : T} {u : UInt32} (h : toUInt32? a = some u) :
    toUInt32AnnexF a = (u, (toUInt32AnnexF a).2) ∧ (toUInt32AnnexF a).2.invalid = false := by
  unfold toUInt32? at h
  cases ht : Spec.toInt? Format.binary64 0 (2 ^ 32 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨h1, h2⟩ := C.toUIntAnnexF_of_toInt? (f := Format.binary64) 32 ht
    refine ⟨Prod.ext ?_ rfl, h2⟩
    show UInt32.ofBitVec _ = u
    rw [h1, ← h]; rfl

theorem toUInt64AnnexF_of_toUInt64? {a : T} {u : UInt64} (h : toUInt64? a = some u) :
    toUInt64AnnexF a = (u, (toUInt64AnnexF a).2) ∧ (toUInt64AnnexF a).2.invalid = false := by
  unfold toUInt64? at h
  cases ht : Spec.toInt? Format.binary64 0 (2 ^ 64 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨h1, h2⟩ := C.toUIntAnnexF_of_toInt? (f := Format.binary64) 64 ht
    refine ⟨Prod.ext ?_ rfl, h2⟩
    show UInt64.ofBitVec _ = u
    rw [h1, ← h]; rfl

theorem toUInt64AnnexF_invalid (a : T) : (toUInt64AnnexF a).2.invalid = (toUInt64? a).isNone := by
  have h := C.toUIntAnnexF_invalid (f := Format.binary64) 64 a.toBits
  unfold toUInt64?
  revert h; cases Spec.toInt? Format.binary64 0 (2 ^ 64 - 1) a.toBits <;> exact id

theorem toUInt32AnnexF_invalid (a : T) : (toUInt32AnnexF a).2.invalid = (toUInt32? a).isNone := by
  have h := C.toUIntAnnexF_invalid (f := Format.binary64) 32 a.toBits
  unfold toUInt32?
  revert h; cases Spec.toInt? Format.binary64 0 (2 ^ 32 - 1) a.toBits <;> exact id

end Double

/-! ## `float` (namespace `Single`, avoiding a clash with Lean's `Float`) -/

namespace Single
export IEEEFloat.C.Single (neg fabs copysign signbit isnan isinf isfinite isnormal fpclassify
  toInt32? toInt64? toUInt32? toUInt64? ofUInt128InRange ofUInt128RoundsFinite)

/-- `float`: an x86 binary32 value. -/
abbrev T := F32

def add (a b : T) : T := F32.add a b
def sub (a b : T) : T := F32.sub a b
def mul (a b : T) : T := F32.mul a b
def div (a b : T) : T := F32.div a b
def sqrt (a : T) : T := F32.sqrt a
def fma (x y z : T) : T := F32.fma x y z
def fmin (a b : T) : T := F32.ofBits (C.fmin (f := Format.binary32) a.toBits b.toBits)
def fmax (a b : T) : T := F32.ofBits (C.fmax (f := Format.binary32) a.toBits b.toBits)

def eq (a b : T) : Bool := F32.eq a b
def ne (a b : T) : Bool := !F32.eq a b
def lt (a b : T) : Bool := F32.lt a b
def le (a b : T) : Bool := F32.le a b
def gt (a b : T) : Bool := F32.lt b a
def ge (a b : T) : Bool := F32.le b a

/-- `(double) f`: exact. -/
def toDouble (a : T) : F64 := F32.toF64 a

def ofInt32 (n : Int32) : T := F32.ofInt32 n
def ofInt64 (n : Int64) : T := F32.ofInt64 n
def ofUInt32 (n : UInt32) : T := F32.ofUInt32 n
def ofUInt64 (n : UInt64) : T := F32.ofUInt64 n
/-- `(float) n` for `__int128`: correctly rounded to nearest even
(`F32.ofInt128`).  Every signed 128-bit integer has magnitude at most
`2^127 < FLT_MAX`, so the result is finite (`Single.ofInt128_finite`) and
the conversion is defined under every reading of C11 6.3.1.4p2. -/
def ofInt128 (n : BitVec 128) : T := F32.ofInt128 n
/-- `(float) n` for `unsigned __int128`: correctly rounded to nearest even
(`F32.ofUInt128`).  It is finite exactly below `2^128 - 2^103`, the
midpoint between `FLT_MAX = 2^128 - 2^104` and `2^128`, and `+∞` from there
on (`Single.ofUInt128_finite_iff`, `Single.ofUInt128_eq_inf`).  The C view
treats every operand as in range, so the conversion is always defined (C11
5.2.4.2.2p5, F.1: with infinities, every real is in the range of `float`);
`ofUInt128InRange` and `ofUInt128RoundsFinite` are stricter readings for
consumers that adopt one. -/
def ofUInt128 (n : BitVec 128) : T := F32.ofUInt128 n

def toInt32AnnexF (a : T) : Int32 × Flags := F32.cvtt32With a
def toInt64AnnexF (a : T) : Int64 × Flags := F32.cvtt64With a

/-- Annex F (F.4) `(uint32_t) f` (see `Double.toUInt32AnnexF`). -/
def toUInt32AnnexF (a : T) : UInt32 × Flags :=
  let r := C.toUIntAnnexF (f := Format.binary32) 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
/-- Annex F (F.4) `(uint64_t) f`.  The ordinary-C sequence `Consumer.f32ToU64With` is not one. -/
def toUInt64AnnexF (a : T) : UInt64 × Flags :=
  let r := C.toUIntAnnexF (f := Format.binary32) 64 a.toBits; (UInt64.ofBitVec r.1, r.2)

theorem toUInt32AnnexF_of_toUInt32? {a : T} {u : UInt32} (h : toUInt32? a = some u) :
    toUInt32AnnexF a = (u, (toUInt32AnnexF a).2) ∧ (toUInt32AnnexF a).2.invalid = false := by
  unfold toUInt32? at h
  cases ht : Spec.toInt? Format.binary32 0 (2 ^ 32 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨h1, h2⟩ := C.toUIntAnnexF_of_toInt? (f := Format.binary32) 32 ht
    refine ⟨Prod.ext ?_ rfl, h2⟩
    show UInt32.ofBitVec _ = u
    rw [h1, ← h]; rfl

theorem toUInt64AnnexF_of_toUInt64? {a : T} {u : UInt64} (h : toUInt64? a = some u) :
    toUInt64AnnexF a = (u, (toUInt64AnnexF a).2) ∧ (toUInt64AnnexF a).2.invalid = false := by
  unfold toUInt64? at h
  cases ht : Spec.toInt? Format.binary32 0 (2 ^ 64 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨h1, h2⟩ := C.toUIntAnnexF_of_toInt? (f := Format.binary32) 64 ht
    refine ⟨Prod.ext ?_ rfl, h2⟩
    show UInt64.ofBitVec _ = u
    rw [h1, ← h]; rfl

theorem toUInt64AnnexF_invalid (a : T) : (toUInt64AnnexF a).2.invalid = (toUInt64? a).isNone := by
  have h := C.toUIntAnnexF_invalid (f := Format.binary32) 64 a.toBits
  unfold toUInt64?
  revert h; cases Spec.toInt? Format.binary32 0 (2 ^ 64 - 1) a.toBits <;> exact id

theorem toUInt32AnnexF_invalid (a : T) : (toUInt32AnnexF a).2.invalid = (toUInt32? a).isNone := by
  have h := C.toUIntAnnexF_invalid (f := Format.binary32) 32 a.toBits
  unfold toUInt32?
  revert h; cases Spec.toInt? Format.binary32 0 (2 ^ 32 - 1) a.toBits <;> exact id

end Single

end C
end X86Float
