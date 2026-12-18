/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.API.Basic
public import IEEEFloat.C.Basic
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
`IEEEFloat.F64` and `C.Single.T` is `IEEEFloat.F32`.  The format-generic
definitions (`C.fpclassify`, `C.toUIntAnnexF`, …) work on bit patterns.  C `float` is binary32 and `double` is
binary64; evaluation is in the type (`FLT_EVAL_METHOD == 0`), in the default
environment.

* The arithmetic operators `+ - * /` and `sqrt` are the x86 operations.
* `fmin`/`fmax` follow Annex F (F.10.9.2–3) with a stated policy for the
  cases C leaves open; they and `copysign` are the architecture-neutral
  `IEEEFloat.C.fmin`/`fmax`/`copysign` (`IEEEFloat/C/Basic.lean`).  This
  differs from `minsd`/`maxsd`, which return the second operand whenever
  either is a NaN or both are zeros; if both arguments are NaNs, `fmin`
  returns the first one quieted, what `addsd a, b` produces.
* `copysign`, `signbit`, `isnan`, `isinf`, `isfinite`, `fpclassify`.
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
  `X86Float/Theory/NaNRel.lean` (the arithmetic operations, conversions,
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

/-! ## Classification (`<math.h>`) -/

/-- The `fpclassify` categories. -/
inductive FpCategory where
  | nan | infinite | zero | subnormal | normal
deriving DecidableEq, Repr, Inhabited

/-- The values of the `FP_*` macros on x86-64 Linux (glibc):
`FP_NAN = 0`, `FP_INFINITE = 1`, `FP_ZERO = 2`, `FP_SUBNORMAL = 3`,
`FP_NORMAL = 4`.  C only requires distinct values; these are the platform's. -/
def FpCategory.toInt : FpCategory → Int
  | .nan => 0 | .infinite => 1 | .zero => 2 | .subnormal => 3 | .normal => 4

def FpCategory.ofClass : FpClass → FpCategory
  | .qnan | .snan => .nan
  | .infinite => .infinite
  | .zero => .zero
  | .subnormal => .subnormal
  | .normal => .normal

/-! ## Generic definitions over a format -/

section Generic

variable {f : Format}

/-- `fpclassify`. -/
def fpclassify (a : Bits f) : FpCategory := FpCategory.ofClass a.cls

/-- `signbit`: the sign bit (also of zeros and NaNs). -/
def signbit (a : Bits f) : Bool := a.sign

/-- `isnan`. -/
def isnan (a : Bits f) : Bool := a.isNaN
/-- `isinf`. -/
def isinf (a : Bits f) : Bool := a.isInf
/-- `isfinite`. -/
def isfinite (a : Bits f) : Bool := a.isFinite
/-- `isnormal`. -/
def isnormal (a : Bits f) : Bool := a.cls == .normal

/-- `fabs`: clear the sign bit. -/
def fabs (a : Bits f) : Bits f := Spec.abs f a

/-- Unary minus: flip the sign bit. -/
def neg (a : Bits f) : Bits f := Spec.neg f a

/-- **The exception contract of `fmin`/`fmax`** (Annex F): an implementation
may raise invalid only if an argument is a signalling NaN, and raises none of
divide-by-zero, overflow, underflow and inexact.  C11 F.10.9.2–3 specify no
exception for `fmin`/`fmax`, and quiet NaN arguments must not raise invalid;
signalling NaNs are outside C11 Annex F (F.2.1), and IEEE 754 `minNum`
(as C23 `fmin`) signals invalid for them, so invalid is allowed then.  The
x86 denormal-operand flag (`denormal`, DE) is not a C exception
(`FE_ALL_EXCEPT` does not include it) and is unconstrained.  The consumer
sequences of `X86Float/Consumer/MinMax.lean` meet it (`fminSeq_annexF`), with
invalid exactly for a signalling NaN argument. -/
def MinMaxFlagsOK (a b : Bits f) (fl : Flags) : Bool :=
  (!fl.invalid || a.isSNaN || b.isSNaN) && !fl.divByZero && !fl.overflow && !fl.underflow &&
    !fl.precision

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

/-- `double`: an x86 binary64 value. -/
abbrev T := F64

/-- `a + b` in the default environment. -/
def add (a b : T) : T := F64.add a b
def sub (a b : T) : T := F64.sub a b
def mul (a b : T) : T := F64.mul a b
def div (a b : T) : T := F64.div a b
def sqrt (a : T) : T := F64.sqrt a
def fma (x y z : T) : T := F64.fma x y z
def neg (a : T) : T := a.neg
def fabs (a : T) : T := a.abs
def fmin (a b : T) : T := F64.ofBits (C.fmin (f := Format.binary64) a.toBits b.toBits)
def fmax (a b : T) : T := F64.ofBits (C.fmax (f := Format.binary64) a.toBits b.toBits)
def copysign (x y : T) : T := F64.ofBits (C.copysign (f := Format.binary64) x.toBits y.toBits)
def signbit (a : T) : Bool := C.signbit (f := Format.binary64) a.toBits
def isnan (a : T) : Bool := C.isnan (f := Format.binary64) a.toBits
def isinf (a : T) : Bool := C.isinf (f := Format.binary64) a.toBits
def isfinite (a : T) : Bool := C.isfinite (f := Format.binary64) a.toBits
def fpclassify (a : T) : FpCategory := C.fpclassify (f := Format.binary64) a.toBits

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

/-- Ordinary C (6.3.1.4): `(int32_t) d` truncates; `none` (undefined
behaviour) for NaN, infinity or an out-of-range value. -/
def toInt32? (a : T) : Option Int32 := F64.toInt32? a
def toInt64? (a : T) : Option Int64 := F64.toInt64? a
def toUInt32? (a : T) : Option UInt32 := F64.toUInt32? a
def toUInt64? (a : T) : Option UInt64 := F64.toUInt64? a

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
  unfold toUInt32? F64.toUInt32? at h
  cases ht : Spec.toInt? F64.fmt 0 (2 ^ 32 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨h1, h2⟩ := C.toUIntAnnexF_of_toInt? (f := F64.fmt) 32 ht
    refine ⟨Prod.ext ?_ rfl, h2⟩
    show UInt32.ofBitVec _ = u
    rw [h1, ← h]; rfl

theorem toUInt64AnnexF_of_toUInt64? {a : T} {u : UInt64} (h : toUInt64? a = some u) :
    toUInt64AnnexF a = (u, (toUInt64AnnexF a).2) ∧ (toUInt64AnnexF a).2.invalid = false := by
  unfold toUInt64? F64.toUInt64? at h
  cases ht : Spec.toInt? F64.fmt 0 (2 ^ 64 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨h1, h2⟩ := C.toUIntAnnexF_of_toInt? (f := F64.fmt) 64 ht
    refine ⟨Prod.ext ?_ rfl, h2⟩
    show UInt64.ofBitVec _ = u
    rw [h1, ← h]; rfl

theorem toUInt64AnnexF_invalid (a : T) : (toUInt64AnnexF a).2.invalid = (toUInt64? a).isNone := by
  have h := C.toUIntAnnexF_invalid (f := F64.fmt) 64 a.toBits
  unfold toUInt64? F64.toUInt64?
  revert h; cases Spec.toInt? F64.fmt 0 (2 ^ 64 - 1) a.toBits <;> exact id

theorem toUInt32AnnexF_invalid (a : T) : (toUInt32AnnexF a).2.invalid = (toUInt32? a).isNone := by
  have h := C.toUIntAnnexF_invalid (f := F64.fmt) 32 a.toBits
  unfold toUInt32? F64.toUInt32?
  revert h; cases Spec.toInt? F64.fmt 0 (2 ^ 32 - 1) a.toBits <;> exact id

end Double

/-! ## `float` (namespace `Single`, avoiding a clash with Lean's `Float`) -/

namespace Single

/-- `float`: an x86 binary32 value. -/
abbrev T := F32

def add (a b : T) : T := F32.add a b
def sub (a b : T) : T := F32.sub a b
def mul (a b : T) : T := F32.mul a b
def div (a b : T) : T := F32.div a b
def sqrt (a : T) : T := F32.sqrt a
def fma (x y z : T) : T := F32.fma x y z
def neg (a : T) : T := a.neg
def fabs (a : T) : T := a.abs
def fmin (a b : T) : T := F32.ofBits (C.fmin (f := Format.binary32) a.toBits b.toBits)
def fmax (a b : T) : T := F32.ofBits (C.fmax (f := Format.binary32) a.toBits b.toBits)
def copysign (x y : T) : T := F32.ofBits (C.copysign (f := Format.binary32) x.toBits y.toBits)
def signbit (a : T) : Bool := C.signbit (f := Format.binary32) a.toBits
def isnan (a : T) : Bool := C.isnan (f := Format.binary32) a.toBits
def isinf (a : T) : Bool := C.isinf (f := Format.binary32) a.toBits
def isfinite (a : T) : Bool := C.isfinite (f := Format.binary32) a.toBits
def fpclassify (a : T) : FpCategory := C.fpclassify (f := Format.binary32) a.toBits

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

/-- C11 6.3.1.4p2 for `(float) n` of `unsigned __int128`, reading "the range
of values that can be represented" as `[-FLT_MAX, FLT_MAX]`: defined exactly
for `n ≤ FLT_MAX = 2^128 - 2^104` (`IEEEFloat.C.Int128.toFloatInRange`).  A
stricter reading than the C view's, which treats every operand as in range
(C11 5.2.4.2.2p5, F.1). -/
def ofUInt128InRange (n : BitVec 128) : Bool := IEEEFloat.C.Int128.toFloatInRange n

/-- C11 6.3.1.4p2 for `(float) n` of `unsigned __int128`, reading the range
as the values that round to a finite `float`: defined exactly for
`n < 2^128 - 2^103`, where `ofUInt128 n` is finite
(`ofUInt128RoundsFinite_iff`).  A stricter reading than the C view's, which
treats every operand as in range (C11 5.2.4.2.2p5, F.1). -/
def ofUInt128RoundsFinite (n : BitVec 128) : Bool := IEEEFloat.C.Int128.toFloatRoundsFinite n

def toInt32? (a : T) : Option Int32 := F32.toInt32? a
def toInt64? (a : T) : Option Int64 := F32.toInt64? a
def toUInt32? (a : T) : Option UInt32 := F32.toUInt32? a
def toUInt64? (a : T) : Option UInt64 := F32.toUInt64? a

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
  unfold toUInt32? F32.toUInt32? at h
  cases ht : Spec.toInt? F32.fmt 0 (2 ^ 32 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨h1, h2⟩ := C.toUIntAnnexF_of_toInt? (f := F32.fmt) 32 ht
    refine ⟨Prod.ext ?_ rfl, h2⟩
    show UInt32.ofBitVec _ = u
    rw [h1, ← h]; rfl

theorem toUInt64AnnexF_of_toUInt64? {a : T} {u : UInt64} (h : toUInt64? a = some u) :
    toUInt64AnnexF a = (u, (toUInt64AnnexF a).2) ∧ (toUInt64AnnexF a).2.invalid = false := by
  unfold toUInt64? F32.toUInt64? at h
  cases ht : Spec.toInt? F32.fmt 0 (2 ^ 64 - 1) a.toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨h1, h2⟩ := C.toUIntAnnexF_of_toInt? (f := F32.fmt) 64 ht
    refine ⟨Prod.ext ?_ rfl, h2⟩
    show UInt64.ofBitVec _ = u
    rw [h1, ← h]; rfl

theorem toUInt64AnnexF_invalid (a : T) : (toUInt64AnnexF a).2.invalid = (toUInt64? a).isNone := by
  have h := C.toUIntAnnexF_invalid (f := F32.fmt) 64 a.toBits
  unfold toUInt64? F32.toUInt64?
  revert h; cases Spec.toInt? F32.fmt 0 (2 ^ 64 - 1) a.toBits <;> exact id

theorem toUInt32AnnexF_invalid (a : T) : (toUInt32AnnexF a).2.invalid = (toUInt32? a).isNone := by
  have h := C.toUIntAnnexF_invalid (f := F32.fmt) 32 a.toBits
  unfold toUInt32? F32.toUInt32?
  revert h; cases Spec.toInt? F32.fmt 0 (2 ^ 32 - 1) a.toBits <;> exact id

end Single

end C
end X86Float
