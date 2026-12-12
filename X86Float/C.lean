/-
Copyright (c) 2026 the lean-x86-float contributors. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float.API

/-!
# The C view (C11 Annex F)

The operations a C semantics needs, defined on top of the x86 operations
(`X86Float.F32`/`X86Float.F64`).  C `float` is binary32 and `double` is
binary64; evaluation is in the type (`FLT_EVAL_METHOD == 0`), in the default
environment.

* The arithmetic operators `+ - * /` and `sqrt` are the x86 operations.
* `fmin`/`fmax` follow Annex F (F.10.9.2–3) with a stated policy for the
  cases C leaves open; this differs from `minsd`/`maxsd` (see `fmin`).
* `copysign`, `signbit`, `isnan`, `isinf`, `isfinite`, `fpclassify`.
* Float-to-integer conversion has two views: ordinary C (6.3.1.4) leaves an
  out-of-range conversion undefined (`toInt32?` etc. return `none`); Annex F
  (F.4) instead requires invalid and an unspecified value (`toInt32AnnexF`
  etc., which return the x86 result and the invalid flag).
* `NaNRel` relates values that are bit-equal or both NaNs, regardless of
  sign and payload.  A C interpreter that computes up to `NaNRel` is sound for
  every target, since C does not fix NaN payloads.
-/

namespace X86Float
namespace C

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

/-- `copysign(x, y)`: `x` with the sign bit of `y`.  A pure bit operation
(no quieting, no flags), as Annex F requires (F.10.8.1). -/
def copysign (x y : Bits f) : Bits f :=
  (x &&& ~~~(Bits.signMask f)) ||| (y &&& Bits.signMask f)

/-- `fabs`: clear the sign bit. -/
def fabs (a : Bits f) : Bits f := Spec.abs f a

/-- Unary minus: flip the sign bit. -/
def neg (a : Bits f) : Bits f := Spec.neg f a

/-- `fmin(a, b)` (Annex F.10.9.3), with this library's policy:
* if exactly one argument is a NaN (quiet or signalling), the result is the
  other argument, unchanged (a NaN argument "loses");
* if both are NaNs, the result is the *first* argument quieted (quiet bit
  set, sign and payload kept) — what `addsd a, b` produces;
* if both are zeros, the result is `−0` if either is `−0` (the bitwise OR,
  `orpd`), so `fmin(−0, +0) = fmin(+0, −0) = −0`;
* otherwise the numerically smaller argument.

Signalling NaNs are treated as quiet NaNs.  This differs from `minsd`, which
returns the second operand whenever either is a NaN or both are zeros.  Only
the result bits are specified; the C view does not specify flags for
`fmin`/`fmax`. -/
def fmin (a b : Bits f) : Bits f :=
  if a.isNaN && b.isNaN then Bits.quiet a
  else if a.isNaN then b
  else if b.isNaN then a
  else if a.isZero && b.isZero then a ||| b
  else if Spec.cmp f a b == .gt then b else a

/-- `fmax(a, b)`: as `fmin`, but for two zeros the result is `+0` if either
is `+0` (the bitwise AND, `andpd`), and otherwise the numerically larger. -/
def fmax (a b : Bits f) : Bits f :=
  if a.isNaN && b.isNaN then Bits.quiet a
  else if a.isNaN then b
  else if b.isNaN then a
  else if a.isZero && b.isZero then a &&& b
  else if Spec.cmp f a b == .lt then b else a

/-- The payload-agnostic NaN relation: bit-equal, or both NaNs of the
format (any sign and payload). -/
def NaNRel (a b : Bits f) : Prop := a = b ∨ (a.isNaN = true ∧ b.isNaN = true)

instance (a b : Bits f) : Decidable (NaNRel a b) := inferInstanceAs (Decidable (_ ∨ _))

theorem NaNRel.refl (a : Bits f) : NaNRel a a := Or.inl rfl

theorem NaNRel.symm {a b : Bits f} : NaNRel a b → NaNRel b a
  | .inl h => .inl h.symm
  | .inr ⟨ha, hb⟩ => .inr ⟨hb, ha⟩

theorem NaNRel.trans {a b c : Bits f} : NaNRel a b → NaNRel b c → NaNRel a c
  | .inl h, h' => h ▸ h'
  | .inr ⟨ha, _⟩, .inl h => .inr ⟨ha, h ▸ ‹b.isNaN = true›⟩
  | .inr ⟨ha, _⟩, .inr ⟨_, hc⟩ => .inr ⟨ha, hc⟩

end Generic

/-! ## `double` -/

namespace Double

abbrev T := BitVec 64

/-- `a + b` in the default environment. -/
def add (a b : T) : T := F64.add a b
def sub (a b : T) : T := F64.sub a b
def mul (a b : T) : T := F64.mul a b
def div (a b : T) : T := F64.div a b
def sqrt (a : T) : T := F64.sqrt a
def fma (x y z : T) : T := F64.fma x y z
def neg (a : T) : T := F64.neg a
def fabs (a : T) : T := F64.abs a
def fmin (a b : T) : T := C.fmin (f := Format.binary64) a b
def fmax (a b : T) : T := C.fmax (f := Format.binary64) a b
def copysign (x y : T) : T := C.copysign (f := Format.binary64) x y
def signbit (a : T) : Bool := C.signbit (f := Format.binary64) a
def isnan (a : T) : Bool := C.isnan (f := Format.binary64) a
def isinf (a : T) : Bool := C.isinf (f := Format.binary64) a
def isfinite (a : T) : Bool := C.isfinite (f := Format.binary64) a
def fpclassify (a : T) : FpCategory := C.fpclassify (f := Format.binary64) a

/-- `==`, `!=`, `<`, `<=`, `>`, `>=` (IEEE predicates; `!=` is true for NaNs). -/
def eq (a b : T) : Bool := F64.eq a b
def ne (a b : T) : Bool := !F64.eq a b
def lt (a b : T) : Bool := F64.lt a b
def le (a b : T) : Bool := F64.le a b
def gt (a b : T) : Bool := F64.lt b a
def ge (a b : T) : Bool := F64.le b a

/-- `(float) d`. -/
def toFloat (a : T) : BitVec 32 := F64.toF32 a

/-- Integer to `double`: `(double) n` for each integer type. -/
def ofInt32 (n : BitVec 32) : T := F64.ofInt32 n
def ofInt64 (n : BitVec 64) : T := F64.ofInt64 n
def ofUInt32 (n : BitVec 32) : T := F64.ofUInt32 n
def ofUInt64 (n : BitVec 64) : T := F64.ofUInt64 n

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
def toInt32AnnexF (a : T) : BitVec 32 × Flags := F64.cvtt32With a
def toInt64AnnexF (a : T) : BitVec 64 × Flags := F64.cvtt64With a

end Double

/-! ## `float` (namespace `Single`, avoiding a clash with Lean's `Float`) -/

namespace Single

abbrev T := BitVec 32

def add (a b : T) : T := F32.add a b
def sub (a b : T) : T := F32.sub a b
def mul (a b : T) : T := F32.mul a b
def div (a b : T) : T := F32.div a b
def sqrt (a : T) : T := F32.sqrt a
def fma (x y z : T) : T := F32.fma x y z
def neg (a : T) : T := F32.neg a
def fabs (a : T) : T := F32.abs a
def fmin (a b : T) : T := C.fmin (f := Format.binary32) a b
def fmax (a b : T) : T := C.fmax (f := Format.binary32) a b
def copysign (x y : T) : T := C.copysign (f := Format.binary32) x y
def signbit (a : T) : Bool := C.signbit (f := Format.binary32) a
def isnan (a : T) : Bool := C.isnan (f := Format.binary32) a
def isinf (a : T) : Bool := C.isinf (f := Format.binary32) a
def isfinite (a : T) : Bool := C.isfinite (f := Format.binary32) a
def fpclassify (a : T) : FpCategory := C.fpclassify (f := Format.binary32) a

def eq (a b : T) : Bool := F32.eq a b
def ne (a b : T) : Bool := !F32.eq a b
def lt (a b : T) : Bool := F32.lt a b
def le (a b : T) : Bool := F32.le a b
def gt (a b : T) : Bool := F32.lt b a
def ge (a b : T) : Bool := F32.le b a

/-- `(double) f`: exact. -/
def toDouble (a : T) : BitVec 64 := F32.toF64 a

def ofInt32 (n : BitVec 32) : T := F32.ofInt32 n
def ofInt64 (n : BitVec 64) : T := F32.ofInt64 n
def ofUInt32 (n : BitVec 32) : T := F32.ofUInt32 n
def ofUInt64 (n : BitVec 64) : T := F32.ofUInt64 n

def toInt32? (a : T) : Option Int32 := F32.toInt32? a
def toInt64? (a : T) : Option Int64 := F32.toInt64? a
def toUInt32? (a : T) : Option UInt32 := F32.toUInt32? a
def toUInt64? (a : T) : Option UInt64 := F32.toUInt64? a

def toInt32AnnexF (a : T) : BitVec 32 × Flags := F32.cvtt32With a
def toInt64AnnexF (a : T) : BitVec 64 × Flags := F32.cvtt64With a

end Single

end C
end X86Float
