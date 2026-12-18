/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.EnvOps
public import IEEEFloat.Types

@[expose] public section

/-!
# Public API: A64 scalar floating point on `IEEEFloat.F16` / `F32` / `F64`

The values are the shared value types `IEEEFloat.F16`, `IEEEFloat.F32` and
`IEEEFloat.F64` (`IEEEFloat/Types.lean`), structures around the bit pattern
as a `UInt16`, `UInt32` or `UInt64`: the A64 `H`, `S` and `D` lanes.  The
operations of A64 are here, in `AArch64Float.F16`, `F32` and `F64`; the
architecture-neutral functions (classification, `sign`, `toRat?`, `neg`
and `abs`, which are `fneg` and `fabs`) are the value types' own
(`IEEEFloat.F64.isNaN`, `x.neg`).

The suffixes:

* `F64.add a b : F64`: the default environment (FPCR = 0: round to nearest
  even, no flushing, no default NaN, IEEE half), value only;
* `F64.addWith rm a b : F64 × Flags`: the IEEE 754 operation in rounding
  mode `rm`, with the FPSR cumulative flags it raises, under the A64 policy
  and no other FPCR state (no flushing, no default NaN); operations that do
  not round (`minWith`, `cmpWith`, `eqWith`, the exact widenings
  `F16.toF32With`, `F16.toF64With`, `F32.toF64With`, and the conversions to
  integers, which round in the instruction's own mode) take no mode;
* `F64.addEnv env a b : Outcome F64`: the whole FPCR `env` (`RMode`, `FZ`,
  `FZ16`, `DN`, `AHP` and the trap enables), with trapped exceptions, for
  the implementation choices `impl` (default `{}`); the specification is
  `Outcome.Permitted`.  With no trap enabled the outcome is `.ok`, and
  `(F64.addEnv env a b).result?` is the instruction's result.

Integer operands and results are Lean core's `Int32`, `Int64`, `UInt32` and
`UInt64` (the `W` and `X` registers); 128-bit integers are `BitVec 128`.
`ofInt32 n` is `scvtf d0, w1` and `cvtzs32 a` is `fcvtzs w0, d1`.  Operand
order is the instruction's: `add a b` is `fadd d0, a, b`; `madd n m a` is
`fmadd d0, n, m, a`, that is `a + n · m`.

All of these are definitionally the specification (`AArch64Float.Spec`,
`AArch64Float.EnvOps`, and the core's operations at `aarch64Policy` on
`toBits`), so consumers can unfold them to it.  Compiled code runs the fast
implementation (`AArch64Float.Fast`) on the `UInt` fields, through the
`@[csimp]` hooks of `AArch64Float/Csimp.lean`, and in the default
environment the native path of `AArch64Float/Native.lean`.
-/

namespace AArch64Float

open IEEEFloat

/-- A binary16 specification result on bit patterns, as a value. -/
@[inline] def F16.lift (r : BitVec 16 × Flags) : F16 × Flags := (F16.ofBits r.1, r.2)
/-- A bfloat16 specification result on bit patterns, as a value. -/
@[inline] def BF16.lift (r : BitVec 16 × Flags) : BF16 × Flags := (BF16.ofBits r.1, r.2)
/-- A binary32 specification result on bit patterns, as a value. -/
@[inline] def F32.lift (r : BitVec 32 × Flags) : F32 × Flags := (F32.ofBits r.1, r.2)
/-- A binary64 specification result on bit patterns, as a value. -/
@[inline] def F64.lift (r : BitVec 64 × Flags) : F64 × Flags := (F64.ofBits r.1, r.2)

@[simp] theorem F16.lift_fst (r : BitVec 16 × Flags) : (F16.lift r).1 = F16.ofBits r.1 := rfl
@[simp] theorem F16.lift_snd (r : BitVec 16 × Flags) : (F16.lift r).2 = r.2 := rfl
@[simp] theorem BF16.lift_fst (r : BitVec 16 × Flags) : (BF16.lift r).1 = BF16.ofBits r.1 := rfl
@[simp] theorem BF16.lift_snd (r : BitVec 16 × Flags) : (BF16.lift r).2 = r.2 := rfl
@[simp] theorem F32.lift_fst (r : BitVec 32 × Flags) : (F32.lift r).1 = F32.ofBits r.1 := rfl
@[simp] theorem F32.lift_snd (r : BitVec 32 × Flags) : (F32.lift r).2 = r.2 := rfl
@[simp] theorem F64.lift_fst (r : BitVec 64 × Flags) : (F64.lift r).1 = F64.ofBits r.1 := rfl
@[simp] theorem F64.lift_snd (r : BitVec 64 × Flags) : (F64.lift r).2 = r.2 := rfl

/-! ## half precision (`H` registers) -/
namespace F16

/-- The format. -/
abbrev fmt : Format := Format.binary16

/-- Addition `a + b` (`fadd`). -/
def addWith (rm : RoundingMode) (a b : F16) : F16 × Flags :=
  lift (IEEEFloat.Spec.add (aarch64Policy Env.default) fmt rm a.toBits b.toBits)
@[inherit_doc addWith] def add (a b : F16) : F16 := (addWith .nearestEven a b).1
@[inherit_doc addWith] def addEnv (env : Env) (a b : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fadd impl fmt env a.toBits b.toBits).map F16.ofBits

/-- Subtraction `a - b` (`fsub`). -/
def subWith (rm : RoundingMode) (a b : F16) : F16 × Flags :=
  lift (IEEEFloat.Spec.sub (aarch64Policy Env.default) fmt rm a.toBits b.toBits)
@[inherit_doc subWith] def sub (a b : F16) : F16 := (subWith .nearestEven a b).1
@[inherit_doc subWith] def subEnv (env : Env) (a b : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fsub impl fmt env a.toBits b.toBits).map F16.ofBits

/-- Multiplication (`fmul`). -/
def mulWith (rm : RoundingMode) (a b : F16) : F16 × Flags :=
  lift (IEEEFloat.Spec.mul (aarch64Policy Env.default) fmt rm a.toBits b.toBits)
@[inherit_doc mulWith] def mul (a b : F16) : F16 := (mulWith .nearestEven a b).1
@[inherit_doc mulWith] def mulEnv (env : Env) (a b : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fmul impl fmt env a.toBits b.toBits).map F16.ofBits

/-- Division `a / b` (`fdiv`). -/
def divWith (rm : RoundingMode) (a b : F16) : F16 × Flags :=
  lift (IEEEFloat.Spec.div (aarch64Policy Env.default) fmt rm a.toBits b.toBits)
@[inherit_doc divWith] def div (a b : F16) : F16 := (divWith .nearestEven a b).1
@[inherit_doc divWith] def divEnv (env : Env) (a b : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fdiv impl fmt env a.toBits b.toBits).map F16.ofBits

/-- Negated multiplication `-(a · b)` (rounded, then negated) (`fnmul`). -/
def nmulWith (rm : RoundingMode) (a b : F16) : F16 × Flags :=
  let r := mulWith rm a b; (r.1.neg, r.2)
@[inherit_doc nmulWith] def nmul (a b : F16) : F16 := (nmulWith .nearestEven a b).1
@[inherit_doc nmulWith] def nmulEnv (env : Env) (a b : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fnmul impl fmt env a.toBits b.toBits).map F16.ofBits

/-- Minimum, NaN-propagating, `−0 < +0` (`fmin`). -/
def minWith (a b : F16) : F16 × Flags := lift (Spec.fmin fmt Env.default a.toBits b.toBits)
@[inherit_doc minWith] def min (a b : F16) : F16 := (minWith a b).1
@[inherit_doc minWith] def minEnv (env : Env) (a b : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fmin impl fmt env a.toBits b.toBits).map F16.ofBits

/-- Maximum, NaN-propagating, `−0 < +0` (`fmax`). -/
def maxWith (a b : F16) : F16 × Flags := lift (Spec.fmax fmt Env.default a.toBits b.toBits)
@[inherit_doc maxWith] def max (a b : F16) : F16 := (maxWith a b).1
@[inherit_doc maxWith] def maxEnv (env : Env) (a b : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fmax impl fmt env a.toBits b.toBits).map F16.ofBits

/-- `minNum`: a lone quiet NaN loses (`fminnm`). -/
def minnmWith (a b : F16) : F16 × Flags := lift (Spec.fminnm fmt Env.default a.toBits b.toBits)
@[inherit_doc minnmWith] def minnm (a b : F16) : F16 := (minnmWith a b).1
@[inherit_doc minnmWith] def minnmEnv (env : Env) (a b : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fminnm impl fmt env a.toBits b.toBits).map F16.ofBits

/-- `maxNum`: a lone quiet NaN loses (`fmaxnm`). -/
def maxnmWith (a b : F16) : F16 × Flags := lift (Spec.fmaxnm fmt Env.default a.toBits b.toBits)
@[inherit_doc maxnmWith] def maxnm (a b : F16) : F16 := (maxnmWith a b).1
@[inherit_doc maxnmWith] def maxnmEnv (env : Env) (a b : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fmaxnm impl fmt env a.toBits b.toBits).map F16.ofBits

/-- Square root (`fsqrt`). -/
def sqrtWith (rm : RoundingMode) (a : F16) : F16 × Flags :=
  lift (IEEEFloat.Spec.sqrt (aarch64Policy Env.default) fmt rm a.toBits)
@[inherit_doc sqrtWith] def sqrt (a : F16) : F16 := (sqrtWith .nearestEven a).1
@[inherit_doc sqrtWith] def sqrtEnv (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fsqrt impl fmt env a.toBits).map F16.ofBits

/-- `fmadd h0, n, m, a`: `a + n · m`, one rounding. -/
def maddWith (rm : RoundingMode) (n m a : F16) : F16 × Flags :=
  lift (IEEEFloat.Spec.fma (aarch64Policy Env.default) fmt rm n.toBits m.toBits a.toBits)
@[inherit_doc maddWith] def madd (n m a : F16) : F16 := (maddWith .nearestEven n m a).1
@[inherit_doc maddWith] def maddEnv (env : Env) (n m a : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fmadd impl fmt env n.toBits m.toBits a.toBits).map F16.ofBits

/-- `fmsub h0, n, m, a`: `a - n · m`, one rounding. -/
def msubWith (rm : RoundingMode) (n m a : F16) : F16 × Flags := maddWith rm n.neg m a
@[inherit_doc msubWith] def msub (n m a : F16) : F16 := (msubWith .nearestEven n m a).1
@[inherit_doc msubWith] def msubEnv (env : Env) (n m a : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fmsub impl fmt env n.toBits m.toBits a.toBits).map F16.ofBits

/-- `fnmadd h0, n, m, a`: `-a - n · m`, one rounding. -/
def nmaddWith (rm : RoundingMode) (n m a : F16) : F16 × Flags := maddWith rm n.neg m a.neg
@[inherit_doc nmaddWith] def nmadd (n m a : F16) : F16 := (nmaddWith .nearestEven n m a).1
@[inherit_doc nmaddWith] def nmaddEnv (env : Env) (n m a : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fnmadd impl fmt env n.toBits m.toBits a.toBits).map F16.ofBits

/-- `fnmsub h0, n, m, a`: `-a + n · m`, one rounding. -/
def nmsubWith (rm : RoundingMode) (n m a : F16) : F16 × Flags := maddWith rm n m a.neg
@[inherit_doc nmsubWith] def nmsub (n m a : F16) : F16 := (nmsubWith .nearestEven n m a).1
@[inherit_doc nmsubWith] def nmsubEnv (env : Env) (n m a : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fnmsub impl fmt env n.toBits m.toBits a.toBits).map F16.ofBits

/-- `fcmp`: the `NZCV` flags (less `1000`, equal `0110`, greater `0010`,
unordered `0011`); invalid only for a signalling NaN. -/
def cmpWith (a b : F16) : BitVec 4 × Flags := Spec.fcmp fmt Env.default a.toBits b.toBits
@[inherit_doc cmpWith] def cmp (a b : F16) : BitVec 4 := (cmpWith a b).1
@[inherit_doc cmpWith] def cmpEnv (env : Env) (a b : F16) (impl : TrapImpl := {}) : Outcome (BitVec 4) :=
  EnvOps.fcmp impl fmt env a.toBits b.toBits

/-- `fcmpe`: the `NZCV` flags (less `1000`, equal `0110`, greater `0010`,
unordered `0011`); invalid for any NaN. -/
def cmpeWith (a b : F16) : BitVec 4 × Flags := Spec.fcmpe fmt Env.default a.toBits b.toBits
@[inherit_doc cmpeWith] def cmpe (a b : F16) : BitVec 4 := (cmpeWith a b).1
@[inherit_doc cmpeWith] def cmpeEnv (env : Env) (a b : F16) (impl : TrapImpl := {}) : Outcome (BitVec 4) :=
  EnvOps.fcmpe impl fmt env a.toBits b.toBits

/-- IEEE `compareQuietEqual` (the `fcmp` flags), on the unpacked operands. -/
def eqWith (a b : F16) : Bool × Flags := IEEEFloat.Spec.eq (aarch64Policy Env.default) fmt a.toBits b.toBits
@[inherit_doc eqWith] def eq (a b : F16) : Bool := (eqWith a b).1
@[inherit_doc eqWith] def eqEnv (env : Env) (a b : F16) (impl : TrapImpl := {}) : Outcome Bool :=
  finish impl env false (IEEEFloat.Spec.eq (aarch64Policy env) fmt a.toBits b.toBits)

/-- IEEE `compareSignalingLess` (the `fcmpe` flags), on the unpacked operands. -/
def ltWith (a b : F16) : Bool × Flags := IEEEFloat.Spec.lt (aarch64Policy Env.default) fmt a.toBits b.toBits
@[inherit_doc ltWith] def lt (a b : F16) : Bool := (ltWith a b).1
@[inherit_doc ltWith] def ltEnv (env : Env) (a b : F16) (impl : TrapImpl := {}) : Outcome Bool :=
  finish impl env false (IEEEFloat.Spec.lt (aarch64Policy env) fmt a.toBits b.toBits)

/-- IEEE `compareSignalingLessEqual` (the `fcmpe` flags), on the unpacked operands. -/
def leWith (a b : F16) : Bool × Flags := IEEEFloat.Spec.le (aarch64Policy Env.default) fmt a.toBits b.toBits
@[inherit_doc leWith] def le (a b : F16) : Bool := (leWith a b).1
@[inherit_doc leWith] def leEnv (env : Env) (a b : F16) (impl : TrapImpl := {}) : Outcome Bool :=
  finish impl env false (IEEEFloat.Spec.le (aarch64Policy env) fmt a.toBits b.toBits)

/-- IEEE `compareQuietUnordered` (the `fcmp` flags), on the unpacked operands. -/
def unorderedWith (a b : F16) : Bool × Flags := IEEEFloat.Spec.unordered (aarch64Policy Env.default) fmt a.toBits b.toBits
@[inherit_doc unorderedWith] def unordered (a b : F16) : Bool := (unorderedWith a b).1
@[inherit_doc unorderedWith] def unorderedEnv (env : Env) (a b : F16) (impl : TrapImpl := {}) : Outcome Bool :=
  finish impl env false (IEEEFloat.Spec.unordered (aarch64Policy env) fmt a.toBits b.toBits)

/-- `fcvt s0, h1`: conversion to single precision (exact). -/
def toF32With (a : F16) : F32 × Flags := F32.lift (Spec.fcvt Env.default fmt Format.binary32 a.toBits)
@[inherit_doc toF32With] def toF32 (a : F16) : F32 := (toF32With a).1
@[inherit_doc toF32With] def toF32Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fcvt impl env fmt Format.binary32 a.toBits).map F32.ofBits

/-- `fcvt d0, h1`: conversion to double precision (exact). -/
def toF64With (a : F16) : F64 × Flags := F64.lift (Spec.fcvt Env.default fmt Format.binary64 a.toBits)
@[inherit_doc toF64With] def toF64 (a : F16) : F64 := (toF64With a).1
@[inherit_doc toF64With] def toF64Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fcvt impl env fmt Format.binary64 a.toBits).map F64.ofBits

/-- `scvtf` from `W`. -/
def ofInt32With (rm : RoundingMode) (n : Int32) : F16 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toInt)
@[inherit_doc ofInt32With] def ofInt32 (n : Int32) : F16 := (ofInt32With .nearestEven n).1
@[inherit_doc ofInt32With] def ofInt32Env (env : Env) (n : Int32) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.scvtf impl fmt env n.toBitVec).map F16.ofBits

/-- `scvtf` from `X`. -/
def ofInt64With (rm : RoundingMode) (n : Int64) : F16 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toInt)
@[inherit_doc ofInt64With] def ofInt64 (n : Int64) : F16 := (ofInt64With .nearestEven n).1
@[inherit_doc ofInt64With] def ofInt64Env (env : Env) (n : Int64) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.scvtf impl fmt env n.toBitVec).map F16.ofBits

/-- `ucvtf` from `W`. -/
def ofUInt32With (rm : RoundingMode) (n : UInt32) : F16 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toNat)
@[inherit_doc ofUInt32With] def ofUInt32 (n : UInt32) : F16 := (ofUInt32With .nearestEven n).1
@[inherit_doc ofUInt32With] def ofUInt32Env (env : Env) (n : UInt32) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.ucvtf impl fmt env n.toBitVec).map F16.ofBits

/-- `ucvtf` from `X`. -/
def ofUInt64With (rm : RoundingMode) (n : UInt64) : F16 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toNat)
@[inherit_doc ofUInt64With] def ofUInt64 (n : UInt64) : F16 := (ofUInt64With .nearestEven n).1
@[inherit_doc ofUInt64With] def ofUInt64Env (env : Env) (n : UInt64) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.ucvtf impl fmt env n.toBitVec).map F16.ofBits

/-- `fcvtzs w0, h1` (rounding `.towardZero`, saturating). -/
def cvtzs32With (a : F16) : Int32 × Flags :=
  let r := Spec.toFixed fmt Env.default .towardZero true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc cvtzs32With] def cvtzs32 (a : F16) : Int32 := (cvtzs32With a).1
@[inherit_doc cvtzs32With] def cvtzs32Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome Int32 :=
  (EnvOps.toFixed impl fmt env .towardZero true 32 a.toBits).map Int32.ofBitVec

/-- `fcvtzs x0, h1` (rounding `.towardZero`, saturating). -/
def cvtzs64With (a : F16) : Int64 × Flags :=
  let r := Spec.toFixed fmt Env.default .towardZero true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtzs64With] def cvtzs64 (a : F16) : Int64 := (cvtzs64With a).1
@[inherit_doc cvtzs64With] def cvtzs64Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome Int64 :=
  (EnvOps.toFixed impl fmt env .towardZero true 64 a.toBits).map Int64.ofBitVec

/-- `fcvtzu w0, h1` (rounding `.towardZero`, saturating). -/
def cvtzu32With (a : F16) : UInt32 × Flags :=
  let r := Spec.toFixed fmt Env.default .towardZero false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc cvtzu32With] def cvtzu32 (a : F16) : UInt32 := (cvtzu32With a).1
@[inherit_doc cvtzu32With] def cvtzu32Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome UInt32 :=
  (EnvOps.toFixed impl fmt env .towardZero false 32 a.toBits).map UInt32.ofBitVec

/-- `fcvtzu x0, h1` (rounding `.towardZero`, saturating). -/
def cvtzu64With (a : F16) : UInt64 × Flags :=
  let r := Spec.toFixed fmt Env.default .towardZero false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc cvtzu64With] def cvtzu64 (a : F16) : UInt64 := (cvtzu64With a).1
@[inherit_doc cvtzu64With] def cvtzu64Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome UInt64 :=
  (EnvOps.toFixed impl fmt env .towardZero false 64 a.toBits).map UInt64.ofBitVec

/-- `fcvtns w0, h1` (rounding `.nearestEven`, saturating). -/
def cvtns32With (a : F16) : Int32 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestEven true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc cvtns32With] def cvtns32 (a : F16) : Int32 := (cvtns32With a).1
@[inherit_doc cvtns32With] def cvtns32Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome Int32 :=
  (EnvOps.toFixed impl fmt env .nearestEven true 32 a.toBits).map Int32.ofBitVec

/-- `fcvtns x0, h1` (rounding `.nearestEven`, saturating). -/
def cvtns64With (a : F16) : Int64 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestEven true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtns64With] def cvtns64 (a : F16) : Int64 := (cvtns64With a).1
@[inherit_doc cvtns64With] def cvtns64Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome Int64 :=
  (EnvOps.toFixed impl fmt env .nearestEven true 64 a.toBits).map Int64.ofBitVec

/-- `fcvtnu w0, h1` (rounding `.nearestEven`, saturating). -/
def cvtnu32With (a : F16) : UInt32 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestEven false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc cvtnu32With] def cvtnu32 (a : F16) : UInt32 := (cvtnu32With a).1
@[inherit_doc cvtnu32With] def cvtnu32Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome UInt32 :=
  (EnvOps.toFixed impl fmt env .nearestEven false 32 a.toBits).map UInt32.ofBitVec

/-- `fcvtnu x0, h1` (rounding `.nearestEven`, saturating). -/
def cvtnu64With (a : F16) : UInt64 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestEven false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc cvtnu64With] def cvtnu64 (a : F16) : UInt64 := (cvtnu64With a).1
@[inherit_doc cvtnu64With] def cvtnu64Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome UInt64 :=
  (EnvOps.toFixed impl fmt env .nearestEven false 64 a.toBits).map UInt64.ofBitVec

/-- `fcvtas w0, h1` (rounding `.nearestAway`, saturating). -/
def cvtas32With (a : F16) : Int32 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestAway true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc cvtas32With] def cvtas32 (a : F16) : Int32 := (cvtas32With a).1
@[inherit_doc cvtas32With] def cvtas32Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome Int32 :=
  (EnvOps.toFixed impl fmt env .nearestAway true 32 a.toBits).map Int32.ofBitVec

/-- `fcvtas x0, h1` (rounding `.nearestAway`, saturating). -/
def cvtas64With (a : F16) : Int64 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestAway true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtas64With] def cvtas64 (a : F16) : Int64 := (cvtas64With a).1
@[inherit_doc cvtas64With] def cvtas64Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome Int64 :=
  (EnvOps.toFixed impl fmt env .nearestAway true 64 a.toBits).map Int64.ofBitVec

/-- `fcvtau w0, h1` (rounding `.nearestAway`, saturating). -/
def cvtau32With (a : F16) : UInt32 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestAway false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc cvtau32With] def cvtau32 (a : F16) : UInt32 := (cvtau32With a).1
@[inherit_doc cvtau32With] def cvtau32Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome UInt32 :=
  (EnvOps.toFixed impl fmt env .nearestAway false 32 a.toBits).map UInt32.ofBitVec

/-- `fcvtau x0, h1` (rounding `.nearestAway`, saturating). -/
def cvtau64With (a : F16) : UInt64 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestAway false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc cvtau64With] def cvtau64 (a : F16) : UInt64 := (cvtau64With a).1
@[inherit_doc cvtau64With] def cvtau64Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome UInt64 :=
  (EnvOps.toFixed impl fmt env .nearestAway false 64 a.toBits).map UInt64.ofBitVec

/-- `fcvtms w0, h1` (rounding `.down`, saturating). -/
def cvtms32With (a : F16) : Int32 × Flags :=
  let r := Spec.toFixed fmt Env.default .down true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc cvtms32With] def cvtms32 (a : F16) : Int32 := (cvtms32With a).1
@[inherit_doc cvtms32With] def cvtms32Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome Int32 :=
  (EnvOps.toFixed impl fmt env .down true 32 a.toBits).map Int32.ofBitVec

/-- `fcvtms x0, h1` (rounding `.down`, saturating). -/
def cvtms64With (a : F16) : Int64 × Flags :=
  let r := Spec.toFixed fmt Env.default .down true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtms64With] def cvtms64 (a : F16) : Int64 := (cvtms64With a).1
@[inherit_doc cvtms64With] def cvtms64Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome Int64 :=
  (EnvOps.toFixed impl fmt env .down true 64 a.toBits).map Int64.ofBitVec

/-- `fcvtmu w0, h1` (rounding `.down`, saturating). -/
def cvtmu32With (a : F16) : UInt32 × Flags :=
  let r := Spec.toFixed fmt Env.default .down false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc cvtmu32With] def cvtmu32 (a : F16) : UInt32 := (cvtmu32With a).1
@[inherit_doc cvtmu32With] def cvtmu32Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome UInt32 :=
  (EnvOps.toFixed impl fmt env .down false 32 a.toBits).map UInt32.ofBitVec

/-- `fcvtmu x0, h1` (rounding `.down`, saturating). -/
def cvtmu64With (a : F16) : UInt64 × Flags :=
  let r := Spec.toFixed fmt Env.default .down false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc cvtmu64With] def cvtmu64 (a : F16) : UInt64 := (cvtmu64With a).1
@[inherit_doc cvtmu64With] def cvtmu64Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome UInt64 :=
  (EnvOps.toFixed impl fmt env .down false 64 a.toBits).map UInt64.ofBitVec

/-- `fcvtps w0, h1` (rounding `.up`, saturating). -/
def cvtps32With (a : F16) : Int32 × Flags :=
  let r := Spec.toFixed fmt Env.default .up true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc cvtps32With] def cvtps32 (a : F16) : Int32 := (cvtps32With a).1
@[inherit_doc cvtps32With] def cvtps32Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome Int32 :=
  (EnvOps.toFixed impl fmt env .up true 32 a.toBits).map Int32.ofBitVec

/-- `fcvtps x0, h1` (rounding `.up`, saturating). -/
def cvtps64With (a : F16) : Int64 × Flags :=
  let r := Spec.toFixed fmt Env.default .up true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtps64With] def cvtps64 (a : F16) : Int64 := (cvtps64With a).1
@[inherit_doc cvtps64With] def cvtps64Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome Int64 :=
  (EnvOps.toFixed impl fmt env .up true 64 a.toBits).map Int64.ofBitVec

/-- `fcvtpu w0, h1` (rounding `.up`, saturating). -/
def cvtpu32With (a : F16) : UInt32 × Flags :=
  let r := Spec.toFixed fmt Env.default .up false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc cvtpu32With] def cvtpu32 (a : F16) : UInt32 := (cvtpu32With a).1
@[inherit_doc cvtpu32With] def cvtpu32Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome UInt32 :=
  (EnvOps.toFixed impl fmt env .up false 32 a.toBits).map UInt32.ofBitVec

/-- `fcvtpu x0, h1` (rounding `.up`, saturating). -/
def cvtpu64With (a : F16) : UInt64 × Flags :=
  let r := Spec.toFixed fmt Env.default .up false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc cvtpu64With] def cvtpu64 (a : F16) : UInt64 := (cvtpu64With a).1
@[inherit_doc cvtpu64With] def cvtpu64Env (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome UInt64 :=
  (EnvOps.toFixed impl fmt env .up false 64 a.toBits).map UInt64.ofBitVec

end F16

/-! ## single precision (`S` registers) -/
namespace F32

/-- The format. -/
abbrev fmt : Format := Format.binary32

/-- Addition `a + b` (`fadd`). -/
def addWith (rm : RoundingMode) (a b : F32) : F32 × Flags :=
  lift (IEEEFloat.Spec.add (aarch64Policy Env.default) fmt rm a.toBits b.toBits)
@[inherit_doc addWith] def add (a b : F32) : F32 := (addWith .nearestEven a b).1
@[inherit_doc addWith] def addEnv (env : Env) (a b : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fadd impl fmt env a.toBits b.toBits).map F32.ofBits

/-- Subtraction `a - b` (`fsub`). -/
def subWith (rm : RoundingMode) (a b : F32) : F32 × Flags :=
  lift (IEEEFloat.Spec.sub (aarch64Policy Env.default) fmt rm a.toBits b.toBits)
@[inherit_doc subWith] def sub (a b : F32) : F32 := (subWith .nearestEven a b).1
@[inherit_doc subWith] def subEnv (env : Env) (a b : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fsub impl fmt env a.toBits b.toBits).map F32.ofBits

/-- Multiplication (`fmul`). -/
def mulWith (rm : RoundingMode) (a b : F32) : F32 × Flags :=
  lift (IEEEFloat.Spec.mul (aarch64Policy Env.default) fmt rm a.toBits b.toBits)
@[inherit_doc mulWith] def mul (a b : F32) : F32 := (mulWith .nearestEven a b).1
@[inherit_doc mulWith] def mulEnv (env : Env) (a b : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fmul impl fmt env a.toBits b.toBits).map F32.ofBits

/-- Division `a / b` (`fdiv`). -/
def divWith (rm : RoundingMode) (a b : F32) : F32 × Flags :=
  lift (IEEEFloat.Spec.div (aarch64Policy Env.default) fmt rm a.toBits b.toBits)
@[inherit_doc divWith] def div (a b : F32) : F32 := (divWith .nearestEven a b).1
@[inherit_doc divWith] def divEnv (env : Env) (a b : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fdiv impl fmt env a.toBits b.toBits).map F32.ofBits

/-- Negated multiplication `-(a · b)` (rounded, then negated) (`fnmul`). -/
def nmulWith (rm : RoundingMode) (a b : F32) : F32 × Flags :=
  let r := mulWith rm a b; (r.1.neg, r.2)
@[inherit_doc nmulWith] def nmul (a b : F32) : F32 := (nmulWith .nearestEven a b).1
@[inherit_doc nmulWith] def nmulEnv (env : Env) (a b : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fnmul impl fmt env a.toBits b.toBits).map F32.ofBits

/-- Minimum, NaN-propagating, `−0 < +0` (`fmin`). -/
def minWith (a b : F32) : F32 × Flags := lift (Spec.fmin fmt Env.default a.toBits b.toBits)
@[inherit_doc minWith] def min (a b : F32) : F32 := (minWith a b).1
@[inherit_doc minWith] def minEnv (env : Env) (a b : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fmin impl fmt env a.toBits b.toBits).map F32.ofBits

/-- Maximum, NaN-propagating, `−0 < +0` (`fmax`). -/
def maxWith (a b : F32) : F32 × Flags := lift (Spec.fmax fmt Env.default a.toBits b.toBits)
@[inherit_doc maxWith] def max (a b : F32) : F32 := (maxWith a b).1
@[inherit_doc maxWith] def maxEnv (env : Env) (a b : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fmax impl fmt env a.toBits b.toBits).map F32.ofBits

/-- `minNum`: a lone quiet NaN loses (`fminnm`). -/
def minnmWith (a b : F32) : F32 × Flags := lift (Spec.fminnm fmt Env.default a.toBits b.toBits)
@[inherit_doc minnmWith] def minnm (a b : F32) : F32 := (minnmWith a b).1
@[inherit_doc minnmWith] def minnmEnv (env : Env) (a b : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fminnm impl fmt env a.toBits b.toBits).map F32.ofBits

/-- `maxNum`: a lone quiet NaN loses (`fmaxnm`). -/
def maxnmWith (a b : F32) : F32 × Flags := lift (Spec.fmaxnm fmt Env.default a.toBits b.toBits)
@[inherit_doc maxnmWith] def maxnm (a b : F32) : F32 := (maxnmWith a b).1
@[inherit_doc maxnmWith] def maxnmEnv (env : Env) (a b : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fmaxnm impl fmt env a.toBits b.toBits).map F32.ofBits

/-- Square root (`fsqrt`). -/
def sqrtWith (rm : RoundingMode) (a : F32) : F32 × Flags :=
  lift (IEEEFloat.Spec.sqrt (aarch64Policy Env.default) fmt rm a.toBits)
@[inherit_doc sqrtWith] def sqrt (a : F32) : F32 := (sqrtWith .nearestEven a).1
@[inherit_doc sqrtWith] def sqrtEnv (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fsqrt impl fmt env a.toBits).map F32.ofBits

/-- `fmadd s0, n, m, a`: `a + n · m`, one rounding. -/
def maddWith (rm : RoundingMode) (n m a : F32) : F32 × Flags :=
  lift (IEEEFloat.Spec.fma (aarch64Policy Env.default) fmt rm n.toBits m.toBits a.toBits)
@[inherit_doc maddWith] def madd (n m a : F32) : F32 := (maddWith .nearestEven n m a).1
@[inherit_doc maddWith] def maddEnv (env : Env) (n m a : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fmadd impl fmt env n.toBits m.toBits a.toBits).map F32.ofBits

/-- `fmsub s0, n, m, a`: `a - n · m`, one rounding. -/
def msubWith (rm : RoundingMode) (n m a : F32) : F32 × Flags := maddWith rm n.neg m a
@[inherit_doc msubWith] def msub (n m a : F32) : F32 := (msubWith .nearestEven n m a).1
@[inherit_doc msubWith] def msubEnv (env : Env) (n m a : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fmsub impl fmt env n.toBits m.toBits a.toBits).map F32.ofBits

/-- `fnmadd s0, n, m, a`: `-a - n · m`, one rounding. -/
def nmaddWith (rm : RoundingMode) (n m a : F32) : F32 × Flags := maddWith rm n.neg m a.neg
@[inherit_doc nmaddWith] def nmadd (n m a : F32) : F32 := (nmaddWith .nearestEven n m a).1
@[inherit_doc nmaddWith] def nmaddEnv (env : Env) (n m a : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fnmadd impl fmt env n.toBits m.toBits a.toBits).map F32.ofBits

/-- `fnmsub s0, n, m, a`: `-a + n · m`, one rounding. -/
def nmsubWith (rm : RoundingMode) (n m a : F32) : F32 × Flags := maddWith rm n m a.neg
@[inherit_doc nmsubWith] def nmsub (n m a : F32) : F32 := (nmsubWith .nearestEven n m a).1
@[inherit_doc nmsubWith] def nmsubEnv (env : Env) (n m a : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fnmsub impl fmt env n.toBits m.toBits a.toBits).map F32.ofBits

/-- `fcmp`: the `NZCV` flags (less `1000`, equal `0110`, greater `0010`,
unordered `0011`); invalid only for a signalling NaN. -/
def cmpWith (a b : F32) : BitVec 4 × Flags := Spec.fcmp fmt Env.default a.toBits b.toBits
@[inherit_doc cmpWith] def cmp (a b : F32) : BitVec 4 := (cmpWith a b).1
@[inherit_doc cmpWith] def cmpEnv (env : Env) (a b : F32) (impl : TrapImpl := {}) : Outcome (BitVec 4) :=
  EnvOps.fcmp impl fmt env a.toBits b.toBits

/-- `fcmpe`: the `NZCV` flags (less `1000`, equal `0110`, greater `0010`,
unordered `0011`); invalid for any NaN. -/
def cmpeWith (a b : F32) : BitVec 4 × Flags := Spec.fcmpe fmt Env.default a.toBits b.toBits
@[inherit_doc cmpeWith] def cmpe (a b : F32) : BitVec 4 := (cmpeWith a b).1
@[inherit_doc cmpeWith] def cmpeEnv (env : Env) (a b : F32) (impl : TrapImpl := {}) : Outcome (BitVec 4) :=
  EnvOps.fcmpe impl fmt env a.toBits b.toBits

/-- IEEE `compareQuietEqual` (the `fcmp` flags), on the unpacked operands. -/
def eqWith (a b : F32) : Bool × Flags := IEEEFloat.Spec.eq (aarch64Policy Env.default) fmt a.toBits b.toBits
@[inherit_doc eqWith] def eq (a b : F32) : Bool := (eqWith a b).1
@[inherit_doc eqWith] def eqEnv (env : Env) (a b : F32) (impl : TrapImpl := {}) : Outcome Bool :=
  finish impl env false (IEEEFloat.Spec.eq (aarch64Policy env) fmt a.toBits b.toBits)

/-- IEEE `compareSignalingLess` (the `fcmpe` flags), on the unpacked operands. -/
def ltWith (a b : F32) : Bool × Flags := IEEEFloat.Spec.lt (aarch64Policy Env.default) fmt a.toBits b.toBits
@[inherit_doc ltWith] def lt (a b : F32) : Bool := (ltWith a b).1
@[inherit_doc ltWith] def ltEnv (env : Env) (a b : F32) (impl : TrapImpl := {}) : Outcome Bool :=
  finish impl env false (IEEEFloat.Spec.lt (aarch64Policy env) fmt a.toBits b.toBits)

/-- IEEE `compareSignalingLessEqual` (the `fcmpe` flags), on the unpacked operands. -/
def leWith (a b : F32) : Bool × Flags := IEEEFloat.Spec.le (aarch64Policy Env.default) fmt a.toBits b.toBits
@[inherit_doc leWith] def le (a b : F32) : Bool := (leWith a b).1
@[inherit_doc leWith] def leEnv (env : Env) (a b : F32) (impl : TrapImpl := {}) : Outcome Bool :=
  finish impl env false (IEEEFloat.Spec.le (aarch64Policy env) fmt a.toBits b.toBits)

/-- IEEE `compareQuietUnordered` (the `fcmp` flags), on the unpacked operands. -/
def unorderedWith (a b : F32) : Bool × Flags := IEEEFloat.Spec.unordered (aarch64Policy Env.default) fmt a.toBits b.toBits
@[inherit_doc unorderedWith] def unordered (a b : F32) : Bool := (unorderedWith a b).1
@[inherit_doc unorderedWith] def unorderedEnv (env : Env) (a b : F32) (impl : TrapImpl := {}) : Outcome Bool :=
  finish impl env false (IEEEFloat.Spec.unordered (aarch64Policy env) fmt a.toBits b.toBits)

/-- `fcvt h0, s1`: conversion to half precision, rounded. -/
def toF16With (rm : RoundingMode) (a : F32) : F16 × Flags :=
  F16.lift (IEEEFloat.Spec.convert (fcvtPolicy Env.default) rm fmt Format.binary16 a.toBits)
@[inherit_doc toF16With] def toF16 (a : F32) : F16 := (toF16With .nearestEven a).1
@[inherit_doc toF16With] def toF16Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fcvt impl env fmt Format.binary16 a.toBits).map F16.ofBits

/-- `fcvt d0, s1`: conversion to double precision (exact). -/
def toF64With (a : F32) : F64 × Flags := F64.lift (Spec.fcvt Env.default fmt Format.binary64 a.toBits)
@[inherit_doc toF64With] def toF64 (a : F32) : F64 := (toF64With a).1
@[inherit_doc toF64With] def toF64Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fcvt impl env fmt Format.binary64 a.toBits).map F64.ofBits

/-- `bfcvt h0, s1`: conversion to bfloat16, rounded. -/
def toBF16With (rm : RoundingMode) (a : F32) : BF16 × Flags :=
  BF16.lift (IEEEFloat.Spec.convert (aarch64Policy Env.default) rm fmt Format.bfloat16 a.toBits)
@[inherit_doc toBF16With] def toBF16 (a : F32) : BF16 := (toBF16With .nearestEven a).1
@[inherit_doc toBF16With] def toBF16Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome BF16 :=
  (EnvOps.bfcvt impl env a.toBits).map BF16.ofBits

/-- `scvtf` from `W`. -/
def ofInt32With (rm : RoundingMode) (n : Int32) : F32 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toInt)
@[inherit_doc ofInt32With] def ofInt32 (n : Int32) : F32 := (ofInt32With .nearestEven n).1
@[inherit_doc ofInt32With] def ofInt32Env (env : Env) (n : Int32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.scvtf impl fmt env n.toBitVec).map F32.ofBits

/-- `scvtf` from `X`. -/
def ofInt64With (rm : RoundingMode) (n : Int64) : F32 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toInt)
@[inherit_doc ofInt64With] def ofInt64 (n : Int64) : F32 := (ofInt64With .nearestEven n).1
@[inherit_doc ofInt64With] def ofInt64Env (env : Env) (n : Int64) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.scvtf impl fmt env n.toBitVec).map F32.ofBits

/-- `ucvtf` from `W`. -/
def ofUInt32With (rm : RoundingMode) (n : UInt32) : F32 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toNat)
@[inherit_doc ofUInt32With] def ofUInt32 (n : UInt32) : F32 := (ofUInt32With .nearestEven n).1
@[inherit_doc ofUInt32With] def ofUInt32Env (env : Env) (n : UInt32) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.ucvtf impl fmt env n.toBitVec).map F32.ofBits

/-- `ucvtf` from `X`. -/
def ofUInt64With (rm : RoundingMode) (n : UInt64) : F32 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toNat)
@[inherit_doc ofUInt64With] def ofUInt64 (n : UInt64) : F32 := (ofUInt64With .nearestEven n).1
@[inherit_doc ofUInt64With] def ofUInt64Env (env : Env) (n : UInt64) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.ucvtf impl fmt env n.toBitVec).map F32.ofBits

/-- A signed 128-bit integer (C `__int128`) to float, rounded.  No A64
instruction converts a 128-bit integer; this is `scvtf`'s `FixedToFP`
rounding (Arm ARM `FPRound`) applied to the 128-bit value. -/
def ofInt128With (rm : RoundingMode) (n : BitVec 128) : F32 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toInt)
@[inherit_doc ofInt128With] def ofInt128 (n : BitVec 128) : F32 := (ofInt128With .nearestEven n).1
@[inherit_doc ofInt128With] def ofInt128Env (env : Env) (n : BitVec 128) (impl : TrapImpl := {}) :
    Outcome F32 := (EnvOps.scvtf impl fmt env n).map F32.ofBits

/-- An unsigned 128-bit integer (C `unsigned __int128`) to float, as `ucvtf`
on a 128-bit value (see `ofInt128With`). -/
def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : F32 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toNat)
@[inherit_doc ofUInt128With] def ofUInt128 (n : BitVec 128) : F32 := (ofUInt128With .nearestEven n).1
@[inherit_doc ofUInt128With] def ofUInt128Env (env : Env) (n : BitVec 128) (impl : TrapImpl := {}) :
    Outcome F32 := (EnvOps.ucvtf impl fmt env n).map F32.ofBits

/-- `fcvtzs w0, s1` (rounding `.towardZero`, saturating). -/
def cvtzs32With (a : F32) : Int32 × Flags :=
  let r := Spec.toFixed fmt Env.default .towardZero true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc cvtzs32With] def cvtzs32 (a : F32) : Int32 := (cvtzs32With a).1
@[inherit_doc cvtzs32With] def cvtzs32Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome Int32 :=
  (EnvOps.toFixed impl fmt env .towardZero true 32 a.toBits).map Int32.ofBitVec

/-- `fcvtzs x0, s1` (rounding `.towardZero`, saturating). -/
def cvtzs64With (a : F32) : Int64 × Flags :=
  let r := Spec.toFixed fmt Env.default .towardZero true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtzs64With] def cvtzs64 (a : F32) : Int64 := (cvtzs64With a).1
@[inherit_doc cvtzs64With] def cvtzs64Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome Int64 :=
  (EnvOps.toFixed impl fmt env .towardZero true 64 a.toBits).map Int64.ofBitVec

/-- `fcvtzu w0, s1` (rounding `.towardZero`, saturating). -/
def cvtzu32With (a : F32) : UInt32 × Flags :=
  let r := Spec.toFixed fmt Env.default .towardZero false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc cvtzu32With] def cvtzu32 (a : F32) : UInt32 := (cvtzu32With a).1
@[inherit_doc cvtzu32With] def cvtzu32Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome UInt32 :=
  (EnvOps.toFixed impl fmt env .towardZero false 32 a.toBits).map UInt32.ofBitVec

/-- `fcvtzu x0, s1` (rounding `.towardZero`, saturating). -/
def cvtzu64With (a : F32) : UInt64 × Flags :=
  let r := Spec.toFixed fmt Env.default .towardZero false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc cvtzu64With] def cvtzu64 (a : F32) : UInt64 := (cvtzu64With a).1
@[inherit_doc cvtzu64With] def cvtzu64Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome UInt64 :=
  (EnvOps.toFixed impl fmt env .towardZero false 64 a.toBits).map UInt64.ofBitVec

/-- `fcvtns w0, s1` (rounding `.nearestEven`, saturating). -/
def cvtns32With (a : F32) : Int32 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestEven true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc cvtns32With] def cvtns32 (a : F32) : Int32 := (cvtns32With a).1
@[inherit_doc cvtns32With] def cvtns32Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome Int32 :=
  (EnvOps.toFixed impl fmt env .nearestEven true 32 a.toBits).map Int32.ofBitVec

/-- `fcvtns x0, s1` (rounding `.nearestEven`, saturating). -/
def cvtns64With (a : F32) : Int64 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestEven true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtns64With] def cvtns64 (a : F32) : Int64 := (cvtns64With a).1
@[inherit_doc cvtns64With] def cvtns64Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome Int64 :=
  (EnvOps.toFixed impl fmt env .nearestEven true 64 a.toBits).map Int64.ofBitVec

/-- `fcvtnu w0, s1` (rounding `.nearestEven`, saturating). -/
def cvtnu32With (a : F32) : UInt32 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestEven false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc cvtnu32With] def cvtnu32 (a : F32) : UInt32 := (cvtnu32With a).1
@[inherit_doc cvtnu32With] def cvtnu32Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome UInt32 :=
  (EnvOps.toFixed impl fmt env .nearestEven false 32 a.toBits).map UInt32.ofBitVec

/-- `fcvtnu x0, s1` (rounding `.nearestEven`, saturating). -/
def cvtnu64With (a : F32) : UInt64 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestEven false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc cvtnu64With] def cvtnu64 (a : F32) : UInt64 := (cvtnu64With a).1
@[inherit_doc cvtnu64With] def cvtnu64Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome UInt64 :=
  (EnvOps.toFixed impl fmt env .nearestEven false 64 a.toBits).map UInt64.ofBitVec

/-- `fcvtas w0, s1` (rounding `.nearestAway`, saturating). -/
def cvtas32With (a : F32) : Int32 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestAway true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc cvtas32With] def cvtas32 (a : F32) : Int32 := (cvtas32With a).1
@[inherit_doc cvtas32With] def cvtas32Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome Int32 :=
  (EnvOps.toFixed impl fmt env .nearestAway true 32 a.toBits).map Int32.ofBitVec

/-- `fcvtas x0, s1` (rounding `.nearestAway`, saturating). -/
def cvtas64With (a : F32) : Int64 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestAway true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtas64With] def cvtas64 (a : F32) : Int64 := (cvtas64With a).1
@[inherit_doc cvtas64With] def cvtas64Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome Int64 :=
  (EnvOps.toFixed impl fmt env .nearestAway true 64 a.toBits).map Int64.ofBitVec

/-- `fcvtau w0, s1` (rounding `.nearestAway`, saturating). -/
def cvtau32With (a : F32) : UInt32 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestAway false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc cvtau32With] def cvtau32 (a : F32) : UInt32 := (cvtau32With a).1
@[inherit_doc cvtau32With] def cvtau32Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome UInt32 :=
  (EnvOps.toFixed impl fmt env .nearestAway false 32 a.toBits).map UInt32.ofBitVec

/-- `fcvtau x0, s1` (rounding `.nearestAway`, saturating). -/
def cvtau64With (a : F32) : UInt64 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestAway false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc cvtau64With] def cvtau64 (a : F32) : UInt64 := (cvtau64With a).1
@[inherit_doc cvtau64With] def cvtau64Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome UInt64 :=
  (EnvOps.toFixed impl fmt env .nearestAway false 64 a.toBits).map UInt64.ofBitVec

/-- `fcvtms w0, s1` (rounding `.down`, saturating). -/
def cvtms32With (a : F32) : Int32 × Flags :=
  let r := Spec.toFixed fmt Env.default .down true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc cvtms32With] def cvtms32 (a : F32) : Int32 := (cvtms32With a).1
@[inherit_doc cvtms32With] def cvtms32Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome Int32 :=
  (EnvOps.toFixed impl fmt env .down true 32 a.toBits).map Int32.ofBitVec

/-- `fcvtms x0, s1` (rounding `.down`, saturating). -/
def cvtms64With (a : F32) : Int64 × Flags :=
  let r := Spec.toFixed fmt Env.default .down true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtms64With] def cvtms64 (a : F32) : Int64 := (cvtms64With a).1
@[inherit_doc cvtms64With] def cvtms64Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome Int64 :=
  (EnvOps.toFixed impl fmt env .down true 64 a.toBits).map Int64.ofBitVec

/-- `fcvtmu w0, s1` (rounding `.down`, saturating). -/
def cvtmu32With (a : F32) : UInt32 × Flags :=
  let r := Spec.toFixed fmt Env.default .down false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc cvtmu32With] def cvtmu32 (a : F32) : UInt32 := (cvtmu32With a).1
@[inherit_doc cvtmu32With] def cvtmu32Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome UInt32 :=
  (EnvOps.toFixed impl fmt env .down false 32 a.toBits).map UInt32.ofBitVec

/-- `fcvtmu x0, s1` (rounding `.down`, saturating). -/
def cvtmu64With (a : F32) : UInt64 × Flags :=
  let r := Spec.toFixed fmt Env.default .down false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc cvtmu64With] def cvtmu64 (a : F32) : UInt64 := (cvtmu64With a).1
@[inherit_doc cvtmu64With] def cvtmu64Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome UInt64 :=
  (EnvOps.toFixed impl fmt env .down false 64 a.toBits).map UInt64.ofBitVec

/-- `fcvtps w0, s1` (rounding `.up`, saturating). -/
def cvtps32With (a : F32) : Int32 × Flags :=
  let r := Spec.toFixed fmt Env.default .up true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc cvtps32With] def cvtps32 (a : F32) : Int32 := (cvtps32With a).1
@[inherit_doc cvtps32With] def cvtps32Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome Int32 :=
  (EnvOps.toFixed impl fmt env .up true 32 a.toBits).map Int32.ofBitVec

/-- `fcvtps x0, s1` (rounding `.up`, saturating). -/
def cvtps64With (a : F32) : Int64 × Flags :=
  let r := Spec.toFixed fmt Env.default .up true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtps64With] def cvtps64 (a : F32) : Int64 := (cvtps64With a).1
@[inherit_doc cvtps64With] def cvtps64Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome Int64 :=
  (EnvOps.toFixed impl fmt env .up true 64 a.toBits).map Int64.ofBitVec

/-- `fcvtpu w0, s1` (rounding `.up`, saturating). -/
def cvtpu32With (a : F32) : UInt32 × Flags :=
  let r := Spec.toFixed fmt Env.default .up false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc cvtpu32With] def cvtpu32 (a : F32) : UInt32 := (cvtpu32With a).1
@[inherit_doc cvtpu32With] def cvtpu32Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome UInt32 :=
  (EnvOps.toFixed impl fmt env .up false 32 a.toBits).map UInt32.ofBitVec

/-- `fcvtpu x0, s1` (rounding `.up`, saturating). -/
def cvtpu64With (a : F32) : UInt64 × Flags :=
  let r := Spec.toFixed fmt Env.default .up false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc cvtpu64With] def cvtpu64 (a : F32) : UInt64 := (cvtpu64With a).1
@[inherit_doc cvtpu64With] def cvtpu64Env (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome UInt64 :=
  (EnvOps.toFixed impl fmt env .up false 64 a.toBits).map UInt64.ofBitVec

end F32

/-! ## double precision (`D` registers) -/
namespace F64

/-- The format. -/
abbrev fmt : Format := Format.binary64

/-- Addition `a + b` (`fadd`). -/
def addWith (rm : RoundingMode) (a b : F64) : F64 × Flags :=
  lift (IEEEFloat.Spec.add (aarch64Policy Env.default) fmt rm a.toBits b.toBits)
@[inherit_doc addWith] def add (a b : F64) : F64 := (addWith .nearestEven a b).1
@[inherit_doc addWith] def addEnv (env : Env) (a b : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fadd impl fmt env a.toBits b.toBits).map F64.ofBits

/-- Subtraction `a - b` (`fsub`). -/
def subWith (rm : RoundingMode) (a b : F64) : F64 × Flags :=
  lift (IEEEFloat.Spec.sub (aarch64Policy Env.default) fmt rm a.toBits b.toBits)
@[inherit_doc subWith] def sub (a b : F64) : F64 := (subWith .nearestEven a b).1
@[inherit_doc subWith] def subEnv (env : Env) (a b : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fsub impl fmt env a.toBits b.toBits).map F64.ofBits

/-- Multiplication (`fmul`). -/
def mulWith (rm : RoundingMode) (a b : F64) : F64 × Flags :=
  lift (IEEEFloat.Spec.mul (aarch64Policy Env.default) fmt rm a.toBits b.toBits)
@[inherit_doc mulWith] def mul (a b : F64) : F64 := (mulWith .nearestEven a b).1
@[inherit_doc mulWith] def mulEnv (env : Env) (a b : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fmul impl fmt env a.toBits b.toBits).map F64.ofBits

/-- Division `a / b` (`fdiv`). -/
def divWith (rm : RoundingMode) (a b : F64) : F64 × Flags :=
  lift (IEEEFloat.Spec.div (aarch64Policy Env.default) fmt rm a.toBits b.toBits)
@[inherit_doc divWith] def div (a b : F64) : F64 := (divWith .nearestEven a b).1
@[inherit_doc divWith] def divEnv (env : Env) (a b : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fdiv impl fmt env a.toBits b.toBits).map F64.ofBits

/-- Negated multiplication `-(a · b)` (rounded, then negated) (`fnmul`). -/
def nmulWith (rm : RoundingMode) (a b : F64) : F64 × Flags :=
  let r := mulWith rm a b; (r.1.neg, r.2)
@[inherit_doc nmulWith] def nmul (a b : F64) : F64 := (nmulWith .nearestEven a b).1
@[inherit_doc nmulWith] def nmulEnv (env : Env) (a b : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fnmul impl fmt env a.toBits b.toBits).map F64.ofBits

/-- Minimum, NaN-propagating, `−0 < +0` (`fmin`). -/
def minWith (a b : F64) : F64 × Flags := lift (Spec.fmin fmt Env.default a.toBits b.toBits)
@[inherit_doc minWith] def min (a b : F64) : F64 := (minWith a b).1
@[inherit_doc minWith] def minEnv (env : Env) (a b : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fmin impl fmt env a.toBits b.toBits).map F64.ofBits

/-- Maximum, NaN-propagating, `−0 < +0` (`fmax`). -/
def maxWith (a b : F64) : F64 × Flags := lift (Spec.fmax fmt Env.default a.toBits b.toBits)
@[inherit_doc maxWith] def max (a b : F64) : F64 := (maxWith a b).1
@[inherit_doc maxWith] def maxEnv (env : Env) (a b : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fmax impl fmt env a.toBits b.toBits).map F64.ofBits

/-- `minNum`: a lone quiet NaN loses (`fminnm`). -/
def minnmWith (a b : F64) : F64 × Flags := lift (Spec.fminnm fmt Env.default a.toBits b.toBits)
@[inherit_doc minnmWith] def minnm (a b : F64) : F64 := (minnmWith a b).1
@[inherit_doc minnmWith] def minnmEnv (env : Env) (a b : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fminnm impl fmt env a.toBits b.toBits).map F64.ofBits

/-- `maxNum`: a lone quiet NaN loses (`fmaxnm`). -/
def maxnmWith (a b : F64) : F64 × Flags := lift (Spec.fmaxnm fmt Env.default a.toBits b.toBits)
@[inherit_doc maxnmWith] def maxnm (a b : F64) : F64 := (maxnmWith a b).1
@[inherit_doc maxnmWith] def maxnmEnv (env : Env) (a b : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fmaxnm impl fmt env a.toBits b.toBits).map F64.ofBits

/-- Square root (`fsqrt`). -/
def sqrtWith (rm : RoundingMode) (a : F64) : F64 × Flags :=
  lift (IEEEFloat.Spec.sqrt (aarch64Policy Env.default) fmt rm a.toBits)
@[inherit_doc sqrtWith] def sqrt (a : F64) : F64 := (sqrtWith .nearestEven a).1
@[inherit_doc sqrtWith] def sqrtEnv (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fsqrt impl fmt env a.toBits).map F64.ofBits

/-- `fmadd d0, n, m, a`: `a + n · m`, one rounding. -/
def maddWith (rm : RoundingMode) (n m a : F64) : F64 × Flags :=
  lift (IEEEFloat.Spec.fma (aarch64Policy Env.default) fmt rm n.toBits m.toBits a.toBits)
@[inherit_doc maddWith] def madd (n m a : F64) : F64 := (maddWith .nearestEven n m a).1
@[inherit_doc maddWith] def maddEnv (env : Env) (n m a : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fmadd impl fmt env n.toBits m.toBits a.toBits).map F64.ofBits

/-- `fmsub d0, n, m, a`: `a - n · m`, one rounding. -/
def msubWith (rm : RoundingMode) (n m a : F64) : F64 × Flags := maddWith rm n.neg m a
@[inherit_doc msubWith] def msub (n m a : F64) : F64 := (msubWith .nearestEven n m a).1
@[inherit_doc msubWith] def msubEnv (env : Env) (n m a : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fmsub impl fmt env n.toBits m.toBits a.toBits).map F64.ofBits

/-- `fnmadd d0, n, m, a`: `-a - n · m`, one rounding. -/
def nmaddWith (rm : RoundingMode) (n m a : F64) : F64 × Flags := maddWith rm n.neg m a.neg
@[inherit_doc nmaddWith] def nmadd (n m a : F64) : F64 := (nmaddWith .nearestEven n m a).1
@[inherit_doc nmaddWith] def nmaddEnv (env : Env) (n m a : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fnmadd impl fmt env n.toBits m.toBits a.toBits).map F64.ofBits

/-- `fnmsub d0, n, m, a`: `-a + n · m`, one rounding. -/
def nmsubWith (rm : RoundingMode) (n m a : F64) : F64 × Flags := maddWith rm n m a.neg
@[inherit_doc nmsubWith] def nmsub (n m a : F64) : F64 := (nmsubWith .nearestEven n m a).1
@[inherit_doc nmsubWith] def nmsubEnv (env : Env) (n m a : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.fnmsub impl fmt env n.toBits m.toBits a.toBits).map F64.ofBits

/-- `fcmp`: the `NZCV` flags (less `1000`, equal `0110`, greater `0010`,
unordered `0011`); invalid only for a signalling NaN. -/
def cmpWith (a b : F64) : BitVec 4 × Flags := Spec.fcmp fmt Env.default a.toBits b.toBits
@[inherit_doc cmpWith] def cmp (a b : F64) : BitVec 4 := (cmpWith a b).1
@[inherit_doc cmpWith] def cmpEnv (env : Env) (a b : F64) (impl : TrapImpl := {}) : Outcome (BitVec 4) :=
  EnvOps.fcmp impl fmt env a.toBits b.toBits

/-- `fcmpe`: the `NZCV` flags (less `1000`, equal `0110`, greater `0010`,
unordered `0011`); invalid for any NaN. -/
def cmpeWith (a b : F64) : BitVec 4 × Flags := Spec.fcmpe fmt Env.default a.toBits b.toBits
@[inherit_doc cmpeWith] def cmpe (a b : F64) : BitVec 4 := (cmpeWith a b).1
@[inherit_doc cmpeWith] def cmpeEnv (env : Env) (a b : F64) (impl : TrapImpl := {}) : Outcome (BitVec 4) :=
  EnvOps.fcmpe impl fmt env a.toBits b.toBits

/-- IEEE `compareQuietEqual` (the `fcmp` flags), on the unpacked operands. -/
def eqWith (a b : F64) : Bool × Flags := IEEEFloat.Spec.eq (aarch64Policy Env.default) fmt a.toBits b.toBits
@[inherit_doc eqWith] def eq (a b : F64) : Bool := (eqWith a b).1
@[inherit_doc eqWith] def eqEnv (env : Env) (a b : F64) (impl : TrapImpl := {}) : Outcome Bool :=
  finish impl env false (IEEEFloat.Spec.eq (aarch64Policy env) fmt a.toBits b.toBits)

/-- IEEE `compareSignalingLess` (the `fcmpe` flags), on the unpacked operands. -/
def ltWith (a b : F64) : Bool × Flags := IEEEFloat.Spec.lt (aarch64Policy Env.default) fmt a.toBits b.toBits
@[inherit_doc ltWith] def lt (a b : F64) : Bool := (ltWith a b).1
@[inherit_doc ltWith] def ltEnv (env : Env) (a b : F64) (impl : TrapImpl := {}) : Outcome Bool :=
  finish impl env false (IEEEFloat.Spec.lt (aarch64Policy env) fmt a.toBits b.toBits)

/-- IEEE `compareSignalingLessEqual` (the `fcmpe` flags), on the unpacked operands. -/
def leWith (a b : F64) : Bool × Flags := IEEEFloat.Spec.le (aarch64Policy Env.default) fmt a.toBits b.toBits
@[inherit_doc leWith] def le (a b : F64) : Bool := (leWith a b).1
@[inherit_doc leWith] def leEnv (env : Env) (a b : F64) (impl : TrapImpl := {}) : Outcome Bool :=
  finish impl env false (IEEEFloat.Spec.le (aarch64Policy env) fmt a.toBits b.toBits)

/-- IEEE `compareQuietUnordered` (the `fcmp` flags), on the unpacked operands. -/
def unorderedWith (a b : F64) : Bool × Flags := IEEEFloat.Spec.unordered (aarch64Policy Env.default) fmt a.toBits b.toBits
@[inherit_doc unorderedWith] def unordered (a b : F64) : Bool := (unorderedWith a b).1
@[inherit_doc unorderedWith] def unorderedEnv (env : Env) (a b : F64) (impl : TrapImpl := {}) : Outcome Bool :=
  finish impl env false (IEEEFloat.Spec.unordered (aarch64Policy env) fmt a.toBits b.toBits)

/-- `fcvt h0, d1`: conversion to half precision, rounded. -/
def toF16With (rm : RoundingMode) (a : F64) : F16 × Flags :=
  F16.lift (IEEEFloat.Spec.convert (fcvtPolicy Env.default) rm fmt Format.binary16 a.toBits)
@[inherit_doc toF16With] def toF16 (a : F64) : F16 := (toF16With .nearestEven a).1
@[inherit_doc toF16With] def toF16Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome F16 :=
  (EnvOps.fcvt impl env fmt Format.binary16 a.toBits).map F16.ofBits

/-- `fcvt s0, d1`: conversion to single precision, rounded. -/
def toF32With (rm : RoundingMode) (a : F64) : F32 × Flags :=
  F32.lift (IEEEFloat.Spec.convert (fcvtPolicy Env.default) rm fmt Format.binary32 a.toBits)
@[inherit_doc toF32With] def toF32 (a : F64) : F32 := (toF32With .nearestEven a).1
@[inherit_doc toF32With] def toF32Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.fcvt impl env fmt Format.binary32 a.toBits).map F32.ofBits

/-- `scvtf` from `W`. -/
def ofInt32With (rm : RoundingMode) (n : Int32) : F64 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toInt)
@[inherit_doc ofInt32With] def ofInt32 (n : Int32) : F64 := (ofInt32With .nearestEven n).1
@[inherit_doc ofInt32With] def ofInt32Env (env : Env) (n : Int32) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.scvtf impl fmt env n.toBitVec).map F64.ofBits

/-- `scvtf` from `X`. -/
def ofInt64With (rm : RoundingMode) (n : Int64) : F64 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toInt)
@[inherit_doc ofInt64With] def ofInt64 (n : Int64) : F64 := (ofInt64With .nearestEven n).1
@[inherit_doc ofInt64With] def ofInt64Env (env : Env) (n : Int64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.scvtf impl fmt env n.toBitVec).map F64.ofBits

/-- `ucvtf` from `W`. -/
def ofUInt32With (rm : RoundingMode) (n : UInt32) : F64 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toNat)
@[inherit_doc ofUInt32With] def ofUInt32 (n : UInt32) : F64 := (ofUInt32With .nearestEven n).1
@[inherit_doc ofUInt32With] def ofUInt32Env (env : Env) (n : UInt32) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.ucvtf impl fmt env n.toBitVec).map F64.ofBits

/-- `ucvtf` from `X`. -/
def ofUInt64With (rm : RoundingMode) (n : UInt64) : F64 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toNat)
@[inherit_doc ofUInt64With] def ofUInt64 (n : UInt64) : F64 := (ofUInt64With .nearestEven n).1
@[inherit_doc ofUInt64With] def ofUInt64Env (env : Env) (n : UInt64) (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.ucvtf impl fmt env n.toBitVec).map F64.ofBits

/-- A signed 128-bit integer (C `__int128`) to double, rounded.  No A64
instruction converts a 128-bit integer; this is `scvtf`'s `FixedToFP`
rounding (Arm ARM `FPRound`) applied to the 128-bit value. -/
def ofInt128With (rm : RoundingMode) (n : BitVec 128) : F64 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toInt)
@[inherit_doc ofInt128With] def ofInt128 (n : BitVec 128) : F64 := (ofInt128With .nearestEven n).1
@[inherit_doc ofInt128With] def ofInt128Env (env : Env) (n : BitVec 128) (impl : TrapImpl := {}) :
    Outcome F64 := (EnvOps.scvtf impl fmt env n).map F64.ofBits

/-- An unsigned 128-bit integer (C `unsigned __int128`) to double, as `ucvtf`
on a 128-bit value (see `ofInt128With`). -/
def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : F64 × Flags :=
  lift (IEEEFloat.Spec.ofInt (aarch64Policy Env.default) fmt rm n.toNat)
@[inherit_doc ofUInt128With] def ofUInt128 (n : BitVec 128) : F64 := (ofUInt128With .nearestEven n).1
@[inherit_doc ofUInt128With] def ofUInt128Env (env : Env) (n : BitVec 128) (impl : TrapImpl := {}) :
    Outcome F64 := (EnvOps.ucvtf impl fmt env n).map F64.ofBits

/-- `fcvtzs w0, d1` (rounding `.towardZero`, saturating). -/
def cvtzs32With (a : F64) : Int32 × Flags :=
  let r := Spec.toFixed fmt Env.default .towardZero true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc cvtzs32With] def cvtzs32 (a : F64) : Int32 := (cvtzs32With a).1
@[inherit_doc cvtzs32With] def cvtzs32Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome Int32 :=
  (EnvOps.toFixed impl fmt env .towardZero true 32 a.toBits).map Int32.ofBitVec

/-- `fcvtzs x0, d1` (rounding `.towardZero`, saturating). -/
def cvtzs64With (a : F64) : Int64 × Flags :=
  let r := Spec.toFixed fmt Env.default .towardZero true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtzs64With] def cvtzs64 (a : F64) : Int64 := (cvtzs64With a).1
@[inherit_doc cvtzs64With] def cvtzs64Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome Int64 :=
  (EnvOps.toFixed impl fmt env .towardZero true 64 a.toBits).map Int64.ofBitVec

/-- `fcvtzu w0, d1` (rounding `.towardZero`, saturating). -/
def cvtzu32With (a : F64) : UInt32 × Flags :=
  let r := Spec.toFixed fmt Env.default .towardZero false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc cvtzu32With] def cvtzu32 (a : F64) : UInt32 := (cvtzu32With a).1
@[inherit_doc cvtzu32With] def cvtzu32Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome UInt32 :=
  (EnvOps.toFixed impl fmt env .towardZero false 32 a.toBits).map UInt32.ofBitVec

/-- `fcvtzu x0, d1` (rounding `.towardZero`, saturating). -/
def cvtzu64With (a : F64) : UInt64 × Flags :=
  let r := Spec.toFixed fmt Env.default .towardZero false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc cvtzu64With] def cvtzu64 (a : F64) : UInt64 := (cvtzu64With a).1
@[inherit_doc cvtzu64With] def cvtzu64Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome UInt64 :=
  (EnvOps.toFixed impl fmt env .towardZero false 64 a.toBits).map UInt64.ofBitVec

/-- `fcvtns w0, d1` (rounding `.nearestEven`, saturating). -/
def cvtns32With (a : F64) : Int32 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestEven true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc cvtns32With] def cvtns32 (a : F64) : Int32 := (cvtns32With a).1
@[inherit_doc cvtns32With] def cvtns32Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome Int32 :=
  (EnvOps.toFixed impl fmt env .nearestEven true 32 a.toBits).map Int32.ofBitVec

/-- `fcvtns x0, d1` (rounding `.nearestEven`, saturating). -/
def cvtns64With (a : F64) : Int64 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestEven true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtns64With] def cvtns64 (a : F64) : Int64 := (cvtns64With a).1
@[inherit_doc cvtns64With] def cvtns64Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome Int64 :=
  (EnvOps.toFixed impl fmt env .nearestEven true 64 a.toBits).map Int64.ofBitVec

/-- `fcvtnu w0, d1` (rounding `.nearestEven`, saturating). -/
def cvtnu32With (a : F64) : UInt32 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestEven false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc cvtnu32With] def cvtnu32 (a : F64) : UInt32 := (cvtnu32With a).1
@[inherit_doc cvtnu32With] def cvtnu32Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome UInt32 :=
  (EnvOps.toFixed impl fmt env .nearestEven false 32 a.toBits).map UInt32.ofBitVec

/-- `fcvtnu x0, d1` (rounding `.nearestEven`, saturating). -/
def cvtnu64With (a : F64) : UInt64 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestEven false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc cvtnu64With] def cvtnu64 (a : F64) : UInt64 := (cvtnu64With a).1
@[inherit_doc cvtnu64With] def cvtnu64Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome UInt64 :=
  (EnvOps.toFixed impl fmt env .nearestEven false 64 a.toBits).map UInt64.ofBitVec

/-- `fcvtas w0, d1` (rounding `.nearestAway`, saturating). -/
def cvtas32With (a : F64) : Int32 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestAway true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc cvtas32With] def cvtas32 (a : F64) : Int32 := (cvtas32With a).1
@[inherit_doc cvtas32With] def cvtas32Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome Int32 :=
  (EnvOps.toFixed impl fmt env .nearestAway true 32 a.toBits).map Int32.ofBitVec

/-- `fcvtas x0, d1` (rounding `.nearestAway`, saturating). -/
def cvtas64With (a : F64) : Int64 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestAway true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtas64With] def cvtas64 (a : F64) : Int64 := (cvtas64With a).1
@[inherit_doc cvtas64With] def cvtas64Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome Int64 :=
  (EnvOps.toFixed impl fmt env .nearestAway true 64 a.toBits).map Int64.ofBitVec

/-- `fcvtau w0, d1` (rounding `.nearestAway`, saturating). -/
def cvtau32With (a : F64) : UInt32 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestAway false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc cvtau32With] def cvtau32 (a : F64) : UInt32 := (cvtau32With a).1
@[inherit_doc cvtau32With] def cvtau32Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome UInt32 :=
  (EnvOps.toFixed impl fmt env .nearestAway false 32 a.toBits).map UInt32.ofBitVec

/-- `fcvtau x0, d1` (rounding `.nearestAway`, saturating). -/
def cvtau64With (a : F64) : UInt64 × Flags :=
  let r := Spec.toFixed fmt Env.default .nearestAway false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc cvtau64With] def cvtau64 (a : F64) : UInt64 := (cvtau64With a).1
@[inherit_doc cvtau64With] def cvtau64Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome UInt64 :=
  (EnvOps.toFixed impl fmt env .nearestAway false 64 a.toBits).map UInt64.ofBitVec

/-- `fcvtms w0, d1` (rounding `.down`, saturating). -/
def cvtms32With (a : F64) : Int32 × Flags :=
  let r := Spec.toFixed fmt Env.default .down true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc cvtms32With] def cvtms32 (a : F64) : Int32 := (cvtms32With a).1
@[inherit_doc cvtms32With] def cvtms32Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome Int32 :=
  (EnvOps.toFixed impl fmt env .down true 32 a.toBits).map Int32.ofBitVec

/-- `fcvtms x0, d1` (rounding `.down`, saturating). -/
def cvtms64With (a : F64) : Int64 × Flags :=
  let r := Spec.toFixed fmt Env.default .down true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtms64With] def cvtms64 (a : F64) : Int64 := (cvtms64With a).1
@[inherit_doc cvtms64With] def cvtms64Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome Int64 :=
  (EnvOps.toFixed impl fmt env .down true 64 a.toBits).map Int64.ofBitVec

/-- `fcvtmu w0, d1` (rounding `.down`, saturating). -/
def cvtmu32With (a : F64) : UInt32 × Flags :=
  let r := Spec.toFixed fmt Env.default .down false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc cvtmu32With] def cvtmu32 (a : F64) : UInt32 := (cvtmu32With a).1
@[inherit_doc cvtmu32With] def cvtmu32Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome UInt32 :=
  (EnvOps.toFixed impl fmt env .down false 32 a.toBits).map UInt32.ofBitVec

/-- `fcvtmu x0, d1` (rounding `.down`, saturating). -/
def cvtmu64With (a : F64) : UInt64 × Flags :=
  let r := Spec.toFixed fmt Env.default .down false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc cvtmu64With] def cvtmu64 (a : F64) : UInt64 := (cvtmu64With a).1
@[inherit_doc cvtmu64With] def cvtmu64Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome UInt64 :=
  (EnvOps.toFixed impl fmt env .down false 64 a.toBits).map UInt64.ofBitVec

/-- `fcvtps w0, d1` (rounding `.up`, saturating). -/
def cvtps32With (a : F64) : Int32 × Flags :=
  let r := Spec.toFixed fmt Env.default .up true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc cvtps32With] def cvtps32 (a : F64) : Int32 := (cvtps32With a).1
@[inherit_doc cvtps32With] def cvtps32Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome Int32 :=
  (EnvOps.toFixed impl fmt env .up true 32 a.toBits).map Int32.ofBitVec

/-- `fcvtps x0, d1` (rounding `.up`, saturating). -/
def cvtps64With (a : F64) : Int64 × Flags :=
  let r := Spec.toFixed fmt Env.default .up true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtps64With] def cvtps64 (a : F64) : Int64 := (cvtps64With a).1
@[inherit_doc cvtps64With] def cvtps64Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome Int64 :=
  (EnvOps.toFixed impl fmt env .up true 64 a.toBits).map Int64.ofBitVec

/-- `fcvtpu w0, d1` (rounding `.up`, saturating). -/
def cvtpu32With (a : F64) : UInt32 × Flags :=
  let r := Spec.toFixed fmt Env.default .up false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc cvtpu32With] def cvtpu32 (a : F64) : UInt32 := (cvtpu32With a).1
@[inherit_doc cvtpu32With] def cvtpu32Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome UInt32 :=
  (EnvOps.toFixed impl fmt env .up false 32 a.toBits).map UInt32.ofBitVec

/-- `fcvtpu x0, d1` (rounding `.up`, saturating). -/
def cvtpu64With (a : F64) : UInt64 × Flags :=
  let r := Spec.toFixed fmt Env.default .up false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc cvtpu64With] def cvtpu64 (a : F64) : UInt64 := (cvtpu64With a).1
@[inherit_doc cvtpu64With] def cvtpu64Env (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome UInt64 :=
  (EnvOps.toFixed impl fmt env .up false 64 a.toBits).map UInt64.ofBitVec

end F64

end AArch64Float
