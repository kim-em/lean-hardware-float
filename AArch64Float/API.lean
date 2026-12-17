/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.EnvOps

@[expose] public section

/-!
# Public API: A64 scalar floating point on `BitVec 16/32/64`

`AArch64Float.F16`, `F32` and `F64` are the A64 `H`, `S` and `D` lanes.  For
each instruction there are three functions:

* `F64.add a b`: the default-environment projection (FPCR = 0: round to
  nearest even, no flushing, no default NaN, IEEE half), flags discarded;
* `F64.addWith env a b`: under the FPCR `env`, returning the result and the
  FPSR cumulative flags it raises (trap enables ignored);
* `F64.addEnv env a b`: the `Outcome` under `env` with trapped exceptions,
  for the implementation choices `impl` (default `{}`); the specification
  is `Outcome.Permitted`.

All are definitionally the specification (`AArch64Float.Spec`).  Compiled
code runs the fast implementation (`AArch64Float.Fast`, with the reference
implementation `AArch64Float.Ref` as its fallback) through the `@[csimp]`
hooks of `AArch64Float/Csimp.lean`, and in the default environment the
native path of `AArch64Float/Native.lean`.  Operand order is the
instruction's: `add a b` is `fadd d0, a, b`; `madd n m a` is
`fmadd d0, n, m, a`, that is `a + n · m`.  The integer conversions take or
give the `W` (32-bit) or `X` (64-bit) register: `ofInt32 x` is
`scvtf d0, w1`, `cvtzs32 a` is `fcvtzs w0, d1` (the `W` write zero-extends
to 64 bits, which is the instruction semantics' business).
-/

namespace AArch64Float

open IEEEFloat

/-! ## half precision (`H` registers) on `BitVec 16` -/
namespace F16

/-- The format. -/
abbrev fmt : Format := Format.binary16

/-- Addition `a + b` (`fadd`). -/
def addWith (env : Env) (a b : BitVec 16) : BitVec 16 × Flags := Spec.fadd fmt env a b
@[inherit_doc addWith] def add (a b : BitVec 16) : BitVec 16 := (addWith Env.default a b).1
@[inherit_doc addWith] def addEnv (env : Env) (a b : BitVec 16) (impl : TrapImpl := {}) : Outcome (BitVec 16) :=
  EnvOps.fadd impl fmt env a b

/-- Subtraction `a - b` (`fsub`). -/
def subWith (env : Env) (a b : BitVec 16) : BitVec 16 × Flags := Spec.fsub fmt env a b
@[inherit_doc subWith] def sub (a b : BitVec 16) : BitVec 16 := (subWith Env.default a b).1
@[inherit_doc subWith] def subEnv (env : Env) (a b : BitVec 16) (impl : TrapImpl := {}) : Outcome (BitVec 16) :=
  EnvOps.fsub impl fmt env a b

/-- Multiplication (`fmul`). -/
def mulWith (env : Env) (a b : BitVec 16) : BitVec 16 × Flags := Spec.fmul fmt env a b
@[inherit_doc mulWith] def mul (a b : BitVec 16) : BitVec 16 := (mulWith Env.default a b).1
@[inherit_doc mulWith] def mulEnv (env : Env) (a b : BitVec 16) (impl : TrapImpl := {}) : Outcome (BitVec 16) :=
  EnvOps.fmul impl fmt env a b

/-- Division `a / b` (`fdiv`). -/
def divWith (env : Env) (a b : BitVec 16) : BitVec 16 × Flags := Spec.fdiv fmt env a b
@[inherit_doc divWith] def div (a b : BitVec 16) : BitVec 16 := (divWith Env.default a b).1
@[inherit_doc divWith] def divEnv (env : Env) (a b : BitVec 16) (impl : TrapImpl := {}) : Outcome (BitVec 16) :=
  EnvOps.fdiv impl fmt env a b

/-- Negated multiplication `-(a · b)` (rounded, then negated) (`fnmul`). -/
def nmulWith (env : Env) (a b : BitVec 16) : BitVec 16 × Flags := Spec.fnmul fmt env a b
@[inherit_doc nmulWith] def nmul (a b : BitVec 16) : BitVec 16 := (nmulWith Env.default a b).1
@[inherit_doc nmulWith] def nmulEnv (env : Env) (a b : BitVec 16) (impl : TrapImpl := {}) : Outcome (BitVec 16) :=
  EnvOps.fnmul impl fmt env a b

/-- Minimum, NaN-propagating, `−0 < +0` (`fmin`). -/
def minWith (env : Env) (a b : BitVec 16) : BitVec 16 × Flags := Spec.fmin fmt env a b
@[inherit_doc minWith] def min (a b : BitVec 16) : BitVec 16 := (minWith Env.default a b).1
@[inherit_doc minWith] def minEnv (env : Env) (a b : BitVec 16) (impl : TrapImpl := {}) : Outcome (BitVec 16) :=
  EnvOps.fmin impl fmt env a b

/-- Maximum, NaN-propagating, `−0 < +0` (`fmax`). -/
def maxWith (env : Env) (a b : BitVec 16) : BitVec 16 × Flags := Spec.fmax fmt env a b
@[inherit_doc maxWith] def max (a b : BitVec 16) : BitVec 16 := (maxWith Env.default a b).1
@[inherit_doc maxWith] def maxEnv (env : Env) (a b : BitVec 16) (impl : TrapImpl := {}) : Outcome (BitVec 16) :=
  EnvOps.fmax impl fmt env a b

/-- `minNum`: a lone quiet NaN loses (`fminnm`). -/
def minnmWith (env : Env) (a b : BitVec 16) : BitVec 16 × Flags := Spec.fminnm fmt env a b
@[inherit_doc minnmWith] def minnm (a b : BitVec 16) : BitVec 16 := (minnmWith Env.default a b).1
@[inherit_doc minnmWith] def minnmEnv (env : Env) (a b : BitVec 16) (impl : TrapImpl := {}) : Outcome (BitVec 16) :=
  EnvOps.fminnm impl fmt env a b

/-- `maxNum`: a lone quiet NaN loses (`fmaxnm`). -/
def maxnmWith (env : Env) (a b : BitVec 16) : BitVec 16 × Flags := Spec.fmaxnm fmt env a b
@[inherit_doc maxnmWith] def maxnm (a b : BitVec 16) : BitVec 16 := (maxnmWith Env.default a b).1
@[inherit_doc maxnmWith] def maxnmEnv (env : Env) (a b : BitVec 16) (impl : TrapImpl := {}) : Outcome (BitVec 16) :=
  EnvOps.fmaxnm impl fmt env a b

/-- Square root (`fsqrt`). -/
def sqrtWith (env : Env) (a : BitVec 16) : BitVec 16 × Flags := Spec.fsqrt fmt env a
@[inherit_doc sqrtWith] def sqrt (a : BitVec 16) : BitVec 16 := (sqrtWith Env.default a).1
@[inherit_doc sqrtWith] def sqrtEnv (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) : Outcome (BitVec 16) :=
  EnvOps.fsqrt impl fmt env a

/-- `fmadd d0, n, m, a`: `a + n · m`, one rounding. -/
def maddWith (env : Env) (n m a : BitVec 16) : BitVec 16 × Flags := Spec.fmadd fmt env n m a
@[inherit_doc maddWith] def madd (n m a : BitVec 16) : BitVec 16 := (maddWith Env.default n m a).1
@[inherit_doc maddWith] def maddEnv (env : Env) (n m a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 16) := EnvOps.fmadd impl fmt env n m a

/-- `fmsub d0, n, m, a`: `a - n · m`, one rounding. -/
def msubWith (env : Env) (n m a : BitVec 16) : BitVec 16 × Flags := Spec.fmsub fmt env n m a
@[inherit_doc msubWith] def msub (n m a : BitVec 16) : BitVec 16 := (msubWith Env.default n m a).1
@[inherit_doc msubWith] def msubEnv (env : Env) (n m a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 16) := EnvOps.fmsub impl fmt env n m a

/-- `fnmadd d0, n, m, a`: `-a - n · m`, one rounding. -/
def nmaddWith (env : Env) (n m a : BitVec 16) : BitVec 16 × Flags := Spec.fnmadd fmt env n m a
@[inherit_doc nmaddWith] def nmadd (n m a : BitVec 16) : BitVec 16 := (nmaddWith Env.default n m a).1
@[inherit_doc nmaddWith] def nmaddEnv (env : Env) (n m a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 16) := EnvOps.fnmadd impl fmt env n m a

/-- `fnmsub d0, n, m, a`: `-a + n · m`, one rounding. -/
def nmsubWith (env : Env) (n m a : BitVec 16) : BitVec 16 × Flags := Spec.fnmsub fmt env n m a
@[inherit_doc nmsubWith] def nmsub (n m a : BitVec 16) : BitVec 16 := (nmsubWith Env.default n m a).1
@[inherit_doc nmsubWith] def nmsubEnv (env : Env) (n m a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 16) := EnvOps.fnmsub impl fmt env n m a

/-- Negation (`fneg`): the sign bit only, no flags. -/
def neg (a : BitVec 16) : BitVec 16 := Spec.fneg fmt a
/-- Absolute value (`fabs`): the sign bit only, no flags. -/
def abs (a : BitVec 16) : BitVec 16 := Spec.fabs fmt a

/-- `fcmp`: the `NZCV` flags (less `1000`, equal `0110`, greater `0010`,
unordered `0011`); invalid only for a signalling NaN. -/
def cmpWith (env : Env) (a b : BitVec 16) : BitVec 4 × Flags := Spec.fcmp fmt env a b
@[inherit_doc cmpWith] def cmp (a b : BitVec 16) : BitVec 4 := (cmpWith Env.default a b).1
@[inherit_doc cmpWith] def cmpEnv (env : Env) (a b : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 4) := EnvOps.fcmp impl fmt env a b

/-- `fcmpe`: the `NZCV` flags (less `1000`, equal `0110`, greater `0010`,
unordered `0011`); invalid for any NaN. -/
def cmpeWith (env : Env) (a b : BitVec 16) : BitVec 4 × Flags := Spec.fcmpe fmt env a b
@[inherit_doc cmpeWith] def cmpe (a b : BitVec 16) : BitVec 4 := (cmpeWith Env.default a b).1
@[inherit_doc cmpeWith] def cmpeEnv (env : Env) (a b : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 4) := EnvOps.fcmpe impl fmt env a b

/-- IEEE `compareQuietEqual` (the `fcmp` flags), on the unpacked operands. -/
def eqWith (env : Env) (a b : BitVec 16) : Bool × Flags := Spec.eq fmt env a b
@[inherit_doc eqWith] def eq (a b : BitVec 16) : Bool := (eqWith Env.default a b).1

/-- IEEE `compareSignalingLess` (the `fcmpe` flags), on the unpacked operands. -/
def ltWith (env : Env) (a b : BitVec 16) : Bool × Flags := Spec.lt fmt env a b
@[inherit_doc ltWith] def lt (a b : BitVec 16) : Bool := (ltWith Env.default a b).1

/-- IEEE `compareSignalingLessEqual` (the `fcmpe` flags), on the unpacked operands. -/
def leWith (env : Env) (a b : BitVec 16) : Bool × Flags := Spec.le fmt env a b
@[inherit_doc leWith] def le (a b : BitVec 16) : Bool := (leWith Env.default a b).1

/-- IEEE `compareQuietUnordered` (the `fcmp` flags), on the unpacked operands. -/
def unorderedWith (env : Env) (a b : BitVec 16) : Bool × Flags := Spec.unordered fmt env a b
@[inherit_doc unorderedWith] def unordered (a b : BitVec 16) : Bool := (unorderedWith Env.default a b).1

/-- `fcvt s0, h1`: conversion to single precision. -/
def toF32With (env : Env) (a : BitVec 16) : BitVec 32 × Flags := Spec.fcvt env fmt Format.binary32 a
@[inherit_doc toF32With] def toF32 (a : BitVec 16) : BitVec 32 := (toF32With Env.default a).1
@[inherit_doc toF32With] def toF32Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.fcvt impl env fmt Format.binary32 a

/-- `fcvt d0, h1`: conversion to double precision. -/
def toF64With (env : Env) (a : BitVec 16) : BitVec 64 × Flags := Spec.fcvt env fmt Format.binary64 a
@[inherit_doc toF64With] def toF64 (a : BitVec 16) : BitVec 64 := (toF64With Env.default a).1
@[inherit_doc toF64With] def toF64Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.fcvt impl env fmt Format.binary64 a

/-- `scvtf` from `W`. -/
def ofInt32With (env : Env) (x : BitVec 32) : BitVec 16 × Flags := Spec.scvtf fmt env x
@[inherit_doc ofInt32With] def ofInt32 (x : BitVec 32) : BitVec 16 := (ofInt32With Env.default x).1
@[inherit_doc ofInt32With] def ofInt32Env (env : Env) (x : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 16) := EnvOps.scvtf impl fmt env x

/-- `scvtf` from `X`. -/
def ofInt64With (env : Env) (x : BitVec 64) : BitVec 16 × Flags := Spec.scvtf fmt env x
@[inherit_doc ofInt64With] def ofInt64 (x : BitVec 64) : BitVec 16 := (ofInt64With Env.default x).1
@[inherit_doc ofInt64With] def ofInt64Env (env : Env) (x : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 16) := EnvOps.scvtf impl fmt env x

/-- `ucvtf` from `W`. -/
def ofUInt32With (env : Env) (x : BitVec 32) : BitVec 16 × Flags := Spec.ucvtf fmt env x
@[inherit_doc ofUInt32With] def ofUInt32 (x : BitVec 32) : BitVec 16 := (ofUInt32With Env.default x).1
@[inherit_doc ofUInt32With] def ofUInt32Env (env : Env) (x : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 16) := EnvOps.ucvtf impl fmt env x

/-- `ucvtf` from `X`. -/
def ofUInt64With (env : Env) (x : BitVec 64) : BitVec 16 × Flags := Spec.ucvtf fmt env x
@[inherit_doc ofUInt64With] def ofUInt64 (x : BitVec 64) : BitVec 16 := (ofUInt64With Env.default x).1
@[inherit_doc ofUInt64With] def ofUInt64Env (env : Env) (x : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 16) := EnvOps.ucvtf impl fmt env x

/-- `fcvtzs w0, h1` (rounding `.towardZero`, saturating). -/
def cvtzs32With (env : Env) (a : BitVec 16) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .towardZero true 32 a
@[inherit_doc cvtzs32With] def cvtzs32 (a : BitVec 16) : BitVec 32 := (cvtzs32With Env.default a).1
@[inherit_doc cvtzs32With] def cvtzs32Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .towardZero true 32 a

/-- `fcvtzs x0, h1` (rounding `.towardZero`, saturating). -/
def cvtzs64With (env : Env) (a : BitVec 16) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .towardZero true 64 a
@[inherit_doc cvtzs64With] def cvtzs64 (a : BitVec 16) : BitVec 64 := (cvtzs64With Env.default a).1
@[inherit_doc cvtzs64With] def cvtzs64Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .towardZero true 64 a

/-- `fcvtzu w0, h1` (rounding `.towardZero`, saturating). -/
def cvtzu32With (env : Env) (a : BitVec 16) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .towardZero false 32 a
@[inherit_doc cvtzu32With] def cvtzu32 (a : BitVec 16) : BitVec 32 := (cvtzu32With Env.default a).1
@[inherit_doc cvtzu32With] def cvtzu32Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .towardZero false 32 a

/-- `fcvtzu x0, h1` (rounding `.towardZero`, saturating). -/
def cvtzu64With (env : Env) (a : BitVec 16) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .towardZero false 64 a
@[inherit_doc cvtzu64With] def cvtzu64 (a : BitVec 16) : BitVec 64 := (cvtzu64With Env.default a).1
@[inherit_doc cvtzu64With] def cvtzu64Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .towardZero false 64 a

/-- `fcvtns w0, h1` (rounding `.nearestEven`, saturating). -/
def cvtns32With (env : Env) (a : BitVec 16) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .nearestEven true 32 a
@[inherit_doc cvtns32With] def cvtns32 (a : BitVec 16) : BitVec 32 := (cvtns32With Env.default a).1
@[inherit_doc cvtns32With] def cvtns32Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .nearestEven true 32 a

/-- `fcvtns x0, h1` (rounding `.nearestEven`, saturating). -/
def cvtns64With (env : Env) (a : BitVec 16) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .nearestEven true 64 a
@[inherit_doc cvtns64With] def cvtns64 (a : BitVec 16) : BitVec 64 := (cvtns64With Env.default a).1
@[inherit_doc cvtns64With] def cvtns64Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .nearestEven true 64 a

/-- `fcvtnu w0, h1` (rounding `.nearestEven`, saturating). -/
def cvtnu32With (env : Env) (a : BitVec 16) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .nearestEven false 32 a
@[inherit_doc cvtnu32With] def cvtnu32 (a : BitVec 16) : BitVec 32 := (cvtnu32With Env.default a).1
@[inherit_doc cvtnu32With] def cvtnu32Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .nearestEven false 32 a

/-- `fcvtnu x0, h1` (rounding `.nearestEven`, saturating). -/
def cvtnu64With (env : Env) (a : BitVec 16) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .nearestEven false 64 a
@[inherit_doc cvtnu64With] def cvtnu64 (a : BitVec 16) : BitVec 64 := (cvtnu64With Env.default a).1
@[inherit_doc cvtnu64With] def cvtnu64Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .nearestEven false 64 a

/-- `fcvtas w0, h1` (rounding `.nearestAway`, saturating). -/
def cvtas32With (env : Env) (a : BitVec 16) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .nearestAway true 32 a
@[inherit_doc cvtas32With] def cvtas32 (a : BitVec 16) : BitVec 32 := (cvtas32With Env.default a).1
@[inherit_doc cvtas32With] def cvtas32Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .nearestAway true 32 a

/-- `fcvtas x0, h1` (rounding `.nearestAway`, saturating). -/
def cvtas64With (env : Env) (a : BitVec 16) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .nearestAway true 64 a
@[inherit_doc cvtas64With] def cvtas64 (a : BitVec 16) : BitVec 64 := (cvtas64With Env.default a).1
@[inherit_doc cvtas64With] def cvtas64Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .nearestAway true 64 a

/-- `fcvtau w0, h1` (rounding `.nearestAway`, saturating). -/
def cvtau32With (env : Env) (a : BitVec 16) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .nearestAway false 32 a
@[inherit_doc cvtau32With] def cvtau32 (a : BitVec 16) : BitVec 32 := (cvtau32With Env.default a).1
@[inherit_doc cvtau32With] def cvtau32Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .nearestAway false 32 a

/-- `fcvtau x0, h1` (rounding `.nearestAway`, saturating). -/
def cvtau64With (env : Env) (a : BitVec 16) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .nearestAway false 64 a
@[inherit_doc cvtau64With] def cvtau64 (a : BitVec 16) : BitVec 64 := (cvtau64With Env.default a).1
@[inherit_doc cvtau64With] def cvtau64Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .nearestAway false 64 a

/-- `fcvtms w0, h1` (rounding `.down`, saturating). -/
def cvtms32With (env : Env) (a : BitVec 16) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .down true 32 a
@[inherit_doc cvtms32With] def cvtms32 (a : BitVec 16) : BitVec 32 := (cvtms32With Env.default a).1
@[inherit_doc cvtms32With] def cvtms32Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .down true 32 a

/-- `fcvtms x0, h1` (rounding `.down`, saturating). -/
def cvtms64With (env : Env) (a : BitVec 16) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .down true 64 a
@[inherit_doc cvtms64With] def cvtms64 (a : BitVec 16) : BitVec 64 := (cvtms64With Env.default a).1
@[inherit_doc cvtms64With] def cvtms64Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .down true 64 a

/-- `fcvtmu w0, h1` (rounding `.down`, saturating). -/
def cvtmu32With (env : Env) (a : BitVec 16) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .down false 32 a
@[inherit_doc cvtmu32With] def cvtmu32 (a : BitVec 16) : BitVec 32 := (cvtmu32With Env.default a).1
@[inherit_doc cvtmu32With] def cvtmu32Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .down false 32 a

/-- `fcvtmu x0, h1` (rounding `.down`, saturating). -/
def cvtmu64With (env : Env) (a : BitVec 16) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .down false 64 a
@[inherit_doc cvtmu64With] def cvtmu64 (a : BitVec 16) : BitVec 64 := (cvtmu64With Env.default a).1
@[inherit_doc cvtmu64With] def cvtmu64Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .down false 64 a

/-- `fcvtps w0, h1` (rounding `.up`, saturating). -/
def cvtps32With (env : Env) (a : BitVec 16) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .up true 32 a
@[inherit_doc cvtps32With] def cvtps32 (a : BitVec 16) : BitVec 32 := (cvtps32With Env.default a).1
@[inherit_doc cvtps32With] def cvtps32Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .up true 32 a

/-- `fcvtps x0, h1` (rounding `.up`, saturating). -/
def cvtps64With (env : Env) (a : BitVec 16) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .up true 64 a
@[inherit_doc cvtps64With] def cvtps64 (a : BitVec 16) : BitVec 64 := (cvtps64With Env.default a).1
@[inherit_doc cvtps64With] def cvtps64Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .up true 64 a

/-- `fcvtpu w0, h1` (rounding `.up`, saturating). -/
def cvtpu32With (env : Env) (a : BitVec 16) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .up false 32 a
@[inherit_doc cvtpu32With] def cvtpu32 (a : BitVec 16) : BitVec 32 := (cvtpu32With Env.default a).1
@[inherit_doc cvtpu32With] def cvtpu32Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .up false 32 a

/-- `fcvtpu x0, h1` (rounding `.up`, saturating). -/
def cvtpu64With (env : Env) (a : BitVec 16) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .up false 64 a
@[inherit_doc cvtpu64With] def cvtpu64 (a : BitVec 16) : BitVec 64 := (cvtpu64With Env.default a).1
@[inherit_doc cvtpu64With] def cvtpu64Env (env : Env) (a : BitVec 16) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .up false 64 a

end F16

/-! ## single precision (`S` registers) on `BitVec 32` -/
namespace F32

/-- The format. -/
abbrev fmt : Format := Format.binary32

/-- Addition `a + b` (`fadd`). -/
def addWith (env : Env) (a b : BitVec 32) : BitVec 32 × Flags := Spec.fadd fmt env a b
@[inherit_doc addWith] def add (a b : BitVec 32) : BitVec 32 := (addWith Env.default a b).1
@[inherit_doc addWith] def addEnv (env : Env) (a b : BitVec 32) (impl : TrapImpl := {}) : Outcome (BitVec 32) :=
  EnvOps.fadd impl fmt env a b

/-- Subtraction `a - b` (`fsub`). -/
def subWith (env : Env) (a b : BitVec 32) : BitVec 32 × Flags := Spec.fsub fmt env a b
@[inherit_doc subWith] def sub (a b : BitVec 32) : BitVec 32 := (subWith Env.default a b).1
@[inherit_doc subWith] def subEnv (env : Env) (a b : BitVec 32) (impl : TrapImpl := {}) : Outcome (BitVec 32) :=
  EnvOps.fsub impl fmt env a b

/-- Multiplication (`fmul`). -/
def mulWith (env : Env) (a b : BitVec 32) : BitVec 32 × Flags := Spec.fmul fmt env a b
@[inherit_doc mulWith] def mul (a b : BitVec 32) : BitVec 32 := (mulWith Env.default a b).1
@[inherit_doc mulWith] def mulEnv (env : Env) (a b : BitVec 32) (impl : TrapImpl := {}) : Outcome (BitVec 32) :=
  EnvOps.fmul impl fmt env a b

/-- Division `a / b` (`fdiv`). -/
def divWith (env : Env) (a b : BitVec 32) : BitVec 32 × Flags := Spec.fdiv fmt env a b
@[inherit_doc divWith] def div (a b : BitVec 32) : BitVec 32 := (divWith Env.default a b).1
@[inherit_doc divWith] def divEnv (env : Env) (a b : BitVec 32) (impl : TrapImpl := {}) : Outcome (BitVec 32) :=
  EnvOps.fdiv impl fmt env a b

/-- Negated multiplication `-(a · b)` (rounded, then negated) (`fnmul`). -/
def nmulWith (env : Env) (a b : BitVec 32) : BitVec 32 × Flags := Spec.fnmul fmt env a b
@[inherit_doc nmulWith] def nmul (a b : BitVec 32) : BitVec 32 := (nmulWith Env.default a b).1
@[inherit_doc nmulWith] def nmulEnv (env : Env) (a b : BitVec 32) (impl : TrapImpl := {}) : Outcome (BitVec 32) :=
  EnvOps.fnmul impl fmt env a b

/-- Minimum, NaN-propagating, `−0 < +0` (`fmin`). -/
def minWith (env : Env) (a b : BitVec 32) : BitVec 32 × Flags := Spec.fmin fmt env a b
@[inherit_doc minWith] def min (a b : BitVec 32) : BitVec 32 := (minWith Env.default a b).1
@[inherit_doc minWith] def minEnv (env : Env) (a b : BitVec 32) (impl : TrapImpl := {}) : Outcome (BitVec 32) :=
  EnvOps.fmin impl fmt env a b

/-- Maximum, NaN-propagating, `−0 < +0` (`fmax`). -/
def maxWith (env : Env) (a b : BitVec 32) : BitVec 32 × Flags := Spec.fmax fmt env a b
@[inherit_doc maxWith] def max (a b : BitVec 32) : BitVec 32 := (maxWith Env.default a b).1
@[inherit_doc maxWith] def maxEnv (env : Env) (a b : BitVec 32) (impl : TrapImpl := {}) : Outcome (BitVec 32) :=
  EnvOps.fmax impl fmt env a b

/-- `minNum`: a lone quiet NaN loses (`fminnm`). -/
def minnmWith (env : Env) (a b : BitVec 32) : BitVec 32 × Flags := Spec.fminnm fmt env a b
@[inherit_doc minnmWith] def minnm (a b : BitVec 32) : BitVec 32 := (minnmWith Env.default a b).1
@[inherit_doc minnmWith] def minnmEnv (env : Env) (a b : BitVec 32) (impl : TrapImpl := {}) : Outcome (BitVec 32) :=
  EnvOps.fminnm impl fmt env a b

/-- `maxNum`: a lone quiet NaN loses (`fmaxnm`). -/
def maxnmWith (env : Env) (a b : BitVec 32) : BitVec 32 × Flags := Spec.fmaxnm fmt env a b
@[inherit_doc maxnmWith] def maxnm (a b : BitVec 32) : BitVec 32 := (maxnmWith Env.default a b).1
@[inherit_doc maxnmWith] def maxnmEnv (env : Env) (a b : BitVec 32) (impl : TrapImpl := {}) : Outcome (BitVec 32) :=
  EnvOps.fmaxnm impl fmt env a b

/-- Square root (`fsqrt`). -/
def sqrtWith (env : Env) (a : BitVec 32) : BitVec 32 × Flags := Spec.fsqrt fmt env a
@[inherit_doc sqrtWith] def sqrt (a : BitVec 32) : BitVec 32 := (sqrtWith Env.default a).1
@[inherit_doc sqrtWith] def sqrtEnv (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) : Outcome (BitVec 32) :=
  EnvOps.fsqrt impl fmt env a

/-- `fmadd d0, n, m, a`: `a + n · m`, one rounding. -/
def maddWith (env : Env) (n m a : BitVec 32) : BitVec 32 × Flags := Spec.fmadd fmt env n m a
@[inherit_doc maddWith] def madd (n m a : BitVec 32) : BitVec 32 := (maddWith Env.default n m a).1
@[inherit_doc maddWith] def maddEnv (env : Env) (n m a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.fmadd impl fmt env n m a

/-- `fmsub d0, n, m, a`: `a - n · m`, one rounding. -/
def msubWith (env : Env) (n m a : BitVec 32) : BitVec 32 × Flags := Spec.fmsub fmt env n m a
@[inherit_doc msubWith] def msub (n m a : BitVec 32) : BitVec 32 := (msubWith Env.default n m a).1
@[inherit_doc msubWith] def msubEnv (env : Env) (n m a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.fmsub impl fmt env n m a

/-- `fnmadd d0, n, m, a`: `-a - n · m`, one rounding. -/
def nmaddWith (env : Env) (n m a : BitVec 32) : BitVec 32 × Flags := Spec.fnmadd fmt env n m a
@[inherit_doc nmaddWith] def nmadd (n m a : BitVec 32) : BitVec 32 := (nmaddWith Env.default n m a).1
@[inherit_doc nmaddWith] def nmaddEnv (env : Env) (n m a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.fnmadd impl fmt env n m a

/-- `fnmsub d0, n, m, a`: `-a + n · m`, one rounding. -/
def nmsubWith (env : Env) (n m a : BitVec 32) : BitVec 32 × Flags := Spec.fnmsub fmt env n m a
@[inherit_doc nmsubWith] def nmsub (n m a : BitVec 32) : BitVec 32 := (nmsubWith Env.default n m a).1
@[inherit_doc nmsubWith] def nmsubEnv (env : Env) (n m a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.fnmsub impl fmt env n m a

/-- Negation (`fneg`): the sign bit only, no flags. -/
def neg (a : BitVec 32) : BitVec 32 := Spec.fneg fmt a
/-- Absolute value (`fabs`): the sign bit only, no flags. -/
def abs (a : BitVec 32) : BitVec 32 := Spec.fabs fmt a

/-- `fcmp`: the `NZCV` flags (less `1000`, equal `0110`, greater `0010`,
unordered `0011`); invalid only for a signalling NaN. -/
def cmpWith (env : Env) (a b : BitVec 32) : BitVec 4 × Flags := Spec.fcmp fmt env a b
@[inherit_doc cmpWith] def cmp (a b : BitVec 32) : BitVec 4 := (cmpWith Env.default a b).1
@[inherit_doc cmpWith] def cmpEnv (env : Env) (a b : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 4) := EnvOps.fcmp impl fmt env a b

/-- `fcmpe`: the `NZCV` flags (less `1000`, equal `0110`, greater `0010`,
unordered `0011`); invalid for any NaN. -/
def cmpeWith (env : Env) (a b : BitVec 32) : BitVec 4 × Flags := Spec.fcmpe fmt env a b
@[inherit_doc cmpeWith] def cmpe (a b : BitVec 32) : BitVec 4 := (cmpeWith Env.default a b).1
@[inherit_doc cmpeWith] def cmpeEnv (env : Env) (a b : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 4) := EnvOps.fcmpe impl fmt env a b

/-- IEEE `compareQuietEqual` (the `fcmp` flags), on the unpacked operands. -/
def eqWith (env : Env) (a b : BitVec 32) : Bool × Flags := Spec.eq fmt env a b
@[inherit_doc eqWith] def eq (a b : BitVec 32) : Bool := (eqWith Env.default a b).1

/-- IEEE `compareSignalingLess` (the `fcmpe` flags), on the unpacked operands. -/
def ltWith (env : Env) (a b : BitVec 32) : Bool × Flags := Spec.lt fmt env a b
@[inherit_doc ltWith] def lt (a b : BitVec 32) : Bool := (ltWith Env.default a b).1

/-- IEEE `compareSignalingLessEqual` (the `fcmpe` flags), on the unpacked operands. -/
def leWith (env : Env) (a b : BitVec 32) : Bool × Flags := Spec.le fmt env a b
@[inherit_doc leWith] def le (a b : BitVec 32) : Bool := (leWith Env.default a b).1

/-- IEEE `compareQuietUnordered` (the `fcmp` flags), on the unpacked operands. -/
def unorderedWith (env : Env) (a b : BitVec 32) : Bool × Flags := Spec.unordered fmt env a b
@[inherit_doc unorderedWith] def unordered (a b : BitVec 32) : Bool := (unorderedWith Env.default a b).1

/-- `fcvt h0, s1`: conversion to half precision. -/
def toF16With (env : Env) (a : BitVec 32) : BitVec 16 × Flags := Spec.fcvt env fmt Format.binary16 a
@[inherit_doc toF16With] def toF16 (a : BitVec 32) : BitVec 16 := (toF16With Env.default a).1
@[inherit_doc toF16With] def toF16Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 16) := EnvOps.fcvt impl env fmt Format.binary16 a

/-- `fcvt d0, s1`: conversion to double precision. -/
def toF64With (env : Env) (a : BitVec 32) : BitVec 64 × Flags := Spec.fcvt env fmt Format.binary64 a
@[inherit_doc toF64With] def toF64 (a : BitVec 32) : BitVec 64 := (toF64With Env.default a).1
@[inherit_doc toF64With] def toF64Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.fcvt impl env fmt Format.binary64 a

/-- `bfcvt h0, s1`: conversion to bfloat16. -/
def toBF16With (env : Env) (a : BitVec 32) : BitVec 16 × Flags := Spec.bfcvt env a
@[inherit_doc toBF16With] def toBF16 (a : BitVec 32) : BitVec 16 := (toBF16With Env.default a).1
@[inherit_doc toBF16With] def toBF16Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 16) := EnvOps.bfcvt impl env a

/-- `scvtf` from `W`. -/
def ofInt32With (env : Env) (x : BitVec 32) : BitVec 32 × Flags := Spec.scvtf fmt env x
@[inherit_doc ofInt32With] def ofInt32 (x : BitVec 32) : BitVec 32 := (ofInt32With Env.default x).1
@[inherit_doc ofInt32With] def ofInt32Env (env : Env) (x : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.scvtf impl fmt env x

/-- `scvtf` from `X`. -/
def ofInt64With (env : Env) (x : BitVec 64) : BitVec 32 × Flags := Spec.scvtf fmt env x
@[inherit_doc ofInt64With] def ofInt64 (x : BitVec 64) : BitVec 32 := (ofInt64With Env.default x).1
@[inherit_doc ofInt64With] def ofInt64Env (env : Env) (x : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.scvtf impl fmt env x

/-- `ucvtf` from `W`. -/
def ofUInt32With (env : Env) (x : BitVec 32) : BitVec 32 × Flags := Spec.ucvtf fmt env x
@[inherit_doc ofUInt32With] def ofUInt32 (x : BitVec 32) : BitVec 32 := (ofUInt32With Env.default x).1
@[inherit_doc ofUInt32With] def ofUInt32Env (env : Env) (x : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.ucvtf impl fmt env x

/-- `ucvtf` from `X`. -/
def ofUInt64With (env : Env) (x : BitVec 64) : BitVec 32 × Flags := Spec.ucvtf fmt env x
@[inherit_doc ofUInt64With] def ofUInt64 (x : BitVec 64) : BitVec 32 := (ofUInt64With Env.default x).1
@[inherit_doc ofUInt64With] def ofUInt64Env (env : Env) (x : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.ucvtf impl fmt env x

/-- A signed 128-bit integer (C `__int128`) to float, rounded in the FPCR's
mode.  No A64 instruction converts a 128-bit integer; this is `scvtf`'s
`FixedToFP` rounding (Arm ARM `FPRound`) applied to the 128-bit value. -/
def ofInt128With (env : Env) (x : BitVec 128) : BitVec 32 × Flags := Spec.scvtf fmt env x
@[inherit_doc ofInt128With] def ofInt128 (x : BitVec 128) : BitVec 32 := (ofInt128With Env.default x).1

/-- An unsigned 128-bit integer (C `unsigned __int128`) to float, as `ucvtf`
on a 128-bit value (see `ofInt128With`). -/
def ofUInt128With (env : Env) (x : BitVec 128) : BitVec 32 × Flags := Spec.ucvtf fmt env x
@[inherit_doc ofUInt128With] def ofUInt128 (x : BitVec 128) : BitVec 32 := (ofUInt128With Env.default x).1

/-- `fcvtzs w0, s1` (rounding `.towardZero`, saturating). -/
def cvtzs32With (env : Env) (a : BitVec 32) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .towardZero true 32 a
@[inherit_doc cvtzs32With] def cvtzs32 (a : BitVec 32) : BitVec 32 := (cvtzs32With Env.default a).1
@[inherit_doc cvtzs32With] def cvtzs32Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .towardZero true 32 a

/-- `fcvtzs x0, s1` (rounding `.towardZero`, saturating). -/
def cvtzs64With (env : Env) (a : BitVec 32) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .towardZero true 64 a
@[inherit_doc cvtzs64With] def cvtzs64 (a : BitVec 32) : BitVec 64 := (cvtzs64With Env.default a).1
@[inherit_doc cvtzs64With] def cvtzs64Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .towardZero true 64 a

/-- `fcvtzu w0, s1` (rounding `.towardZero`, saturating). -/
def cvtzu32With (env : Env) (a : BitVec 32) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .towardZero false 32 a
@[inherit_doc cvtzu32With] def cvtzu32 (a : BitVec 32) : BitVec 32 := (cvtzu32With Env.default a).1
@[inherit_doc cvtzu32With] def cvtzu32Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .towardZero false 32 a

/-- `fcvtzu x0, s1` (rounding `.towardZero`, saturating). -/
def cvtzu64With (env : Env) (a : BitVec 32) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .towardZero false 64 a
@[inherit_doc cvtzu64With] def cvtzu64 (a : BitVec 32) : BitVec 64 := (cvtzu64With Env.default a).1
@[inherit_doc cvtzu64With] def cvtzu64Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .towardZero false 64 a

/-- `fcvtns w0, s1` (rounding `.nearestEven`, saturating). -/
def cvtns32With (env : Env) (a : BitVec 32) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .nearestEven true 32 a
@[inherit_doc cvtns32With] def cvtns32 (a : BitVec 32) : BitVec 32 := (cvtns32With Env.default a).1
@[inherit_doc cvtns32With] def cvtns32Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .nearestEven true 32 a

/-- `fcvtns x0, s1` (rounding `.nearestEven`, saturating). -/
def cvtns64With (env : Env) (a : BitVec 32) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .nearestEven true 64 a
@[inherit_doc cvtns64With] def cvtns64 (a : BitVec 32) : BitVec 64 := (cvtns64With Env.default a).1
@[inherit_doc cvtns64With] def cvtns64Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .nearestEven true 64 a

/-- `fcvtnu w0, s1` (rounding `.nearestEven`, saturating). -/
def cvtnu32With (env : Env) (a : BitVec 32) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .nearestEven false 32 a
@[inherit_doc cvtnu32With] def cvtnu32 (a : BitVec 32) : BitVec 32 := (cvtnu32With Env.default a).1
@[inherit_doc cvtnu32With] def cvtnu32Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .nearestEven false 32 a

/-- `fcvtnu x0, s1` (rounding `.nearestEven`, saturating). -/
def cvtnu64With (env : Env) (a : BitVec 32) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .nearestEven false 64 a
@[inherit_doc cvtnu64With] def cvtnu64 (a : BitVec 32) : BitVec 64 := (cvtnu64With Env.default a).1
@[inherit_doc cvtnu64With] def cvtnu64Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .nearestEven false 64 a

/-- `fcvtas w0, s1` (rounding `.nearestAway`, saturating). -/
def cvtas32With (env : Env) (a : BitVec 32) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .nearestAway true 32 a
@[inherit_doc cvtas32With] def cvtas32 (a : BitVec 32) : BitVec 32 := (cvtas32With Env.default a).1
@[inherit_doc cvtas32With] def cvtas32Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .nearestAway true 32 a

/-- `fcvtas x0, s1` (rounding `.nearestAway`, saturating). -/
def cvtas64With (env : Env) (a : BitVec 32) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .nearestAway true 64 a
@[inherit_doc cvtas64With] def cvtas64 (a : BitVec 32) : BitVec 64 := (cvtas64With Env.default a).1
@[inherit_doc cvtas64With] def cvtas64Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .nearestAway true 64 a

/-- `fcvtau w0, s1` (rounding `.nearestAway`, saturating). -/
def cvtau32With (env : Env) (a : BitVec 32) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .nearestAway false 32 a
@[inherit_doc cvtau32With] def cvtau32 (a : BitVec 32) : BitVec 32 := (cvtau32With Env.default a).1
@[inherit_doc cvtau32With] def cvtau32Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .nearestAway false 32 a

/-- `fcvtau x0, s1` (rounding `.nearestAway`, saturating). -/
def cvtau64With (env : Env) (a : BitVec 32) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .nearestAway false 64 a
@[inherit_doc cvtau64With] def cvtau64 (a : BitVec 32) : BitVec 64 := (cvtau64With Env.default a).1
@[inherit_doc cvtau64With] def cvtau64Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .nearestAway false 64 a

/-- `fcvtms w0, s1` (rounding `.down`, saturating). -/
def cvtms32With (env : Env) (a : BitVec 32) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .down true 32 a
@[inherit_doc cvtms32With] def cvtms32 (a : BitVec 32) : BitVec 32 := (cvtms32With Env.default a).1
@[inherit_doc cvtms32With] def cvtms32Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .down true 32 a

/-- `fcvtms x0, s1` (rounding `.down`, saturating). -/
def cvtms64With (env : Env) (a : BitVec 32) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .down true 64 a
@[inherit_doc cvtms64With] def cvtms64 (a : BitVec 32) : BitVec 64 := (cvtms64With Env.default a).1
@[inherit_doc cvtms64With] def cvtms64Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .down true 64 a

/-- `fcvtmu w0, s1` (rounding `.down`, saturating). -/
def cvtmu32With (env : Env) (a : BitVec 32) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .down false 32 a
@[inherit_doc cvtmu32With] def cvtmu32 (a : BitVec 32) : BitVec 32 := (cvtmu32With Env.default a).1
@[inherit_doc cvtmu32With] def cvtmu32Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .down false 32 a

/-- `fcvtmu x0, s1` (rounding `.down`, saturating). -/
def cvtmu64With (env : Env) (a : BitVec 32) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .down false 64 a
@[inherit_doc cvtmu64With] def cvtmu64 (a : BitVec 32) : BitVec 64 := (cvtmu64With Env.default a).1
@[inherit_doc cvtmu64With] def cvtmu64Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .down false 64 a

/-- `fcvtps w0, s1` (rounding `.up`, saturating). -/
def cvtps32With (env : Env) (a : BitVec 32) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .up true 32 a
@[inherit_doc cvtps32With] def cvtps32 (a : BitVec 32) : BitVec 32 := (cvtps32With Env.default a).1
@[inherit_doc cvtps32With] def cvtps32Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .up true 32 a

/-- `fcvtps x0, s1` (rounding `.up`, saturating). -/
def cvtps64With (env : Env) (a : BitVec 32) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .up true 64 a
@[inherit_doc cvtps64With] def cvtps64 (a : BitVec 32) : BitVec 64 := (cvtps64With Env.default a).1
@[inherit_doc cvtps64With] def cvtps64Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .up true 64 a

/-- `fcvtpu w0, s1` (rounding `.up`, saturating). -/
def cvtpu32With (env : Env) (a : BitVec 32) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .up false 32 a
@[inherit_doc cvtpu32With] def cvtpu32 (a : BitVec 32) : BitVec 32 := (cvtpu32With Env.default a).1
@[inherit_doc cvtpu32With] def cvtpu32Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .up false 32 a

/-- `fcvtpu x0, s1` (rounding `.up`, saturating). -/
def cvtpu64With (env : Env) (a : BitVec 32) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .up false 64 a
@[inherit_doc cvtpu64With] def cvtpu64 (a : BitVec 32) : BitVec 64 := (cvtpu64With Env.default a).1
@[inherit_doc cvtpu64With] def cvtpu64Env (env : Env) (a : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .up false 64 a

end F32

/-! ## double precision (`D` registers) on `BitVec 64` -/
namespace F64

/-- The format. -/
abbrev fmt : Format := Format.binary64

/-- Addition `a + b` (`fadd`). -/
def addWith (env : Env) (a b : BitVec 64) : BitVec 64 × Flags := Spec.fadd fmt env a b
@[inherit_doc addWith] def add (a b : BitVec 64) : BitVec 64 := (addWith Env.default a b).1
@[inherit_doc addWith] def addEnv (env : Env) (a b : BitVec 64) (impl : TrapImpl := {}) : Outcome (BitVec 64) :=
  EnvOps.fadd impl fmt env a b

/-- Subtraction `a - b` (`fsub`). -/
def subWith (env : Env) (a b : BitVec 64) : BitVec 64 × Flags := Spec.fsub fmt env a b
@[inherit_doc subWith] def sub (a b : BitVec 64) : BitVec 64 := (subWith Env.default a b).1
@[inherit_doc subWith] def subEnv (env : Env) (a b : BitVec 64) (impl : TrapImpl := {}) : Outcome (BitVec 64) :=
  EnvOps.fsub impl fmt env a b

/-- Multiplication (`fmul`). -/
def mulWith (env : Env) (a b : BitVec 64) : BitVec 64 × Flags := Spec.fmul fmt env a b
@[inherit_doc mulWith] def mul (a b : BitVec 64) : BitVec 64 := (mulWith Env.default a b).1
@[inherit_doc mulWith] def mulEnv (env : Env) (a b : BitVec 64) (impl : TrapImpl := {}) : Outcome (BitVec 64) :=
  EnvOps.fmul impl fmt env a b

/-- Division `a / b` (`fdiv`). -/
def divWith (env : Env) (a b : BitVec 64) : BitVec 64 × Flags := Spec.fdiv fmt env a b
@[inherit_doc divWith] def div (a b : BitVec 64) : BitVec 64 := (divWith Env.default a b).1
@[inherit_doc divWith] def divEnv (env : Env) (a b : BitVec 64) (impl : TrapImpl := {}) : Outcome (BitVec 64) :=
  EnvOps.fdiv impl fmt env a b

/-- Negated multiplication `-(a · b)` (rounded, then negated) (`fnmul`). -/
def nmulWith (env : Env) (a b : BitVec 64) : BitVec 64 × Flags := Spec.fnmul fmt env a b
@[inherit_doc nmulWith] def nmul (a b : BitVec 64) : BitVec 64 := (nmulWith Env.default a b).1
@[inherit_doc nmulWith] def nmulEnv (env : Env) (a b : BitVec 64) (impl : TrapImpl := {}) : Outcome (BitVec 64) :=
  EnvOps.fnmul impl fmt env a b

/-- Minimum, NaN-propagating, `−0 < +0` (`fmin`). -/
def minWith (env : Env) (a b : BitVec 64) : BitVec 64 × Flags := Spec.fmin fmt env a b
@[inherit_doc minWith] def min (a b : BitVec 64) : BitVec 64 := (minWith Env.default a b).1
@[inherit_doc minWith] def minEnv (env : Env) (a b : BitVec 64) (impl : TrapImpl := {}) : Outcome (BitVec 64) :=
  EnvOps.fmin impl fmt env a b

/-- Maximum, NaN-propagating, `−0 < +0` (`fmax`). -/
def maxWith (env : Env) (a b : BitVec 64) : BitVec 64 × Flags := Spec.fmax fmt env a b
@[inherit_doc maxWith] def max (a b : BitVec 64) : BitVec 64 := (maxWith Env.default a b).1
@[inherit_doc maxWith] def maxEnv (env : Env) (a b : BitVec 64) (impl : TrapImpl := {}) : Outcome (BitVec 64) :=
  EnvOps.fmax impl fmt env a b

/-- `minNum`: a lone quiet NaN loses (`fminnm`). -/
def minnmWith (env : Env) (a b : BitVec 64) : BitVec 64 × Flags := Spec.fminnm fmt env a b
@[inherit_doc minnmWith] def minnm (a b : BitVec 64) : BitVec 64 := (minnmWith Env.default a b).1
@[inherit_doc minnmWith] def minnmEnv (env : Env) (a b : BitVec 64) (impl : TrapImpl := {}) : Outcome (BitVec 64) :=
  EnvOps.fminnm impl fmt env a b

/-- `maxNum`: a lone quiet NaN loses (`fmaxnm`). -/
def maxnmWith (env : Env) (a b : BitVec 64) : BitVec 64 × Flags := Spec.fmaxnm fmt env a b
@[inherit_doc maxnmWith] def maxnm (a b : BitVec 64) : BitVec 64 := (maxnmWith Env.default a b).1
@[inherit_doc maxnmWith] def maxnmEnv (env : Env) (a b : BitVec 64) (impl : TrapImpl := {}) : Outcome (BitVec 64) :=
  EnvOps.fmaxnm impl fmt env a b

/-- Square root (`fsqrt`). -/
def sqrtWith (env : Env) (a : BitVec 64) : BitVec 64 × Flags := Spec.fsqrt fmt env a
@[inherit_doc sqrtWith] def sqrt (a : BitVec 64) : BitVec 64 := (sqrtWith Env.default a).1
@[inherit_doc sqrtWith] def sqrtEnv (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) : Outcome (BitVec 64) :=
  EnvOps.fsqrt impl fmt env a

/-- `fmadd d0, n, m, a`: `a + n · m`, one rounding. -/
def maddWith (env : Env) (n m a : BitVec 64) : BitVec 64 × Flags := Spec.fmadd fmt env n m a
@[inherit_doc maddWith] def madd (n m a : BitVec 64) : BitVec 64 := (maddWith Env.default n m a).1
@[inherit_doc maddWith] def maddEnv (env : Env) (n m a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.fmadd impl fmt env n m a

/-- `fmsub d0, n, m, a`: `a - n · m`, one rounding. -/
def msubWith (env : Env) (n m a : BitVec 64) : BitVec 64 × Flags := Spec.fmsub fmt env n m a
@[inherit_doc msubWith] def msub (n m a : BitVec 64) : BitVec 64 := (msubWith Env.default n m a).1
@[inherit_doc msubWith] def msubEnv (env : Env) (n m a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.fmsub impl fmt env n m a

/-- `fnmadd d0, n, m, a`: `-a - n · m`, one rounding. -/
def nmaddWith (env : Env) (n m a : BitVec 64) : BitVec 64 × Flags := Spec.fnmadd fmt env n m a
@[inherit_doc nmaddWith] def nmadd (n m a : BitVec 64) : BitVec 64 := (nmaddWith Env.default n m a).1
@[inherit_doc nmaddWith] def nmaddEnv (env : Env) (n m a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.fnmadd impl fmt env n m a

/-- `fnmsub d0, n, m, a`: `-a + n · m`, one rounding. -/
def nmsubWith (env : Env) (n m a : BitVec 64) : BitVec 64 × Flags := Spec.fnmsub fmt env n m a
@[inherit_doc nmsubWith] def nmsub (n m a : BitVec 64) : BitVec 64 := (nmsubWith Env.default n m a).1
@[inherit_doc nmsubWith] def nmsubEnv (env : Env) (n m a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.fnmsub impl fmt env n m a

/-- Negation (`fneg`): the sign bit only, no flags. -/
def neg (a : BitVec 64) : BitVec 64 := Spec.fneg fmt a
/-- Absolute value (`fabs`): the sign bit only, no flags. -/
def abs (a : BitVec 64) : BitVec 64 := Spec.fabs fmt a

/-- `fcmp`: the `NZCV` flags (less `1000`, equal `0110`, greater `0010`,
unordered `0011`); invalid only for a signalling NaN. -/
def cmpWith (env : Env) (a b : BitVec 64) : BitVec 4 × Flags := Spec.fcmp fmt env a b
@[inherit_doc cmpWith] def cmp (a b : BitVec 64) : BitVec 4 := (cmpWith Env.default a b).1
@[inherit_doc cmpWith] def cmpEnv (env : Env) (a b : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 4) := EnvOps.fcmp impl fmt env a b

/-- `fcmpe`: the `NZCV` flags (less `1000`, equal `0110`, greater `0010`,
unordered `0011`); invalid for any NaN. -/
def cmpeWith (env : Env) (a b : BitVec 64) : BitVec 4 × Flags := Spec.fcmpe fmt env a b
@[inherit_doc cmpeWith] def cmpe (a b : BitVec 64) : BitVec 4 := (cmpeWith Env.default a b).1
@[inherit_doc cmpeWith] def cmpeEnv (env : Env) (a b : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 4) := EnvOps.fcmpe impl fmt env a b

/-- IEEE `compareQuietEqual` (the `fcmp` flags), on the unpacked operands. -/
def eqWith (env : Env) (a b : BitVec 64) : Bool × Flags := Spec.eq fmt env a b
@[inherit_doc eqWith] def eq (a b : BitVec 64) : Bool := (eqWith Env.default a b).1

/-- IEEE `compareSignalingLess` (the `fcmpe` flags), on the unpacked operands. -/
def ltWith (env : Env) (a b : BitVec 64) : Bool × Flags := Spec.lt fmt env a b
@[inherit_doc ltWith] def lt (a b : BitVec 64) : Bool := (ltWith Env.default a b).1

/-- IEEE `compareSignalingLessEqual` (the `fcmpe` flags), on the unpacked operands. -/
def leWith (env : Env) (a b : BitVec 64) : Bool × Flags := Spec.le fmt env a b
@[inherit_doc leWith] def le (a b : BitVec 64) : Bool := (leWith Env.default a b).1

/-- IEEE `compareQuietUnordered` (the `fcmp` flags), on the unpacked operands. -/
def unorderedWith (env : Env) (a b : BitVec 64) : Bool × Flags := Spec.unordered fmt env a b
@[inherit_doc unorderedWith] def unordered (a b : BitVec 64) : Bool := (unorderedWith Env.default a b).1

/-- `fcvt h0, d1`: conversion to half precision. -/
def toF16With (env : Env) (a : BitVec 64) : BitVec 16 × Flags := Spec.fcvt env fmt Format.binary16 a
@[inherit_doc toF16With] def toF16 (a : BitVec 64) : BitVec 16 := (toF16With Env.default a).1
@[inherit_doc toF16With] def toF16Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 16) := EnvOps.fcvt impl env fmt Format.binary16 a

/-- `fcvt s0, d1`: conversion to single precision. -/
def toF32With (env : Env) (a : BitVec 64) : BitVec 32 × Flags := Spec.fcvt env fmt Format.binary32 a
@[inherit_doc toF32With] def toF32 (a : BitVec 64) : BitVec 32 := (toF32With Env.default a).1
@[inherit_doc toF32With] def toF32Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.fcvt impl env fmt Format.binary32 a

/-- `scvtf` from `W`. -/
def ofInt32With (env : Env) (x : BitVec 32) : BitVec 64 × Flags := Spec.scvtf fmt env x
@[inherit_doc ofInt32With] def ofInt32 (x : BitVec 32) : BitVec 64 := (ofInt32With Env.default x).1
@[inherit_doc ofInt32With] def ofInt32Env (env : Env) (x : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.scvtf impl fmt env x

/-- `scvtf` from `X`. -/
def ofInt64With (env : Env) (x : BitVec 64) : BitVec 64 × Flags := Spec.scvtf fmt env x
@[inherit_doc ofInt64With] def ofInt64 (x : BitVec 64) : BitVec 64 := (ofInt64With Env.default x).1
@[inherit_doc ofInt64With] def ofInt64Env (env : Env) (x : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.scvtf impl fmt env x

/-- `ucvtf` from `W`. -/
def ofUInt32With (env : Env) (x : BitVec 32) : BitVec 64 × Flags := Spec.ucvtf fmt env x
@[inherit_doc ofUInt32With] def ofUInt32 (x : BitVec 32) : BitVec 64 := (ofUInt32With Env.default x).1
@[inherit_doc ofUInt32With] def ofUInt32Env (env : Env) (x : BitVec 32) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.ucvtf impl fmt env x

/-- `ucvtf` from `X`. -/
def ofUInt64With (env : Env) (x : BitVec 64) : BitVec 64 × Flags := Spec.ucvtf fmt env x
@[inherit_doc ofUInt64With] def ofUInt64 (x : BitVec 64) : BitVec 64 := (ofUInt64With Env.default x).1
@[inherit_doc ofUInt64With] def ofUInt64Env (env : Env) (x : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.ucvtf impl fmt env x

/-- A signed 128-bit integer (C `__int128`) to double, rounded in the FPCR's
mode.  No A64 instruction converts a 128-bit integer; this is `scvtf`'s
`FixedToFP` rounding (Arm ARM `FPRound`) applied to the 128-bit value. -/
def ofInt128With (env : Env) (x : BitVec 128) : BitVec 64 × Flags := Spec.scvtf fmt env x
@[inherit_doc ofInt128With] def ofInt128 (x : BitVec 128) : BitVec 64 := (ofInt128With Env.default x).1

/-- An unsigned 128-bit integer (C `unsigned __int128`) to double, as `ucvtf`
on a 128-bit value (see `ofInt128With`). -/
def ofUInt128With (env : Env) (x : BitVec 128) : BitVec 64 × Flags := Spec.ucvtf fmt env x
@[inherit_doc ofUInt128With] def ofUInt128 (x : BitVec 128) : BitVec 64 := (ofUInt128With Env.default x).1

/-- `fcvtzs w0, d1` (rounding `.towardZero`, saturating). -/
def cvtzs32With (env : Env) (a : BitVec 64) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .towardZero true 32 a
@[inherit_doc cvtzs32With] def cvtzs32 (a : BitVec 64) : BitVec 32 := (cvtzs32With Env.default a).1
@[inherit_doc cvtzs32With] def cvtzs32Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .towardZero true 32 a

/-- `fcvtzs x0, d1` (rounding `.towardZero`, saturating). -/
def cvtzs64With (env : Env) (a : BitVec 64) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .towardZero true 64 a
@[inherit_doc cvtzs64With] def cvtzs64 (a : BitVec 64) : BitVec 64 := (cvtzs64With Env.default a).1
@[inherit_doc cvtzs64With] def cvtzs64Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .towardZero true 64 a

/-- `fcvtzu w0, d1` (rounding `.towardZero`, saturating). -/
def cvtzu32With (env : Env) (a : BitVec 64) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .towardZero false 32 a
@[inherit_doc cvtzu32With] def cvtzu32 (a : BitVec 64) : BitVec 32 := (cvtzu32With Env.default a).1
@[inherit_doc cvtzu32With] def cvtzu32Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .towardZero false 32 a

/-- `fcvtzu x0, d1` (rounding `.towardZero`, saturating). -/
def cvtzu64With (env : Env) (a : BitVec 64) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .towardZero false 64 a
@[inherit_doc cvtzu64With] def cvtzu64 (a : BitVec 64) : BitVec 64 := (cvtzu64With Env.default a).1
@[inherit_doc cvtzu64With] def cvtzu64Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .towardZero false 64 a

/-- `fcvtns w0, d1` (rounding `.nearestEven`, saturating). -/
def cvtns32With (env : Env) (a : BitVec 64) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .nearestEven true 32 a
@[inherit_doc cvtns32With] def cvtns32 (a : BitVec 64) : BitVec 32 := (cvtns32With Env.default a).1
@[inherit_doc cvtns32With] def cvtns32Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .nearestEven true 32 a

/-- `fcvtns x0, d1` (rounding `.nearestEven`, saturating). -/
def cvtns64With (env : Env) (a : BitVec 64) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .nearestEven true 64 a
@[inherit_doc cvtns64With] def cvtns64 (a : BitVec 64) : BitVec 64 := (cvtns64With Env.default a).1
@[inherit_doc cvtns64With] def cvtns64Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .nearestEven true 64 a

/-- `fcvtnu w0, d1` (rounding `.nearestEven`, saturating). -/
def cvtnu32With (env : Env) (a : BitVec 64) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .nearestEven false 32 a
@[inherit_doc cvtnu32With] def cvtnu32 (a : BitVec 64) : BitVec 32 := (cvtnu32With Env.default a).1
@[inherit_doc cvtnu32With] def cvtnu32Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .nearestEven false 32 a

/-- `fcvtnu x0, d1` (rounding `.nearestEven`, saturating). -/
def cvtnu64With (env : Env) (a : BitVec 64) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .nearestEven false 64 a
@[inherit_doc cvtnu64With] def cvtnu64 (a : BitVec 64) : BitVec 64 := (cvtnu64With Env.default a).1
@[inherit_doc cvtnu64With] def cvtnu64Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .nearestEven false 64 a

/-- `fcvtas w0, d1` (rounding `.nearestAway`, saturating). -/
def cvtas32With (env : Env) (a : BitVec 64) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .nearestAway true 32 a
@[inherit_doc cvtas32With] def cvtas32 (a : BitVec 64) : BitVec 32 := (cvtas32With Env.default a).1
@[inherit_doc cvtas32With] def cvtas32Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .nearestAway true 32 a

/-- `fcvtas x0, d1` (rounding `.nearestAway`, saturating). -/
def cvtas64With (env : Env) (a : BitVec 64) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .nearestAway true 64 a
@[inherit_doc cvtas64With] def cvtas64 (a : BitVec 64) : BitVec 64 := (cvtas64With Env.default a).1
@[inherit_doc cvtas64With] def cvtas64Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .nearestAway true 64 a

/-- `fcvtau w0, d1` (rounding `.nearestAway`, saturating). -/
def cvtau32With (env : Env) (a : BitVec 64) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .nearestAway false 32 a
@[inherit_doc cvtau32With] def cvtau32 (a : BitVec 64) : BitVec 32 := (cvtau32With Env.default a).1
@[inherit_doc cvtau32With] def cvtau32Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .nearestAway false 32 a

/-- `fcvtau x0, d1` (rounding `.nearestAway`, saturating). -/
def cvtau64With (env : Env) (a : BitVec 64) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .nearestAway false 64 a
@[inherit_doc cvtau64With] def cvtau64 (a : BitVec 64) : BitVec 64 := (cvtau64With Env.default a).1
@[inherit_doc cvtau64With] def cvtau64Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .nearestAway false 64 a

/-- `fcvtms w0, d1` (rounding `.down`, saturating). -/
def cvtms32With (env : Env) (a : BitVec 64) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .down true 32 a
@[inherit_doc cvtms32With] def cvtms32 (a : BitVec 64) : BitVec 32 := (cvtms32With Env.default a).1
@[inherit_doc cvtms32With] def cvtms32Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .down true 32 a

/-- `fcvtms x0, d1` (rounding `.down`, saturating). -/
def cvtms64With (env : Env) (a : BitVec 64) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .down true 64 a
@[inherit_doc cvtms64With] def cvtms64 (a : BitVec 64) : BitVec 64 := (cvtms64With Env.default a).1
@[inherit_doc cvtms64With] def cvtms64Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .down true 64 a

/-- `fcvtmu w0, d1` (rounding `.down`, saturating). -/
def cvtmu32With (env : Env) (a : BitVec 64) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .down false 32 a
@[inherit_doc cvtmu32With] def cvtmu32 (a : BitVec 64) : BitVec 32 := (cvtmu32With Env.default a).1
@[inherit_doc cvtmu32With] def cvtmu32Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .down false 32 a

/-- `fcvtmu x0, d1` (rounding `.down`, saturating). -/
def cvtmu64With (env : Env) (a : BitVec 64) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .down false 64 a
@[inherit_doc cvtmu64With] def cvtmu64 (a : BitVec 64) : BitVec 64 := (cvtmu64With Env.default a).1
@[inherit_doc cvtmu64With] def cvtmu64Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .down false 64 a

/-- `fcvtps w0, d1` (rounding `.up`, saturating). -/
def cvtps32With (env : Env) (a : BitVec 64) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .up true 32 a
@[inherit_doc cvtps32With] def cvtps32 (a : BitVec 64) : BitVec 32 := (cvtps32With Env.default a).1
@[inherit_doc cvtps32With] def cvtps32Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .up true 32 a

/-- `fcvtps x0, d1` (rounding `.up`, saturating). -/
def cvtps64With (env : Env) (a : BitVec 64) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .up true 64 a
@[inherit_doc cvtps64With] def cvtps64 (a : BitVec 64) : BitVec 64 := (cvtps64With Env.default a).1
@[inherit_doc cvtps64With] def cvtps64Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .up true 64 a

/-- `fcvtpu w0, d1` (rounding `.up`, saturating). -/
def cvtpu32With (env : Env) (a : BitVec 64) : BitVec 32 × Flags :=
  Spec.toFixed fmt env .up false 32 a
@[inherit_doc cvtpu32With] def cvtpu32 (a : BitVec 64) : BitVec 32 := (cvtpu32With Env.default a).1
@[inherit_doc cvtpu32With] def cvtpu32Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 32) := EnvOps.toFixed impl fmt env .up false 32 a

/-- `fcvtpu x0, d1` (rounding `.up`, saturating). -/
def cvtpu64With (env : Env) (a : BitVec 64) : BitVec 64 × Flags :=
  Spec.toFixed fmt env .up false 64 a
@[inherit_doc cvtpu64With] def cvtpu64 (a : BitVec 64) : BitVec 64 := (cvtpu64With Env.default a).1
@[inherit_doc cvtpu64With] def cvtpu64Env (env : Env) (a : BitVec 64) (impl : TrapImpl := {}) :
    Outcome (BitVec 64) := EnvOps.toFixed impl fmt env .up false 64 a

end F64

end AArch64Float
