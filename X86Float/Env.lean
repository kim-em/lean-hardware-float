/-
Copyright (c) 2026 the lean-x86-float contributors. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float.Spec.Ops

/-!
# The MXCSR environment

`Env` is the SSE control/status register: rounding control, flush-to-zero
(FTZ), denormals-are-zero (DAZ), the six exception masks and the six sticky
flags.  Each environment-aware operation returns an `Outcome`: a result with
the flags it raised, or a *fault* when an unmasked exception occurs (the
destination is then not written; the flags are those reported at the fault).
`Env.update` accumulates the raised flags into the sticky flags.

The rules (Intel SDM Vol. 1 §11.5; confirmed on hardware, see `tests/hw`):

1. **DAZ**: with DAZ set, every subnormal floating-point source operand is
   replaced by a zero of the same sign before anything else, so the
   denormal-operand flag is not raised.  This applies to every instruction
   with floating-point sources (arithmetic, conversions, comparisons,
   `min`/`max`, `cvtts*2si`).
2. **Pre-computation exceptions** (invalid, divide-by-zero, denormal
   operand), detected as in the masked specification: if one of them is
   raised and unmasked, the instruction faults with exactly the
   pre-computation flags.
3. **Overflow and underflow** are judged on the result *computed as though
   the exponent range were unbounded* (IEEE 754-2019 §7.4–7.5).  This is the
   same operation evaluated in a format with the same precision and a much
   wider exponent range, where no overflow or underflow can occur for the
   operands: `f.wide` for operands of `f` (`Format.wide`),
   `Format.convWide src dst` for a conversion from `src` to `dst`, and
   `Format.intWide f n` for the integer `n`.  The result is *tiny* when that
   value is nonzero with magnitude below `2^emin` (tininess after rounding).
   * Overflow unmasked: fault, with the pre-computation flags, overflow, and
     precision if the unbounded result is inexact.
   * Underflow unmasked and the result tiny (exact or not): fault, with the
     pre-computation flags, underflow, and precision if the unbounded result
     is inexact.  FTZ has no effect when underflow is unmasked.
4. Otherwise the masked result is formed.  With **FTZ** set (and underflow
   masked), a tiny result is replaced by a zero of the result's sign, and
   underflow and precision are raised (even if the tiny result was exact).
5. **Precision** unmasked and raised: fault, with all the flags of the
   (masked) result.
6. Otherwise the result is returned with its flags.

With the default environment (`Env.default`: round to nearest even, all
exceptions masked, FTZ and DAZ clear) every operation is its masked
specification (`Env` theorems in `X86Float/Theory/Env.lean`).
-/

namespace X86Float

/-- The SSE rounding-control field `MXCSR.RC` (bits 13–14). -/
inductive RoundingControl where
  | nearest | down | up | towardZero
deriving DecidableEq, Repr, Inhabited

def RoundingControl.toMode : RoundingControl → RoundingMode
  | .nearest => .nearestEven
  | .down => .down
  | .up => .up
  | .towardZero => .towardZero

def RoundingControl.toNat : RoundingControl → Nat
  | .nearest => 0 | .down => 1 | .up => 2 | .towardZero => 3

def RoundingControl.ofBits (n : Nat) : RoundingControl :=
  match n % 4 with
  | 0 => .nearest | 1 => .down | 2 => .up | _ => .towardZero

/-- The MXCSR environment. -/
structure Env where
  /-- Rounding control. -/
  rc : RoundingControl := .nearest
  /-- Flush to zero (MXCSR bit 15). -/
  ftz : Bool := false
  /-- Denormals are zero (MXCSR bit 6). -/
  daz : Bool := false
  /-- Exception masks (MXCSR bits 7–12); `true` means masked. -/
  masks : Flags := ⟨true, true, true, true, true, true⟩
  /-- Sticky exception flags (MXCSR bits 0–5). -/
  flags : Flags := {}
deriving DecidableEq, Repr, Inhabited

namespace Env

/-- The default environment: MXCSR `0x1F80`. -/
def default : Env := {}

/-- Decode MXCSR. -/
def ofMXCSR (m : Nat) : Env where
  rc := RoundingControl.ofBits (m / 2 ^ 13)
  ftz := m / 2 ^ 15 % 2 = 1
  daz := m / 2 ^ 6 % 2 = 1
  masks := Flags.ofNat (m / 2 ^ 7)
  flags := Flags.ofNat m

/-- Encode MXCSR (reserved bits zero). -/
def toMXCSR (env : Env) : Nat :=
  env.flags.toNat + (if env.daz then 2 ^ 6 else 0) + env.masks.toNat * 2 ^ 7 +
  env.rc.toNat * 2 ^ 13 + (if env.ftz then 2 ^ 15 else 0)

def mode (env : Env) : RoundingMode := env.rc.toMode

end Env

/-- The outcome of an environment-aware operation. -/
inductive Outcome (α : Type) where
  /-- The result was written, raising `raised`. -/
  | ok (result : α) (raised : Flags)
  /-- An unmasked exception: the destination is not written; `raised` are
  the flags reported at the fault. -/
  | fault (raised : Flags)
deriving DecidableEq, Repr, Inhabited

namespace Outcome

variable {α : Type}

def raised : Outcome α → Flags
  | ok _ fl => fl
  | fault fl => fl

def result? : Outcome α → Option α
  | ok r _ => some r
  | fault _ => none

end Outcome

/-- Accumulate an outcome's flags into the sticky flags. -/
def Env.update {α : Type} (env : Env) (o : Outcome α) : Env :=
  { env with flags := env.flags ||| o.raised }

/-- A wide format with the same precision as `f` and an exponent range wide
enough that no operation on values of `f` overflows or underflows in it:
its bias `2^(e + 1 + log₂ p) − 1` is at least `2·bias + 2p + 2`, which covers
products and quotients of any two values of `f` (including subnormals) and
`fma`, with room to spare. -/
def Format.wide (f : Format) : Format := ⟨f.e + 2 + Nat.log2 f.p, f.p⟩

/-- The unbounded-exponent format of a conversion from `src` to `dst`: the
precision of `dst`, and an exponent range covering both `dst.wide` and
`src.wide`, so that no value of `src` (subnormals included) underflows or
overflows in it when rounded to the precision of `dst`.  (`dst.wide` alone
is too narrow when `src` has the wider exponent range: binary64 `2^-1022`
would underflow in `tiny33.wide`.) -/
def Format.convWide (src dst : Format) : Format := ⟨max src.wide.e dst.wide.e, dst.p⟩

/-- The unbounded-exponent format of the conversion of the integer `n` to
`f`: the precision of `f`, and an exponent range covering `f.wide` and
`|n|` (rounded up to the next power of two), so that rounding `n` cannot
overflow in it.  Its bias `2^(e − 1) − 1` is at least `2·(⌊log₂ |n|⌋ + 1)`.
For binary32 and binary64 and `|n| < 2^64` this is the exponent width of
`f.wide`. -/
def Format.intWide (f : Format) (n : Int) : Format :=
  ⟨max f.wide.e (Nat.log2 (Nat.log2 n.natAbs + 1) + 3), f.p⟩

namespace EnvOps

variable {f : Format}

/-- DAZ: a subnormal operand becomes a zero of the same sign. -/
def daz (env : Env) (a : Bits f) : Bits f :=
  if env.daz && a.isSubnormal then encode (Value.zero a.sign) else a

/-- Exact widening into `f.wide` (used only for the numeric value). -/
def widen (a : Bits f) : Bits f.wide := (Spec.convert f f.wide .nearestEven a).1

/-- The pre-computation flags. -/
def preFlags (fl : Flags) : Flags :=
  { invalid := fl.invalid, denormal := fl.denormal, divByZero := fl.divByZero }

/-- Is a pre-computation exception raised and unmasked? -/
def preFault (env : Env) (fl : Flags) : Bool :=
  (fl.invalid && !env.masks.invalid) || (fl.divByZero && !env.masks.divByZero) ||
  (fl.denormal && !env.masks.denormal)

variable (f) in
/-- Is the unbounded-exponent result (a value of a wide format `w`, such as
`f.wide`) tiny for `f`: nonzero with magnitude below `2^emin`? -/
def tinyWide {w : Format} (r : Bits w) : Bool :=
  match (decode r).toRat? with
  | some q => decide (q ≠ 0 ∧ (if q < 0 then -q else q) < (2 : Rat) ^ f.emin)
  | none => false

/-- The environment wrapper for an operation whose result is rounded:
`narrow` is the masked specification result in `f`, `wide` the same
operation in a format `w` with the precision of `f` and an exponent range
wide enough that the operation neither overflows nor underflows in it (the
unbounded-exponent result): `f.wide`, `Format.convWide` or
`Format.intWide`. -/
def rounded {w : Format} (env : Env) (narrow : Bits f × Flags) (wide : Bits w × Flags) :
    Outcome (Bits f) :=
  let (r, fl) := narrow
  let pre := preFlags fl
  if preFault env fl then .fault pre else
  let tiny := tinyWide f wide.1
  let wideInexact := wide.2.precision
  if fl.overflow && !env.masks.overflow then
    .fault (pre ||| { overflow := true, precision := wideInexact })
  else if tiny && !env.masks.underflow then
    .fault (pre ||| { underflow := true, precision := wideInexact })
  else
    let (r, fl) := if env.ftz && tiny then
        (encode (Value.zero r.sign), pre ||| { underflow := true, precision := true })
      else (r, fl)
    if fl.precision && !env.masks.precision then .fault fl else .ok r fl

/-- The environment wrapper for an operation that does not round to a
floating-point result (comparisons, `min`/`max`, `cvtts*2si`): only the
pre-computation exceptions and precision apply. -/
def unrounded {α : Type} (env : Env) (r : α × Flags) : Outcome α :=
  let (x, fl) := r
  if preFault env fl then .fault (preFlags fl)
  else if fl.precision && !env.masks.precision then .fault fl
  else .ok x fl

variable (f) in
/-- `addss`/`addsd` in an environment. -/
def add (env : Env) (a b : Bits f) : Outcome (Bits f) :=
  let a := daz env a
  let b := daz env b
  rounded env (Spec.add f env.mode a b) (Spec.add f.wide env.mode (widen a) (widen b))

variable (f) in
def sub (env : Env) (a b : Bits f) : Outcome (Bits f) :=
  let a := daz env a
  let b := daz env b
  rounded env (Spec.sub f env.mode a b) (Spec.sub f.wide env.mode (widen a) (widen b))

variable (f) in
def mul (env : Env) (a b : Bits f) : Outcome (Bits f) :=
  let a := daz env a
  let b := daz env b
  rounded env (Spec.mul f env.mode a b) (Spec.mul f.wide env.mode (widen a) (widen b))

variable (f) in
def div (env : Env) (a b : Bits f) : Outcome (Bits f) :=
  let a := daz env a
  let b := daz env b
  rounded env (Spec.div f env.mode a b) (Spec.div f.wide env.mode (widen a) (widen b))

variable (f) in
def sqrt (env : Env) (a : Bits f) : Outcome (Bits f) :=
  let a := daz env a
  rounded env (Spec.sqrt f env.mode a) (Spec.sqrt f.wide env.mode (widen a))

variable (f) in
/-- Fused multiply-add `x * y + z` in an environment. -/
def fma (env : Env) (x y z : Bits f) : Outcome (Bits f) :=
  let x := daz env x
  let y := daz env y
  let z := daz env z
  rounded env (Spec.fma f env.mode x y z) (Spec.fma f.wide env.mode (widen x) (widen y) (widen z))

variable (f) in
/-- `fma` in an environment, as executed by a given vendor
(`Spec.fmaVendor`).  `fmaVendor .intel = fma` (`fmaVendor_intel`). -/
def fmaVendor (v : Vendor) (env : Env) (x y z : Bits f) : Outcome (Bits f) :=
  let x := daz env x
  let y := daz env y
  let z := daz env z
  rounded env (Spec.fmaVendor f env.mode v x y z)
    (Spec.fmaVendor f.wide env.mode v (widen x) (widen y) (widen z))

theorem fmaVendor_intel (env : Env) : fmaVendor f .intel env = fma f env := by
  funext x y z; simp [fmaVendor, fma, Spec.fmaVendor_intel]

variable (f) in
def min (env : Env) (a b : Bits f) : Outcome (Bits f) :=
  unrounded env (Spec.min f (daz env a) (daz env b))

variable (f) in
def max (env : Env) (a b : Bits f) : Outcome (Bits f) :=
  unrounded env (Spec.max f (daz env a) (daz env b))

variable (f) in
def ucomi (env : Env) (a b : Bits f) : Outcome Spec.Cmp :=
  unrounded env (Spec.ucomi f (daz env a) (daz env b))

variable (f) in
def comi (env : Env) (a b : Bits f) : Outcome Spec.Cmp :=
  unrounded env (Spec.comi f (daz env a) (daz env b))

/-- Conversion between formats in an environment. -/
def convert (src dst : Format) (env : Env) (a : Bits src) : Outcome (Bits dst) :=
  let a := daz env a
  rounded env (Spec.convert src dst env.mode a)
    (Spec.convert src (Format.convWide src dst) env.mode a)

variable (f) in
/-- Integer to float in an environment. -/
def ofInt (env : Env) (n : Int) : Outcome (Bits f) :=
  rounded env (Spec.ofInt f env.mode n) (Spec.ofInt (f.intWide n) env.mode n)

variable (f) in
/-- `cvtts*2si` in an environment. -/
def cvtt (env : Env) (w : Nat) (a : Bits f) : Outcome (BitVec w) :=
  unrounded env (Spec.cvtt f w (daz env a))

end EnvOps

end X86Float
