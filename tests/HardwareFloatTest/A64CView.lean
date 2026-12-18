/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Float
import X86Float
import HardwareFloatTest.Fault

open IEEEFloat

/-!
# The AArch64 C view (block `a64-c`)

Elaboration-time checks of `AArch64Float.C` and its contract:

* positive and negative examples of the core C contract on A64 results
  (`decide`, `decide +kernel`): the contract rejects wrong behaviour such
  as a wrapping cast without invalid, an `fmin` that returns the NaN of a
  number and a quiet NaN, and the results of the FPCR settings outside the
  permitted-result theorems;
* the differences between the A64 and x86 views, side by side.

The compiled block `a64-c` (`checkC`) evaluates the C view's compiled
operations (the A64 API, through the reference implementation) on special
values and random operands and decides each result's contract: the result
bits of every arithmetic operation, conversion and `fmin`/`fmax`, the flags
of `fmin`/`fmax` (`MinMaxFlagsOK`), and the value and flags of the Annex F
conversions to integers (`ToIntPermitted`).  Under a fault variant
(`swap`, `ulp`, `flag`, `zerosign`) the results are broken before the
check, which must then fail.  The `nan` variant does not apply: the
contract permits any quiet NaN where a NaN is expected.

Unfaulted, the block also checks the A64 evaluation of the C operations
(`C.binEval`, `unEval`, `fmaEval`, `convertEval`) against the C view at
FPCR = 0 and against the compiled `…Env` API under other FPCR settings,
`C.arithPolicy` against `aarch64Policy` where `C.NoFlush` holds, and the
`double`/`float` contract deciders (`C.Double.BinPermitted` and the rest) on
the C view's results and on wrong results.
-/

namespace HardwareFloatTest.A64C

open IEEEFloat AArch64Float
open IEEEFloat.C (BinOp UnOp ConvertPermitted ToIntPermitted CopysignPermitted)

/-! ## The contract on A64 results -/

-- `fmin(1.0, qNaN)`: the A64 result is `1.0`, permitted; the NaN is not.
example : C.Double.fmin (.ofBits 0x3FF0000000000000#64) (.ofBits 0x7FF8000000000000#64) = .ofBits 0x3FF0000000000000#64 := by
  decide +kernel
example : C.Double.BinPermitted .fmin (.ofBits 0x3FF0000000000000#64) (.ofBits 0x7FF8000000000000#64)
    (C.Double.fmin (.ofBits 0x3FF0000000000000#64) (.ofBits 0x7FF8000000000000#64)) := by decide +kernel
example : ¬ C.Double.BinPermitted .fmin (.ofBits 0x3FF0000000000000#64) (.ofBits 0x7FF8000000000000#64)
    (.ofBits 0x7FF8000000000000#64) := by decide
-- the same with the NaN first, and for `fmax` and `float`
example : C.Double.fmax (.ofBits 0x7FF8000000000000#64) (.ofBits 0xBFF0000000000000#64) = .ofBits 0xBFF0000000000000#64 := by
  decide +kernel
example : C.Single.fmin (.ofBits 0x7FC00000#32) (.ofBits 0x3F800000#32) = .ofBits 0x3F800000#32 := by decide +kernel
example : ¬ C.Single.BinPermitted .fmin (.ofBits 0x7FC00000#32) (.ofBits 0x3F800000#32) (.ofBits 0x7FC00000#32) := by decide
-- `fmin(−0, +0) = −0` and `fmax(−0, +0) = +0`, in either order; either zero
-- is permitted, a NaN is not.
example : C.Double.fmin (.ofBits 0#64) (.ofBits 0x8000000000000000#64) = .ofBits 0x8000000000000000#64 := by decide +kernel
example : C.Double.fmax (.ofBits 0x8000000000000000#64) (.ofBits 0#64) = .ofBits 0#64 := by decide +kernel
example : ¬ C.Double.BinPermitted .fmin (.ofBits 0#64) (.ofBits 0x8000000000000000#64) (.ofBits 0x7FF8000000000000#64) := by
  decide
-- two quiet NaNs: the first, quieted (DN clear)
example : C.Double.fmin (.ofBits 0xFFF8000000000001#64) (.ofBits 0x7FF8000000000002#64) = .ofBits 0xFFF8000000000001#64 := by
  decide +kernel
-- the flags of `fminnm(1.0, qNaN)`: none; of `fminnm(sNaN, 1.0)`: invalid
example : (F64.minnmWith (.ofBits 0x3FF0000000000000#64) (.ofBits 0x7FF8000000000000#64)).2 = {} := by
  decide +kernel
example : (F64.minnmWith (.ofBits 0x7FF0000000000001#64) (.ofBits 0x3FF0000000000000#64)).2 =
    { invalid := true } := by decide +kernel
-- `MinMaxFlagsOK` rejects invalid on quiet operands
example : C.MinMaxFlagsOK (f := Format.binary64) 0x3FF0000000000000#64 0x7FF8000000000000#64
    { invalid := true } = false := by decide

-- `0.0 / 0.0` is the positive default NaN; any quiet NaN is permitted, a
-- signalling NaN or a number is not.
example : C.Double.div (.ofBits 0#64) (.ofBits 0#64) = .ofBits 0x7FF8000000000000#64 := by decide +kernel
example : C.Double.BinPermitted .div (.ofBits 0#64) (.ofBits 0#64) (C.Double.div (.ofBits 0#64) (.ofBits 0#64)) := by decide +kernel
example : ¬ C.Double.BinPermitted .div (.ofBits 0#64) (.ofBits 0#64) (.ofBits 0x7FF0000000000001#64) := by decide
-- `1.0 + 1.0` permits only `2.0`
example : C.Double.BinPermitted .add (.ofBits 0x3FF0000000000000#64) (.ofBits 0x3FF0000000000000#64)
    (C.Double.add (.ofBits 0x3FF0000000000000#64) (.ofBits 0x3FF0000000000000#64)) := by decide +kernel
example : ¬ C.Double.BinPermitted .add (.ofBits 0x3FF0000000000000#64) (.ofBits 0x3FF0000000000000#64)
    (.ofBits 0x4000000000000001#64) := by decide +kernel
-- `fma(0, ∞, qNaN)`: the A64 default NaN (`fmadd` raises invalid for 0 · ∞
-- even with a quiet NaN addend), a quiet NaN, permitted
example : C.Double.fma (.ofBits 0#64) (.ofBits 0x7FF0000000000000#64) (.ofBits 0x7FF8000000000001#64) = .ofBits 0x7FF8000000000000#64 := by
  decide +kernel
example : C.Double.FmaPermitted (.ofBits 0#64) (.ofBits 0x7FF0000000000000#64) (.ofBits 0x7FF8000000000001#64)
    (C.Double.fma (.ofBits 0#64) (.ofBits 0x7FF0000000000000#64) (.ofBits 0x7FF8000000000001#64)) := by decide +kernel
-- `(float)` of a double quiet NaN keeps the sign and the top payload bits
example : C.Double.toFloat (.ofBits 0xFFF8000020000000#64) = .ofBits 0xFFC00001#32 := by decide +kernel
example : C.Double.ToFloatPermitted (.ofBits 0xFFF8000020000000#64) (C.Double.toFloat (.ofBits 0xFFF8000020000000#64)) := by
  decide +kernel
example : ¬ C.Double.ToFloatPermitted (.ofBits 0xFFF8000020000000#64) (.ofBits 0x7F800001#32) := by decide
-- `-x` is exact on NaNs
example : C.Double.UnPermitted .neg (.ofBits 0x7FF8000000000000#64) (C.Double.neg (.ofBits 0x7FF8000000000000#64)) := by
  decide
example : ¬ C.Double.UnPermitted .neg (.ofBits 0x7FF8000000000000#64) (.ofBits 0x7FF8000000000000#64) := by decide
-- `copysign(qNaN, −1.0)`
example : C.Double.copysign (.ofBits 0x7FF8000000000000#64) (.ofBits 0xBFF0000000000000#64) = .ofBits 0xFFF8000000000000#64 := by
  decide
example : CopysignPermitted (0x7FF8000000000000 : Bits Format.binary64) 0xBFF0000000000000
    0xFFF8000000000000 := by decide

/-! ### Conversions to integers -/

-- `(int)1.5 = 1`, inexact; the A64 result is permitted
example : C.Double.toInt32AnnexF (.ofBits 0x3FF8000000000000#64) = (1, { precision := true }) := by
  decide +kernel
example : ToIntPermitted true 32 (0x3FF8000000000000 : Bits Format.binary64)
    (C.Double.toInt32AnnexF (.ofBits 0x3FF8000000000000#64)).1.toBitVec
    (C.Double.toInt32AnnexF (.ofBits 0x3FF8000000000000#64)).2 := by decide +kernel
-- `(int)NaN`: A64 gives 0 with invalid, permitted; 0 without invalid is not
example : ToIntPermitted true 32 (0x7FF8000000000000 : Bits Format.binary64)
    (C.Double.toInt32AnnexF (.ofBits 0x7FF8000000000000#64)).1.toBitVec
    (C.Double.toInt32AnnexF (.ofBits 0x7FF8000000000000#64)).2 := by decide +kernel
example : ¬ ToIntPermitted true 32 (0x7FF8000000000000 : Bits Format.binary64) 0#32 {} := by
  decide +kernel
-- a wrapping cast without invalid is rejected: `(uint32_t)-1.0` as
-- `0xFFFFFFFF`, `(int)1e10` as `1e10 mod 2^32`, `(uint32_t)2^32` as 0
example : ¬ ToIntPermitted false 32 (0xBFF0000000000000 : Bits Format.binary64) 0xFFFFFFFF#32 {} := by
  decide +kernel
example : ¬ ToIntPermitted true 32 (0x4202A05F20000000 : Bits Format.binary64)
    (BitVec.ofInt 32 10000000000) {} := by decide +kernel
example : ¬ ToIntPermitted false 32 (0x41F0000000000000 : Bits Format.binary64) 0#32 {} := by
  decide +kernel
-- a saturating cast without invalid is rejected as well
example : ¬ ToIntPermitted true 32 (0x4202A05F20000000 : Bits Format.binary64) 0x7FFFFFFF#32 {} := by
  decide +kernel
-- the A64 saturation, with invalid, is permitted
example : ToIntPermitted true 32 (0x4202A05F20000000 : Bits Format.binary64)
    (C.Double.toInt32AnnexF (.ofBits 0x4202A05F20000000#64)).1.toBitVec
    (C.Double.toInt32AnnexF (.ofBits 0x4202A05F20000000#64)).2 := by decide +kernel
-- the defined-input form: `toUInt64? 2^63 = some 2^63`, and the Annex F
-- conversion returns it without invalid
example : C.Double.toUInt64? (.ofBits 0x43E0000000000000#64) = some 0x8000000000000000 := by decide +kernel
example : C.Double.toUInt64AnnexF (.ofBits 0x43E0000000000000#64) = (0x8000000000000000, {}) := by
  decide +kernel
example : C.Double.toUInt64? (.ofBits 0xBFF0000000000000#64) = none := by decide +kernel

/-! ### Integer to floating -/

-- `(double)UINT64_MAX` rounds to `2^64`; `(float)(2^24 + 1)` to `2^24`
example : C.Double.ofUInt64 0xFFFFFFFFFFFFFFFF = .ofBits 0x43F0000000000000#64 := by decide +kernel
example : C.Single.ofInt32 0x01000001 = .ofBits 0x4B800000#32 := by decide +kernel
example : C.Double.ofInt32 (-1) = .ofBits 0xBFF0000000000000#64 := by decide +kernel

/-! ### Outside the permitted FPCR settings -/

-- FZ: `fadd(min subnormal, +0)` flushes to `+0`; FZ clear keeps it
example : C.binEval { fz := true } Format.binary64 .add 1 0 = 0 := by decide +kernel
example : C.binEval Env.default Format.binary64 .add 1 0 = 1 := by decide +kernel
-- AHP: `(half)qNaN` is `+0` with invalid
example : F32.toF16Env { ahp := true } (.ofBits 0x7FC00000#32) = .ok (.ofBits 0#16) { invalid := true } := by
  decide +kernel
-- DN: two quiet NaNs give the default NaN, still a permitted `fmin` result
example : C.binEval { dn := true } Format.binary64 .fmin 0xFFF8000000000001 0x7FF8000000000002 =
    0x7FF8000000000000 := by decide +kernel
example : (BinOp.Permitted .fmin) (0xFFF8000000000001 : Bits Format.binary64) 0x7FF8000000000002
    (C.binEval { dn := true } Format.binary64 .fmin 0xFFF8000000000001 0x7FF8000000000002) := by
  decide +kernel

/-! ## A64 against x86 -/

-- `0.0 / 0.0`: positive default NaN on A64, negative on x86
example : C.Double.div ⟨0⟩ ⟨0⟩ = ⟨0x7FF8000000000000⟩ ∧
    X86Float.C.Double.div ⟨0⟩ ⟨0⟩ = ⟨0xFFF8000000000000⟩ := by decide +kernel
-- `(int)NaN` and `(int)1e10`: saturation on A64, the signed integer indefinite
-- `0x80…0` (`INT_MIN`) on x86
example : (C.Double.toInt32AnnexF ⟨0x7FF8000000000000⟩).1 = 0 ∧
    (X86Float.C.Double.toInt32AnnexF ⟨0x7FF8000000000000⟩).1 = Int32.minValue := by decide +kernel
example : (C.Double.toInt32AnnexF ⟨0x4202A05F20000000⟩).1 = Int32.maxValue ∧
    (X86Float.C.Double.toInt32AnnexF ⟨0x4202A05F20000000⟩).1 = Int32.minValue := by decide +kernel
-- `(uint64_t)-1.0`, `(unsigned)NaN` and `(unsigned)1e20`: saturation on A64,
-- all ones (`UINT_MAX`) on x86, not the signed indefinite
example : C.Double.toUInt64AnnexF ⟨0xBFF0000000000000⟩ = (0, { invalid := true }) ∧
    X86Float.C.Double.toUInt64AnnexF ⟨0xBFF0000000000000⟩ =
      (0xFFFFFFFFFFFFFFFF, { invalid := true }) := by decide +kernel
example : (C.Double.toUInt32AnnexF ⟨0x7FF8000000000000⟩).1 = 0 ∧
    (X86Float.C.Double.toUInt32AnnexF ⟨0x7FF8000000000000⟩).1 = 0xFFFFFFFF := by decide +kernel
example : (C.Double.toUInt32AnnexF ⟨0x4415AF1D78B58C40⟩).1 = 0xFFFFFFFF ∧
    (X86Float.C.Double.toUInt32AnnexF ⟨0x4415AF1D78B58C40⟩).1 = 0xFFFFFFFF := by decide +kernel
example : (C.Single.toUInt32AnnexF ⟨0x7FC00000⟩).1 = 0 ∧
    (X86Float.C.Single.toUInt32AnnexF ⟨0x7FC00000⟩).1 = 0xFFFFFFFF := by decide +kernel
-- `fmin` is one instruction on A64 (`fminnm`); x86 `minsd` alone returns its
-- second operand for a NaN, which C does not permit; both C views agree on
-- non-signalling operands
example : (X86Float.F64.minWith ⟨0x3FF0000000000000⟩ ⟨0x7FF8000000000000⟩).1 = ⟨0x7FF8000000000000⟩ ∧
    C.Double.fmin ⟨0x3FF0000000000000⟩ ⟨0x7FF8000000000000⟩ =
      X86Float.C.Double.fmin ⟨0x3FF0000000000000⟩ ⟨0x7FF8000000000000⟩ := by decide +kernel
-- on a signalling NaN they differ, and both are permitted
example : C.Double.fmin ⟨0x7FF0000000000001⟩ ⟨0x3FF0000000000000⟩ = ⟨0x7FF8000000000001⟩ ∧
    X86Float.C.Double.fmin ⟨0x7FF0000000000001⟩ ⟨0x3FF0000000000000⟩ = ⟨0x3FF0000000000000⟩ := by
  decide +kernel

/-! ## The compiled contract check -/

/-- The C operations of one format, as compiled. -/
structure Ops (f : Format) where
  bin : BinOp → Bits f → Bits f → Bits f
  un : UnOp → Bits f → Bits f
  fma : Bits f → Bits f → Bits f → Bits f
  minmaxFlags : Bool → Bits f → Bits f → Flags
  ti32 : Bits f → BitVec 32 × Flags
  ti64 : Bits f → BitVec 64 × Flags
  tu32 : Bits f → BitVec 32 × Flags
  tu64 : Bits f → BitVec 64 × Flags
  /-- `ofInt32`, `ofInt64`, `ofUInt32`, `ofUInt64` of the C view (`signed`,
  `wide`; a narrow source is the low 32 bits). -/
  ofInt : Bool → Bool → BitVec 64 → Bits f
  /-- The same through the API in an environment (`ofInt64Env`, …), with flags. -/
  ofIntWith : Env → Bool → Bool → BitVec 64 → Bits f × Flags

/-- The bits and flags of an outcome that does not trap (a trap gives the
all-ones pattern, which no conversion from an integer returns). -/
def okBits {α : Type} {w : Nat} (toBits : α → BitVec w) : Outcome α → BitVec w × Flags
  | .ok r fl => (toBits r, fl)
  | .trap _ fl => (BitVec.allOnes w, fl)

def ops64 : Ops Format.binary64 where
  bin op a b :=
    let (a, b) : F64 × F64 := (.ofBits a, .ofBits b)
    (match op with
      | .add => C.Double.add a b | .sub => C.Double.sub a b | .mul => C.Double.mul a b
      | .div => C.Double.div a b | .fmin => C.Double.fmin a b | .fmax => C.Double.fmax a b).toBits
  un op a :=
    let a : F64 := .ofBits a
    (match op with
      | .sqrt => C.Double.sqrt a | .neg => C.Double.neg a | .fabs => C.Double.fabs a).toBits
  fma a b c := (C.Double.fma (.ofBits a) (.ofBits b) (.ofBits c)).toBits
  minmaxFlags max a b :=
    if max then (F64.maxnmWith (.ofBits a) (.ofBits b)).2 else (F64.minnmWith (.ofBits a) (.ofBits b)).2
  ti32 a := let r := C.Double.toInt32AnnexF (.ofBits a); (r.1.toBitVec, r.2)
  ti64 a := let r := C.Double.toInt64AnnexF (.ofBits a); (r.1.toBitVec, r.2)
  tu32 a := let r := C.Double.toUInt32AnnexF (.ofBits a); (r.1.toBitVec, r.2)
  tu64 a := let r := C.Double.toUInt64AnnexF (.ofBits a); (r.1.toBitVec, r.2)
  ofInt
    | true, true, x => (C.Double.ofInt64 (.ofBitVec x)).toBits
    | true, false, x => (C.Double.ofInt32 (.ofBitVec (x.setWidth 32))).toBits
    | false, true, x => (C.Double.ofUInt64 (.ofBitVec x)).toBits
    | false, false, x => (C.Double.ofUInt32 (.ofBitVec (x.setWidth 32))).toBits
  ofIntWith
    | env, true, true, x => okBits F64.toBits (F64.ofInt64Env env (.ofBitVec x))
    | env, true, false, x => okBits F64.toBits (F64.ofInt32Env env (.ofBitVec (x.setWidth 32)))
    | env, false, true, x => okBits F64.toBits (F64.ofUInt64Env env (.ofBitVec x))
    | env, false, false, x => okBits F64.toBits (F64.ofUInt32Env env (.ofBitVec (x.setWidth 32)))

def ops32 : Ops Format.binary32 where
  bin op a b :=
    let (a, b) : F32 × F32 := (.ofBits a, .ofBits b)
    (match op with
      | .add => C.Single.add a b | .sub => C.Single.sub a b | .mul => C.Single.mul a b
      | .div => C.Single.div a b | .fmin => C.Single.fmin a b | .fmax => C.Single.fmax a b).toBits
  un op a :=
    let a : F32 := .ofBits a
    (match op with
      | .sqrt => C.Single.sqrt a | .neg => C.Single.neg a | .fabs => C.Single.fabs a).toBits
  fma a b c := (C.Single.fma (.ofBits a) (.ofBits b) (.ofBits c)).toBits
  minmaxFlags max a b :=
    if max then (F32.maxnmWith (.ofBits a) (.ofBits b)).2 else (F32.minnmWith (.ofBits a) (.ofBits b)).2
  ti32 a := let r := C.Single.toInt32AnnexF (.ofBits a); (r.1.toBitVec, r.2)
  ti64 a := let r := C.Single.toInt64AnnexF (.ofBits a); (r.1.toBitVec, r.2)
  tu32 a := let r := C.Single.toUInt32AnnexF (.ofBits a); (r.1.toBitVec, r.2)
  tu64 a := let r := C.Single.toUInt64AnnexF (.ofBits a); (r.1.toBitVec, r.2)
  ofInt
    | true, true, x => (C.Single.ofInt64 (.ofBitVec x)).toBits
    | true, false, x => (C.Single.ofInt32 (.ofBitVec (x.setWidth 32))).toBits
    | false, true, x => (C.Single.ofUInt64 (.ofBitVec x)).toBits
    | false, false, x => (C.Single.ofUInt32 (.ofBitVec (x.setWidth 32))).toBits
  ofIntWith
    | env, true, true, x => okBits F32.toBits (F32.ofInt64Env env (.ofBitVec x))
    | env, true, false, x => okBits F32.toBits (F32.ofInt32Env env (.ofBitVec (x.setWidth 32)))
    | env, false, true, x => okBits F32.toBits (F32.ofUInt64Env env (.ofBitVec x))
    | env, false, false, x => okBits F32.toBits (F32.ofUInt32Env env (.ofBitVec (x.setWidth 32)))

/-- A fault variant on a floating-point result. -/
def faultFloat {f : Format} (k : FaultKind) (r : Bits f) : Bits f :=
  match k with
  | .ulp => if r.isFinite && !r.isZero then r + 1 else r
  | .zeroSign => if r.isZero then IEEEFloat.Spec.neg f r else r
  | _ => r

/-- A fault variant on flags: `flag` flips invalid (for `fmin`/`fmax`). -/
def faultMinMaxFlags (k : FaultKind) (fl : Flags) : Flags :=
  if k == .flag then { fl with invalid := !fl.invalid } else fl

/-- A fault variant on a conversion to integer: `ulp` adds one to the
value, `flag` flips inexact. -/
def faultInt {w : Nat} (k : FaultKind) (r : BitVec w × Flags) : BitVec w × Flags :=
  match k with
  | .ulp => (r.1 + 1, r.2)
  | .flag => (r.1, { r.2 with precision := !r.2.precision })
  | _ => r

def specials64 : List (BitVec 64) :=
  [0, 0x8000000000000000, 1, 0x8000000000000001, 0x000FFFFFFFFFFFFF, 0x0010000000000000,
   0x3FF0000000000000, 0xBFF0000000000000, 0x3FF8000000000000, 0xBFF8000000000000,
   0x4000000000000000, 0x3FE0000000000000, 0x7FEFFFFFFFFFFFFF, 0xFFEFFFFFFFFFFFFF,
   0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0xFFF8000000000001,
   0x7FF0000000000001, 0x41DFFFFFFFC00000, 0x41E0000000000000, 0xC1E0000000000000,
   0x41F0000000000000, 0x43E0000000000000, 0x43F0000000000000, 0xC3E0000000000000,
   0x4202A05F20000000, 0x3FF0000000000001]

def specials32 : List (BitVec 32) :=
  [0, 0x80000000, 1, 0x80000001, 0x007FFFFF, 0x00800000, 0x3F800000, 0xBF800000, 0x3FC00000,
   0xBFC00000, 0x40000000, 0x3F000000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000,
   0x7FC00000, 0xFFC00001, 0x7F800001, 0x4F000000, 0xCF000000, 0x4F800000, 0x5F000000,
   0x5F800000, 0xDF000000, 0x501502F9, 0x3F800001]

/-- Integer operands: zero, ±1, the high-bit unsigned values (`2^31`,
`2^32 - 1`, `2^63`, `2^64 - 1`, read as negative when signed), and values
that need rounding in binary32 (`2^24 + 1`) and binary64 (`2^53 + 1`,
`2^63 - 1`), including ties. -/
def intSpecials : List (BitVec 64) :=
  [0, 1, 0xFFFFFFFFFFFFFFFF, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x80000001, 0xFFFFFF7F,
   0x01000001, 0x01000003, 0x00FFFFFF, 0x0000000100000001, 0x0020000000000001,
   0x0020000000000003, 0x001FFFFFFFFFFFFF, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000,
   0x8000000000000001, 0xFFFFFFFFFFFFFC00, 0xFFFFFFFFFFFFF7FF, 0xFFFFFFFF7FFFFFFF]

/-- The environments for the API integer conversions: the C view's, flushing
with exact-tiny underflow (neither applies to an integer), and the other
rounding modes. -/
def intEnvs : List Env :=
  [Env.default, { fz := true, fz16 := true, ufe := true }, { rmode := .rp }, { rmode := .rm, dn := true },
   { rmode := .rz, fz := true }]

/-- Check the integer to floating conversions of `o` on `ns` against the
reference `IEEEFloat.Spec.ofInt refPolicy`: the C view's bits in round to
nearest even, and the API's bits and flags in each of `intEnvs`.  Returns
(checked, failures). -/
def checkOfInt {f : Format} (name : String) (o : Ops f) (ns : List (BitVec 64)) (k : FaultKind)
    (maxReport : Nat) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  for x in ns do
    for signed in [true, false] do
      for wide in [true, false] do
        let v : Int :=
          if wide then (if signed then x.toInt else x.toNat)
          else (if signed then (x.setWidth 32).toInt else (x.setWidth 32).toNat)
        let lbl := s!"of{if signed then "" else "U"}Int{if wide then 64 else 32} {x.toHex}"
        checked := checked + 1
        let r := faultFloat k (o.ofInt signed wide x)
        let e := (IEEEFloat.Spec.ofInt C.refPolicy f .nearestEven v).1
        if r != e then
          if bad < maxReport then IO.println s!"FAIL {name} {lbl} -> {r.toHex}, expected {e.toHex}"
          bad := bad + 1
        for env in intEnvs do
          checked := checked + 1
          let (r, fl) := o.ofIntWith env signed wide x
          let r := faultFloat k r
          let fl := if k == .flag then { fl with precision := !fl.precision } else fl
          let e := IEEEFloat.Spec.ofInt C.refPolicy f env.mode v
          if r != e.1 || fl != e.2 then
            if bad < maxReport then
              IO.println s!"FAIL {name} {lbl} in {repr env.rmode} -> {r.toHex} {repr fl}, expected {e.1.toHex} {repr e.2}"
            bad := bad + 1
  return (checked, bad)

/-- `n` random bit patterns of width `w` (a 64-bit LCG). -/
def randoms (w n : Nat) (seed : UInt64) : List (BitVec w) := Id.run do
  let mut s := seed
  let mut out := []
  for _ in [0:n] do
    s := s * 6364136223846793005 + 1442695040888963407
    -- all 64 bits for a 64-bit sample; the high bits of the state otherwise
    out := BitVec.ofNat w (if w ≥ 64 then s.toNat else (s >>> 16).toNat) :: out
  return out

/-- Named encodings of one format for targeted cases. -/
structure Probes (f : Format) where
  zero : Bits f
  one : Bits f
  two : Bits f
  negOne : Bits f
  inf : Bits f
  negInf : Bits f
  qnan : Bits f
  /-- A quiet NaN with another payload. -/
  qnan2 : Bits f
  snan : Bits f

def probes64 : Probes Format.binary64 :=
  ⟨0, 0x3FF0000000000000, 0x4000000000000000, 0xBFF0000000000000, 0x7FF0000000000000,
   0xFFF0000000000000, 0x7FF8000000000000, 0x7FF8000000000123, 0x7FF0000000000001⟩

def probes32 : Probes Format.binary32 :=
  ⟨0, 0x3F800000, 0x40000000, 0xBF800000, 0x7F800000, 0xFF800000, 0x7FC00000, 0x7FC00123,
   0x7F800001⟩

def probes128 : Probes Format.binary128 :=
  ⟨0, 0x3FFF0000000000000000000000000000, 0x40000000000000000000000000000000,
   0xBFFF0000000000000000000000000000, 0x7FFF0000000000000000000000000000,
   0xFFFF0000000000000000000000000000, 0x7FFF8000000000000000000000000000,
   0x7FFF8000000000000000000000000123, 0x7FFF0000000000000000000000000001⟩

/-- `fma` triples the finite corpus prefixes miss: a quiet and a signalling
NaN in each argument position, and the invalid `0 × ∞` in both orders with a
finite, an infinite and a NaN addend. -/
def fmaTargets {f : Format} (p : Probes f) : List (Bits f × Bits f × Bits f) :=
  ([p.qnan, p.snan].flatMap fun n =>
    [(n, p.one, p.one), (p.one, n, p.one), (p.one, p.one, n), (n, p.zero, p.inf), (p.zero, p.inf, n)]) ++
  [(p.zero, p.inf, p.one), (p.inf, p.zero, p.one), (p.zero, p.negInf, p.two), (p.negInf, p.zero, p.inf),
   (p.zero, p.inf, p.qnan), (p.inf, p.zero, p.snan)]

/-- The triples of `ys` and the targeted ones. -/
def fmaTriples {f : Format} (ys : List (Bits f)) (p : Probes f) : List (Bits f × Bits f × Bits f) :=
  (ys.flatMap fun x => ys.flatMap fun y => ys.map fun z => (x, y, z)) ++ fmaTargets p

/-- Check every operation of `o` on `xs` (pairs and some triples), under
fault `k`.  Returns (checked, failures). -/
def checkFormat {f : Format} [f.IsWF] (name : String) (o : Ops f) (xs : List (Bits f))
    (cvt : Bits f → String × Bool) (p : Probes f) (k : FaultKind) (quiet : Bool) (maxReport : Nat) :
    IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  let report (msg : String) (bad : Nat) : IO Unit :=
    if bad < maxReport then IO.println s!"FAIL {name} {msg}" else pure ()
  for a in xs do
    -- unary operations, conversions
    for op in [UnOp.sqrt, .neg, .fabs] do
      checked := checked + 1
      let r := faultFloat k (o.un op a)
      -- `nan`: `-x` and `fabs` must keep a quiet NaN's payload exactly
      let r := if k == .nanPayload && op != .sqrt && r.isNaN then r ^^^ 1 else r
      if !decide ((UnOp.Permitted op) a r) then
        report s!"{repr op} {a.toHex} -> {r.toHex}" bad; bad := bad + 1
    checked := checked + 1
    let (r, ok) := cvt a
    if !ok then report s!"convert {a.toHex} -> {r}" bad; bad := bad + 1
    let ints : List (String × Bool × Nat × (Σ w, BitVec w × Flags)) :=
      [("toInt32", true, 32, ⟨32, faultInt k (o.ti32 a)⟩), ("toInt64", true, 64, ⟨64, faultInt k (o.ti64 a)⟩),
       ("toUInt32", false, 32, ⟨32, faultInt k (o.tu32 a)⟩), ("toUInt64", false, 64, ⟨64, faultInt k (o.tu64 a)⟩)]
    for (n, signed, _, ⟨w, r, fl⟩) in ints do
      checked := checked + 1
      if !decide (ToIntPermitted signed w a r fl) then
        report s!"{n} {a.toHex} -> {r.toHex} {repr fl}" bad; bad := bad + 1
    for b in xs do
      for op in [BinOp.add, .sub, .mul, .div, .fmin, .fmax] do
        checked := checked + 1
        let r := faultFloat k (if k == .swap then o.bin op b a else o.bin op a b)
        if !decide ((BinOp.Permitted op) a b r) then
          report s!"{repr op} {a.toHex} {b.toHex} -> {r.toHex}" bad; bad := bad + 1
      for max in [false, true] do
        checked := checked + 1
        let fl := faultMinMaxFlags k (o.minmaxFlags max a b)
        if !C.MinMaxFlagsOK a b fl then
          report s!"flags of {if max then "fmax" else "fmin"} {a.toHex} {b.toHex}: {repr fl}" bad
          bad := bad + 1
  -- `fma` on triples of the first operands and the targeted NaN and `0 × ∞` triples
  for (x, y, z) in fmaTriples (xs.take 12) p do
    checked := checked + 1
    let r := faultFloat k (if k == .swap then o.fma y z x else o.fma x y z)
    if !decide (IEEEFloat.C.FmaPermitted x y z r) then
      report s!"fma {x.toHex} {y.toHex} {z.toHex} -> {r.toHex}" bad; bad := bad + 1
  -- integer to floating
  let (ci, bi) ← checkOfInt name o (intSpecials ++ randoms 64 40 3 ++
    (randoms 64 20 4).map (fun x : BitVec 64 => x >>> 20)) k maxReport
  checked := checked + ci
  bad := bad + bi
  if !quiet || bad != 0 then
    IO.println s!"  a64-c {name}: {checked} checked, {bad} failures"
  return (checked, bad)


/-! ## The A64 evaluation of the C operations, and the deciders -/

/-- The A64 API of one format in an environment, on bit patterns: the
instructions `binEval`, `unEval`, `fmaEval` name. -/
structure EnvApi (f : Format) where
  bin : Env → BinOp → Bits f → Bits f → Outcome (Bits f)
  un : Env → UnOp → Bits f → Outcome (Bits f)
  fma : Env → Bits f → Bits f → Bits f → Outcome (Bits f)

def envApi64 : EnvApi Format.binary64 where
  bin env op a b :=
    let (x, y) : F64 × F64 := (.ofBits a, .ofBits b)
    (match op with
      | .add => F64.addEnv env x y | .sub => F64.subEnv env x y | .mul => F64.mulEnv env x y
      | .div => F64.divEnv env x y | .fmin => F64.minnmEnv env x y
      | .fmax => F64.maxnmEnv env x y).map F64.toBits
  un env op a :=
    let x : F64 := .ofBits a
    match op with
    | .sqrt => (F64.sqrtEnv env x).map F64.toBits
    | .neg => .ok x.neg.toBits {} | .fabs => .ok x.abs.toBits {}
  fma env a b c := (F64.maddEnv env (.ofBits a) (.ofBits b) (.ofBits c)).map F64.toBits

def envApi32 : EnvApi Format.binary32 where
  bin env op a b :=
    let (x, y) : F32 × F32 := (.ofBits a, .ofBits b)
    (match op with
      | .add => F32.addEnv env x y | .sub => F32.subEnv env x y | .mul => F32.mulEnv env x y
      | .div => F32.divEnv env x y | .fmin => F32.minnmEnv env x y
      | .fmax => F32.maxnmEnv env x y).map F32.toBits
  un env op a :=
    let x : F32 := .ofBits a
    match op with
    | .sqrt => (F32.sqrtEnv env x).map F32.toBits
    | .neg => .ok x.neg.toBits {} | .fabs => .ok x.abs.toBits {}
  fma env a b c := (F32.maddEnv env (.ofBits a) (.ofBits b) (.ofBits c)).map F32.toBits

/-- Environments without trap enables: FPCR = 0, `FZ`, round toward zero,
`DN` with round toward plus infinity, `FZ16` with `AHP`, and all of `FZ`,
`FZ16`, `DN` with round toward minus infinity. -/
def evalEnvs : List Env :=
  [.default, { fz := true }, { rmode := .rz }, { dn := true, rmode := .rp }, { fz16 := true, ahp := true },
   { fz := true, fz16 := true, dn := true, rmode := .rm }]

/-- The result of an outcome, or the all-ones pattern for a trap (none is
expected: `evalEnvs` enable no trap). -/
def okResult {w : Nat} : Outcome (BitVec w) → BitVec w
  | .ok r _ => r
  | .trap _ _ => BitVec.allOnes w

/-- `binEval`, `unEval`, `fmaEval` against the C view `o` at FPCR = 0 and
against the compiled API `e` in each of `evalEnvs`; `arithPolicy` against
`aarch64Policy` where the environment does not flush the format
(`NoFlush`, decided compiled).  Returns (checked, failures). -/
def checkEvals {f : Format} (name : String) (o : Ops f) (e : EnvApi f) (xs : List (Bits f))
    (p : Probes f) (maxReport : Nat) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  let report (msg : String) (bad : Nat) : IO Unit :=
    if bad < maxReport then IO.println s!"FAIL a64-c {name} {msg}" else pure ()
  let ys := xs.take 8
  for env in evalEnvs do
    let noFlush := decide (C.NoFlush env f)
    for a in xs do
      for op in [UnOp.sqrt, .neg, .fabs] do
        checked := checked + 1
        let r := C.unEval env f op a
        if r != okResult (e.un env op a) || (env == .default && r != o.un op a) then
          report s!"unEval {repr env} {repr op} {a.toHex} -> {r.toHex}" bad; bad := bad + 1
      for b in xs do
        for op in [BinOp.add, .sub, .mul, .div, .fmin, .fmax] do
          checked := checked + 1
          let r := C.binEval env f op a b
          if r != okResult (e.bin env op a b) || (env == .default && r != o.bin op a b) then
            report s!"binEval {repr env} {repr op} {a.toHex} {b.toHex} -> {r.toHex}" bad; bad := bad + 1
        if noFlush then
          let P := aarch64Policy env
          let Q := C.arithPolicy env
          for rm in [env.mode, .nearestEven] do
            checked := checked + 4
            if IEEEFloat.Spec.add P f rm a b != IEEEFloat.Spec.add Q f rm a b ||
                IEEEFloat.Spec.sub P f rm a b != IEEEFloat.Spec.sub Q f rm a b ||
                IEEEFloat.Spec.mul P f rm a b != IEEEFloat.Spec.mul Q f rm a b ||
                IEEEFloat.Spec.div P f rm a b != IEEEFloat.Spec.div Q f rm a b then
              report s!"arithPolicy {repr env} {a.toHex} {b.toHex}" bad; bad := bad + 1
      if noFlush then
        checked := checked + 1
        let P := aarch64Policy env
        if IEEEFloat.Spec.sqrt P f env.mode a != IEEEFloat.Spec.sqrt (C.arithPolicy env) f env.mode a then
          report s!"arithPolicy sqrt {repr env} {a.toHex}" bad; bad := bad + 1
    for (x, y, z) in fmaTriples ys p do
      checked := checked + 1
      let r := C.fmaEval env f x y z
      if r != okResult (e.fma env x y z) || (env == .default && r != o.fma x y z) ||
          (noFlush && IEEEFloat.Spec.fma (aarch64Policy env) f env.mode x y z !=
            IEEEFloat.Spec.fma (C.arithPolicy env) f env.mode x y z) then
        report s!"fmaEval {repr env} {x.toHex} {y.toHex} {z.toHex} -> {r.toHex}" bad; bad := bad + 1
  return (checked, bad)

/-- `convertEval` between binary64, binary32 and binary16 against the C
view (FPCR = 0) and the compiled `…Env` conversions, in each of
`evalEnvs`.  Returns (checked, failures). -/
def checkConvertEval (maxReport : Nat) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  for env in evalEnvs do
    for a in specials64 ++ randoms 64 20 5 do
      checked := checked + 2
      let r32 := C.convertEval env Format.binary64 Format.binary32 a
      let r16 := C.convertEval env Format.binary64 Format.binary16 a
      if r32 != okResult ((F64.toF32Env env (.ofBits a)).map F32.toBits) ||
          (env == .default && r32 != (C.Double.toFloat (.ofBits a)).toBits) ||
          r16 != okResult ((F64.toF16Env env (.ofBits a)).map F16.toBits) then
        if bad < maxReport then IO.println s!"FAIL a64-c convertEval {repr env} double {a.toHex}"
        bad := bad + 1
    for a in specials32 ++ randoms 32 20 6 do
      checked := checked + 2
      let r64 := C.convertEval env Format.binary32 Format.binary64 a
      let r16 := C.convertEval env Format.binary32 Format.binary16 a
      if r64 != okResult ((F32.toF64Env env (.ofBits a)).map F64.toBits) ||
          (env == .default && r64 != (C.Single.toDouble (.ofBits a)).toBits) ||
          r16 != okResult ((F32.toF16Env env (.ofBits a)).map F16.toBits) then
        if bad < maxReport then IO.println s!"FAIL a64-c convertEval {repr env} float {a.toHex}"
        bad := bad + 1
  -- `NoFlush`: `FZ16` for half precision, `FZ` for every other format
  for fz in [false, true] do
    for fz16 in [false, true] do
      let env : Env := { fz, fz16 }
      for f in [Format.binary16, Format.binary32, Format.binary64, Format.binary128] do
        checked := checked + 1
        if decide (C.NoFlush env f) != (if f == Format.binary16 then !fz16 else !fz) then
          IO.println s!"FAIL a64-c NoFlush fz={fz} fz16={fz16} {repr f}"; bad := bad + 1
  return (checked, bad)

/-- The deciders of a C type's contract (the `double`/`float` instances of
`AArch64Float.C`), on bit patterns. -/
structure Deciders (f g : Format) where
  bin : BinOp → Bits f → Bits f → Bits f → Bool
  un : UnOp → Bits f → Bits f → Bool
  fma : Bits f → Bits f → Bits f → Bits f → Bool
  /-- To the other C type of the pair (`(float)` of a `double`, `(double)` of a `float`). -/
  cvt : Bits f → Bits g → Bool

def deciders64 : Deciders Format.binary64 Format.binary32 where
  bin op a b r := @decide _ (C.Double.instDecidableBinPermitted op (.ofBits a) (.ofBits b) (.ofBits r))
  un op a r := @decide _ (C.Double.instDecidableUnPermitted op (.ofBits a) (.ofBits r))
  fma x y z r := @decide _ (C.Double.instDecidableFmaPermitted (.ofBits x) (.ofBits y) (.ofBits z) (.ofBits r))
  cvt a r := @decide _ (C.Double.instDecidableToFloatPermitted (.ofBits a) (.ofBits r))

def deciders32 : Deciders Format.binary32 Format.binary64 where
  bin op a b r := @decide _ (C.Single.instDecidableBinPermitted op (.ofBits a) (.ofBits b) (.ofBits r))
  un op a r := @decide _ (C.Single.instDecidableUnPermitted op (.ofBits a) (.ofBits r))
  fma x y z r := @decide _ (C.Single.instDecidableFmaPermitted (.ofBits x) (.ofBits y) (.ofBits z) (.ofBits r))
  cvt a r := @decide _ (C.Single.instDecidableToDoublePermitted (.ofBits a) (.ofBits r))

/-- Targeted decider cases with verdicts worked out from the C contract
(C11 F.2.1, the quiet-NaN rule of `QuietRel`), not from a decider:
`(case, decider's verdict, expected verdict)`. -/
def deciderCases {f g : Format} (d : Deciders f g) (p : Probes f) (pg : Probes g) :
    List (String × Bool × Bool) :=
  let negQ : Bits f := p.qnan ||| p.negInf
  [("sqrt qNaN -> other qNaN", d.un .sqrt p.qnan p.qnan2, true),
   ("sqrt qNaN -> 1", d.un .sqrt p.qnan p.one, false),
   ("sqrt qNaN -> sNaN", d.un .sqrt p.qnan p.snan, false),
   ("sqrt -1 -> qNaN", d.un .sqrt p.negOne p.qnan2, true),
   ("sqrt -1 -> 0", d.un .sqrt p.negOne p.zero, false),
   ("sqrt sNaN -> 1", d.un .sqrt p.snan p.one, true),
   ("-1 -> -1", d.un .neg p.one p.negOne, true),
   ("-1 -> 1", d.un .neg p.one p.one, false),
   ("-qNaN -> sign flipped", d.un .neg p.qnan negQ, true),
   ("-qNaN -> other payload", d.un .neg p.qnan p.qnan2, false),
   ("fabs -1 -> 1", d.un .fabs p.negOne p.one, true),
   ("fabs -1 -> -1", d.un .fabs p.negOne p.negOne, false),
   ("1 + 1 -> 2", d.bin .add p.one p.one p.two, true),
   ("1 + 1 -> 1", d.bin .add p.one p.one p.one, false),
   ("1 / 0 -> inf", d.bin .div p.one p.zero p.inf, true),
   ("1 / 0 -> -inf", d.bin .div p.one p.zero p.negInf, false),
   ("0 / 0 -> qNaN", d.bin .div p.zero p.zero p.qnan2, true),
   ("0 / 0 -> 0", d.bin .div p.zero p.zero p.zero, false),
   ("0 / 0 -> sNaN", d.bin .div p.zero p.zero p.snan, false),
   ("sNaN + 1 -> 1", d.bin .add p.snan p.one p.one, true),
   ("1 / sNaN -> 2", d.bin .div p.one p.snan p.two, true),
   ("fmin 1 2 -> 1", d.bin .fmin p.one p.two p.one, true),
   ("fmin 1 2 -> 2", d.bin .fmin p.one p.two p.two, false),
   ("fmin qNaN 1 -> 1", d.bin .fmin p.qnan p.one p.one, true),
   ("fmin qNaN 1 -> qNaN", d.bin .fmin p.qnan p.one p.qnan, false),
   ("fmax 1 2 -> 2", d.bin .fmax p.one p.two p.two, true),
   ("fmax 1 2 -> 1", d.bin .fmax p.one p.two p.one, false),
   ("fma 0 inf 1 -> qNaN", d.fma p.zero p.inf p.one p.qnan2, true),
   ("fma 0 inf 1 -> 1", d.fma p.zero p.inf p.one p.one, false),
   ("fma 1 1 1 -> 2", d.fma p.one p.one p.one p.two, true),
   ("fma 1 1 1 -> 1", d.fma p.one p.one p.one p.one, false),
   ("fma sNaN 1 1 -> 1", d.fma p.snan p.one p.one p.one, true),
   ("fma 1 1 qNaN -> other qNaN", d.fma p.one p.one p.qnan p.qnan2, true),
   ("fma 1 1 qNaN -> sNaN", d.fma p.one p.one p.qnan p.snan, false),
   ("convert 1 -> 1", d.cvt p.one pg.one, true),
   ("convert 1 -> 2", d.cvt p.one pg.two, false),
   ("convert inf -> inf", d.cvt p.inf pg.inf, true),
   ("convert inf -> -inf", d.cvt p.inf pg.negInf, false),
   ("convert qNaN -> other qNaN", d.cvt p.qnan pg.qnan2, true),
   ("convert qNaN -> 1", d.cvt p.qnan pg.one, false),
   ("convert sNaN -> 1", d.cvt p.snan pg.one, true)]

/-- The deciders `d` on the C view's results (each must hold) and on the
results with the low bit flipped (each must agree with the core contract's
decider; some of these must fail), on the targeted `fma` triples, and on
`deciderCases`.  Returns (checked, failures). -/
def checkDeciders {f g : Format} [f.IsWF] (name : String) (o : Ops f) (d : Deciders f g)
    (xs : List (Bits f)) (cvt : Bits f → Bits g) (p : Probes f) (pg : Probes g) (maxReport : Nat) :
    IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  let mut rejected := 0
  let report (msg : String) (bad : Nat) : IO Unit :=
    if bad < maxReport then IO.println s!"FAIL a64-c {name} decider {msg}" else pure ()
  for a in xs do
    for op in [UnOp.sqrt, .neg, .fabs] do
      checked := checked + 2
      let r := o.un op a
      let r' := r ^^^ 1
      if !d.un op a r || d.un op a r' != decide ((UnOp.Permitted op) a r') then
        report s!"{repr op} {a.toHex}" bad; bad := bad + 1
      if !d.un op a r' then rejected := rejected + 1
    checked := checked + 2
    let c := cvt a
    let c' := c ^^^ 1
    if !d.cvt a c || d.cvt a c' != decide (ConvertPermitted f g a c') then
      report s!"convert {a.toHex}" bad; bad := bad + 1
    if !d.cvt a c' then rejected := rejected + 1
    for b in xs do
      for op in [BinOp.add, .sub, .mul, .div, .fmin, .fmax] do
        checked := checked + 2
        let r := o.bin op a b
        let r' := r ^^^ 1
        if !d.bin op a b r || d.bin op a b r' != decide ((BinOp.Permitted op) a b r') then
          report s!"{repr op} {a.toHex} {b.toHex}" bad; bad := bad + 1
        if !d.bin op a b r' then rejected := rejected + 1
  for (x, y, z) in fmaTriples (xs.take 6) p do
    checked := checked + 2
    let r := o.fma x y z
    let r' := r ^^^ 1
    if !d.fma x y z r || d.fma x y z r' != decide (IEEEFloat.C.FmaPermitted x y z r') then
      report s!"fma {x.toHex} {y.toHex} {z.toHex}" bad; bad := bad + 1
    if !d.fma x y z r' then rejected := rejected + 1
  for (n, got, want) in deciderCases d p pg do
    checked := checked + 1
    if got != want then report s!"{n}: {got}, expected {want}" bad; bad := bad + 1
  checked := checked + 1
  if rejected == 0 then IO.println s!"FAIL a64-c {name} deciders reject nothing"; bad := bad + 1
  return (checked, bad)

/-- Block `a64-c`. -/
def checkC (k : FaultKind := .none) (quiet : Bool := false) (maxReport : Nat := 10) :
    IO (Nat × Nat) := do
  let xs64 : List (Bits Format.binary64) := specials64 ++ randoms 64 40 1
  let xs32 : List (Bits Format.binary32) := specials32 ++ randoms 32 40 2
  let (c1, b1) ← checkFormat "double" ops64 xs64
    (fun a => let r := faultFloat (f := Format.binary32) k (C.Double.toFloat (.ofBits a)).toBits
      (r.toHex, decide (ConvertPermitted Format.binary64 Format.binary32 a r))) probes64 k quiet maxReport
  let (c2, b2) ← checkFormat "float" ops32 xs32
    (fun a => let r := faultFloat (f := Format.binary64) k (C.Single.toDouble (.ofBits a)).toBits
      (r.toHex, decide (ConvertPermitted Format.binary32 Format.binary64 a r))) probes32 k quiet maxReport
  -- the evaluation of the C operations and the deciders (never faulted)
  let s64 : List (Bits Format.binary64) := specials64
  let s32 : List (Bits Format.binary32) := specials32
  let parts : List (String × IO (Nat × Nat)) :=
    [("double binEval/unEval/fmaEval/arithPolicy", checkEvals "double" ops64 envApi64 s64 probes64 maxReport),
     ("float binEval/unEval/fmaEval/arithPolicy", checkEvals "float" ops32 envApi32 s32 probes32 maxReport),
     ("convertEval, NoFlush", checkConvertEval maxReport),
     ("double deciders", checkDeciders "double" ops64 deciders64 s64
        (fun a => (C.Double.toFloat (.ofBits a)).toBits) probes64 probes32 maxReport),
     ("float deciders", checkDeciders "float" ops32 deciders32 s32
        (fun a => (C.Single.toDouble (.ofBits a)).toBits) probes32 probes64 maxReport)]
  let mut checked := c1 + c2
  let mut bad := b1 + b2
  for (n, act) in parts do
    let (c, b) ← act
    checked := checked + c
    bad := bad + b
    if !quiet || b != 0 then IO.println s!"  a64-c {n}: {c} checked, {b} failures"
  return (checked, bad)

end HardwareFloatTest.A64C
