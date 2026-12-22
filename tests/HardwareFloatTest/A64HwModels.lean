/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Float
import HardwareFloatTest.A64Hw
import HardwareFloatTest.A64Kat
import HardwareFloatTest.A64Examples
import HardwareFloatTest.A64ApiModel

open IEEEFloat

/-!
# Models of the A64 hardware driver

A model predicts the driver's reply to a command (`Expect`); `none` means
it does not cover the command.

* `spec`: the specification, `AArch64Float.EnvOps` (`HardwareFloatTest.A64.model`,
  default `TrapImpl`): destination and whole FPSR;
* `ref`: the reference implementation, `AArch64Float.Ref.EnvOps` (the same
  contract);
* `api`: the public API (`HardwareFloatTest.A64.ApiModel`), compiled through the
  `@[csimp]` hooks, so the reference implementation as a consumer runs it;
* `host`: Lean core's `Float`/`Float32` (and the integer-to-float
  conversions of `Int32`/`Int64`/`UInt32`/`UInt64`), which run on the
  machine's own floating-point unit: `fadd fsub fmul fdiv fsqrt` at S and
  D, `fcvt` between S and D, `scvtf`/`ucvtf` to S and D; FPCR = 0 only;
  result bits only, and only for non-NaN results; no flags;
* `kat`: the driver self-check's known answers (`HardwareFloatTest.A64.kats`)
  and the AArch64 bit examples of `docs/SPEC.md` §18
  (`HardwareFloatTest.A64.examples`), hand-derived from the Arm ARM, and a few
  operand-swapped twins (`twins`), run as extra commands with their own
  FPCR and starting FPSR.

Fault variants (`HardwareFloatTest.FaultKind`) act as in the A64 known-answer
block: `swap` exchanges `a` and `b` of two- and three-operand instructions
only; `ulp` adds one to a finite nonzero floating-point result or an integer
result; `nan` changes the payload of a NaN result (never of an alternative
half result, which has no NaN); `zerosign` flips the sign of a zero
floating-point result; `flag` flips `IXC` in the expected FPSR (bit 4, the
A64 layout).
-/
namespace HardwareFloatTest.A64

open IEEEFloat AArch64Float

/-- A modelled reply as an expectation. -/
def Reply.toExpect : Reply → Expect
  | .ok r s => { result := some r, fpsr := some s }
  | .trap rep s =>
    { result := none, fpsr := some s, trap := true, reported := some (fpsrOfFlags rep).toNat }

/-- The specification model. -/
def specModel (op : AOp) (c : Cmd) : Option Expect :=
  (model op.name c.fpcr c.a c.b c.c c.fpsrIn).map Reply.toExpect

/-- The reference implementation as a model of the driver's commands (as
`HardwareFloatTest.A64.model`, with `AArch64Float.Ref.EnvOps`). -/
def refReply (op : String) (fpcr a b c fpsrIn : Nat) (impl : TrapImpl := {}) : Option Reply := do
  let env := Env.ofFPCR (BitVec.ofNat 64 fpcr)
  match op.splitOn "_" with
  | [mn, p] =>
    if mn == "fcvt" then
      match p.toList with
      | [s, '2', d] =>
        let src ← fmtOf? s.toString
        let dst ← fmtOf? d.toString
        return ofOutcome BitVec.toNat fpsrIn (Ref.EnvOps.fcvt impl env src dst (bv src a))
      | _ => none
    else if mn == "scvtf" || mn == "ucvtf" then
      match p.toList with
      | [r, '2', d] =>
        let dst ← fmtOf? d.toString
        let w ← if r == 'w' then some 32 else if r == 'x' then some 64 else none
        let x := BitVec.ofNat w a
        return ofOutcome BitVec.toNat fpsrIn
          (if mn == "scvtf" then Ref.EnvOps.scvtf impl dst env x else Ref.EnvOps.ucvtf impl dst env x)
      | _ => none
    else if mn.startsWith "fcvt" && mn.length == 6 then
      match p.toList with
      | [s, '2', r] =>
        let src ← fmtOf? s.toString
        let w ← if r == 'w' then some 32 else if r == 'x' then some 64 else none
        let rm ← match mn.toList[4]? with
          | some 'z' => some RoundingMode.towardZero | some 'n' => some .nearestEven
          | some 'a' => some .nearestAway | some 'm' => some .down | some 'p' => some .up
          | _ => none
        let signed ← match mn.toList[5]? with
          | some 's' => some true | some 'u' => some false | _ => none
        return ofOutcome BitVec.toNat fpsrIn (Ref.EnvOps.toFixed impl src env rm signed w (bv src a))
      | _ => none
    else if mn == "fcmp" || mn == "fcmpe" then
      let f ← fmtOf? p
      return ofOutcome BitVec.toNat fpsrIn
        (if mn == "fcmp" then Ref.EnvOps.fcmp impl f env (bv f a) (bv f b)
         else Ref.EnvOps.fcmpe impl f env (bv f a) (bv f b))
    else if let some (rm, exact, n) := frintKind? mn then
      -- FRINT* has no separate reference implementation: the specification.
      let f ← fmtOf? p
      let rm := rm.getD env.mode
      return ofOutcome BitVec.toNat fpsrIn <| match n with
        | none => EnvOps.frint impl f env rm exact (bv f a)
        | some n => EnvOps.frintN impl f env rm exact n (bv f a)
    else
      let f ← fmtOf? p
      let x := bv f a
      let y := bv f b
      let z := bv f c
      let o : Outcome (Bits f) ← match mn with
        | "fadd" => some (Ref.EnvOps.fadd impl f env x y)
        | "fsub" => some (Ref.EnvOps.fsub impl f env x y)
        | "fmul" => some (Ref.EnvOps.fmul impl f env x y)
        | "fdiv" => some (Ref.EnvOps.fdiv impl f env x y)
        | "fnmul" => some (Ref.EnvOps.fnmul impl f env x y)
        | "fsqrt" => some (Ref.EnvOps.fsqrt impl f env x)
        | "fmadd" => some (Ref.EnvOps.fmadd impl f env x y z)
        | "fmsub" => some (Ref.EnvOps.fmsub impl f env x y z)
        | "fnmadd" => some (Ref.EnvOps.fnmadd impl f env x y z)
        | "fnmsub" => some (Ref.EnvOps.fnmsub impl f env x y z)
        | "fneg" => some (Ref.EnvOps.fneg f x)
        | "fabs" => some (Ref.EnvOps.fabs f x)
        | "fmin" => some (Ref.EnvOps.fmin impl f env x y)
        | "fmax" => some (Ref.EnvOps.fmax impl f env x y)
        | "fminnm" => some (Ref.EnvOps.fminnm impl f env x y)
        | "fmaxnm" => some (Ref.EnvOps.fmaxnm impl f env x y)
        | _ => none
      return ofOutcome BitVec.toNat fpsrIn o
  | ["bfcvt"] => return ofOutcome BitVec.toNat fpsrIn (Ref.EnvOps.bfcvt impl env (bv _ a))
  | _ => none

/-- The reference model. -/
def refModel (op : AOp) (c : Cmd) : Option Expect :=
  (refReply op.name c.fpcr c.a c.b c.c c.fpsrIn).map Reply.toExpect

/-- The trapped-exception choices that expose the permitted trap states:
reporting every enabled exception gives the enabled trappable exceptions
raised, and writing both the untrapped and the trapped ones gives every
flag raised. -/
def exposeImpl : TrapImpl := { reportAll := true, writeUntrapped := true, restoreFPSR := false }

/-- The trap states the specification permits for a command
(`Outcome.Permitted`); `none` if it does not trap. -/
def trapPermit (op : AOp) (c : Cmd) : Option TrapPermit :=
  match model op.name c.fpcr c.a c.b c.c 0 exposeImpl with
  | some (.trap rep s) => some ⟨(fpsrOfFlags rep).toNat, s⟩
  | _ => none

/-! ## The host model -/

def hf64 (x : Nat) : Float := Float.ofBits x.toUInt64
def hf32 (x : Nat) : Float32 := Float32.ofBits x.toUInt32

/-- Lean core's `Float`/`Float32` on the machine running the test: FPCR = 0,
non-NaN result bits only. -/
def hostModel (op : AOp) (c : Cmd) : Option Expect := do
  if c.fpcr != 0 then none
  let r : Nat ← match op.name with
    | "fadd_d" => some (hf64 c.a + hf64 c.b).toBits.toNat
    | "fsub_d" => some (hf64 c.a - hf64 c.b).toBits.toNat
    | "fmul_d" => some (hf64 c.a * hf64 c.b).toBits.toNat
    | "fdiv_d" => some (hf64 c.a / hf64 c.b).toBits.toNat
    | "fsqrt_d" => some (hf64 c.a).sqrt.toBits.toNat
    | "fadd_s" => some (hf32 c.a + hf32 c.b).toBits.toNat
    | "fsub_s" => some (hf32 c.a - hf32 c.b).toBits.toNat
    | "fmul_s" => some (hf32 c.a * hf32 c.b).toBits.toNat
    | "fdiv_s" => some (hf32 c.a / hf32 c.b).toBits.toNat
    | "fsqrt_s" => some (hf32 c.a).sqrt.toBits.toNat
    | "fcvt_s2d" => some (hf32 c.a).toFloat.toBits.toNat
    | "fcvt_d2s" => some (hf64 c.a).toFloat32.toBits.toNat
    | "scvtf_x2d" => some c.a.toUInt64.toInt64.toFloat.toBits.toNat
    | "scvtf_w2d" => some c.a.toUInt32.toInt32.toFloat.toBits.toNat
    | "scvtf_x2s" => some c.a.toUInt64.toInt64.toFloat32.toBits.toNat
    | "scvtf_w2s" => some c.a.toUInt32.toInt32.toFloat32.toBits.toNat
    | "ucvtf_x2d" => some c.a.toUInt64.toFloat.toBits.toNat
    | "ucvtf_w2d" => some c.a.toUInt32.toFloat.toBits.toNat
    | "ucvtf_x2s" => some c.a.toUInt64.toFloat32.toBits.toNat
    | "ucvtf_w2s" => some c.a.toUInt32.toFloat32.toBits.toNat
    | _ => none
  let f ← op.dst.raw?
  if f.isNaN r.toUInt64 then none
  return { result := some r, fpsr := none }

/-- The native path as a model (`native`): the default-environment
binary32 and binary64 arithmetic (`F64.add`, …, `F32.madd`) and the
integer conversions (`ucvtf`, `scvtf`: `F64.ofUInt32`, …, `F32.ofInt64`;
`fcvtzs`, `fcvtzu`: `F64.cvtzs32`, …, `F32.cvtzu64`), each compiled
through its `@[csimp]` hook to the native entry point (`AArch64Float.Native`):
the host operation, or the integer implementation for a NaN result.
Contract: FPCR = 0, any FPSR; the whole result, NaN sign and payload
included; no FPSR, since the default-environment functions return no flags. -/
def nativeModel (op : AOp) (c : Cmd) : Option Expect := do
  if c.fpcr != 0 then none
  let d (x : Nat) : F64 := .ofBits (BitVec.ofNat 64 x)
  let s (x : Nat) : F32 := .ofBits (BitVec.ofNat 32 x)
  let i32 (x : Nat) := Int32.ofBitVec (BitVec.ofNat 32 x)
  let i64 (x : Nat) := Int64.ofBitVec (BitVec.ofNat 64 x)
  let u32 (x : Nat) := UInt32.ofBitVec (BitVec.ofNat 32 x)
  let u64 (x : Nat) := UInt64.ofBitVec (BitVec.ofNat 64 x)
  let r : Nat ← match op.name with
    | "fadd_d" => some (AArch64Float.F64.add (d c.a) (d c.b)).toBits.toNat
    | "fsub_d" => some (AArch64Float.F64.sub (d c.a) (d c.b)).toBits.toNat
    | "fmul_d" => some (AArch64Float.F64.mul (d c.a) (d c.b)).toBits.toNat
    | "fdiv_d" => some (AArch64Float.F64.div (d c.a) (d c.b)).toBits.toNat
    | "fsqrt_d" => some (AArch64Float.F64.sqrt (d c.a)).toBits.toNat
    | "fmadd_d" => some (AArch64Float.F64.madd (d c.a) (d c.b) (d c.c)).toBits.toNat
    | "fadd_s" => some (AArch64Float.F32.add (s c.a) (s c.b)).toBits.toNat
    | "fsub_s" => some (AArch64Float.F32.sub (s c.a) (s c.b)).toBits.toNat
    | "fmul_s" => some (AArch64Float.F32.mul (s c.a) (s c.b)).toBits.toNat
    | "fdiv_s" => some (AArch64Float.F32.div (s c.a) (s c.b)).toBits.toNat
    | "fsqrt_s" => some (AArch64Float.F32.sqrt (s c.a)).toBits.toNat
    | "fmadd_s" => some (AArch64Float.F32.madd (s c.a) (s c.b) (s c.c)).toBits.toNat
    | "ucvtf_w2d" => some (AArch64Float.F64.ofUInt32 (u32 c.a)).toBits.toNat
    | "ucvtf_x2d" => some (AArch64Float.F64.ofUInt64 (u64 c.a)).toBits.toNat
    | "ucvtf_w2s" => some (AArch64Float.F32.ofUInt32 (u32 c.a)).toBits.toNat
    | "ucvtf_x2s" => some (AArch64Float.F32.ofUInt64 (u64 c.a)).toBits.toNat
    | "scvtf_w2d" => some (AArch64Float.F64.ofInt32 (i32 c.a)).toBits.toNat
    | "scvtf_x2d" => some (AArch64Float.F64.ofInt64 (i64 c.a)).toBits.toNat
    | "scvtf_w2s" => some (AArch64Float.F32.ofInt32 (i32 c.a)).toBits.toNat
    | "scvtf_x2s" => some (AArch64Float.F32.ofInt64 (i64 c.a)).toBits.toNat
    | "fcvtzs_d2w" => some (AArch64Float.F64.cvtzs32 (d c.a)).toBitVec.toNat
    | "fcvtzs_d2x" => some (AArch64Float.F64.cvtzs64 (d c.a)).toBitVec.toNat
    | "fcvtzu_d2w" => some (AArch64Float.F64.cvtzu32 (d c.a)).toBitVec.toNat
    | "fcvtzu_d2x" => some (AArch64Float.F64.cvtzu64 (d c.a)).toBitVec.toNat
    | "fcvtzs_s2w" => some (AArch64Float.F32.cvtzs32 (s c.a)).toBitVec.toNat
    | "fcvtzs_s2x" => some (AArch64Float.F32.cvtzs64 (s c.a)).toBitVec.toNat
    | "fcvtzu_s2w" => some (AArch64Float.F32.cvtzu32 (s c.a)).toBitVec.toNat
    | "fcvtzu_s2x" => some (AArch64Float.F32.cvtzu64 (s c.a)).toBitVec.toNat
    | _ => none
  return { result := some r, fpsr := none }

/-! ## The known answers -/

def Kat.cmd (k : Kat) : Cmd := ⟨k.op, k.fpcr, k.a, k.b, k.c, k.fpsrIn⟩

def Kat.expect (k : Kat) : Expect :=
  match k.fault with
  | none => { result := some k.result, fpsr := some k.fpsr }
  | some c => { result := none, fpsr := none, trap := true, cause := some c }

/-- Known answers with the operands of an asymmetric known answer (of
`kats` or `examples`) exchanged, derived by hand from the same rules, so
that under the `swap` fault the model's expectation for one order is
compared with the hardware's result for the other: two quiet NaNs give the
first, quieted (`FPProcessNaNs`); `fcmp(2, 1)` is greater (`0010`); and
`1 - 2`, `2 - 1`. -/
def twins : List Kat := [
  ex "two qNaNs, swapped: the first" "fadd_s" 0 0xffc00003 0x7fc00002 0 0xffc00003 0,
  ex "fcmp(2, 1) greater" "fcmp_d" 0 0x4000000000000000 0x3ff0000000000000 0 0x2 0,
  ex "1 - 2 = -1" "fsub_s" 0 0x3f800000 0x40000000 0 0xbf800000 0,
  ex "2 - 1 = 1" "fsub_s" 0 0x40000000 0x3f800000 0 0x3f800000 0,
  ex "fmin(qNaN, qNaN'): the first" "fmin_d" 0 0x7ff8000000000005 0xfff8000000000006 0
    0x7ff8000000000005 0,
  ex "fmin(qNaN', qNaN): the first" "fmin_d" 0 0xfff8000000000006 0x7ff8000000000005 0
    0xfff8000000000006 0]

/-- Every known answer the hardware harness runs. -/
def allKats : List Kat := kats ++ examples ++ twins

/-- The known-answer model: covers exactly the commands of `allKats`. -/
def katModel (_ : AOp) (c : Cmd) : Option Expect :=
  (allKats.find? fun k => k.cmd == c).map Kat.expect

/-- The known-answer commands of an op. -/
def katCmds (op : AOp) : Array Cmd :=
  ((allKats.filter (·.op == op.name)).map Kat.cmd).toArray

/-! ## Fault variants -/

/-- A fault variant applied to an expectation (`swap` is applied to the
operands, by `faultOperands`).  A missing FPSR (the host model) stays
missing; a trap is left alone. -/
def applyFaultE (k : FaultKind) (op : AOp) (fpcr : Nat) (e : Expect) (a : Option Nat := none) :
    Expect :=
  if e.trap then e else
  match e.result with
  | none => e
  | some r =>
    match applyFault k op.name fpcr (.ok r (e.fpsr.getD 0)) a with
    | .ok r' s' => { e with result := some r', fpsr := e.fpsr.map fun _ => s' }
    | .trap .. => e

end HardwareFloatTest.A64
