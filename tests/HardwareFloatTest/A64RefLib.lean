/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.RefCheck
import HardwareFloatTest.A64HwModels
import HardwareFloatTest.A64Gen

open IEEEFloat

/-!
# Cross-check of the A64 forms against the reference libraries

`refcheck --arch a64`: the AArch64 counterpart of `HardwareFloatTest.RefCheck`,
through the same oracle drivers and line protocol (`tests/ORACLES.md`).
Each oracle op is prefixed `a64.`, which makes the SoftFloat driver use its
AArch64 specialization (tininess before rounding, invalid for
`0 × ∞ + qNaN`); the FloatLib driver has a single behaviour (tininess
after rounding, invalid for `0 × ∞ + qNaN`), so for it the underflow flag
is not compared (counted as `uf-exempt=`).

The A64 forms map to IEEE operations as `AArch64Float.Spec` defines them
(Arm ARM `FPMulAdd`, `FPNeg`): `fmsub`, `fnmadd` and `fnmsub` negate their
`n` and/or `a` operands first, which the harness does on the operand bits;
`fnmul` negates the rounded product, which the harness does on the oracle's
result.  The float-to-integer forms take their rounding from the mnemonic
(`fcvtas`/`fcvtau`: ties away, oracle `rna`) and run once, under FPCR = 0;
the others run under FPCR = 0 and each `RMode`, with `FZ`, `DN`, `AHP`
clear.

Contract: result bits on every non-NaN result (a NaN must be matched by a
NaN), zero signs included; integer results unless the oracle reports
invalid (out-of-range results are compared against hardware only); the
flags IOC, DZC, OFC, UFC (SoftFloat only) and IXC, mapped to the oracle's
MXCSR layout.  Not compared: NaN payloads, IDC (never raised with `FZ`
clear) and, for FloatLib, UFC.  Not covered (no oracle operation):
`fneg`, `fabs`, `fmin`/`fmax`/`fminnm`/`fmaxnm`, `fcmp`/`fcmpe` and
`bfcvt`.
-/
namespace HardwareFloatTest.A64

open HardwareFloatTest

/-- The FPCR settings of the cross-check: `RMode` only. -/
def refEnvsA : List (String × String × Nat) := [
  ("default", "rne", 0), ("rp", "rup", 0x400000), ("rm", "rdn", 0x800000), ("rz", "rtz", 0xC00000)]

/-- The oracle form of an op: oracle op (without the `a64.` prefix), the
operand order, the operand positions negated first, whether the result is
negated, and the fixed oracle rounding (float-to-integer forms). -/
structure RefOpA where
  rop : String
  perm : List Nat
  negIn : List Nat := []
  negOut : Bool := false
  rm : Option String := none

def fmtTag : AKind → String
  | .h => "f16" | .s => "f32" | .d => "f64" | .w => "32" | .x => "64" | _ => "?"

def refOpOfA (op : AOp) : Option RefOpA :=
  let f := fmtTag op.src
  match op.mn with
  | "fadd" => some ⟨s!"{f}.add", [0, 1], [], false, none⟩
  | "fsub" => some ⟨s!"{f}.sub", [0, 1], [], false, none⟩
  | "fmul" => some ⟨s!"{f}.mul", [0, 1], [], false, none⟩
  | "fdiv" => some ⟨s!"{f}.div", [0, 1], [], false, none⟩
  | "fnmul" => some ⟨s!"{f}.mul", [0, 1], [], true, none⟩
  | "fsqrt" => some ⟨s!"{f}.sqrt", [0], [], false, none⟩
  -- `n m a` ↦ `n * m + a`
  | "fmadd" => some ⟨s!"{f}.fma", [0, 1, 2], [], false, none⟩
  | "fmsub" => some ⟨s!"{f}.fma", [0, 1, 2], [0], false, none⟩
  | "fnmadd" => some ⟨s!"{f}.fma", [0, 1, 2], [0, 2], false, none⟩
  | "fnmsub" => some ⟨s!"{f}.fma", [0, 1, 2], [2], false, none⟩
  | "fcvt" => some ⟨s!"cvt.{f}.{fmtTag op.dst}", [0], [], false, none⟩
  | "scvtf" => some ⟨s!"cvt.i{f}.{fmtTag op.dst}", [0], [], false, none⟩
  | "ucvtf" => some ⟨s!"cvt.u{f}.{fmtTag op.dst}", [0], [], false, none⟩
  | mn =>
    if toIntMns.contains mn then
      let rm := match mn.toList[4]? with
        | some 'z' => "rtz" | some 'n' => "rne" | some 'a' => "rna" | some 'm' => "rdn" | _ => "rup"
      let s := if mn.toList[5]? == some 's' then "i" else "u"
      some ⟨s!"cvti.{f}.{s}{fmtTag op.dst}", [0], [], false, some rm⟩
    else none

/-- The A64 FPSR flags in the oracle's MXCSR layout (IOC→IE, DZC→ZE,
OFC→OE, UFC→UE, IXC→PE; IDC dropped). -/
def fpsrToMx (s : Nat) : UInt8 :=
  (if s &&& 0x01 != 0 then 0x01 else 0) ||| (if s &&& 0x02 != 0 then 0x04 else 0) |||
  (if s &&& 0x04 != 0 then 0x08 else 0) ||| (if s &&& 0x08 != 0 then 0x10 else 0) |||
  (if s &&& 0x10 != 0 then 0x20 else 0)

def negBits (k : AKind) (x : Nat) : Nat := x ^^^ 2 ^ (k.width - 1)

structure RefItemA where
  op : AOp
  env : String
  cmd : Cmd
  line : String
  negOut : Bool
  supported : Bool

def refItemsA (cfg : RefConfig) (op : AOp) (r : RefOpA) (env : String × String × Nat)
    (supported : Bool) : Array RefItemA := Id.run do
  let (envName, rm, fpcr) := env
  let mut cmds : Array Cmd := if cfg.corpus then corpusCmdsA op fpcr else #[]
  let mut g := Rng.ofSeed (Rng.deriveSeed cfg.seed s!"a64ref/{op.name}/{envName}")
  for _ in [0:cfg.n] do
    let ((a, b, c), g') := randOperandsA op g
    g := g'
    cmds := cmds.push ⟨op.name, fpcr, a, b, c, 0⟩
  let rm := r.rm.getD rm
  return cmds.map fun c =>
    let xs := #[c.a, c.b, c.c]
    let xs := (List.range 3).toArray.map fun i =>
      let v := xs[i]! % 2 ^ op.src.width
      if r.negIn.contains i then negBits op.src v else v
    let line := " ".intercalate (s!"a64.{r.rop}" :: rm :: r.perm.map fun i => toHex xs[i]!)
    -- the corpus may carry a nonzero starting FPSR; the cross-check starts from 0
    ⟨op, envName, { c with fpsrIn := 0 }, line, r.negOut, supported⟩

/-- Compare an oracle answer with the expectation; `none`: nothing
comparable.  `flagMask` is in the MXCSR layout. -/
def refAgreesA (it : RefItemA) (e : Expect) (r : UInt64) (f : UInt8) (flagMask : UInt8) :
    Option Bool :=
  let k := it.op.dst
  let m : Nat := 2 ^ k.width - 1
  let r := r.toNat &&& m
  let resOk : Option Bool := e.result.bind fun x =>
    let x := x &&& m
    match k.raw? with
    | some fmt =>
      let r := if it.negOut && !fmt.isNaN r.toUInt64 then negBits k r else r
      if fmt.isNaN x.toUInt64 || fmt.isNaN r.toUInt64 then
        some (fmt.isNaN x.toUInt64 && fmt.isNaN r.toUInt64)
      else some (x == r)
    | none => if f &&& 0x01 != 0 then none else some (x == r)
  let flagOk : Option Bool := e.fpsr.map fun s => (fpsrToMx s &&& flagMask) == (f &&& flagMask)
  match resOk, flagOk with
  | none, none => none
  | a, b => some (a.getD true && b.getD true)

/-- Oracle ops each driver supports: SoftFloat every op, FloatLib the
arithmetic of the three formats (after the `a64.` prefix). -/
def driverSupportA (driver : String) (rop : String) : Bool :=
  driver == "softfloat" ||
    (rop.startsWith "f16." || rop.startsWith "f32." || rop.startsWith "f64.")

/-- As `runRef`, for the A64 forms.  `model` is `specModel` or `refModel`. -/
def runRefA64 (cfg : RefConfig) (modelName : String) (model : AOp → Cmd → Option Expect) :
    IO UInt32 := do
  let driver := cfg.driver <|> driverOfPath? cfg.oracle
  let some driver := driver
    | IO.eprintln s!"refcheck: unknown driver for oracle {cfg.oracle}; pass --driver softfloat|floatlib"
      return 2
  -- FloatLib detects tininess after rounding: its UE is not compared
  let flagMask : UInt8 := if driver == "floatlib" then 0x2D else 0x3D
  IO.println s!"arch=a64 model={modelName} oracle={cfg.oracle} driver={driver} \
    fault={cfg.fault.name} seed={cfg.seed} n={cfg.n}"
  let m : AOp → Cmd → Option Expect := fun op c =>
    let (a, b) := faultOperands cfg.fault op.name c.a c.b
    (model op { c with a := a, b := b }).map (fun e => applyFaultE cfg.fault op c.fpcr e (some a))
  let mut perOp : Std.HashMap String RefTally := {}
  let mut reported := 0
  let mut pending : Array RefItemA := #[]
  let mut keys : Array String := #[]
  let flush (pending : Array RefItemA) (perOp : Std.HashMap String RefTally) (reported : Nat) :
      IO (Std.HashMap String RefTally × Nat) := do
    let outs ← runOracle cfg.oracle (pending.map (·.line))
    let mut perOp := perOp
    let mut reported := reported
    for h : i in [0:pending.size] do
      let it := pending[i]
      let key := s!"{it.op.name} {it.env}"
      let t := perOp.getD key {}
      let ans ← match parseRef outs[i]! with
        | .ok a => pure a
        | .error e => throw (IO.userError e)
      if ans.isNone && it.supported then
        perOp := perOp.insert key { t with dropped := t.dropped + 1 }
        continue
      let verdict : Option (Bool × UInt64 × UInt8 × Expect) := do
        let (r, f) ← ans
        let e ← m it.op it.cmd
        let ok ← refAgreesA it e r f flagMask
        return (ok, r, f, e)
      match verdict with
      | none => perOp := perOp.insert key { t with skipped := t.skipped + 1 }
      | some (ok, r, f, e) =>
        let t := { t with checked := t.checked + 1, failures := t.failures + (if ok then 0 else 1),
                          exempt := t.exempt + (if flagMask &&& 0x10 == 0 then 1 else 0) }
        perOp := perOp.insert key t
        if !ok && reported < cfg.maxReport then
          reported := reported + 1
          IO.println s!"MISMATCH {it.op.name} env={it.env} [{it.line}] (driver {it.cmd.render}) \
            seed={cfg.seed}: oracle result={toHex r.toNat} flags={toHex f.toNat 2}\
            {if it.negOut then " (negated)" else ""}, {modelName} {e}"
    return (perOp, reported)
  for op in opTable do
    if let some sel := cfg.ops then
      if !sel.contains op.name then continue
    let some r := refOpOfA op | continue
    let envs := if r.rm.isSome then refEnvsA.take 1 else refEnvsA
    for env in envs do
      keys := keys.push s!"{op.name} {env.1}"
      pending := pending ++ refItemsA cfg op r env (driverSupportA driver r.rop)
      while pending.size ≥ cfg.batch do
        (perOp, reported) ← flush (pending.extract 0 cfg.batch) perOp reported
        pending := pending.extract cfg.batch pending.size
  if !pending.isEmpty then
    (perOp, reported) ← flush pending perOp reported
  let mut total : RefTally := {}
  let mut uncovered : Array String := #[]
  for key in keys do
    let t := perOp.getD key {}
    let some op := findOp? ((key.splitOn " ").headD "") | continue
    let supported := (refOpOfA op).any fun r => driverSupportA driver r.rop
    if !cfg.quiet || t.dropped > 0 then
      if t.checked + t.skipped + t.dropped > 0 then
        IO.println s!"{key}: checked={t.checked} skipped={t.skipped} failures={t.failures}\
          {if t.exempt > 0 then s!" uf-exempt={t.exempt}" else ""}\
          {if t.dropped > 0 then s!" unsupported={t.dropped}" else ""}"
    if supported && t.checked == 0 then uncovered := uncovered.push key
    total := { checked := total.checked + t.checked, skipped := total.skipped + t.skipped,
               failures := total.failures + t.failures, dropped := total.dropped + t.dropped,
               exempt := total.exempt + t.exempt }
  IO.println s!"TOTAL checked={total.checked} skipped={total.skipped} failures={total.failures} \
    errors={total.dropped} uf-exempt={total.exempt}"
  if total.dropped > 0 then
    IO.println s!"ERROR: the {driver} driver answered unsupported {total.dropped} times \
      for ops it is declared to support"
    return 3
  if total.checked == 0 then
    IO.println "ERROR: nothing was checked"
    return 4
  if !uncovered.isEmpty then
    IO.println s!"ERROR: nothing checked for supported {", ".intercalate uncovered.toList}"
    return 4
  return if total.failures == 0 then 0 else 1

end HardwareFloatTest.A64
