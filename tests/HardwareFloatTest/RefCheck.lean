import HardwareFloatTest.Fault
import HardwareFloatTest.Gen
import HardwareFloatTest.SpecModel
import Std.Data.HashMap

open IEEEFloat

/-!
# Cross-check against the reference libraries

The reference libraries (`kaznak/softfloat-lean-code`, `lean-dojo/FloatLib`)
are built with their own toolchains in `tests/.lake/reflibs` and wrapped by the
oracle drivers in `tests/reflibs/*-oracle`.  They are test oracles only and
never dependencies of this library, so they are reached through a process
and a line protocol (see `tests/ORACLES.md`):

    <op> <rm> <a> [<b> [<c>]]    →    <result-hex> <flags-hex> | unsupported

Contract: result bits on every non-NaN result (a NaN on one side and not
on the other is a mismatch), the sign of zero results, and the five IEEE
flags (MXCSR layout, without DE).  Not compared: NaN payloads, the integer
indefinite value (the result bits of a truncating conversion that the
oracle reports invalid), and the denormal-operand flag.

One exemption (`zeroInfQNaNInvalidDriver`): FloatLib signals invalid for
`fma(±0, ±∞, qNaN)`, a choice IEEE 754-2019 §7.2 leaves to the
implementation, whereas the SDM (Vol. 1 §14.5.2, Table 14-17) does not.
For the FloatLib driver, in exactly that case, the invalid flag is not
compared (the result and the other flags are; the hardware harness checks
the case); such items are counted (`ie-exempt=`), not skipped.
-/
namespace HardwareFloatTest

/-- Rounding-control environments the reference libraries can express. -/
def refEnvs : List (String × String × UInt32) := [
  ("default", "rne", 0x1F80), ("down", "rdn", 0x3F80),
  ("up", "rup", 0x5F80), ("zero", "rtz", 0x7F80)]

/-- The oracle command for an instruction: oracle op name and the operand
permutation (indices into the driver operands `a b c`). -/
def refOpOf (name : String) : Option (String × List Nat) :=
  match name with
  | "addss" => some ("f32.add", [0, 1]) | "addsd" => some ("f64.add", [0, 1])
  | "subss" => some ("f32.sub", [0, 1]) | "subsd" => some ("f64.sub", [0, 1])
  | "mulss" => some ("f32.mul", [0, 1]) | "mulsd" => some ("f64.mul", [0, 1])
  | "divss" => some ("f32.div", [0, 1]) | "divsd" => some ("f64.div", [0, 1])
  | "sqrtss" => some ("f32.sqrt", [0]) | "sqrtsd" => some ("f64.sqrt", [0])
  | "cvtss2sd" => some ("cvt.f32.f64", [0]) | "cvtsd2ss" => some ("cvt.f64.f32", [0])
  | "cvtsi2ss32" => some ("cvt.i32.f32", [0]) | "cvtsi2ss64" => some ("cvt.i64.f32", [0])
  | "cvtsi2sd32" => some ("cvt.i32.f64", [0]) | "cvtsi2sd64" => some ("cvt.i64.f64", [0])
  | "cvttss2si32" => some ("cvtt.f32.i32", [0]) | "cvttss2si64" => some ("cvtt.f32.i64", [0])
  | "cvttsd2si32" => some ("cvtt.f64.i32", [0]) | "cvttsd2si64" => some ("cvtt.f64.i64", [0])
  -- FMA3 forms: x * y + z with (x, y, z) as in `SpecModel`.
  | "vfmadd132ss" => some ("f32.fma", [0, 2, 1]) | "vfmadd132sd" => some ("f64.fma", [0, 2, 1])
  | "vfmadd213ss" => some ("f32.fma", [1, 0, 2]) | "vfmadd213sd" => some ("f64.fma", [1, 0, 2])
  | "vfmadd231ss" => some ("f32.fma", [1, 2, 0]) | "vfmadd231sd" => some ("f64.fma", [1, 2, 0])
  | _ => none

/-- The oracle ops each driver is declared to support (tests/ORACLES.md):
the SoftFloat driver every op of the protocol, the FloatLib driver the six
arithmetic operations only (its conversions answer `unsupported`).  An
`unsupported` answer for a declared op is an infrastructure error. -/
def driverSupport (driver : String) : Option (String → Bool) :=
  match driver with
  | "softfloat" => some fun _ => true
  | "floatlib" => some fun rop => rop.startsWith "f32." || rop.startsWith "f64."
  | _ => none

/-- Drivers whose library signals invalid for `fma(0, ∞, qNaN)` (FloatLib:
`Status.fma`, documented there as its IEEE 754-2019 §7.2 choice).  The
softfloat driver's specialization follows the SDM instead. -/
def zeroInfQNaNInvalidDriver (driver : String) : Bool := driver == "floatlib"

/-- The driver of an oracle path, by its directory name. -/
def driverOfPath? (oracle : System.FilePath) : Option String :=
  let s := oracle.toString
  if (s.splitOn "softfloat-oracle").length > 1 then some "softfloat"
  else if (s.splitOn "floatlib-oracle").length > 1 then some "floatlib"
  else none

structure RefConfig where
  oracle : System.FilePath := "tests/reflibs/softfloat-oracle/.lake/build/bin/softfloat-oracle"
  /-- The driver (`softfloat`, `floatlib`), whose declared support is
  enforced; `none`: inferred from `oracle`. -/
  driver : Option String := none
  fault : FaultKind := .none
  n : Nat := 2000
  seed : UInt64 := 1
  ops : Option (List String) := none
  corpus : Bool := true
  batch : Nat := 250000
  maxReport : Nat := 10
  quiet : Bool := false
  /-- `x86` (the SSE forms, `runRef`) or `a64` (the A64 forms,
  `HardwareFloatTest.A64.runRefA64`). -/
  arch : String := "x86"
  /-- For `a64`: `spec` (`AArch64Float.EnvOps`) or `ref` (`AArch64Float.Ref.EnvOps`). -/
  model : String := "spec"

/-- One cross-check item. -/
structure RefItem where
  op : OpInfo
  env : String
  cmd : HwCmd
  line : String
  /-- Whether the driver is declared to support the item's oracle op. -/
  supported : Bool
  /-- An FMA with one factor a zero, the other an infinity, and a quiet-NaN
  addend (in the oracle's operand order). -/
  zeroInfQNaN : Bool := false

/-- `x * y + z` with `0 × ∞` (either order) and `z` a quiet NaN. -/
def zeroInfQNaNCmd (op : OpInfo) (perm : List Nat) (c : HwCmd) : Bool := Id.run do
  let some f := RawFmt.ofKind op.src | return false
  let xs := #[c.a, c.b, c.c]
  let (x, y, z) := (xs[perm[0]!]!, xs[perm[1]!]!, xs[perm[2]!]!)
  return ((f.isZero x && f.isInfinite y) || (f.isInfinite x && f.isZero y)) &&
    f.isNaN z && (z &&& f.quietBit) != 0

def renderRef (rop : String) (rm : String) (perm : List Nat) (c : HwCmd) : String :=
  let xs := #[c.a, c.b, c.c]
  " ".intercalate (rop :: rm :: perm.map fun i => toHex xs[i]!.toNat)

/-- Parse an oracle answer: `some (result, flags)` or `none` (unsupported). -/
def parseRef (s : String) : Except String (Option (UInt64 × UInt8)) :=
  match s.trimAscii.toString.splitOn " " with
  | ["unsupported"] => .ok none
  | [r, f] => match ofHex? r, ofHex? f with
    | some r, some f => .ok (some (r.toUInt64, f.toUInt8))
    | _, _ => .error s!"bad oracle line: {s}"
  | _ => .error s!"bad oracle line: {s}"

def runOracle (oracle : System.FilePath) (lines : Array String) : IO (Array String) := do
  let input := "\n".intercalate lines.toList ++ "\n"
  let out ← IO.Process.output { cmd := oracle.toString } (some input)
  if out.exitCode != 0 then
    throw <| IO.userError s!"oracle exited with {out.exitCode}: {out.stderr}"
  let ls := (out.stdout.splitOn "\n").filter (· ≠ "")
  if ls.length != lines.size then
    throw <| IO.userError s!"oracle returned {ls.length} lines for {lines.size} commands"
  return ls.toArray

/-- Flags the reference libraries report: all but DE. -/
def refFlagMask : UInt8 := 0x3D

/-- Compare an oracle answer with the model's prediction.
`none`: nothing comparable; `some ok`. -/
def refAgrees (op : OpInfo) (e : Expect) (r : UInt64) (f : UInt8) : Option Bool :=
  let m := widthMask op.dst
  let r := r &&& m
  let resOk : Option Bool := e.result.bind fun x =>
    let x := x &&& m
    match RawFmt.ofKind op.dst with
    | some fmt =>
      -- non-NaN results compared bit for bit (zero signs included); a NaN
      -- is required to be matched by a NaN, its payload is not compared
      if fmt.isNaN x || fmt.isNaN r then some (fmt.isNaN x && fmt.isNaN r) else some (x == r)
    | none =>
      -- integer results: the indefinite value is checked against hardware only
      if f &&& 0x01 != 0 then none else some (x == r)
  let flagOk : Option Bool := e.flags.map fun ef => (ef &&& refFlagMask) == (f &&& refFlagMask)
  match resOk, flagOk with
  | none, none => none
  | a, b => some (a.getD true && b.getD true)

/-- The items of one op in one environment: corpus, then seeded random. -/
def refItems (cfg : RefConfig) (op : OpInfo) (rop : String) (perm : List Nat)
    (env : String × String × UInt32) (supported : Bool) : Array RefItem := Id.run do
  let (envName, rm, mx) := env
  let mut cmds : Array HwCmd := if cfg.corpus then corpusCmds op mx else #[]
  let mut g := Rng.ofSeed (Rng.deriveSeed cfg.seed s!"ref/{op.name}/{envName}")
  for _ in [0:cfg.n] do
    let ((a, b, c), g') := randOperands op g
    g := g'
    cmds := cmds.push ⟨op.name, mx, a, b, c⟩
  return cmds.map fun c =>
    ⟨op, envName, c, renderRef rop rm perm c, supported, op.fma && zeroInfQNaNCmd op perm c⟩

structure RefTally where
  checked : Nat := 0
  skipped : Nat := 0
  failures : Nat := 0
  /-- `unsupported` answers for an op the driver is declared to support. -/
  dropped : Nat := 0
  /-- Items whose invalid flag is exempt (`fma(±0, ±∞, qNaN)` on FloatLib). -/
  exempt : Nat := 0

structure RefState where
  perOp : Std.HashMap String RefTally := {}
  reported : Nat := 0

/-- Send a chunk of items to the oracle and compare its answers.  With
`adjust` (a `zeroInfQNaNInvalidDriver`), the invalid flag of an
`fma(±0, ±∞, qNaN)` item is not compared. -/
def checkChunk (cfg : RefConfig) (m : Model) (adjust : Bool) (chunk : Array RefItem)
    (st : RefState) : IO RefState := do
  let outs ← runOracle cfg.oracle (chunk.map (·.line))
  let mut st := st
  for h : i in [0:chunk.size] do
    let it := chunk[i]
    let key := s!"{it.op.name} {it.env}"
    let t := st.perOp.getD key {}
    let ans ← match parseRef outs[i]! with
      | .ok a => pure a
      | .error e => throw (IO.userError e)
    if ans.isNone && it.supported then
      st := { st with perOp := st.perOp.insert key { t with dropped := t.dropped + 1 } }
      continue
    let adj := adjust && it.zeroInfQNaN
    let t := if adj then { t with exempt := t.exempt + 1 } else t
    let verdict : Option (Bool × UInt64 × UInt8 × Expect) := do
      let (r, f) ← ans
      let e ← m it.op it.cmd
      let ok ← if adj then
          refAgrees it.op { e with flags := e.flags.map (· &&& ~~~0x01) } r (f &&& ~~~0x01)
        else refAgrees it.op e r f
      return (ok, r, f, e)
    match verdict with
    | none =>
      st := { st with perOp := st.perOp.insert key { t with skipped := t.skipped + 1 } }
    | some (ok, r, f, e) =>
      let t := { t with checked := t.checked + 1, failures := t.failures + (if ok then 0 else 1) }
      st := { st with perOp := st.perOp.insert key t }
      if !ok && st.reported < cfg.maxReport then
        st := { st with reported := st.reported + 1 }
        IO.println s!"MISMATCH {it.op.name} env={it.env} [{it.line}] seed={cfg.seed}: \
          oracle result={toHex r.toNat} flags={toHex f.toNat 2}\
          {if adj then " (IE not compared)" else ""}, spec {e}"
  return st

/-- Exit status: 0 pass, 1 mismatches only, 2 usage (including an oracle
whose driver is unknown), 3 infrastructure (the driver answered
`unsupported` for an op it is declared to support), 4 nothing checked, or
nothing checked for some selected op the driver supports.  Oracle failures
(missing driver, nonzero exit, malformed or missing lines) are thrown as
I/O errors, which `main` reports as status 3. -/
def runRef (cfg : RefConfig) (model : Model) : IO UInt32 := do
  let m := cfg.fault.apply model
  let driver := cfg.driver <|> driverOfPath? cfg.oracle
  let some supports := driver.bind driverSupport
    | IO.eprintln s!"refcheck: unknown driver for oracle {cfg.oracle}; pass --driver softfloat|floatlib"
      return 2
  let adjust := driver.any zeroInfQNaNInvalidDriver
  IO.println s!"oracle={cfg.oracle} driver={driver.getD "?"} fault={cfg.fault.name} seed={cfg.seed} n={cfg.n}"
  let mut st : RefState := {}
  -- Items are generated per op and environment and sent in chunks of
  -- `batch` lines, so memory stays bounded and the oracle is started rarely.
  let mut pending : Array RefItem := #[]
  for op in opTable do
    if let some sel := cfg.ops then
      if !sel.contains op.name then continue
    let some (rop, perm) := refOpOf op.name | continue
    for env in refEnvs do
      pending := pending ++ refItems cfg op rop perm env (supports rop)
      while pending.size ≥ cfg.batch do
        st ← checkChunk cfg m adjust (pending.extract 0 cfg.batch) st
        pending := pending.extract cfg.batch pending.size
  if !pending.isEmpty then
    st ← checkChunk cfg m adjust pending st
  let mut total : RefTally := {}
  let mut uncovered : Array String := #[]
  for op in opTable do
    let some (rop, _) := refOpOf op.name | continue
    for (envName, _, _) in refEnvs do
      let some t := st.perOp.get? s!"{op.name} {envName}" | continue
      if !cfg.quiet || t.dropped > 0 then
        IO.println s!"{op.name} {envName}: checked={t.checked} skipped={t.skipped} \
          failures={t.failures}{if t.exempt > 0 then s!" ie-exempt={t.exempt}" else ""}\
          {if t.dropped > 0 then s!" unsupported={t.dropped}" else ""}"
      if supports rop && t.checked == 0 then uncovered := uncovered.push s!"{op.name} {envName}"
      total := { checked := total.checked + t.checked, skipped := total.skipped + t.skipped,
                 failures := total.failures + t.failures, dropped := total.dropped + t.dropped,
                 exempt := total.exempt + t.exempt }
  IO.println s!"TOTAL checked={total.checked} skipped={total.skipped} failures={total.failures} \
    errors={total.dropped} ie-exempt={total.exempt}"
  if total.dropped > 0 then
    IO.println s!"ERROR: the {driver.getD "?"} driver answered unsupported {total.dropped} times \
      for ops it is declared to support"
    return 3
  if total.checked == 0 then
    IO.println "ERROR: nothing was checked"
    return 4
  if !uncovered.isEmpty then
    IO.println s!"ERROR: nothing checked for supported {", ".intercalate uncovered.toList}"
    return 4
  return if total.failures == 0 then 0 else 1

def parseRefArgs (args : List String) (cfg : RefConfig := {}) : Except String RefConfig :=
  match args with
  | [] => .ok cfg
  | "--oracle" :: v :: r => parseRefArgs r { cfg with oracle := v }
  | "--driver" :: v :: r =>
    if (driverSupport v).isSome then parseRefArgs r { cfg with driver := some v }
    else .error s!"unknown driver {v} (softfloat, floatlib)"
  | "--fault" :: v :: r => match FaultKind.ofString? v with
    | some k => parseRefArgs r { cfg with fault := k }
    | none => .error s!"unknown fault {v}"
  | "--n" :: v :: r => match v.toNat? with
    | some n => parseRefArgs r { cfg with n := n }
    | none => .error s!"bad --n {v}"
  | "--seed" :: v :: r => match v.toNat? with
    | some n => parseRefArgs r { cfg with seed := n.toUInt64 }
    | none => .error s!"bad --seed {v}"
  | "--batch" :: v :: r => match v.toNat? with
    | some n => if n == 0 then .error "bad --batch 0" else parseRefArgs r { cfg with batch := n }
    | none => .error s!"bad --batch {v}"
  | "--ops" :: v :: r => parseRefArgs r { cfg with ops := some (v.splitOn ",") }
  | "--no-corpus" :: r => parseRefArgs r { cfg with corpus := false }
  | "--quiet" :: r => parseRefArgs r { cfg with quiet := true }
  | "--arch" :: v :: r =>
    if v == "x86" || v == "a64" then parseRefArgs r { cfg with arch := v }
    else .error s!"unknown arch {v} (x86, a64)"
  | "--model" :: v :: r =>
    if v == "spec" || v == "ref" then parseRefArgs r { cfg with model := v }
    else .error s!"unknown model {v} (spec, ref)"
  | a :: _ => .error s!"unknown argument {a}"

end HardwareFloatTest
