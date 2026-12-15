/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86FloatTest.X87ArithHw

/-!
# x87 arithmetic and comparison differential testing

`x87arithdiff` compares the milestone 20c ops of the x87 driver
(`tests/hw/x87/arith.S`, glibc's `fmal`/`sqrtl`) with `X86Float.X87`:
the registers left on the stack, the six flags, `C1`, the condition codes
of the comparisons and `ZF PF CF` of `fcomi`/`fucomi`.  Each (op, control
word) runs the edge corpus of its operand kinds, then `--n` seeded random
operand tuples, as a parallel task.

The vendor-difference check (family `vendor`) depends on the CPU vendor,
which the driver reads with `cpuid` (leaf 0): on `AuthenticAMD` it expects
`C1` left unchanged by the `fcomi` family, on `GenuineIntel` cleared as the
SDM specifies; on any other vendor it is skipped (`SKIP`, exit status 77
when it was the only thing selected).  `--vendor` overrides the reading.

Exit status (as for `x87hwdiff`): `0` every check agreed; `1` mismatches
found (the only status that counts as a detected fault); `2` bad command
line; `3` infrastructure error; `4` nothing was checked; `77` only the
vendor check was selected and this vendor has none.
-/
namespace X86FloatTest.X87Arith
open X86FloatTest.X87Hw (cwTable defaultDriver query)

structure Config where
  fault : Fault := .none
  n : Nat := 10000
  seed : UInt64 := 1
  ops : Option (List String) := none
  families : Option (List String) := none
  cws : List (String × Nat) := cwTable
  driver : System.FilePath := defaultDriver
  maxReport : Nat := 10
  corpus : Bool := true
  batch : Nat := 20000
  quiet : Bool := false
  /-- Print the time per check of each stage (generation, driver, model and
  comparison) per op. -/
  profile : Bool := false
  /-- The CPU vendor for the vendor check, in place of the driver's
  `cpuid` reading. -/
  vendor : Option String := none

structure Tally where
  checked : Nat := 0
  failures : Nat := 0
  errors : Nat := 0
  log : Array String := #[]
  genNs : Nat := 0
  drvNs : Nat := 0
  modelNs : Nat := 0

def Tally.add (s t : Tally) : Tally :=
  { checked := s.checked + t.checked, failures := s.failures + t.failures,
    errors := s.errors + t.errors, genNs := s.genNs + t.genNs, drvNs := s.drvNs + t.drvNs,
    modelNs := s.modelNs + t.modelNs }

/-- Nanoseconds per check, to 0.1 µs. -/
def usPer (ns n : Nat) : String :=
  let d := ns / (max n 1 * 100)
  s!"{d / 10}.{d % 10}"

def Tally.profile (t : Tally) : String :=
  s!"gen={usPer t.genNs t.checked} driver={usPer t.drvNs t.checked} \
    model={usPer t.modelNs t.checked} us/check"

def driverOp (cfg : Config) (op : Op) : String :=
  if cfg.fault == .late then op.name ++ "_late"
  else if cfg.fault == .pop then op.name ++ "_pop" else op.name

def runOpCw (cfg : Config) (op : Op) (cw : String × Nat) : IO Tally := do
  let mut g := Rng.ofSeed (Rng.deriveSeed cfg.seed s!"x87arith/{op.name}/{cw.1}")
  let corpus := if cfg.corpus then corpusFor op else #[]
  let mut next := 0
  let mut remaining := cfg.n
  let mut t : Tally := {}
  let dop := driverOp cfg op
  while remaining > 0 || next < corpus.size do
    let mut pending : Array (Array Nat) := corpus.extract next (next + cfg.batch)
    next := next + pending.size
    let k := min remaining (cfg.batch - pending.size)
    let t0 ← IO.monoNanosNow
    for _ in [0:k] do
      let (v, g') := (randArgs op).run g
      g := g'
      pending := pending.push v
    remaining := remaining - k
    let t1 ← IO.monoNanosNow
    let outs ← runBatchBin cfg.driver dop cw.2 pending
    let t2 ← IO.monoNanosNow
    for i in [0:pending.size] do
      let v := pending[i]!
      let o := outs[i]!
      if let .err msg := o then
        t := { t with errors := t.errors + 1 }
        if t.errors ≤ cfg.maxReport then
          t := { t with log := t.log.push s!"DRIVER ERROR [{render dop cw.2 v}]: {msg}" }
        continue
      let e := expect cfg.fault op cw.2 v
      t := { t with checked := t.checked + 1 }
      if !agrees e o then
        t := { t with failures := t.failures + 1 }
        if t.failures ≤ cfg.maxReport then
          t := { t with log := t.log.push s!"MISMATCH [{render dop cw.2 v}] seed={cfg.seed} \
            cw={cw.1}: hardware {o.render}, model {e.render}" }
    let t3 ← IO.monoNanosNow
    t := { t with genNs := t.genNs + (t1 - t0), drvNs := t.drvNs + (t2 - t1),
                  modelNs := t.modelNs + (t3 - t2) }
  return t

def runAll (cfg : Config) : IO UInt32 := do
  let cpu ← query cfg.driver "cpu" "C"
  IO.println s!"cpu: {cpu}"
  if !(cpu.splitOn " ").contains "ldbl=64/16" then
    IO.println s!"ERROR: long double is not the x87 format in 16 bytes here: {cpu}"
    return 3
  let avail := ((← query cfg.driver "ops2" "O").splitOn " ").drop 1
  let detected := ((cpu.splitOn " ").drop 1).headD ""
  let vendor := cfg.vendor.getD detected
  let amd := vendor == "AuthenticAMD"
  let known := amd || vendor == "GenuineIntel"
  let selected := (opTableFor amd).filter fun op =>
    (cfg.ops.map (·.contains op.name)).getD true &&
      (cfg.families.map (·.contains op.family)).getD true
  let mut selected := selected
  if selected.any (·.family == "vendor") then
    let src := if cfg.vendor.isSome then s!"{vendor} (--vendor; cpuid gives {detected})"
      else s!"{vendor} (cpuid)"
    if known then
      IO.println s!"vendor check: CPU vendor {src}: fcomi, fcomip, fucomi and fucomip with C1 \
        preset to 1 must leave C1 \
        {if amd then "unchanged (AMD)" else "cleared (the SDM and the specification)"}"
    else
      IO.println s!"SKIP vendor check: CPU vendor {src} is neither AuthenticAMD nor GenuineIntel"
      selected := selected.filter (·.family != "vendor")
      if selected.isEmpty then return 77
  IO.println s!"model=spec fault={cfg.fault.name} seed={cfg.seed} n={cfg.n}"
  let t0 ← IO.monoMsNow
  let mut jobs := #[]
  for op in selected do
    if !avail.contains op.name then
      IO.println s!"ERROR: the driver has no op {op.name}"
      return 3
    for cw in cfg.cws do
      jobs := jobs.push (op, cw, ← IO.asTask (runOpCw cfg op cw) (prio := .dedicated))
  let mut total : Tally := {}
  for (op, cw, task) in jobs do
    let t ← IO.ofExcept task.get
    for l in t.log do IO.println l
    if !cfg.quiet || t.failures > 0 || cfg.profile then
      let prof := if cfg.profile then " " ++ t.profile else ""
      IO.println s!"{op.name} {cw.1}: checked={t.checked} failures={t.failures}{prof}"
    total := total.add t
  let t1 ← IO.monoMsNow
  IO.println s!"TOTAL checked={total.checked} failures={total.failures} errors={total.errors} \
    ms={t1 - t0}"
  if cfg.profile then IO.println s!"PROFILE {total.profile} (summed over tasks)"
  if total.errors > 0 then
    IO.println s!"ERROR: {total.errors} driver error replies"
    return 3
  if total.checked == 0 then
    IO.println "ERROR: nothing was checked"
    return 4
  return if total.failures == 0 then 0 else 1

def parseNum (s : String) : Option Nat :=
  if s.startsWith "0x" then ofHex? s else s.toNat?

def families : List String := ["arith", "sqrt", "cmp", "vendor", "seq", "lib"]

def parseArgs (args : List String) (cfg : Config := {}) : Except String Config :=
  match args with
  | [] => .ok cfg
  | "--fault" :: v :: r => match Fault.ofString? v with
    | some k => parseArgs r { cfg with fault := k }
    | none => .error s!"unknown fault {v}"
  | "--n" :: v :: r => match parseNum v with
    | some n => parseArgs r { cfg with n := n }
    | none => .error s!"bad --n {v}"
  | "--seed" :: v :: r => match v.toNat? with
    | some n => parseArgs r { cfg with seed := n.toUInt64 }
    | none => .error s!"bad --seed {v}"
  | "--ops" :: v :: r =>
    let names := v.splitOn ","
    match names.find? (fun n => (findOp? n).isNone) with
    | some bad => .error s!"unknown op {bad}"
    | none => parseArgs r { cfg with ops := some names }
  | "--family" :: v :: r =>
    let names := v.splitOn ","
    match names.find? (fun n => !families.contains n) with
    | some bad => .error s!"unknown family {bad} ({", ".intercalate families})"
    | none => parseArgs r { cfg with families := some names }
  | "--cws" :: v :: r =>
    let names := v.splitOn ","
    match names.mapM (fun n => (cwTable.lookup n).map (n, ·)) with
    | some cs => parseArgs r { cfg with cws := cs }
    | none => .error s!"unknown control word in {v} (nearest, down, up, zero)"
  | "--driver" :: v :: r => parseArgs r { cfg with driver := v }
  | "--batch" :: v :: r => match v.toNat? with
    | some n => if n > 0 then parseArgs r { cfg with batch := n } else .error "bad --batch"
    | none => .error s!"bad --batch {v}"
  | "--max-report" :: v :: r => match v.toNat? with
    | some n => parseArgs r { cfg with maxReport := n }
    | none => .error s!"bad --max-report {v}"
  | "--no-corpus" :: r => parseArgs r { cfg with corpus := false }
  | "--quiet" :: r => parseArgs r { cfg with quiet := true }
  | "--profile" :: r => parseArgs r { cfg with profile := true }
  | "--vendor" :: v :: r => parseArgs r { cfg with vendor := some v }
  | a :: _ => .error s!"unknown argument {a}"

end X86FloatTest.X87Arith
