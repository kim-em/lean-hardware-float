/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.A64HwModels
import HardwareFloatTest.A64Gen

/-!
# A64 hardware differential testing harness (`a64hwdiff`)

The AArch64 counterpart of `HardwareFloatTest.HwDiff`: each selected op of
`tests/hw/a64` is run on the corpus (`corpusCmdsA`), on the model's extra
commands (the known answers, for model `kat`) and on seeded random operands,
under each selected FPCR setting, and every reply is compared with the
model: the whole 64-bit destination and the whole FPSR (or, for model
`host`, the non-NaN result only).  Commands run in batches through the
driver, one process per batch, so the harness needs only the driver binary
on the machine under test.

A `U` reply (the machine cannot run the command: a trap enable that does
not stick, a missing `FEAT_FP16`/`FEAT_BF16`) is counted as `uncovered`,
never as a check; ops the CPU cannot run are skipped with a notice.

Exit status of `a64hwdiff`:
* `0`: every check agreed;
* `1`: the run completed and found model mismatches (and nothing else went
  wrong): the only status that counts as a detected fault;
* `2`: bad command line;
* `3`: infrastructure error (driver missing or crashed, error replies,
  malformed replies, other I/O errors);
* `77` with a `SKIP` line: `--envs traps` on a machine where no trap
  enable sticks (no setting to run);
* `4`: a supported op missed its random-input budget in some selected
  setting (`budgetMet`: a `U` reply not explained by missing trap support
  or, for a command setting `FZ16`, a CPU without `FEAT_FP16`,
  or a skip by a model that predicts every command), an explicitly
  requested op or setting got no checks, or nothing at all was checked.
  Ops the CPU does not advertise (a missing `FEAT_FP16`/`FEAT_BF16`) are
  skipped with a notice and not counted.
-/
namespace HardwareFloatTest.A64

open HardwareFloatTest

/-- The grid of FPCR control settings that need no trap support: each of
the four `RMode` values with each combination of `FZ`, `FZ16`, `DN` and
`AHP` (64 settings).  A setting's name lists its `RMode` (omitted for
`RN`) and its set controls in the order `fz`, `fz16`, `dn`, `ahp`, joined
by `-`; `default` is FPCR = 0. -/
def gridEnvs : List (String × Nat) := Id.run do
  let mut out := #[]
  for (rn, rv) in [("", 0), ("rp", 0x400000), ("rm", 0x800000), ("rz", 0xC00000)] do
    for i in [0:16] do
      let ctl := [("fz", 0x1000000), ("fz16", 0x80000), ("dn", 0x2000000), ("ahp", 0x4000000)]
      let on := (ctl.zipIdx).filter fun (_, k) => (i >>> k) % 2 == 1
      let names := (if rn.isEmpty then [] else [rn]) ++ on.map (·.1.1)
      let v := on.foldl (fun acc ((_, b), _) => acc ||| b) rv
      out := out.push ((if names.isEmpty then "default" else "-".intercalate names), v)
  return out.toList

/-- Named settings with trap enables (selectable by name): answered
`U traps` where they do not stick. -/
def trapEnvs : List (String × Nat) := [
  ("ioe", 0x100), ("dze", 0x200), ("ofe", 0x400), ("ufe", 0x800), ("ixe", 0x1000),
  ("ide", 0x8000), ("fz-ufe", 0x1000800), ("fz-ide-ioe", 0x1008100),
  ("all-traps", 0x9F00), ("rz-fz-dn-all-traps", 0x3C09F00), ("fz16-ufe-ixe", 0x81800),
  ("ahp-ioe-ufe", 0x4000900), ("rp-ofe-ixe", 0x401400), ("rm-fz-ufe-ixe", 0x1801800),
  ("dn-ioe", 0x2000100), ("fz-fz16-dn-ahp-ide-dze", 0x7088200)]

/-- The trap grid of a machine whose sticking enables are `mask`
(`--envs traps`): every nonempty combination of the sticking enables with
every combination of the controls that change which exceptions an
instruction raises or traps on (`FZ`, `FZ16`, `DN`, `AHP`, and `RMode`
`RN` or `RZ`: the directed modes change overflow and inexact).  Named as
the grid, then the enables (`rz-fz-ixe`).  Empty if no enable sticks. -/
def trapGridEnvs (mask : Nat) : List (String × Nat) := Id.run do
  let enables := [("ioe", 0x100), ("dze", 0x200), ("ofe", 0x400), ("ufe", 0x800),
    ("ixe", 0x1000), ("ide", 0x8000)].filter fun (_, b) => mask &&& b != 0
  let ctls := gridEnvs.filter fun (_, v) => v &&& 0xC00000 == 0 || v &&& 0xC00000 == 0xC00000
  let mut out := #[]
  for i in [1:2 ^ enables.length] do
    let on := (enables.zipIdx).filter fun (_, k) => (i >>> k) % 2 == 1
    let en := on.foldl (fun acc ((_, b), _) => acc ||| b) 0
    let enName := "-".intercalate (on.map (·.1.1))
    for (cn, cv) in ctls do
      out := out.push ((if cn == "default" then enName else cn ++ "-" ++ enName), cv ||| en)
  return out.toList

/-- Named FPCR settings (`AH`, `FIZ`, `NEP` clear): the grid, two older
aliases, and the named trap settings.  `--envs all` (or `grid`) selects
the grid; `--envs traps` selects the trap grid of the machine
(`trapGridEnvs` of its sticking enables). -/
def envTable : List (String × Nat) :=
  gridEnvs ++ [("fz-rm", 0x1800000), ("fz-fz16-dn-ahp-rz", 0x7C80000)] ++ trapEnvs

def nonTrapEnvs : List (String × Nat) := gridEnvs

/-- A registered model. -/
structure ModelEntry where
  model : AOp → Cmd → Option Expect
  /-- Commands the model supplies itself, for an op (independent of the
  selected settings). -/
  extraCmds : AOp → Array Cmd := fun _ => #[]
  /-- The model predicts every command (`spec`, `ref`, `api`): a skip is a
  failure of the random-input budget. -/
  total : Bool := false

def models : List (String × ModelEntry) :=
  [("spec", { model := specModel, total := true }), ("ref", { model := refModel, total := true }),
   ("api", { model := ApiModel.model, total := true }), ("host", { model := hostModel }),
   ("native", { model := nativeModel }),
   ("kat", { model := katModel, extraCmds := katCmds })]

structure Config where
  modelName : String := "ref"
  fault : FaultKind := .none
  n : Nat := 10000
  seed : UInt64 := 1
  ops : Option (List String) := none
  envs : List (String × Nat) := [("default", 0)]
  envsExplicit : Bool := false
  /-- `--envs traps`: the settings are the machine's trap grid. -/
  trapGrid : Bool := false
  driver : System.FilePath := defaultDriver
  maxReport : Nat := 10
  corpus : Bool := true
  batch : Nat := 100000
  quiet : Bool := false
  /-- Random commands with a random nonzero starting FPSR (`randFpsr`). -/
  fpsrIn : Bool := true
  /-- Op-and-setting cells run at once (each holds one batch and one
  driver process); `0`: the number of CPUs (`nproc`). -/
  jobs : Nat := 0

structure Tally where
  checked : Nat := 0
  skipped : Nat := 0
  uncovered : Nat := 0
  failures : Nat := 0
  errors : Nat := 0
  /-- `U` replies not explained by missing hardware support. -/
  unexplained : Nat := 0
  /-- Of the random commands: compared, skipped by the model, uncovered. -/
  randomChecked : Nat := 0
  randomSkipped : Nat := 0
  randomUncovered : Nat := 0
  log : Array String := #[]

def Tally.add (s t : Tally) : Tally :=
  { checked := s.checked + t.checked, skipped := s.skipped + t.skipped,
    uncovered := s.uncovered + t.uncovered, failures := s.failures + t.failures,
    errors := s.errors + t.errors, unexplained := s.unexplained + t.unexplained,
    randomChecked := s.randomChecked + t.randomChecked,
    randomSkipped := s.randomSkipped + t.randomSkipped,
    randomUncovered := s.randomUncovered + t.randomUncovered }

/-- The model's expectation under fault `k`. -/
def faulted (k : FaultKind) (m : AOp → Cmd → Option Expect) (op : AOp) (c : Cmd) : Option Expect :=
  let (a, b) := faultOperands k op.name c.a c.b
  (m op { c with a := a, b := b }).map (fun e => applyFaultE k op c.fpcr e (some a))

/-- Run one op in one setting (`extra` commands included).  `traps`: the
trap enables that stick on this machine; `noFp16`: the CPU reports no
`FEAT_FP16` (`fphp=0`). -/
def runOpEnv (cfg : Config) (entry : ModelEntry) (op : AOp) (env : String × Nat)
    (extra : Array Cmd) (traps : Nat) (noFp16 : Bool) : IO Tally := do
  let mut cmds : Array Cmd := (if cfg.corpus then corpusCmdsA op env.2 else #[]) ++ extra
  let nFixed := cmds.size
  let mut seen := 0
  let mut g := Rng.ofSeed (Rng.deriveSeed cfg.seed s!"{op.name}/{env.1}")
  let mut t : Tally := {}
  let mut reported := 0
  let mut remaining := cfg.n
  let mut first := true
  -- a `U traps` reply is explained only by a trap enable the command
  -- requests (its own FPCR: a known answer has its own) that does not
  -- stick here
  let trapsExplained (fpcr : Nat) := (fpcr &&& 0x9F00) - (fpcr &&& 0x9F00 &&& traps) != 0
  while first || remaining > 0 || cmds.size > 0 do
    first := false
    let k := min remaining (cfg.batch - min cfg.batch cmds.size)
    for _ in [0:k] do
      let ((a, b, c), g') := randOperandsA op g
      let (s, g'') := if cfg.fpsrIn then randFpsr g' else (0, g')
      g := g''
      cmds := cmds.push ⟨op.name, env.2, a, b, c, s⟩
    remaining := remaining - k
    if cmds.isEmpty then break
    let outs ← runBatch cfg.driver cmds
    for i in [0:cmds.size] do
      let cmd := cmds[i]!
      let random := seen ≥ nFixed
      seen := seen + 1
      match outs[i]! with
      | .err msg =>
        t := { t with errors := t.errors + 1 }
        if t.errors ≤ cfg.maxReport then
          t := { t with log := t.log.push s!"DRIVER ERROR [{cmd.render}] env={env.1}: {msg}" }
      | .unsupported reason =>
        -- `U no-fp16` is explained only by a command setting FZ16 on a CPU
        -- without FEAT_FP16 (the driver cannot set FZ16 there)
        if reason == "traps" && trapsExplained cmd.fpcr ||
            reason == "no-fp16" && noFp16 && cmd.fpcr &&& 0x80000 != 0 then
          t := { t with uncovered := t.uncovered + 1,
                        randomUncovered := t.randomUncovered + (if random then 1 else 0) }
        else
          t := { t with unexplained := t.unexplained + 1 }
          if t.unexplained ≤ cfg.maxReport then
            t := { t with log := t.log.push s!"UNEXPLAINED U {reason} [{cmd.render}] env={env.1}: \
              the driver advertises {op.name} and the setting needs no missing trap support" }
      | o =>
        match faulted cfg.fault entry.model op cmd with
        | none => t := { t with skipped := t.skipped + 1,
                                randomSkipped := t.randomSkipped + (if random then 1 else 0) }
        | some e =>
          t := { t with checked := t.checked + 1,
                        randomChecked := t.randomChecked + (if random then 1 else 0) }
          let permit := match o with
            | .trap .. => trapPermit op cmd
            | _ => none
          if !agrees op e o cmd.fpsrIn permit then
            t := { t with failures := t.failures + 1 }
            if reported < cfg.maxReport then
              reported := reported + 1
              t := { t with log := t.log.push s!"MISMATCH [{cmd.render}] seed={cfg.seed} \
                env={env.1}: hardware {o}, model {e}" }
    cmds := #[]
  return t

/-- The random-input budget of a cell is met: no unexplained `U` reply,
and every random command was compared, or not run for missing trap
support, or (only for a model whose contract excludes some commands,
`host`) skipped by the model; a model that predicts every command must
also have compared something unless every command was explained-uncovered. -/
def budgetMet (cfg : Config) (entry : ModelEntry) (t : Tally) : Bool :=
  t.unexplained == 0 &&
  (if entry.total then
     t.randomChecked + t.randomUncovered == cfg.n && t.skipped == 0 &&
       (t.checked > 0 || t.uncovered > 0)
   else t.randomChecked + t.randomSkipped + t.randomUncovered == cfg.n)

def run (cfg : Config) : IO UInt32 := do
  let some entry := models.lookup cfg.modelName
    | IO.eprintln s!"unknown model {cfg.modelName}"; return 2
  let cpu ← cpuInfo cfg.driver
  let avail ← supportedOps cfg.driver
  IO.println s!"cpu: {cpu}"
  let traps ← trapMask cfg.driver
  let noFp16 := (cpu.splitOn " ").contains "fphp=0"
  IO.println s!"traps: {toHex traps}"
  let cfg := if cfg.trapGrid then { cfg with envs := trapGridEnvs traps } else cfg
  if cfg.trapGrid && cfg.envs.isEmpty then
    IO.println "SKIP: --envs traps: no trap enable sticks on this machine"
    return 77
  IO.println s!"model={cfg.modelName} fault={cfg.fault.name} seed={cfg.seed} n={cfg.n} \
    envs={if cfg.trapGrid then s!"trap grid ({cfg.envs.length} settings)" else ",".intercalate (cfg.envs.map (·.1))}"
  let mut cellsTodo : Array (AOp × (String × Nat) × Array Cmd) := #[]
  for op in opTable do
    if let some sel := cfg.ops then
      if !sel.contains op.name then continue
    if !avail.contains op.name then
      IO.println s!"NOTICE: {op.name} not supported on this CPU, skipped"
      continue
    let mut firstEnv := true
    for env in cfg.envs do
      let extra := if firstEnv then entry.extraCmds op else #[]
      firstEnv := false
      cellsTodo := cellsTodo.push (op, env, extra)
  -- A fixed pool of workers takes the cells in order, so memory and driver
  -- processes stay bounded whatever the number of ops and settings.
  let nWorkers ← if cfg.jobs != 0 then pure cfg.jobs else do
    let o ← IO.Process.output { cmd := "nproc" }
    pure ((o.stdout.trimAscii.toString.toNat?).getD 4)
  let next ← IO.mkRef 0
  let results ← IO.mkRef (Array.replicate cellsTodo.size (none : Option Tally))
  let worker : IO Unit := do
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      if h : i < cellsTodo.size then
        let (op, env, extra) := cellsTodo[i]
        let t ← runOpEnv cfg entry op env extra traps noFp16
        results.modify (·.set! i (some t))
      else break
  let mut workers : Array (Task (Except IO.Error Unit)) := #[]
  for _ in [0:max 1 (min nWorkers cellsTodo.size)] do
    workers := workers.push (← IO.asTask worker (prio := .dedicated))
  for w in workers do
    IO.ofExcept w.get
  let results ← results.get
  let mut total : Tally := {}
  let mut cells : List (String × String × Tally) := []
  for h : i in [0:cellsTodo.size] do
    let (op, env, _) := cellsTodo[i]
    let some t := results[i]! | throw (IO.userError s!"internal: no result for {op.name} {env.1}")
    for l in t.log do IO.println l
    cells := (op.name, env.1, t) :: cells
    if !cfg.quiet && (t.checked > 0 || t.uncovered > 0) then
      IO.println s!"{op.name} {env.1}: checked={t.checked} skipped={t.skipped} \
        uncovered={t.uncovered} failures={t.failures}"
    total := total.add t
  IO.println s!"TOTAL checked={total.checked} skipped={total.skipped} uncovered={total.uncovered} \
    failures={total.failures} errors={total.errors} unexplained={total.unexplained}"
  if total.errors > 0 then
    IO.println s!"ERROR: {total.errors} driver error replies"
    return 3
  -- every supported op in every selected setting must meet its budget
  let short := cells.reverse.filter fun c => !budgetMet cfg entry c.2.2
  if !short.isEmpty then
    let listed := short.take 20 |>.map fun c =>
      s!"{c.1} {c.2.1} (random checked={c.2.2.randomChecked} skipped={c.2.2.randomSkipped} \
        uncovered={c.2.2.randomUncovered} of {cfg.n}, unexplained U={c.2.2.unexplained})"
    IO.println s!"UNCOVERED: {short.length} op-and-setting cells missed their random-input budget: \
      {", ".intercalate listed}"
    return 4
  -- explicitly selected ops (or settings) that got no checks at all
  let checkedWhere (p : String × String × Tally → Bool) :=
    cells.any fun c => p c && c.2.2.checked > 0
  let mut missing : List String := []
  if let some ops := cfg.ops then
    missing := missing ++ ops.filter fun o => cells.any (·.1 == o) && !checkedWhere (·.1 == o)
  if cfg.envsExplicit then
    missing := missing ++ (cfg.envs.map (·.1)).filter fun e =>
      !checkedWhere (·.2.1 == e) && !(cells.any fun c => c.2.1 == e && c.2.2.uncovered > 0)
  if !missing.isEmpty then
    IO.println s!"UNSUPPORTED: model {cfg.modelName} checked nothing for: {", ".intercalate missing}"
    return 4
  if total.checked == 0 then
    IO.println "ERROR: nothing was checked"
    return 4
  return if total.failures == 0 then 0 else 1

def parseArgs (args : List String) (cfg : Config := {}) : Except String Config :=
  match args with
  | [] => .ok cfg
  | "--model" :: v :: r => parseArgs r { cfg with modelName := v }
  | "--fault" :: v :: r => match FaultKind.ofString? v with
    | some k => parseArgs r { cfg with fault := k }
    | none => .error s!"unknown fault {v}"
  | "--n" :: v :: r => match v.toNat? with
    | some n => parseArgs r { cfg with n := n }
    | none => .error s!"bad --n {v}"
  | "--seed" :: v :: r => match v.toNat? with
    | some n => parseArgs r { cfg with seed := n.toUInt64 }
    | none => .error s!"bad --seed {v}"
  | "--batch" :: v :: r => match v.toNat? with
    | some n => if n == 0 then .error "bad --batch 0" else parseArgs r { cfg with batch := n }
    | none => .error s!"bad --batch {v}"
  | "--ops" :: v :: r =>
    let names := v.splitOn ","
    match names.find? (fun n => (findOp? n).isNone) with
    | some bad => .error s!"unknown op {bad}"
    | none => parseArgs r { cfg with ops := some names }
  | "--envs" :: v :: r =>
    let names := v.splitOn ","
    if names == ["traps"] then parseArgs r { cfg with envs := [], trapGrid := true, envsExplicit := true }
    else
      let names := if names == ["all"] || names == ["grid"] then nonTrapEnvs.map (·.1) else names
      match names.mapM (fun n => (envTable.lookup n).map (n, ·)) with
      | some es => parseArgs r { cfg with envs := es, envsExplicit := true }
      | none => .error s!"unknown setting in {v}"
  | "--driver" :: v :: r => parseArgs r { cfg with driver := v }
  | "--no-corpus" :: r => parseArgs r { cfg with corpus := false }
  | "--no-fpsr-in" :: r => parseArgs r { cfg with fpsrIn := false }
  | "--quiet" :: r => parseArgs r { cfg with quiet := true }
  | "--jobs" :: v :: r => match v.toNat? with
    | some n => parseArgs r { cfg with jobs := n }
    | none => .error s!"bad --jobs {v}"
  | a :: _ => .error s!"unknown argument {a}"

end HardwareFloatTest.A64
