import HardwareFloatTest.Fault
import HardwareFloatTest.Gen

/-!
# Hardware differential testing harness

Exit status of `hwdiff`:
* `0`: every check agreed;
* `1`: the run completed and found model mismatches (and nothing else went
  wrong) — the only status that counts as a detected fault;
* `2`: bad command line;
* `3`: infrastructure error (driver missing or crashed, malformed or
  error replies, other I/O errors);
* `4`: an explicitly requested op or environment got no checks (the model
  does not support it), or nothing at all was checked.
-/
namespace HardwareFloatTest

/-- Named MXCSR settings.  The sticky flags are always cleared by the driver. -/
def envTable : List (String × UInt32) := [
  ("default", 0x1F80), ("down", 0x3F80), ("up", 0x5F80), ("zero", 0x7F80),
  ("ftz", 0x9F80), ("daz", 0x1FC0), ("ftzdaz", 0x9FC0),
  ("unmask-ie", 0x1F00), ("unmask-de", 0x1E80), ("unmask-ze", 0x1D80),
  ("unmask-oe", 0x1B80), ("unmask-ue", 0x1780), ("unmask-pe", 0x0F80),
  ("unmask-all", 0x0000),
  -- FTZ with underflow unmasked: FTZ has no effect, a tiny result traps
  ("ftz-unmask-ue", 0x9780)]

structure HwConfig where
  modelName : String := "host"
  fault : FaultKind := .none
  n : Nat := 10000
  seed : UInt64 := 1
  /-- Explicitly requested ops; `none` is the default selection (every op). -/
  ops : Option (List String) := none
  envs : List (String × UInt32) := [("default", 0x1F80)]
  /-- Whether `envs` was given explicitly (the default is `default` only). -/
  envsExplicit : Bool := false
  driver : System.FilePath := defaultDriver
  maxReport : Nat := 10
  corpus : Bool := true
  batch : Nat := 100000
  quiet : Bool := false

structure Tally where
  checked : Nat := 0
  skipped : Nat := 0
  failures : Nat := 0
  /-- Driver error replies (infrastructure errors, not mismatches). -/
  errors : Nat := 0
  /-- Report lines (mismatches, driver errors), printed after the op finishes. -/
  log : Array String := #[]

def Tally.add (s t : Tally) : Tally :=
  { checked := s.checked + t.checked, skipped := s.skipped + t.skipped,
    failures := s.failures + t.failures, errors := s.errors + t.errors }

/-- Run one op in one environment. -/
def runOpEnv (cfg : HwConfig) (entry : ModelEntry) (op : OpInfo) (env : String × UInt32) :
    IO Tally := do
  let m := cfg.fault.apply entry.model
  let mut cmds : Array HwCmd := if cfg.corpus then corpusCmds op env.2 else #[]
  cmds := cmds ++ entry.extraCmds op env.2
  let seed := Rng.deriveSeed cfg.seed s!"{op.name}/{env.1}"
  let mut g := Rng.ofSeed seed
  let mut t : Tally := {}
  let mut reported := 0
  let mut remaining := cfg.n
  let mut first := true
  while first || remaining > 0 || cmds.size > 0 do
    first := false
    -- fill a batch with random commands
    let k := min remaining (cfg.batch - min cfg.batch cmds.size)
    for _ in [0:k] do
      let ((a, b, c), g') := randOperands op g
      g := g'
      cmds := cmds.push ⟨op.name, env.2, a, b, c⟩
    remaining := remaining - k
    if cmds.isEmpty then break
    let outs ← runBatch cfg.driver cmds
    for i in [0:cmds.size] do
      let cmd := cmds[i]!
      if let .err msg := outs[i]! then
        t := { t with errors := t.errors + 1 }
        if t.errors ≤ cfg.maxReport then
          t := { t with log := t.log.push s!"DRIVER ERROR [{cmd.render}] env={env.1}: {msg}" }
        continue
      match m op cmd with
      | none => t := { t with skipped := t.skipped + 1 }
      | some e =>
        t := { t with checked := t.checked + 1 }
        if !agrees op e outs[i]! then
          t := { t with failures := t.failures + 1 }
          if reported < cfg.maxReport then
            reported := reported + 1
            t := { t with log := t.log.push s!"MISMATCH [{cmd.render}] seed={cfg.seed} env={env.1}: \
              hardware {outs[i]!}, model {e}" }
    cmds := #[]
  return t

/-- Explicit selections that got no checks.  With both ops and environments
explicit, every (op, environment) pair must be checked; with only one of
them explicit, each selected op (or environment) must be checked in some
environment (or by some op). -/
def unsupportedSelections (cfg : HwConfig) (cells : List (String × String × Tally)) :
    List String :=
  let checkedWhere (p : String × String × Tally → Bool) :=
    cells.any fun c => p c && c.2.2.checked > 0
  let envNames := cfg.envs.map (·.1)
  match cfg.ops, cfg.envsExplicit with
  | some ops, true =>
    ops.flatMap fun o => (envNames.filter fun e =>
      cells.any (fun c => c.1 == o) && !checkedWhere (fun c => c.1 == o && c.2.1 == e)).map
        fun e => s!"{o} in {e}"
  | some ops, false =>
    (ops.filter fun o => cells.any (·.1 == o) && !checkedWhere (·.1 == o))
  | none, true => envNames.filter fun e => !checkedWhere (·.2.1 == e)
  | none, false => []

def runHw (cfg : HwConfig) (models : List (String × ModelEntry)) : IO UInt32 := do
  let some entry := models.lookup cfg.modelName
    | IO.eprintln s!"unknown model {cfg.modelName}"; return 2
  let cpu ← cpuInfo cfg.driver
  let avail ← supportedOps cfg.driver
  IO.println s!"cpu: {cpu}"
  IO.println s!"model={cfg.modelName} fault={cfg.fault.name} seed={cfg.seed} n={cfg.n}"
  let mut total : Tally := {}
  -- one task per (op, environment), run in parallel; results printed in order
  let mut jobs : Array (OpInfo × (String × UInt32) × Task (Except IO.Error Tally)) := #[]
  for op in opTable do
    if let some sel := cfg.ops then
      if !sel.contains op.name then continue
    if !avail.contains op.name then
      IO.println s!"NOTICE: {op.name} not supported on this CPU, skipped"
      continue
    for env in cfg.envs do
      let task ← IO.asTask (runOpEnv cfg entry op env) (prio := .dedicated)
      jobs := jobs.push (op, env, task)
  -- (op, env, tally) for every op that ran on this CPU
  let mut cells : List (String × String × Tally) := []
  for (op, env, task) in jobs do
    let t ← IO.ofExcept task.get
    for l in t.log do IO.println l
    cells := (op.name, env.1, t) :: cells
    if t.checked > 0 && !cfg.quiet then
      IO.println s!"{op.name} {env.1}: checked={t.checked} skipped={t.skipped} failures={t.failures}"
    total := total.add t
  IO.println s!"TOTAL checked={total.checked} skipped={total.skipped} failures={total.failures} \
    errors={total.errors}"
  if total.errors > 0 then
    IO.println s!"ERROR: {total.errors} driver error replies"
    return 3
  let unsupported := unsupportedSelections cfg cells
  if !unsupported.isEmpty then
    IO.println s!"UNSUPPORTED: model {cfg.modelName} checked nothing for: \
      {String.intercalate ", " unsupported}"
    return 4
  if total.checked == 0 then
    IO.println "ERROR: nothing was checked"
    return 4
  return if total.failures == 0 then 0 else 1

/-- Parse `--key value` arguments. -/
def parseHwArgs (args : List String) (cfg : HwConfig := {}) : Except String HwConfig :=
  match args with
  | [] => .ok cfg
  | "--model" :: v :: r => parseHwArgs r { cfg with modelName := v }
  | "--fault" :: v :: r => match FaultKind.ofString? v with
    | some k => parseHwArgs r { cfg with fault := k }
    | none => .error s!"unknown fault {v}"
  | "--n" :: v :: r => match v.toNat? with
    | some n => parseHwArgs r { cfg with n := n }
    | none => .error s!"bad --n {v}"
  | "--seed" :: v :: r => match v.toNat? with
    | some n => parseHwArgs r { cfg with seed := n.toUInt64 }
    | none => .error s!"bad --seed {v}"
  | "--ops" :: v :: r =>
    let names := v.splitOn ","
    match names.find? (fun n => (findOp? n).isNone) with
    | some bad => .error s!"unknown op {bad}"
    | none => parseHwArgs r { cfg with ops := some names }
  | "--envs" :: v :: r =>
    let names := v.splitOn ","
    let names := if names == ["all"] then envTable.map (·.1) else names
    match names.mapM (fun n => (envTable.lookup n).map (n, ·)) with
    | some es => parseHwArgs r { cfg with envs := es, envsExplicit := true }
    | none => .error s!"unknown environment in {v}"
  | "--driver" :: v :: r => parseHwArgs r { cfg with driver := v }
  | "--no-corpus" :: r => parseHwArgs r { cfg with corpus := false }
  | "--quiet" :: r => parseHwArgs r { cfg with quiet := true }
  | a :: _ => .error s!"unknown argument {a}"

end HardwareFloatTest
