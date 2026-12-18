/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.X87Hw

/-!
# x87 hardware differential testing

`x87hwdiff` compares the x87 driver (`tests/hw/x87`) with `X86Float.X87`:
the result bits, the six flags, `C1`, and for `fxam` the class codes.
Each (op, control word) runs the edge corpus of its operand kind, then
`--n` seeded random operands, as a parallel task; at most `--jobs`
(default 16) tasks run at once.

`x87hwdiff sweep` runs a range of 32-bit operands of `fld32` or `fild32`
through the driver's binary sweep command (the exhaustive 2^32 sweeps).

Exit status (as for `hwdiff`):
* `0`: every check agreed;
* `1`: the run completed and found mismatches, and nothing else went wrong
  (the only status that counts as a detected fault);
* `2`: bad command line;
* `3`: infrastructure error (driver missing or crashed, error replies,
  short output, the wrong `long double` format);
* `4`: nothing was checked.
-/
namespace HardwareFloatTest.X87Hw

structure Config where
  fault : Fault := .none
  n : Nat := 10000
  seed : UInt64 := 1
  ops : Option (List String) := none
  cws : List (String × Nat) := cwTable
  driver : System.FilePath := defaultDriver
  maxReport : Nat := 10
  corpus : Bool := true
  batch : Nat := 50000
  quiet : Bool := false
  /-- The most (op, control word) tasks running at once. -/
  jobs : Nat := defaultJobs

structure Tally where
  checked : Nat := 0
  failures : Nat := 0
  errors : Nat := 0
  log : Array String := #[]

def Tally.add (s t : Tally) : Tally :=
  { checked := s.checked + t.checked, failures := s.failures + t.failures,
    errors := s.errors + t.errors }

/-- The driver op name under the fault variant. -/
def driverOp (cfg : Config) (op : Op) : String :=
  if cfg.fault == .late then op.name ++ "_late" else op.name

/-- Run one op under one control word: the corpus, then the random inputs,
in batches. -/
def runOpCw (cfg : Config) (op : Op) (cw : String × Nat) : IO Tally := do
  let mut g := Rng.ofSeed (Rng.deriveSeed cfg.seed s!"x87/{op.name}/{cw.1}")
  let mut pending : Array Nat := if cfg.corpus then (corpusFor op.src).toArray else #[]
  let mut remaining := cfg.n
  let mut t : Tally := {}
  let dop := driverOp cfg op
  while remaining > 0 || pending.size > 0 do
    let k := min remaining (cfg.batch - min cfg.batch pending.size)
    for _ in [0:k] do
      let (a, g') := (randOperand op).run g
      g := g'
      pending := pending.push a
    remaining := remaining - k
    let outs ← runBatch cfg.driver (pending.map (render dop cw.2))
    for i in [0:pending.size] do
      let a := pending[i]!
      let o := outs[i]!
      if let .err msg := o then
        let cmd := render dop cw.2 a
        t := { t with errors := t.errors + 1 }
        if t.errors ≤ cfg.maxReport then
          t := { t with log := t.log.push s!"DRIVER ERROR [{cmd}]: {msg}" }
        continue
      let some e := faultyExpect cfg.fault op cw.2 a
        | throw <| IO.userError s!"no model for {op.name}"
      t := { t with checked := t.checked + 1 }
      if !agrees e o then
        t := { t with failures := t.failures + 1 }
        if t.failures ≤ cfg.maxReport then
          t := { t with log := t.log.push s!"MISMATCH [{render dop cw.2 a}] seed={cfg.seed} cw={cw.1}: \
            hardware {o.render}, model {e.render}" }
    pending := #[]
  return t

def runAll (cfg : Config) : IO UInt32 := do
  let cpu ← query cfg.driver "cpu" "C"
  IO.println s!"cpu: {cpu}"
  -- System V x86-64: long double is the x87 format (64-bit significand) in 16 bytes
  if !(cpu.splitOn " ").contains "ldbl=64/16" then
    IO.println s!"ERROR: long double is not the x87 format in 16 bytes here: {cpu}"
    return 3
  let avail := ((← query cfg.driver "ops" "O").splitOn " ").drop 1
  IO.println s!"model=spec fault={cfg.fault.name} seed={cfg.seed} n={cfg.n}"
  let mut jobs := #[]
  for op in opTable do
    if let some sel := cfg.ops then
      if !sel.contains op.name then continue
    if !avail.contains op.name then
      IO.println s!"ERROR: the driver has no op {op.name}"
      return 3
    for cw in cfg.cws do
      jobs := jobs.push (do return (op, cw, ← runOpCw cfg op cw))
  let total ← boundedFold cfg.jobs jobs ({} : Tally) fun total r => do
    let (op, cw, t) ← IO.ofExcept r
    for l in t.log do IO.println l
    if !cfg.quiet then
      IO.println s!"{op.name} {cw.1}: checked={t.checked} failures={t.failures}"
    return total.add t
  IO.println s!"TOTAL checked={total.checked} failures={total.failures} errors={total.errors}"
  if total.errors > 0 then
    IO.println s!"ERROR: {total.errors} driver error replies"
    return 3
  if total.checked == 0 then
    IO.println "ERROR: nothing was checked"
    return 4
  return if total.failures == 0 then 0 else 1

def parseNum (s : String) : Option Nat :=
  if s.startsWith "0x" then ofHex? s else s.toNat?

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
  | "--cws" :: v :: r =>
    let names := v.splitOn ","
    match names.mapM (fun n => (cwTable.lookup n).map (n, ·)) with
    | some cs => parseArgs r { cfg with cws := cs }
    | none => .error s!"unknown control word in {v} (nearest, down, up, zero)"
  | "--driver" :: v :: r => parseArgs r { cfg with driver := v }
  | "--batch" :: v :: r => match v.toNat? with
    | some n => if n > 0 then parseArgs r { cfg with batch := n } else .error "bad --batch"
    | none => .error s!"bad --batch {v}"
  | "--no-corpus" :: r => parseArgs r { cfg with corpus := false }
  | "--quiet" :: r => parseArgs r { cfg with quiet := true }
  | "--jobs" :: v :: r => do parseArgs r { cfg with jobs := ← parseJobs v }
  | a :: _ => .error s!"unknown argument {a}"

/-! ## Exhaustive sweeps -/

def readLE (b : ByteArray) (i n : Nat) : Nat := Id.run do
  let mut x := 0
  for j in [0:n] do
    x := x + (b.get! (i + j)).toNat * 2 ^ (8 * j)
  return x

structure SweepResult where
  checked : Nat := 0
  failures : Nat := 0
  /-- Infrastructure errors: the driver failed, or its stream was not
  exactly `16 · count` bytes. -/
  errors : Nat := 0
  log : Array String := #[]

/-- Sweep `[start, start + count)` with one driver process.  Each record
is the 10 result bytes, the status word and 4 zero bytes.  The stream is
read to its end and must be exactly `16 · count` bytes: a short stream, a
partial record or bytes after the last record are infrastructure errors
(counted in `errors`), never a pass. -/
def sweepRange (driver : System.FilePath) (fault : Fault) (op : Op) (cw start count : Nat)
    (maxReport : Nat) : IO SweepResult := do
  let child ← IO.Process.spawn { cmd := driver.toString, stdin := .piped, stdout := .piped }
  let (stdin, child) ← child.takeStdin
  let dop := if fault == .late then op.name ++ "_late" else op.name
  stdin.putStr s!"sweep {dop} {toHex cw} {toHex start} {toHex count}\n"
  stdin.flush
  let _ := stdin
  let w := op.dst.width
  let mut res : SweepResult := {}
  let mut i := 0
  let mut total := 0
  let mut pending := ByteArray.empty
  repeat
    let chunk ← child.stdout.read (16 * 65536)
    if chunk.isEmpty then break
    total := total + chunk.size
    let buf := pending ++ chunk
    let nrec := min (buf.size / 16) (count - i)
    for k in [0:nrec] do
      let r := readLE buf (16 * k) (w / 8)
      let sw := readLE buf (16 * k + 10) 2
      let pad := readLE buf (16 * k + 12) 4
      let a := start + i
      let some e := faultyExpect fault op cw a | throw <| IO.userError s!"no model for {op.name}"
      let o := HwOut.ok r sw
      if pad != 0 || !agrees e o then
        res := { res with failures := res.failures + 1 }
        if res.log.size < maxReport then
          res := { res with log := res.log.push s!"MISMATCH [{render op.name cw a}]: \
            hardware {o.render}, model {e.render}" }
      i := i + 1
    res := { res with checked := res.checked + nrec }
    -- keep at most a partial record; anything past `count` records is only counted
    pending := if i < count then buf.extract (16 * nrec) buf.size else ByteArray.empty
  let code ← child.wait
  if code != 0 then
    res := { res with errors := res.errors + 1,
                      log := res.log.push s!"ERROR: driver exited {code} after {i} of {count} records" }
  if total < 16 * count then
    res := { res with errors := res.errors + 1,
                      log := res.log.push s!"ERROR: short stream: {total} bytes for {count} records \
                        ({16 * count} expected)" }
  else if total > 16 * count then
    res := { res with errors := res.errors + 1,
                      log := res.log.push s!"ERROR: trailing bytes: {total} bytes for {count} records \
                        ({16 * count} expected)" }
  return res

/-- `x87hwdiff sweep --op fld32|fild32 [--cw 37f] [--start 0] [--count 2^32]
[--shards N] [--fault f]`. -/
def sweepMain (args : List String) : IO UInt32 := do
  let keys := ["op", "cw", "start", "count", "shards", "fault", "driver"]
  let rec go (as : List String) (kv : List (String × String)) : Except String (List (String × String)) :=
    match as with
    | [] => .ok kv
    | k :: v :: r =>
      let key := (k.drop 2).toString
      if k.startsWith "--" && keys.contains key then go r ((key, v) :: kv)
      else .error s!"unknown option {k}"
    | [k] => .error s!"option {k} needs a value"
  let kv ← match go args [] with
    | .ok kv => pure kv
    | .error e => IO.eprintln s!"x87hwdiff sweep: {e}"; return 2
  let get (k d : String) := (kv.lookup k).getD d
  let opName := get "op" "fld32"
  let some op := findOp? opName | IO.eprintln s!"x87hwdiff sweep: unknown op {opName}"; return 2
  if op.src.width > 64 then
    IO.eprintln s!"x87hwdiff sweep: {opName} has an 80-bit operand"; return 2
  let some cw := ofHex? (get "cw" "37f") | IO.eprintln "x87hwdiff sweep: bad --cw"; return 2
  if cw % 64 != 63 || cw ≥ 2 ^ 16 then
    IO.eprintln "x87hwdiff sweep: --cw must mask every exception"; return 2
  let some fault := Fault.ofString? (get "fault" "none")
    | IO.eprintln s!"x87hwdiff sweep: unknown fault {get "fault" "none"}"; return 2
  let some start := parseNum (get "start" "0") | IO.eprintln "x87hwdiff sweep: bad --start"; return 2
  let some count := parseNum (get "count" (toString (2 ^ op.src.width)))
    | IO.eprintln "x87hwdiff sweep: bad --count"; return 2
  let some shards := parseNum (get "shards" "16") | IO.eprintln "x87hwdiff sweep: bad --shards"; return 2
  let driver : System.FilePath := get "driver" defaultDriver.toString
  if count == 0 then IO.eprintln "x87hwdiff sweep: empty range"; return 2
  if start + count > 2 ^ op.src.width then
    IO.eprintln s!"x87hwdiff sweep: range exceeds the {op.src.width}-bit operand of {opName}"; return 2
  if shards == 0 then IO.eprintln "x87hwdiff sweep: --shards must be positive"; return 2
  IO.println s!"cpu: {← query driver "cpu" "C"}"
  let per := (count + shards - 1) / shards
  let mut tasks := #[]
  for s in [0:shards] do
    let st := start + s * per
    let n := min per (start + count - min (start + count) st)
    if n == 0 then continue
    tasks := tasks.push (← IO.asTask (sweepRange driver fault op cw st n 5) (prio := .dedicated))
  let mut checked := 0
  let mut failures := 0
  let mut errors := 0
  for t in tasks do
    let r ← IO.ofExcept t.get
    for l in r.log do IO.println l
    checked := checked + r.checked
    failures := failures + r.failures
    errors := errors + r.errors
  IO.println s!"TOTAL op={opName} fault={fault.name} cw={toHex cw} start={toHex start} \
    count={count} checked={checked} failures={failures} errors={errors}"
  if errors != 0 then IO.println s!"ERROR: {errors} shard stream errors"; return 3
  if checked != count then IO.println s!"ERROR: {checked} of {count} inputs checked"; return 3
  return if failures == 0 then 0 else 1

end HardwareFloatTest.X87Hw
