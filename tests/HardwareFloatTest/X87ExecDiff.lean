/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.X87ExecHw

/-!
# x87 differential testing under the full control word

`x87execdiff` runs every op of `HardwareFloatTest.X87ExecHw` on the hardware
(the driver's `bin3`) under each control word of the settings (precision
control single, double, extended; the four rounding controls; the mask
settings of `maskTable`) and a random preset status word, at most `--jobs` (default 16) ops at
once, and compares
the outcome with the `exec…` function of `X86Float.X87` in the
environment `{ cw, sw := preset }`, field by field: the destination
written or not and its bits, the other register, the status word (every
bit, with `TOP`), `SIGFPE` delivered exactly when the model's `ES` is
set, the tag word, and `ZF PF CF` for `fcomi`/`fucomi`.  A case for which
is outside the domain of `exec…` (`unspecified`: a pending fault in the
preset, or the reserved `PC = 01`), decided from the control word and the
preset without calling the model, is a skip, counted separately
(`skipped=`) and not run; the model must give `none` there.  A case in the
domain for which the model gives `none`, or an unspecified one for which
it gives an outcome, is a failure (and is not run).

The input families (`families`): `corpus` (the edge corpus of
`x87arithdiff`, and of `x87hwdiff` for the loads and stores: in `share` mode each tuple once, spread over the
control words; in `all` mode every tuple under every control word),
`random` (the generators of `x87arithdiff` and `x87hwdiff`), `pcb` (results near overflow,
tiny, just below `2^−16382` and far beyond either end, for the seven
instructions that precision control affects), `den` (denormal and
pseudo-denormal operands), `store` (stores around the m32/m64 overflow
and underflow thresholds and the integer limits).

Exit status: `0` every check agreed; `1` mismatches found; `2` bad
command line; `3` infrastructure error; `4` nothing was checked.
-/
namespace HardwareFloatTest.X87Exec
open IEEEFloat X86Float
open HardwareFloatTest.X87Hw (hexN defaultDriver query)

structure Config where
  fault : Fault := .none
  /-- Random cases per op, control word and family (`random`, `pcb`,
  `den`, `store`). -/
  n : Nat := 50
  /-- `share`, `all` or `none`. -/
  corpus : String := "share"
  seed : UInt64 := 1
  ops : Option (List String) := none
  families : List String := families
  pcs : List (String × Nat) := pcTable
  rcs : List (String × Nat) := rcTable
  masks : List (String × Nat) := maskTable
  driver : System.FilePath := defaultDriver
  maxReport : Nat := 10
  /-- The most op tasks running at once. -/
  jobs : Nat := HardwareFloatTest.X87Hw.defaultJobs
  batch : Nat := 20000
  quiet : Bool := false

structure Tally where
  checked : Nat := 0
  failures : Nat := 0
  skipped : Nat := 0
  sigfpe : Nat := 0
deriving Inhabited

def Tally.add (s t : Tally) : Tally :=
  { checked := s.checked + t.checked, failures := s.failures + t.failures,
    skipped := s.skipped + t.skipped, sigfpe := s.sigfpe + t.sigfpe }

structure OpResult where
  fams : Array Tally := families.toArray.map fun _ => {}
  errors : Nat := 0
  log : Array String := #[]
  ms : Nat := 0
deriving Inhabited

def Config.cws (cfg : Config) : Array Nat := Id.run do
  let mut out := #[]
  for (_, pc) in cfg.pcs do
    for (_, rc) in cfg.rcs do
      for (_, m) in cfg.masks do
        out := out.push (cwOf pc rc m)
  return out

def famIndex (f : String) : Nat := (families.idxOf? f).getD 0

/-- Compare one batch and add to the tallies. -/
def runBatch (cfg : Config) (op : XOp) (cs : Array (Case × Want)) (r : OpResult) : IO OpResult := do
  if cs.isEmpty then return r
  let outs ← runBatchBin cfg.driver op.name (cs.map (·.1))
  let mut r := r
  for i in [0:cs.size] do
    let (c, w) := cs[i]!
    match outs[i]! with
    | none =>
      r := { r with errors := r.errors + 1 }
      if r.errors ≤ cfg.maxReport then
        r := { r with log := r.log.push s!"DRIVER ERROR [{render op c}]: the record did not fit" }
    | some h =>
      let t := r.fams[c.fam]!
      let t := { t with checked := t.checked + 1, sigfpe := t.sigfpe + (if bit h.st 0 then 1 else 0) }
      let ok := agrees w h
      let t := if ok then t else { t with failures := t.failures + 1 }
      r := { r with fams := r.fams.set! c.fam t }
      if !ok then
        let nf := r.fams.foldl (fun n t => n + t.failures) 0
        if nf ≤ cfg.maxReport then
          r := { r with log := r.log.push s!"MISMATCH [{render op c}] family={families[c.fam]!} \
            seed={cfg.seed}: hardware {h.render op}; model {w.render}" }
  return r
where
  bit (n k : Nat) : Bool := n.testBit k

/-- Every case of one op: per control word, the corpus share and `n`
random cases of each applicable family, each with a random preset. -/
def runOp (cfg : Config) (op : XOp) : IO OpResult := do
  let t0 ← IO.monoMsNow
  let cws := cfg.cws
  let corpus := if cfg.corpus == "none" || !cfg.families.contains "corpus" then #[] else corpusOf op
  let mut g := Rng.ofSeed (Rng.deriveSeed cfg.seed s!"x87exec/{op.name}")
  let mut r : OpResult := {}
  let mut pending : Array (Case × Want) := #[]
  for j in [0:cws.size] do
    let cw := cws[j]!
    let env0 : X87.Env := { cw := BitVec.ofNat 16 cw }
    -- the inputs of this control word: (family, a, b)
    let mut inputs : Array (Nat × Nat × Nat) := #[]
    if !corpus.isEmpty then
      let fi := famIndex "corpus"
      if cfg.corpus == "all" then
        for (a, b) in corpus do inputs := inputs.push (fi, a, b)
      else
        let mut i := j
        while i < corpus.size do
          inputs := inputs.push (fi, corpus[i]!)
          i := i + cws.size
    for fam in cfg.families do
      if fam == "corpus" || !famApplies fam op then continue
      let fi := famIndex fam
      for _ in [0:cfg.n] do
        let (ab, g') := (genArgs fam op).run g
        g := g'
        inputs := inputs.push (fi, ab)
    for (fi, a, b) in inputs do
      let (preset, g') := (randPreset cw).run g
      g := g'
      let env := { env0 with sw := X87.SW.ofBits (BitVec.ofNat 16 preset) }
      let c : Case := ⟨cw, preset, a, b, fi⟩
      -- the domain is decided from the control word and preset alone; the
      -- model must agree with it: `none` exactly for the unspecified cases
      let unspec := unspecified cw preset
      match model cfg.fault op env a b, unspec with
      | none, true =>
        let t := r.fams[fi]!
        r := { r with fams := r.fams.set! fi { t with skipped := t.skipped + 1 } }
      | some _, true | none, false =>
        let t := r.fams[fi]!
        r := { r with fams := r.fams.set! fi { t with failures := t.failures + 1 } }
        let nf := r.fams.foldl (fun n t => n + t.failures) 0
        if nf ≤ cfg.maxReport then
          r := { r with log := r.log.push s!"MISMATCH [{render op c}] family={families[fi]!} \
            seed={cfg.seed}: the model {if unspec then "specifies" else "does not specify (none)"} \
            a case that is {if unspec then "unspecified (reserved PC or a pending fault)" else "ready"} \
            (not run on the hardware)" }
      | some e, false =>
        pending := pending.push (c, want op a b e)
        if pending.size ≥ cfg.batch then
          r ← runBatch cfg op pending r
          pending := #[]
  r ← runBatch cfg op pending r
  let t1 ← IO.monoMsNow
  return { r with ms := t1 - t0 }

def runAll (cfg : Config) : IO UInt32 := do
  let cpu ← query cfg.driver "cpu" "C"
  IO.println s!"cpu: {cpu}"
  if !(cpu.splitOn " ").contains "ldbl=64/16" then
    IO.println s!"ERROR: long double is not the x87 format in 16 bytes here: {cpu}"
    return 3
  let avail := ((← query cfg.driver "ops3" "O").splitOn " ").drop 1
  let selected := opTable.filter fun op => (cfg.ops.map (·.contains op.name)).getD true
  let cws := cfg.cws
  IO.println s!"model=exec fault={cfg.fault.name} seed={cfg.seed} n={cfg.n} corpus={cfg.corpus} \
    families={",".intercalate cfg.families} cws={cws.size} ({",".intercalate (cfg.pcs.map (·.1))} x \
    {",".intercalate (cfg.rcs.map (·.1))} x {",".intercalate (cfg.masks.map (·.1))}) ops={selected.length}"
  let t0 ← IO.monoMsNow
  let mut jobs := #[]
  for op in selected do
    if !avail.contains op.name then
      IO.println s!"ERROR: the driver has no op {op.name}"
      return 3
    jobs := jobs.push (do
      try return (op, ← runOp cfg op)
      catch e => return (op, { errors := 1, log := #[s!"ERROR {op.name}: {e}"] }))
  let fams0 : Array Tally := families.toArray.map fun _ => {}
  let (fams, errors) ← HardwareFloatTest.X87Hw.boundedFold cfg.jobs jobs (fams0, 0)
    fun (fams, errors) res => do
      let (op, r) ← IO.ofExcept res
      for l in r.log do IO.println l
      let tot := r.fams.foldl Tally.add {}
      if !cfg.quiet || tot.failures > 0 then
        IO.println s!"{op.name}: checked={tot.checked} failures={tot.failures} skipped={tot.skipped} \
          sigfpe={tot.sigfpe} ms={r.ms}"
      return ((fams.zip r.fams).map fun (a, b) => a.add b, errors + r.errors)
  let t1 ← IO.monoMsNow
  for i in [0:families.length] do
    let t := fams[i]!
    if cfg.families.contains families[i]! then
      IO.println s!"FAMILY {families[i]!} checked={t.checked} failures={t.failures} \
        skipped={t.skipped} sigfpe={t.sigfpe}"
  let tot := fams.foldl Tally.add {}
  let us := (t1 - t0) * 1000 / max tot.checked 1
  IO.println s!"TOTAL checked={tot.checked} failures={tot.failures} errors={errors} \
    skipped={tot.skipped} sigfpe={tot.sigfpe} ms={t1 - t0} (wall us/check {us / 1}.{(t1 - t0) * 10000 / max tot.checked 1 % 10})"
  if errors > 0 then
    IO.println s!"ERROR: {errors} driver errors"
    return 3
  if tot.checked == 0 then
    IO.println "ERROR: nothing was checked"
    return 4
  return if tot.failures == 0 then 0 else 1

def parseNum (s : String) : Option Nat :=
  if s.startsWith "0x" then HardwareFloatTest.ofHex? (s.drop 2).toString else s.toNat?

def pickNamed (tbl : List (String × Nat)) (v : String) : Option (List (String × Nat)) :=
  (v.splitOn ",").mapM fun n => (tbl.lookup n).map (n, ·)

def parseArgs (args : List String) (cfg : Config := {}) : Except String Config :=
  match args with
  | [] => .ok cfg
  | "--fault" :: v :: r => match Fault.ofString? v with
    | some k => parseArgs r { cfg with fault := k }
    | none => .error s!"unknown fault {v}"
  | "--n" :: v :: r => match parseNum v with
    | some n => parseArgs r { cfg with n := n }
    | none => .error s!"bad --n {v}"
  | "--corpus" :: v :: r =>
    if ["share", "all", "none"].contains v then parseArgs r { cfg with corpus := v }
    else .error s!"bad --corpus {v} (share, all, none)"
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
    | none => parseArgs r { cfg with families := names }
  | "--pcs" :: v :: r => match pickNamed pcTableAll v with
    | some l => parseArgs r { cfg with pcs := l }
    | none => .error s!"bad --pcs {v} (single, double, extended, reserved)"
  | "--rcs" :: v :: r => match pickNamed rcTable v with
    | some l => parseArgs r { cfg with rcs := l }
    | none => .error s!"bad --rcs {v} (nearest, down, up, zero)"
  | "--masks" :: v :: r => match pickNamed maskTable v with
    | some l => parseArgs r { cfg with masks := l }
    | none => .error s!"bad --masks {v} ({", ".intercalate (maskTable.map (·.1))})"
  | "--driver" :: v :: r => parseArgs r { cfg with driver := v }
  | "--batch" :: v :: r => match v.toNat? with
    | some n => if n > 0 then parseArgs r { cfg with batch := n } else .error "bad --batch"
    | none => .error s!"bad --batch {v}"
  | "--max-report" :: v :: r => match v.toNat? with
    | some n => parseArgs r { cfg with maxReport := n }
    | none => .error s!"bad --max-report {v}"
  | "--quiet" :: r => parseArgs r { cfg with quiet := true }
  | "--jobs" :: v :: r => do parseArgs r { cfg with jobs := ← HardwareFloatTest.X87Hw.parseJobs v }
  | a :: _ => .error s!"unknown argument {a}"

end HardwareFloatTest.X87Exec
