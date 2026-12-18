/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.F128Gen
import HardwareFloatTest.Process

/-!
# `f128diff`: binary128 against the oracle of `tests/f128`

Runs `tests/.lake/f128/f128-oracle` (built by `make -C tests/f128`: the runtime's
soft-float routines and `sqrtl`/`fmal` on AArch64, `__float128` on x86-64)
on the edge corpus, the structured hard cases and seeded random operands of
`HardwareFloatTest.F128Gen`, for every operation of the oracle in the selected
rounding modes, and compares each reply with the model under test
(`HardwareFloatTest.F128Model`: `api`, the public `AArch64Float.F128` functions,
or `spec`, the generic specification under `f128Policy`).

The comparison contract depends on the oracle (`tests/ORACLES.md`), which
the harness reads from the oracle's `info` reply:

* `a64` (`long double (AArch64)`): the whole outcome, result bits with NaN
  payloads and every flag, `IDC` included (it must stay clear); each case
  is also run under the extra FPCR bits of `--fpcr` (`FZ`, `DN`), which
  must change nothing (the model is given the same FPCR);
* `x86` (`__float128 (x86-64)`): result bits, except that a NaN result
  needs only a NaN (`__float128` chooses NaNs by significand and has its
  own default NaN); invalid, divide-by-zero, overflow and inexact (they
  agree with the binary128 policy on every calibration vector); not
  underflow (tininess is detected after rounding).  `tof16` and `fromf16`
  reply `U no-f16` there: they are counted as `unavailable=` and not
  covered.

```
f128diff [--oracle PATH] [--target a64|x86] [--model api|spec]
         [--ops add,sub,...] [--modes rne,rdn,rup,rtz] [--fpcr 0,1000000,...]
         [--n N] [--hard N] [--no-corpus] [--seed S] [--jobs J]
         [--fault swap|ulp|nan|flag|zerosign|dropflag] [--max-report K] [--quiet]
```

Exit status: 0 pass, 1 mismatches, 2 usage, 3 infrastructure (the oracle
missing, failing its self-check, or malformed replies), 4 nothing checked,
77 with a `SKIP` line when `--target` names the other machine's oracle (the
run is refused: `scripts/fault-injection.sh` reports such a line as
skipped, so the a64 lines of `tests/fault-matrix.txt` skip on x86-64).
-/

namespace HardwareFloatTest.F128

structure Config where
  oracle : String := "tests/.lake/f128/f128-oracle"
  target : Option Target := none
  model : Model := .api
  ops : Option (List String) := none
  modes : List String := ["rne", "rdn", "rup", "rtz"]
  fpcr : Option (List Nat) := none
  n : Nat := 200
  hard : Nat := 100
  corpus : Bool := true
  seed : Nat := 1
  jobs : Nat := 4
  fault : Fault := .none
  maxReport : Nat := 10
  quiet : Bool := false
  /-- Cases sent to one oracle process. -/
  chunk : Nat := 20000

/-- One question for the oracle. -/
structure Case where
  op : Op
  rm : String
  fpcr : Nat
  a : Nat
  b : Nat
  c : Nat
deriving Inhabited

def Case.render (k : Case) : String :=
  s!"{k.op.name} {k.rm} {toHex k.a} {toHex k.b} {toHex k.c}" ++
    (if k.fpcr == 0 then "" else s!" {toHex k.fpcr}")

def Case.describe (k : Case) : String :=
  let dig (x : Kind) := x.digits
  let opnd := match k.op.arity with
    | 1 => s!"a={toHex k.a (dig k.op.src)}"
    | 2 => s!"a={toHex k.a 32} b={toHex k.b 32}"
    | _ => s!"a={toHex k.a 32} b={toHex k.b 32} c={toHex k.c 32}"
  s!"{k.op.name} {k.rm}{if k.fpcr == 0 then "" else s!" fpcr={toHex k.fpcr}"} {opnd}"

/-- The oracle's configuration line; the target it implies. -/
def oracleInfo (oracle : String) : IO (Except String (String × Target)) := do
  let out ← try outputWithInput oracle "info\n"
    catch e => return .error s!"cannot run {oracle}: {e}"
  if out.exitCode != 0 then
    return .error s!"{oracle} exited {out.exitCode}: {out.stderr.trimAscii}"
  let line := out.stdout.trimAscii.toString
  let has (t : String) : Bool := (line.splitOn t).length > 1
  if !line.startsWith "I " || !has " mant=113" || !has " size=16" then
    return .error s!"unexpected info reply: {line}"
  if has "type=long double (AArch64)" then return .ok (line, .a64)
  if has "type=__float128 (x86-64)" then return .ok (line, .x86)
  return .error s!"unknown oracle type: {line}"

structure Tally where
  checked : Nat := 0
  failures : Nat := 0
  errors : Nat := 0
  unavailable : Nat := 0
  reports : Array String := #[]

def Tally.add (t u : Tally) (maxReport : Nat) : Tally :=
  { checked := t.checked + u.checked, failures := t.failures + u.failures,
    errors := t.errors + u.errors, unavailable := t.unavailable + u.unavailable,
    reports := t.reports ++ u.reports.extract 0 (maxReport - t.reports.size) }

/-- Whether the oracle advertises binary16 (`f16=1` in its `info` line). -/
def infoHasF16 (info : String) : Bool := (info.splitOn " f16=1").length > 1

/-- The one unavailable reply the harness accepts: `U no-f16 <op>` for a
binary16 conversion, from an oracle whose `info` line says `f16=0`.  Any
other `U` reply is an infrastructure error, so that an operation the oracle
silently stops answering cannot pass unchecked. -/
def unavailableOk (hasF16 : Bool) (op : String) (line : String) : Bool :=
  !hasF16 && (op == "tof16" || op == "fromf16") && line == s!"U no-f16 {op}"

/-- Compare one slice of replies with the model (a pure computation, run
in parallel tasks).  `hasF16` is the oracle's `f16=` advertisement. -/
def checkSlice (cfg : Config) (t : Target) (hasF16 : Bool) (cases : Array Case)
    (replies : Array String) (lo hi : Nat) : Tally := Id.run do
  let mut r : Tally := {}
  for i in [lo:hi] do
    let k := cases[i]!
    let line := replies[i]!
    if line.startsWith "U " then
      if unavailableOk hasF16 k.op.name line then
        r := { r with unavailable := r.unavailable + 1 }
      else
        r := { r with errors := r.errors + 1 }
        if r.reports.size < cfg.maxReport then
          let msg := s!"ERROR {k.describe}: unexpected unavailable reply {line} (only \
            `U no-f16 <op>` for a binary16 conversion from an oracle with f16=0 is accepted)"
          r := { r with reports := r.reports.push msg }
      continue
    match Out.parse? line with
    | none =>
      r := { r with errors := r.errors + 1 }
      if r.reports.size < cfg.maxReport then
        r := { r with reports := r.reports.push s!"ERROR {k.describe}: oracle replied {line}" }
    | some o =>
      r := { r with checked := r.checked + 1 }
      match evalFault cfg.model cfg.fault k.op k.rm k.fpcr k.a k.b k.c with
      | none =>
        r := { r with errors := r.errors + 1 }
        if r.reports.size < cfg.maxReport then
          r := { r with reports := r.reports.push s!"ERROR {k.describe}: the model does not cover {k.op.name}" }
      | some m =>
        if !agrees t k.op o m then
          r := { r with failures := r.failures + 1 }
          if r.reports.size < cfg.maxReport then
            let msg := s!"MISMATCH {k.describe}: oracle {o.render k.op.dst}, \
              {cfg.model.name} {m.render k.op.dst} (seed={cfg.seed})"
            r := { r with reports := r.reports.push msg }
  return r

/-- Run a chunk of cases through the oracle and compare. -/
def runChunk (cfg : Config) (t : Target) (hasF16 : Bool) (cases : Array Case) : IO Tally := do
  let input := String.join (cases.toList.map fun k => k.render ++ "\n")
  let out ← try outputWithInput cfg.oracle input
    catch e => return { errors := cases.size, reports := #[s!"ERROR cannot run {cfg.oracle}: {e}"] }
  if out.exitCode != 0 then
    return { errors := cases.size,
             reports := #[s!"ERROR oracle exited {out.exitCode}: {out.stderr.trimAscii}"] }
  let replies := ((out.stdout.splitOn "\n").filter (· != "")).toArray
  if replies.size != cases.size then
    return { errors := cases.size,
             reports := #[s!"ERROR oracle gave {replies.size} replies to {cases.size} cases"] }
  let parts := max 1 cfg.jobs
  let step := (cases.size + parts - 1) / parts
  let tasks := (List.range parts).map fun p =>
    Task.spawn (prio := .dedicated) fun _ =>
      checkSlice cfg t hasF16 cases replies (p * step) (min cases.size ((p + 1) * step))
  return tasks.foldl (fun acc tk => acc.add tk.get cfg.maxReport) {}

/-- The operand triples of one operation. -/
def inputsOf (cfg : Config) (op : Op) : Cases :=
  (if cfg.corpus then corpus op else #[]) ++ hard cfg.seed op cfg.hard ++ random cfg.seed op cfg.n

def run (cfg : Config) : IO UInt32 := do
  let (info, t) ← match ← oracleInfo cfg.oracle with
    | .ok r => pure r
    | .error e =>
      IO.println s!"ERROR {e}"
      IO.println "TOTAL checked=0 failures=0 errors=1"
      return 3
  if let some want := cfg.target then
    if want != t then
      -- refused: this machine's oracle cannot check that contract
      IO.println s!"SKIP f128diff: --target {want.name} needs the {want.name} oracle; this one is {t.name} ({info})"
      return 77
  let fpcrs := cfg.fpcr.getD (if t == .a64 then [0, 0x3000000] else [0])
  if t == .x86 && fpcrs.any (· != 0) then
    IO.eprintln "f128diff: --fpcr needs the a64 target (FPCR bits exist only on AArch64)"
    return 2
  let selected := ops.filter fun op => cfg.ops.all (·.contains op.name)
  if let some l := cfg.ops then
    for n in l do
      if (Op.byName? n).isNone then IO.eprintln s!"f128diff: unknown op {n}"; return 2
  for m in cfg.modes do
    if !(modes.map (·.1)).contains m then IO.eprintln s!"f128diff: unknown mode {m}"; return 2
  IO.println s!"f128diff: oracle {info}; target={t.name} model={cfg.model.name} fault={cfg.fault.name} \
    seed={cfg.seed} n={cfg.n} hard={cfg.hard} corpus={cfg.corpus} fpcr={fpcrs.map (toHex ·)}"
  let t0 ← IO.monoMsNow
  let mut total : Tally := {}
  let mut uncovered : List String := []
  for op in selected do
    let xs := inputsOf cfg op
    -- an operation the rounding mode cannot change runs in nearest only
    let ms := if op.rounds then cfg.modes else ["rne"]
    let mut cases : Array Case := #[]
    for (a, b, c) in xs do
      for rm in ms do
        for fp in fpcrs do
          cases := cases.push ⟨op, rm, fp, a, b, c⟩
    let mut r : Tally := {}
    let mut i := 0
    while i < cases.size do
      let part := cases.extract i (i + cfg.chunk)
      i := i + part.size
      r := r.add (← runChunk cfg t (infoHasF16 info) part) cfg.maxReport
    if r.checked == 0 && r.unavailable > 0 then uncovered := uncovered ++ [op.name]
    if !cfg.quiet then
      IO.println s!"{op.name}: checked={r.checked} failures={r.failures} errors={r.errors}\
        {if r.unavailable > 0 then s!" unavailable={r.unavailable}" else ""}"
    for m in r.reports.extract 0 (cfg.maxReport - total.reports.size) do IO.println m
    total := total.add r cfg.maxReport
  let t1 ← IO.monoMsNow
  if !uncovered.isEmpty then
    IO.println s!"not covered (the oracle reports them unavailable): {", ".intercalate uncovered}"
  IO.println s!"TOTAL checked={total.checked} failures={total.failures} errors={total.errors} \
    unavailable={total.unavailable} time={(t1 - t0) / 1000}s"
  if total.errors > 0 then return 3
  if total.checked == 0 then IO.println "ERROR: nothing was checked"; return 4
  return if total.failures == 0 then 0 else 1

partial def parseArgs (args : List String) (cfg : Config := {}) : Except String Config :=
  let nat (k v : String) (r : List String) (set : Nat → Config) :=
    match v.toNat? with
    | some n => parseArgs r (set n)
    | none => .error s!"bad {k} {v}"
  match args with
  | [] => .ok cfg
  | "--oracle" :: v :: r => parseArgs r { cfg with oracle := v }
  | "--target" :: v :: r => match v with
    | "a64" => parseArgs r { cfg with target := some .a64 }
    | "x86" => parseArgs r { cfg with target := some .x86 }
    | _ => .error s!"unknown --target {v}"
  | "--model" :: v :: r => match Model.ofString? v with
    | some m => parseArgs r { cfg with model := m }
    | none => .error s!"unknown --model {v}"
  | "--ops" :: v :: r => parseArgs r { cfg with ops := some (v.splitOn ",") }
  | "--modes" :: v :: r => parseArgs r { cfg with modes := v.splitOn "," }
  | "--fpcr" :: v :: r =>
    match (v.splitOn ",").mapM ofHex? with
    | some l => parseArgs r { cfg with fpcr := some l }
    | none => .error s!"bad --fpcr {v}"
  | "--n" :: v :: r => nat "--n" v r fun n => { cfg with n := n }
  | "--hard" :: v :: r => nat "--hard" v r fun n => { cfg with hard := n }
  | "--seed" :: v :: r => nat "--seed" v r fun n => { cfg with seed := n }
  | "--jobs" :: v :: r => nat "--jobs" v r fun n => { cfg with jobs := n }
  | "--max-report" :: v :: r => nat "--max-report" v r fun n => { cfg with maxReport := n }
  | "--chunk" :: v :: r => nat "--chunk" v r fun n => { cfg with chunk := max 1 n }
  | "--no-corpus" :: r => parseArgs r { cfg with corpus := false }
  | "--quiet" :: r => parseArgs r { cfg with quiet := true }
  | "--fault" :: v :: r => match Fault.ofString? v with
    | some k => parseArgs r { cfg with fault := k }
    | none => .error s!"unknown fault {v}"
  | a :: _ => .error s!"unknown argument {a}"

/-- Bite test of the unavailable-reply rule (lake -d tests test block
`f128diff-unavailable`): `checkSlice` on canned replies must count the
documented `U no-f16 <op>` as unavailable only from an oracle with `f16=0`,
and must count every other `U` reply (for example `U unexpected sqrt`, an
oracle that stops answering a supported operation) as an error. -/
def unavailableSelfTest (quiet : Bool := false) : IO (Nat × Nat) := do
  let cfg : Config := { quiet := true }
  let some sqrtOp := Op.byName? "sqrt" | throw (IO.userError "no sqrt op")
  let some toF16 := Op.byName? "tof16" | throw (IO.userError "no tof16 op")
  let some fromF16 := Op.byName? "fromf16" | throw (IO.userError "no fromf16 op")
  let one := 0x3FFF0000000000000000000000000000
  -- (description, hasF16, case, reply, expected (unavailable, errors))
  let cases : List (String × Bool × Case × String × Nat × Nat) :=
    [("U unexpected sqrt is an error", false, ⟨sqrtOp, "rne", 0, one, 0, 0⟩, "U unexpected sqrt", 0, 1),
     ("U no-f16 on sqrt is an error", false, ⟨sqrtOp, "rne", 0, one, 0, 0⟩, "U no-f16 sqrt", 0, 1),
     ("U no-f16 tof16 with f16=0 is unavailable", false, ⟨toF16, "rne", 0, one, 0, 0⟩, "U no-f16 tof16", 1, 0),
     ("U no-f16 fromf16 with f16=0 is unavailable", false, ⟨fromF16, "rne", 0, 0x3C00, 0, 0⟩, "U no-f16 fromf16", 1, 0),
     ("U no-f16 tof16 with f16=1 is an error", true, ⟨toF16, "rne", 0, one, 0, 0⟩, "U no-f16 tof16", 0, 1),
     ("U no-f16 with the wrong op is an error", false, ⟨toF16, "rne", 0, one, 0, 0⟩, "U no-f16 fromf16", 0, 1),
     ("U with no reason is an error", false, ⟨toF16, "rne", 0, one, 0, 0⟩, "U ", 0, 1)]
  let mut fails := 0
  for (d, f16, k, reply, u, e) in cases do
    let r := checkSlice cfg .x86 f16 #[k] #[reply] 0 1
    let ok := r.unavailable == u && r.errors == e && r.checked == 0
    if !ok then fails := fails + 1
    if !ok || !quiet then
      IO.println s!"{if ok then "ok  " else "FAIL"} f128diff unavailable rule: {d} \
        (unavailable={r.unavailable} errors={r.errors})"
  IO.println s!"  f128diff unavailable-reply rule: {cases.length} checked, {fails} failures"
  return (cases.length, fails)

end HardwareFloatTest.F128
