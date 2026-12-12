import X86FloatTest.Half
open X86FloatTest X86FloatTest.Half X86Float

/-!
`halftest`: binary16 and bfloat16 against the oracle of `tests/half`
(build it first with `make -C tests/half`).

* `halftest sweep --fmt f16 --op add --rm rne [--start 0] [--count 2^32]
  [--shards N] [--model ref|spec]`: every index in the range (operand pairs
  `a <<< 16 ||| b` for binary ops, binary32 bit patterns for `from.f32`,
  16-bit operands for unary ops), split into `N` shards run in parallel.
* `halftest ci [--seed S] [--pairs N] [--spec-n N]`: the CI suite: every
  unary input (sqrt and widening, both formats, all six modes); for each
  binary op and mode every pair of special values plus `N` random pairs;
  random narrowing from binary32/64; `Spec` against the oracle and `Spec`
  against `Ref` on further seeded samples.
* `halftest bench`: time per evaluation of `Ref`, and of the oracle stream.

Common options: `--oracle PATH`, `--fault swap|ulp|nan|flag|zerosign`,
`--max-report N`, `--quiet`.  Exit status 0 if everything agreed, 1 on
model mismatches only, 2 on a usage error, 3 on an infrastructure error
(oracle missing, failing or returning short output; any I/O error), 4 if
nothing was checked.
-/

structure Opts where
  kv : List (String × String)
  quiet : Bool

def parseOpts (args : List String) : Opts := Id.run do
  let mut kv := []
  let mut quiet := false
  let mut as := args
  while true do
    match as with
    | "--quiet" :: r => quiet := true; as := r
    | k :: v :: r => kv := (k.drop 2 |>.toString, v) :: kv; as := r
    | _ => break
  return ⟨kv, quiet⟩

def Opts.get (o : Opts) (k d : String) : String := (o.kv.lookup k).getD d

def num (s : String) : Nat :=
  if s.startsWith "0x" then (ofHex? s).getD 0
  else if s.startsWith "2^" then 2 ^ (s.drop 2).toString.toNat! else s.toNat!

def runSweep (o : Opts) : IO UInt32 := do
  let some h := HFmt.ofString? (o.get "fmt" "f16") | IO.eprintln "bad --fmt"; return 2
  let some op := HOp.ofString? (o.get "op" "add") | IO.eprintln "bad --op"; return 2
  let some rm := rmOfName? (o.get "rm" "rne") | IO.eprintln "bad --rm"; return 2
  let some fault := FaultKind.ofString? (o.get "fault" "none") | IO.eprintln "bad --fault"; return 2
  if op == .cvt32 || op == .cvt64 || op == .from64 then
    IO.eprintln "sweep: ops with a 16-bit result and a 16- or 32-bit source only"; return 2
  let I := if o.get "model" "ref" == "spec" then specImpl else refImpl
  let oracle : System.FilePath := o.get "oracle" defaultOracle.toString
  if !(← oracle.pathExists) then
    IO.eprintln s!"halftest: no oracle at {oracle}; run `make -C tests/half`"; return 3
  let full := if op.binary || op == .from32 then 2 ^ 32 else 2 ^ 16
  let start := num (o.get "start" "0")
  let count := num (o.get "count" (toString full))
  let shards := max 1 (num (o.get "shards" "16"))
  let maxReport := num (o.get "max-report" "10")
  let per := (count + shards - 1) / shards
  let t0 ← IO.monoMsNow
  let mut tasks := #[]
  for s in [0:shards] do
    let st := start + s * per
    let n := min per (start + count - st)
    if n == 0 then continue
    tasks := tasks.push (← IO.asTask (prio := .dedicated)
      (sweepRange oracle (faulty fault I h op rm) h op rm st n maxReport))
  let mut total : Stats := {}
  for t in tasks do
    total := total.merge (← IO.ofExcept t.get) maxReport
  for l in total.log do IO.println l
  let t1 ← IO.monoMsNow
  IO.println s!"TOTAL fmt={h.name} op={op.name} rm={rmName rm} start={toHex start} count={count} \
    checked={total.checked} failures={total.failures} errors={total.errors} fault={fault.name} \
    ({t1 - t0} ms)"
  if total.errors > 0 || total.checked != count then return 3
  if total.checked == 0 then return 4
  return if total.failures == 0 then 0 else 1

/-- Run `body`, print a summary line, and accumulate. -/
def block (o : Opts) (acc : IO.Ref Stats) (name : String) (body : IO Stats) : IO Unit := do
  let t0 ← IO.monoMsNow
  let s ← body
  let t1 ← IO.monoMsNow
  let maxReport := num (o.get "max-report" "10")
  if !o.quiet || s.failures != 0 || s.errors != 0 then
    for l in s.log.extract 0 maxReport do IO.println l
    IO.println s!"  {name}: {s.checked} checked, {s.failures} failures, {s.errors} errors \
      ({t1 - t0} ms)"
  acc.modify (·.merge { s with log := #[] } 0)

/-- Run several independent checks in parallel. -/
def parallel (jobs : Array (IO Stats)) : IO Stats := do
  let mut tasks := #[]
  for j in jobs do
    tasks := tasks.push (← IO.asTask (prio := .dedicated) j)
  let mut total : Stats := {}
  for t in tasks do
    total := total.merge (← IO.ofExcept t.get) 1000
  return total

def runCi (o : Opts) : IO UInt32 := do
  let some fault := FaultKind.ofString? (o.get "fault" "none") | IO.eprintln "bad --fault"; return 2
  let oracle : System.FilePath := o.get "oracle" defaultOracle.toString
  if !(← oracle.pathExists) then
    IO.eprintln s!"halftest: no oracle at {oracle}; run `make -C tests/half`"; return 3
  let seed := (num (o.get "seed" "1")).toUInt64
  let pairs := num (o.get "pairs" "65536")
  let specN := num (o.get "spec-n" "2000")
  let maxReport := num (o.get "max-report" "10")
  let acc ← IO.mkRef ({} : Stats)
  let model (I : Impl) (h : HFmt) (op : HOp) (rm : RoundingMode) := faulty fault I h op rm
  for h in HFmt.all do
    IO.println s!"format {h.name}"
    -- every unary input, every mode
    for op in [HOp.sqrt, .cvt32, .cvt64] do
      block o acc s!"{op.name} (all 2^16 inputs, 6 modes)" <| parallel <| modes.toArray.map fun rm =>
        listCheck oracle (model refImpl h op rm) h op rm #["range", "0", "10000"] maxReport
    -- binary ops: every pair of special values, plus random pairs
    for op in [HOp.add, .sub, .mul, .div] do
      block o acc s!"{op.name} (special pairs + {pairs} random pairs, 6 modes)" <| parallel <|
        modes.toArray.map fun rm => do
          let s1 ← listCheck oracle (model refImpl h op rm) h op rm #["edge"] maxReport
          let sd := Rng.deriveSeed seed s!"{h.name} {op.name} {rmName rm}"
          let s2 ← listCheck oracle (model refImpl h op rm) h op rm
            #["random", toHex sd.toNat, toHex pairs] maxReport
          return s1.merge s2 maxReport
    -- narrowing from binary32 and binary64
    for op in [HOp.from32, .from64] do
      block o acc s!"{op.name} ({4 * pairs} random operands, 6 modes)" <| parallel <|
        modes.toArray.map fun rm =>
          let sd := Rng.deriveSeed seed s!"{h.name} {op.name} {rmName rm}"
          listCheck oracle (model refImpl h op rm) h op rm #["random", toHex sd.toNat, toHex (4 * pairs)]
            maxReport
    -- the specification itself, against the oracle
    block o acc s!"Spec against the oracle ({specN} random per op and mode)" <| parallel <|
      (HOp.all.toArray.flatMap fun op => modes.toArray.map fun rm => (op, rm)).map fun (op, rm) =>
        let sd := Rng.deriveSeed seed s!"spec {h.name} {op.name} {rmName rm}"
        listCheck oracle (model specImpl h op rm) h op rm #["random", toHex sd.toNat, toHex specN]
          maxReport
    -- Spec = Ref on another sample (no oracle)
    block o acc s!"Spec = Ref ({specN} random per op and mode)" <| parallel <|
      (HOp.all.toArray.flatMap fun op => modes.toArray.map fun rm => (op, rm)).map fun (op, rm) => do
        let mut g := Rng.ofSeed (Rng.deriveSeed seed s!"spec=ref {h.name} {op.name} {rmName rm}")
        let mut st : Stats := {}
        for _ in [0:specN] do
          let (x, g') := randOperand op g
          g := g'
          let e := eval specImpl h op rm x
          let got := model refImpl h op rm x
          st := { st with checked := st.checked + 1 }
          if e != got then
            st := { st with failures := st.failures + 1,
                            log := st.log.push (mismatch "spec" h op rm x e.1 e.2.toUInt64 got) }
        return st
  let s ← acc.get
  IO.println s!"TOTAL checked={s.checked} failures={s.failures} errors={s.errors} \
    fault={fault.name} seed={seed}"
  if s.errors > 0 then return 3
  if s.checked == 0 then return 4
  return if s.failures == 0 then 0 else 1

def runBench (o : Opts) : IO UInt32 := do
  let n := num (o.get "n" "200000")
  for h in HFmt.all do
    for op in HOp.all do
      for (name, I) in [("ref", refImpl), ("spec", specImpl)] do
        let n := if name == "spec" then n / 50 else n
        let mut g := Rng.ofSeed 7
        let mut xs : Array UInt64 := #[]
        for _ in [0:n] do
          let (x, g') := randOperand op g
          g := g'
          xs := xs.push x
        let t0 ← IO.monoNanosNow
        let mut acc : UInt64 := 0
        for x in xs do
          acc := acc + (eval I h op .nearestEven x).1
        let t1 ← IO.monoNanosNow
        IO.println s!"{h.name} {op.name} {name}: {(t1 - t0) / n} ns/eval (checksum {acc})"
  return 0

def main (args : List String) : IO UInt32 := do
  -- a harness error (oracle failed to start, ...) is status 3, never 1
  try mainCore args catch e => IO.eprintln s!"halftest: infrastructure error: {e}"; return 3

where mainCore (args : List String) : IO UInt32 := do
  match args with
  | "sweep" :: r => runSweep (parseOpts r)
  | "ci" :: r => runCi (parseOpts r)
  | "bench" :: r => runBench (parseOpts r)
  | _ => IO.eprintln "usage: halftest sweep|ci|bench [options] (see HalfMain.lean)"; return 2

