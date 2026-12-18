import HardwareFloatTest.Half

open IEEEFloat
open HardwareFloatTest HardwareFloatTest.Half X86Float

/-!
`halftest`: binary16 and bfloat16 against the oracle of `tests/half`
(build it first with `make -C tests/half`).

* `halftest sweep --fmt f16 --op add --rm rne [--start 0] [--count N]
  [--shards N] [--model ref|spec|api]`: every index in the range (operand pairs
  `a <<< 16 ||| b` for binary ops, binary32 bit patterns for `from.f32`,
  16-bit operands for unary ops), split into `N` shards run in parallel.
  The full range is `2^32` (binary ops, `from.f32`) or `2^16`; `--count`
  defaults to the rest of it from `--start`, and a range past its end is a
  usage error.  Ops: those with a 16-bit result and a 16- or 32-bit
  source, i.e. all but `cvt.f32 cvt.f64 from.f64`.  `min max ucomi comi eq
  lt le unordered cls neg abs` ignore `--rm`.
* `halftest ci [--seed S] [--pairs N] [--spec-n N]`: the CI suite: every
  unary input (sqrt and widening in all six modes; `cls neg abs`); for each
  binary op (arithmetic in each mode; `min max ucomi comi eq lt le
  unordered` once) every pair of special values plus `N` random pairs;
  random narrowing from binary32/64; the compiled API's `fma` (every
  triple of edge values, random and near-cancelling triples) and integer
  conversions (boundaries, random integers, every encoding) against `Ref`,
  which the oracle lacks; the compiled public API
  (`X86Float.F16`/`BF16`, the fast implementation) on every unary input,
  every pair of special values and `N` random operands per op and mode;
  `Spec` against the oracle and `Spec` against `Ref` on further seeded
  samples.
* `halftest bench`: time per evaluation of `Ref`, `Spec` and the API.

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
  let I : HModel := match o.get "model" "ref" with
    | "spec" => .impl specH
    | "api" => .api
    | _ => .impl refH
  let oracle : System.FilePath := o.get "oracle" defaultOracle.toString
  if !(← oracle.pathExists) then
    IO.eprintln s!"halftest: no oracle at {oracle}; run `make -C tests/half`"; return 3
  let full := if op.binary || op == .from32 then 2 ^ 32 else 2 ^ 16
  let start := num (o.get "start" "0")
  if start > full then
    IO.eprintln s!"sweep: --start {toHex start} is past the end of the range ({toHex full})"; return 2
  let count := num (o.get "count" (toString (full - start)))
  if start + count > full then
    IO.eprintln s!"sweep: --start {toHex start} --count {toHex count} is past the end of the range \
      ({toHex full})"; return 2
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
  let model (I : HModel) (h : HFmt) (op : HOp) (rm : RoundingMode) := faulty fault I h op rm
  let refM : HModel := .impl refH
  let specM : HModel := .impl specH
  -- the modes an op is checked in: all six, or one if it ignores the mode
  let opModes (op : HOp) : List RoundingMode := if op.rmFree then [.nearestEven] else modes
  let modeDescr (op : HOp) : String := if op.rmFree then "" else ", 6 modes"
  for h in HFmt.all do
    IO.println s!"format {h.name}"
    -- every unary input
    for op in [HOp.sqrt, .cvt32, .cvt64, .cls, .neg, .abs] do
      block o acc s!"{op.name} (all 2^16 inputs{modeDescr op})" <| parallel <|
        (opModes op).toArray.map fun rm =>
          listCheck oracle (model refM h op rm) h op rm #["range", "0", "10000"] (2 ^ 16) maxReport
    -- binary ops: every pair of special values, plus random pairs
    for op in [HOp.add, .sub, .mul, .div, .min, .max, .ucomi, .comi, .eq, .lt, .le, .unord] do
      block o acc s!"{op.name} (special pairs + {pairs} random pairs{modeDescr op})" <| parallel <|
        (opModes op).toArray.map fun rm => do
          let s1 ← listCheck oracle (model refM h op rm) h op rm #["edge"] (edgeCount op) maxReport
          let sd := Rng.deriveSeed seed s!"{h.name} {op.name} {rmName rm}"
          let s2 ← listCheck oracle (model refM h op rm) h op rm
            #["random", toHex sd.toNat, toHex pairs] pairs maxReport
          return s1.merge s2 maxReport
    -- narrowing from binary32 and binary64
    for op in [HOp.from32, .from64] do
      block o acc s!"{op.name} ({4 * pairs} random operands, 6 modes)" <| parallel <|
        modes.toArray.map fun rm =>
          let sd := Rng.deriveSeed seed s!"{h.name} {op.name} {rmName rm}"
          listCheck oracle (model refM h op rm) h op rm #["random", toHex sd.toNat, toHex (4 * pairs)]
            (4 * pairs) maxReport
    let opsModes := HOp.all.toArray.flatMap fun op => (opModes op).toArray.map fun rm => (op, rm)
    -- the compiled public API (the fast implementation), against the oracle
    block o acc s!"the API against the oracle (unary inputs, special pairs + {pairs} random per op and mode)" <|
      parallel <| opsModes.map fun (op, rm) => do
        if op == .from32 || op == .from64 then
          let sd := Rng.deriveSeed seed s!"api {h.name} {op.name} {rmName rm}"
          return ← listCheck oracle (model .api h op rm) h op rm #["random", toHex sd.toNat, toHex pairs]
            pairs maxReport
        if !op.binary then
          return ← listCheck oracle (model .api h op rm) h op rm #["range", "0", "10000"] (2 ^ 16)
            maxReport
        let s1 ← listCheck oracle (model .api h op rm) h op rm #["edge"] (edgeCount op) maxReport
        let sd := Rng.deriveSeed seed s!"api {h.name} {op.name} {rmName rm}"
        let s2 ← listCheck oracle (model .api h op rm) h op rm
          #["random", toHex sd.toNat, toHex pairs] pairs maxReport
        return s1.merge s2 maxReport
    -- the API's fma and integer conversions, which the oracle lacks, against Ref
    let fmaN := pairs / 4
    let fe := (fmaEdges h).length
    block o acc s!"the API fma = Ref (every {fe}^3 edge triple, {2 * fmaN} random and near-cancelling triples, 6 modes)" <| do
      let tasks ← modes.toArray.mapM fun rm =>
        IO.asTask (prio := .dedicated) (IO.lazyPure fun _ => fmaCheck h rm seed fmaN)
      let mut st : Stats := {}
      let mut single := 0
      let mut nanPrec := 0
      for t in tasks do
        let r ← IO.ofExcept t.get
        st := st.merge r.st maxReport
        single := single + r.single
        nanPrec := nanPrec + r.nanPrec
      IO.println s!"  fma: {single} triples where fma differs from multiply-then-add, {nanPrec} with two or more NaNs"
      if single == 0 || nanPrec == 0 then
        return { st with errors := st.errors + 1,
                         log := st.log.push "ERROR: no single-rounding or NaN-precedence case was checked" }
      return st
    block o acc s!"the API integer to float = Ref ({intEdges.length} boundary and {pairs} random integers, 6 modes)" <|
      parallel <| modes.toArray.map fun rm => IO.lazyPure fun _ => ofIntCheck h rm seed pairs
    block o acc s!"the API float to integer = Ref (every encoding, 4 conversions)" <|
      IO.lazyPure fun _ => toIntCheck h
    -- the specification itself, against the oracle
    block o acc s!"Spec against the oracle ({specN} random per op and mode)" <| parallel <|
      opsModes.map fun (op, rm) =>
        let sd := Rng.deriveSeed seed s!"spec {h.name} {op.name} {rmName rm}"
        listCheck oracle (model specM h op rm) h op rm #["random", toHex sd.toNat, toHex specN]
          specN maxReport
    -- Spec = Ref on another sample (no oracle)
    block o acc s!"Spec = Ref ({specN} random per op and mode)" <| parallel <|
      opsModes.map fun (op, rm) => do
        let mut g := Rng.ofSeed (Rng.deriveSeed seed s!"spec=ref {h.name} {op.name} {rmName rm}")
        let mut st : Stats := {}
        for _ in [0:specN] do
          let (x, g') := randOperand op g
          g := g'
          let e := eval specH h op rm x
          let got := model refM h op rm x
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
      for (name, I) in [("ref", HModel.impl refH), ("spec", .impl specH), ("api", .api)] do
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
          acc := acc + (I.eval h op .nearestEven x).1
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

