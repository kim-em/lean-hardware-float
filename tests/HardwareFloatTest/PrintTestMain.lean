import HardwareFloatTest.PrintTest
import HardwareFloatTest.PrintTestX87
import HardwareFloatTest.PrintTestF128
import HardwareFloatTest.PrintfTest

open IEEEFloat

/-!
`lake -d tests exe printtest [quick|full] [seed] [--x87|--f128] [--fault ulp|nan|zerosign|digits|jbit]`:
hex and shortest decimal printing against glibc (the oracle
`tests/literals`, built with `make -C tests/literals`).  With `--x87`, the
x87 `long double` printers instead of binary64 and binary32
(`HardwareFloatTest.PrintTestX87`); the fault `jbit` is for that mode only.
With `--f128`, the binary128 `long double` printers
(`HardwareFloatTest.PrintTestF128`).  See
tests/ORACLES.md.  Printing time is measured by `lake -d tests exe litbench`.

Prints `TOTAL checked=N failures=F errors=E`; exit status 0 (pass),
1 (mismatches), 2 (usage), 3 (infrastructure: missing or failing oracle,
malformed answers), 4 (nothing checked), 77 with a `SKIP` line for `--x87`
where `long double` is not the x87 format (for `--f128`, where glibc has no
binary128 entry points).

`lake -d tests exe printtest printf [quick|full] [seed] [--fault ulp|mode|width|case|zeronan]`:
the `printf` conversions (`X86Float.C.formatDouble…`, `AArch64Float.C.format…`)
against glibc's `snprintf` (`tests/literals/printf_oracle.c`), the whole
output compared (`HardwareFloatTest.PrintfTest`).
-/

open X86Float IEEEFloat.Literal HardwareFloatTest HardwareFloatTest.PrintTest

def usage : String :=
  "usage: printtest [quick|full] [seed] [--x87|--f128] [--fault ulp|nan|zerosign|digits|jbit]\n" ++
  "       printtest printf [quick|full] [seed] [--fault ulp|mode|width|case|zeronan]"

/-- The format printed: binary64 and binary32, x87, or binary128. -/
inductive Mode where
  | std | x87 | f128
deriving DecidableEq

/-- Positional `[quick|full] [seed]`, `--x87`, `--f128` and `--fault NAME`. -/
def parseArgs : List String → List String → Option PrintFault → Mode →
    Except String (List String × PrintFault × Mode)
  | [], pos, f, x => .ok (pos.reverse, f.getD {}, x)
  | "--fault" :: v :: r, pos, _, x => match PrintFault.ofString? v with
    | some k => parseArgs r pos (some k) x
    | none => .error s!"bad --fault {v}"
  | "--x87" :: r, pos, f, _ => parseArgs r pos f .x87
  | "--f128" :: r, pos, f, _ => parseArgs r pos f .f128
  | a :: r, pos, f, x =>
    if a.startsWith "-" then .error s!"unknown argument {a}" else parseArgs r (a :: pos) f x

def run (full : Bool) (seed : UInt64) (pf : PrintFault) (mode : Mode) : IO UInt32 := do
  let x87 := mode == .x87
  let f128 := mode == .f128
  let nRand := if full then 500000 else 20000
  IO.println s!"printtest {if full then "full" else "quick"}{if x87 then " x87" else if f128 then " f128" else ""} seed {seed} fault {pf.name}"
  unless ← oraclePath.pathExists do
    IO.eprintln s!"oracle {oraclePath} not found: run `make -C tests/literals`"
    return 3
  if x87 then
    if let some why ← PrintTestX87.oracleSkip? then
      IO.println why
      return 77
  if f128 then
    match ← PrintTestF128.oracleProbe with
    | .error why => IO.println why; return 77
    | .ok n => IO.println s!"  oracle: glibc binary128 entry points via {n}"
  let t0 ← IO.monoMsNow
  let mut r : Report := {}
  if x87 then r ← PrintTestX87.run full seed pf
  if f128 then r ← PrintTestF128.run full seed pf
  for F in (if x87 || f128 then [] else [F64f, F32f]) do
    let corpus := (corpus (if F.width = 64 then .f64 else .f32)).toArray.map (·.toNat)
    r ← runBatch r F s!"{F.ty}-corpus" corpus pf
    r ← runBatch r F s!"{F.ty}-pow2" (powersOfTwo F) pf
    let mut i := 0
    while i < nRand do
      let m := min 100000 (nRand - i)
      r ← runBatch r F s!"{F.ty}-random" (randomBits F (Rng.deriveSeed seed s!"{F.ty}r{i}") m) pf
      r ← runBatch r F s!"{F.ty}-structured"
        (structured F (Rng.deriveSeed seed s!"{F.ty}s{i}") (m / 4)) pf
      i := i + m
  -- every binary32 boundary class: all exponents with the extreme fractions
  let mut b32 : Array Nat := #[]
  for be in [0:255] do
    for fr in [0, 1, 2, 2 ^ 22, 2 ^ 23 - 2, 2 ^ 23 - 1] do
      b32 := b32.push (be * 2 ^ 23 + fr)
  unless x87 || f128 do r ← runBatch r F32f "f-boundary" b32 pf
  let t1 ← IO.monoMsNow
  IO.println s!"  {r.checks} checks in {t1 - t0} ms"
  IO.println s!"  digit-count histogram (1..{r.digitHist.size - 1}): {(r.digitHist.toList.drop 1)}"
  IO.println s!"TOTAL checked={r.checks} failures={r.failures} errors={r.errors} fault={pf.name} seed={seed}"
  if r.errors > 0 then
    IO.eprintln s!"FAIL: {r.errors} malformed oracle answers"
    return 3
  if r.checks == 0 then return 4
  if r.failures > 0 then
    IO.eprintln s!"FAIL: {r.failures} mismatches (seed {seed})"
    return 1
  IO.println "printtest: all checks passed"
  return 0

/-- `printtest printf [quick|full] [seed] [--fault …]`, with its own faults. -/
def mainPrintf (args : List String) : IO UInt32 := do
  let rec go : List String → List String → PrintfTest.PFault → Except String (List String × PrintfTest.PFault)
    | [], pos, f => .ok (pos.reverse, f)
    | "--fault" :: v :: r, pos, _ => match PrintfTest.PFault.ofString? v with
      | some k => go r pos k
      | none => .error s!"bad --fault {v}"
    | a :: r, pos, f => if a.startsWith "-" then .error s!"unknown argument {a}" else go r (a :: pos) f
  match go args [] .none with
  | .error e => IO.eprintln s!"{e}\n{usage}"; return 2
  | .ok (pos, fault) =>
    let full := pos.head? == some "full"
    let seed : UInt64 := ((pos.drop 1).head?.bind String.toNat?).getD 20262 |>.toUInt64
    if pos.length > 2 || !(pos.head?.all (· ∈ ["quick", "full"])) ||
        !((pos.drop 1).head?.all (·.toNat?.isSome)) then
      IO.eprintln usage
      return 2
    try PrintfTest.run full seed fault
    catch e => IO.eprintln s!"printtest printf: infrastructure error: {e}"; return 3

def main (args : List String) : IO UInt32 := do
  if args.head? == some "printf" then return ← mainPrintf args.tail
  match parseArgs args [] none .std with
  | .error e => IO.eprintln s!"{e}\n{usage}"; return 2
  | .ok (pos, pf, mode) =>
    if pos.length > 2 || !(pos.head?.all (· ∈ ["quick", "full"])) ||
        !((pos.drop 1).head?.all (·.toNat?.isSome)) || (pf.jbit && mode != .x87) then
      IO.eprintln usage; return 2
    let full := pos.head? == some "full"
    let seed : UInt64 := ((pos.drop 1).head?.bind String.toNat?).getD 20261 |>.toUInt64
    try run full seed pf mode
    catch e => IO.eprintln s!"printtest: infrastructure error: {e}"; return 3
