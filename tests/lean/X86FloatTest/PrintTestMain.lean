import X86FloatTest.PrintTest

open X86Float X86Float.Literal X86FloatTest X86FloatTest.PrintTest

/-- `printtest [quick|full] [seed]`. -/
def main (args : List String) : IO UInt32 := do
  let full := args.head? == some "full"
  let seed : UInt64 := ((args.drop 1).head?.bind String.toNat?).getD 20261 |>.toUInt64
  let nRand := if full then 500000 else 20000
  IO.println s!"printtest {if full then "full" else "quick"} seed {seed}"
  unless ← oraclePath.pathExists do
    IO.eprintln s!"oracle {oraclePath} not found: run `make -C tests/literals`"
    return 2
  let t0 ← IO.monoMsNow
  let mut r : Report := {}
  for F in [F64f, F32f] do
    let corpus := (corpus (if F.width = 64 then .f64 else .f32)).toArray.map (·.toNat)
    r ← runBatch r F s!"{F.ty}-corpus" corpus
    r ← runBatch r F s!"{F.ty}-pow2" (powersOfTwo F)
    let mut i := 0
    while i < nRand do
      let m := min 100000 (nRand - i)
      r ← runBatch r F s!"{F.ty}-random" (randomBits F (Rng.deriveSeed seed s!"{F.ty}r{i}") m)
      r ← runBatch r F s!"{F.ty}-structured"
        (structured F (Rng.deriveSeed seed s!"{F.ty}s{i}") (m / 4))
      i := i + m
  -- every binary32 boundary class: all exponents with the extreme fractions
  let mut b32 : Array Nat := #[]
  for be in [0:255] do
    for fr in [0, 1, 2, 2 ^ 22, 2 ^ 23 - 2, 2 ^ 23 - 1] do
      b32 := b32.push (be * 2 ^ 23 + fr)
  r ← runBatch r F32f "f-boundary" b32
  let t1 ← IO.monoMsNow
  IO.println s!"  {r.checks} checks in {t1 - t0} ms"
  IO.println s!"  digit-count histogram (1..17): {(r.digitHist.toList.drop 1)}"
  -- timing of shortest printing for binary64 extremes and random values
  let extremes : List (String × Nat) := [("max finite", 0x7FEFFFFFFFFFFFFF),
    ("min subnormal", 1), ("max subnormal", 0x000FFFFFFFFFFFFF), ("min normal", 0x0010000000000000),
    ("1.0", 0x3FF0000000000000), ("0.1", 0x3FB999999999999A)]
  for (name, n) in extremes do
    let (t, _) ← worstTime F64f #[n] 20
    IO.println s!"  toShortestDec binary64 {name}: {t / 1000} µs"
  let rnd := randomBits F64f (Rng.deriveSeed seed "perf") (if full then 20000 else 2000)
  let (wt, wn) ← worstTime F64f (rnd.filter (isFiniteBits F64f)) 3
  IO.println s!"  toShortestDec binary64 random: worst {wt / 1000} µs (at 0x{hexOf wn})"
  let t2 ← IO.monoNanosNow
  let mut acc := 0
  for n in rnd do
    if isFiniteBits F64f n then acc := acc + (toShortestDec (F64f.bits n)).m % 2
  let t3 ← IO.monoNanosNow
  IO.println s!"  toShortestDec binary64 random: mean {(t3 - t2) / rnd.size / 1000} µs ({acc})"
  let mut code : UInt32 := 0
  if full && wt > 1000000 then
    IO.eprintln s!"FAIL: shortest printing took {wt / 1000} µs (limit 1000 µs)"
    code := 1
  if r.failures > 0 then
    IO.eprintln s!"FAIL: {r.failures} mismatches (seed {seed})"
    code := 1
  else IO.println "printtest: all checks passed"
  return code
