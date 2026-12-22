/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.LibmOracle
import HardwareFloatTest.Process

open IEEEFloat HardwareFloatTest HardwareFloatTest.LibmOracle

/-!
# The exact library functions against the host's C library (`libmoracle`)

Runs the black-box oracle of `tests/libm` (the host C library's `fmod`,
`remainder`, `remquo`, `frexp`, `ldexp`, `scalbn`, `scalbln`, `ilogb`, `logb`,
`nextafter`, `nexttoward` and `fdim` at `float`, `double` and `long double`,
in the rounding mode set with `fesetround`, the exceptions read with
`fetestexcept`) on the corpus of `HardwareFloatTest.LibmOracle` and on random
operands, in the four rounding modes, and compares the result's encoding,
the five C exceptions and the integer result with the `…With` forms of the
target's C view (`X86Float.C`, `AArch64Float.C`, `HardwareFloatTest/LibmOracle.lean`).

The choices C leaves open are reported, not failed: the payload of a NaN
result, the exceptions for a signalling NaN operand, the quotient bits of
`remquo` beyond the three C requires and where the result is a NaN, the
exponent `frexp` stores for an infinity or a NaN, the values of `FP_ILOGB0`
and `FP_ILOGBNAN`, and (x87) the results for unsupported encodings.

Each answer of the library is also checked against the Annex F contract the
C views are proved to meet (`IEEEFloat.C.FmodPermitted` and the others;
`HardwareFloatTest.LibmOracle.contract`), and a violation is a failure.
With `--contract-only` the C library is not run, only that check, so it
runs for either target on any host.

`libmoracle [--oracle PATH] [--target x86|a64] [--n N] [--seed S] [--fault F] [--contract-only]`,
with `F` one of the faults of `HardwareFloatTest.LibmOracle.faulty`.  Under a
fault, every function, type and rounding mode checked that the fault applies
to (`faultApplies`) must show a failure: the comparison with the C library
(or, with `--contract-only`, the contract check) of each that does not is
listed as `UNDETECTED`, and counted in the `undetected` field of the `TOTAL`
line, which `scripts/fault-injection.sh` requires to be 0.  Exit
status 0 (pass), 1 (mismatches), 2 (usage), 3 (oracle errors), 77 (with a `SKIP` line: the
oracle's `long double` is not the target's).  Run by `scripts/libm-exact-tests.sh`
after `make -C tests/libm`.
-/

def main (args : List String) : IO UInt32 := do
  let rec parse (args : List String) (oracle target fault : String) (n seed : Nat) (only : Bool) :
      Except String (String × String × String × Nat × Nat × Bool) :=
    match args with
    | [] => .ok (oracle, target, fault, n, seed, only)
    | "--oracle" :: v :: r => parse r v target fault n seed only
    | "--target" :: v :: r => parse r oracle v fault n seed only
    | "--contract-only" :: r => parse r oracle target fault n seed true
    | "--fault" :: v :: r =>
      if v == "none" || faults.contains v then parse r oracle target v n seed only
      else .error s!"unknown fault {v}"
    | "--n" :: v :: r => match v.toNat? with
      | some k => parse r oracle target fault k seed only | none => .error s!"bad --n {v}"
    | "--seed" :: v :: r => match v.toNat? with
      | some k => parse r oracle target fault n k only | none => .error s!"bad --seed {v}"
    | a :: _ => .error s!"unknown argument {a}"
  match parse args "tests/.lake/libm/exact-oracle" "x86" "none" 300 1 false with
  | .error e => IO.eprintln e; return 2
  | .ok (oracle, target, fault, n, seed, only) =>
  let some tgt := Target.ofString? target | IO.eprintln s!"unknown target {target}"; return 2
  let cases := allCases tgt seed.toUInt64 n
  let contractRun : IO ContractTally := do
    let mut ct : ContractTally := {}
    for c in cases do
      match faulty fault tgt c with
      | some lib => ct := ct.add tgt c lib
      | none => pure ()
    return ct
  if only then
    let ct ← contractRun
    ct.print
    let miss := undetected fault ct.keys ct.failedKeys
    for k in miss do IO.println s!"UNDETECTED fault {fault}: {k}"
    IO.println s!"TOTAL checked={ct.checked} failures={ct.failures} errors=0 undetected={miss.length}"
    return if ct.failures > 0 then 1 else 0
  -- the implementation's open choices, and the `long double` format
  let info ← try outputWithInput oracle "info\n"
    catch e => IO.eprintln s!"libmoracle: cannot run {oracle}: {e}"; return 3
  if info.exitCode != 0 then
    IO.eprintln s!"libmoracle: oracle exited {info.exitCode}: {info.stderr}"; return 3
  let infoLine := info.stdout.trimAscii.toString
  IO.println s!"oracle: {infoLine}"
  let want := match tgt with | .x86 => "ldbl_mant_dig=64" | .a64 => "ldbl_mant_dig=113"
  unless (infoLine.splitOn " ").contains want do
    IO.println s!"SKIP libmoracle --target {target}: the host's long double is not the {target} one ({want})"
    return 77
  let input := String.join (cases.toList.map fun c => c.line ++ "\n")
  let out ← try outputWithInput oracle input
    catch e => IO.eprintln s!"libmoracle: cannot run {oracle}: {e}"; return 3
  if out.exitCode != 0 then
    IO.eprintln s!"libmoracle: oracle exited {out.exitCode}: {out.stderr}"; return 3
  let lines := (out.stdout.splitOn "\n").filter (· != "")
  if lines.length != cases.size then
    IO.eprintln s!"libmoracle: {lines.length} answers for {cases.size} questions"; return 3
  let mut t : Tally := {}
  for (c, got) in cases.toList.zip lines do
    t := t.add tgt c got fault
  t.print
  let ct ← contractRun
  ct.print
  let failures := t.failures + ct.failures
  -- a fault must be detected by the comparison with the C library itself,
  -- for every function, type and rounding mode it applies to
  let miss := undetected fault t.keys t.failedKeys
  for k in miss do IO.println s!"UNDETECTED fault {fault}: {k}"
  IO.println s!"TOTAL checked={cases.size} failures={failures} errors={t.errors} undetected={miss.length}"
  return if t.errors > 0 then 3 else if failures > 0 then 1 else 0
