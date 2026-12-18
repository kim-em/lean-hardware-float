/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.Int128Test
import HardwareFloatTest.Process

open IEEEFloat HardwareFloatTest

/-!
# 128-bit integer conversions against the C compiler's (`int128oracle`)

Runs the oracle of `tests/int128` (the C compiler's conversions of
`__int128` and `unsigned __int128` to `float` and `double`, in the rounding
mode set with `fesetround`) on the boundary corpus of
`HardwareFloatTest.Int128Test` and on random operands, in the four rounding
modes, and compares result bits and the five C exception flags with
`F32`/`F64` `ofInt128With`/`ofUInt128With`.

`int128oracle [--oracle PATH] [--n N] [--seed S]`.  Exit status 0 (pass), 1
(mismatches), 2 (usage), 3 (oracle errors).  Run in CI after
`make -C tests/int128`.
-/

def modes : List (String × RoundingMode) :=
  [("rne", .nearestEven), ("rdn", .down), ("rup", .up), ("rtz", .towardZero)]

def hex64 (n : Nat) : String := (BitVec.ofNat 64 n).toHex

/-- The library's answer, as the oracle prints it (bits, MXCSR-position flags
without the denormal flag, which C does not have). -/
def expected (op : String) (rm : RoundingMode) (x : BitVec 128) : String :=
  let show' {w : Nat} (r : BitVec w × Flags) : String :=
    s!"R {Nat.toDigits 16 r.1.toNat |> String.ofList} {Nat.toDigits 16 (IEEEFloat.Flags.toNat r.2 % 2 + IEEEFloat.Flags.toNat r.2 / 4 * 4) |> String.ofList}"
  match op with
  | "u2s" => let r := X86Float.F32.ofUInt128With rm x; show' (r.1.toBits, r.2)
  | "s2s" => let r := X86Float.F32.ofInt128With rm x; show' (r.1.toBits, r.2)
  | "u2d" => let r := X86Float.F64.ofUInt128With rm x; show' (r.1.toBits, r.2)
  | _ => let r := X86Float.F64.ofInt128With rm x; show' (r.1.toBits, r.2)

def main (args : List String) : IO UInt32 := do
  let rec parse (args : List String) (oracle : String) (n seed : Nat) :
      Except String (String × Nat × Nat) :=
    match args with
    | [] => .ok (oracle, n, seed)
    | "--oracle" :: v :: r => parse r v n seed
    | "--n" :: v :: r => match v.toNat? with | some k => parse r oracle k seed | none => .error s!"bad --n {v}"
    | "--seed" :: v :: r => match v.toNat? with | some k => parse r oracle n k | none => .error s!"bad --seed {v}"
    | a :: _ => .error s!"unknown argument {a}"
  match parse args "tests/.lake/int128/int128-oracle" 20000 1 with
  | .error e => IO.eprintln e; return 2
  | .ok (oracle, n, seed) =>
  let xs := Int128Test.corpus ++ Int128Test.randoms seed.toUInt64 n
  let mut cases : Array (String × String × Nat) := #[]
  for x in xs do
    for op in ["u2s", "s2s", "u2d", "s2d"] do
      for (rmName, _) in modes do
        cases := cases.push (op, rmName, x)
  let input := String.join (cases.toList.map fun (op, rm, x) =>
    s!"{op} {rm} {hex64 (x / 2 ^ 64)} {hex64 (x % 2 ^ 64)}\n")
  let out ← try outputWithInput oracle input
    catch e => IO.eprintln s!"int128oracle: cannot run {oracle}: {e}"; return 3
  if out.exitCode != 0 then
    IO.eprintln s!"int128oracle: oracle exited {out.exitCode}: {out.stderr}"; return 3
  let lines := (out.stdout.splitOn "\n").filter (· != "")
  if lines.length != cases.size then
    IO.eprintln s!"int128oracle: {lines.length} answers for {cases.size} questions"; return 3
  let mut bad := 0
  let mut errors := 0
  for ((op, rm, x), got) in cases.toList.zip lines do
    if got.startsWith "E" then errors := errors + 1; continue
    let rmode := (modes.find? (·.1 == rm)).map (·.2) |>.getD .nearestEven
    let want := expected op rmode (BitVec.ofNat 128 x)
    if got != want then
      bad := bad + 1
      if bad ≤ 10 then IO.println s!"MISMATCH {op} {rm} {(BitVec.ofNat 128 x).toHex}: oracle {got}, library {want}"
  IO.println s!"TOTAL checked={cases.size} failures={bad} errors={errors}"
  return if bad == 0 && errors == 0 then 0 else if errors > 0 then 3 else 1
