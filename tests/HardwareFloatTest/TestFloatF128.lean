/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.TestFloat
import HardwareFloatTest.F128Model

open IEEEFloat

/-!
# Berkeley TestFloat: binary128 (`testfloat --arch f128`)

The `f128` functions of `testfloat_gen`, generated with tininess detected
*before* rounding (`-tininessbefore`), checked against the binary128 models
of `HardwareFloatTest.F128Model`: the public `AArch64Float.F128` API
(`--model api`) or the specification under `f128Policy` (`--model spec`),
in the four FPCR rounding modes (`near_even minMag min max`):

| TestFloat | model |
|---|---|
| `f128_add sub mul div sqrt` | `F128.addWith subWith mulWith divWith sqrtWith` (on `IEEEFloat.F128`) |
| `f128_mulAdd a b c` (`a·b + c`) | `F128.fmaWith a b c` (`fmal`) |
| `f128_eq le lt` | `F128.eqWith leWith ltWith` |
| `f128_eq_signaling le_quiet lt_quiet` | `F128.compareWith true`, `compareWith false` read as predicates |
| `f128_to_f16/f32/f64`, `f16/f32/f64_to_f128` | `F128.toF16With …`, `F128.ofF16With …` |
| `i32 i64 ui32 ui64` to `f128` | `F128.ofInt32With ofInt64With ofUInt32With ofUInt64With` |
| `f128_to_i32 i64 ui32 ui64` with `-exact`, `-rminMag` only | `F128.truncInt32With truncInt64With truncUInt32With truncUInt64With` (C's casts) |

The settings are those of the binary128 policy (`PLAN.md`, *Testing*,
TestFloat): tininess before rounding, and `0 × ∞ + qNaN` raising invalid,
as SoftFloat does, so nothing is exempt (`ie-exempt=0`).  The comparison
is that of `HardwareFloatTest.TestFloat.check`: result bits and the five flags
exactly, with two fields excluded (`tests/ORACLES.md`):

* NaN payloads: when TestFloat's result is a NaN only a NaN is required
  (SoftFloat's default NaN and NaN choice are its own; the binary128 NaN
  rules are checked by `f128-kat`, `f128-obs` and `f128diff --target a64`);
* the integer of an invalid conversion: when TestFloat signals invalid
  the model must too, and its saturated integer (`saturateSign`) is not
  compared (it is checked by `f128-kat` and against the oracle).

The conversions to integer run in `minMag` only: the binary128 API has
C's truncating casts and no other rounding.
-/

namespace HardwareFloatTest.TestFloat

def f128Fmt : Format := Format.binary128

/-- The oracle's name of a rounding mode. -/
def rmName : RoundingMode → String
  | .towardZero => "rtz" | .down => "rdn" | .up => "rup" | _ => "rne"

/-- Our outcome of the binary128 operation `op` (an oracle op name, or
`eqsig`) on the generator's operands. -/
def evalF128 (m : F128.Model) (op : String) (int : Bool) (rm : RoundingMode) (v : Array Nat) : Ours :=
  match m.eval op (F128.envOf (rmName rm) 0) v[0]! (v[1]?.getD 0) (v[2]?.getD 0) with
  | none => ⟨none, 0xFF⟩
  | some o => ⟨if int && o.flags &&& 1 != 0 then none else some o.res, o.flags⟩

def funcsF128 (m : F128.Model) : List Func :=
  let F := Arg.float f128Fmt "f128"
  let fn (name op : String) (args : List Arg) (res : Arg) (rounding := true) : Func :=
    let int := match res with | .int .. => true | _ => false
    { name, args, res, rounding, toInt := int
      modeSet := if !rounding then none else if int then some ["minMag"] else some a64Modes
      eval := evalF128 m op int }
  [ fn "f128_add" "add" [F, F] F, fn "f128_sub" "sub" [F, F] F, fn "f128_mul" "mul" [F, F] F,
    fn "f128_div" "div" [F, F] F, fn "f128_sqrt" "sqrt" [F] F, fn "f128_mulAdd" "fma" [F, F, F] F,
    fn "f128_eq" "eq" [F, F] .bool false, fn "f128_le" "le" [F, F] .bool false,
    fn "f128_lt" "lt" [F, F] .bool false, fn "f128_eq_signaling" "eqsig" [F, F] .bool false,
    fn "f128_le_quiet" "islessequal" [F, F] .bool false,
    fn "f128_lt_quiet" "isless" [F, F] .bool false ] ++
  formats.flatMap (fun (g, n) =>
    [ fn s!"f128_to_{n}" s!"to{n}" [F] (.float g n), fn s!"{n}_to_f128" s!"from{n}" [.float g n] F ]) ++
  ints.flatMap (fun (s, w, n) =>
    let c := if s then "i" else "u"
    [ fn s!"{n}_to_f128" s!"from{c}{w}" [.int s w] F, fn s!"f128_to_{n}" s!"to{c}{w}" [F] (.int s w) ])

end HardwareFloatTest.TestFloat
