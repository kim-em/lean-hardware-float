/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean
import X86FloatTest.AuditCore

/-!
# The compiled call graph reaches host floating point only through the native entry points

Run by `scripts/audit.sh` (`lake env lean --run`).  The kernel-term walk of
`X86FloatTest.Audit` does not see compiler substitutions; this check reads
the compiled IR, which has every `@[csimp]` hook applied.

* `nativeIRProblems` on the three libraries: from every compiled declaration
  (auxiliary ones included), the walk reaches no host float declaration
  except through a native entry point, and each entry point calls only the
  allowed core operations (`nativePrimitives`), directly.
* The native path is reached: every declaration of
  `X86FloatTest.NativeUse` (a downstream `module` calling the API and the C
  view) calls its native entry point directly, and so does the compiled AArch64
  C view's arithmetic.
* Negative cases: on `X86FloatTest.NativeCheckFixture`, with its own entry
  points, the check must report exactly the leaks listed there, and must not
  report the caller of an entry point.
-/

open Lean

/-- `(caller, entry point it must call)`. -/
def mustCall : List (Name × Name) :=
  let u := `X86FloatTest.NativeUse
  [(u ++ `x64add, `X86Float.Native.F64.add), (u ++ `x64sub, `X86Float.Native.F64.sub),
   (u ++ `x64mul, `X86Float.Native.F64.mul), (u ++ `x64div, `X86Float.Native.F64.div),
   (u ++ `x64sqrt, `X86Float.Native.F64.sqrt), (u ++ `x64fma, `X86Float.Native.F64.fma),
   (u ++ `x64fmadd132, `X86Float.Native.F64.fmadd132),
   (u ++ `x64fmadd213, `X86Float.Native.F64.fmadd213),
   (u ++ `x64fmadd231, `X86Float.Native.F64.fmadd231),
   (u ++ `x32add, `X86Float.Native.F32.add), (u ++ `x32sqrt, `X86Float.Native.F32.sqrt),
   (u ++ `x32fma, `X86Float.Native.F32.fma), (u ++ `xCdiv, `X86Float.Native.F64.div),
   (u ++ `xCfma, `X86Float.Native.F32.fma),
   (u ++ `a64add, `AArch64Float.Native.F64.add), (u ++ `a64madd, `AArch64Float.Native.F64.madd),
   (u ++ `a32div, `AArch64Float.Native.F32.div), (u ++ `a32sqrt, `AArch64Float.Native.F32.sqrt),
   (u ++ `aCmul, `AArch64Float.Native.F64.mul), (u ++ `aCsub, `AArch64Float.Native.F32.sub),
   (u ++ `x64ofU32, `X86Float.Native.F64.ofUInt32), (u ++ `x32ofU64, `X86Float.Native.F32.ofUInt64),
   (u ++ `xCofU64, `X86Float.Native.F64.ofUInt64), (u ++ `a64ofU64, `AArch64Float.Native.F64.ofUInt64),
   (u ++ `a32ofU32, `AArch64Float.Native.F32.ofUInt32)] ++
  -- the A64 C view is compiled where the API's native hooks are visible
  (["add", "sub", "mul", "div", "sqrt", "ofUInt32", "ofUInt64"].flatMap fun o =>
    [(`AArch64Float.C.Double ++ o.toName, `AArch64Float.Native.F64 ++ o.toName),
     (`AArch64Float.C.Single ++ o.toName, `AArch64Float.Native.F32 ++ o.toName)]) ++
  [(`AArch64Float.C.Double.fma, `AArch64Float.Native.F64.madd),
   (`AArch64Float.C.Single.fma, `AArch64Float.Native.F32.madd)]

/-- Negative cases (`fixture` argument; a second import needs a process of its own). -/
unsafe def fixture : IO UInt32 := do
  let envF ← importModules #[{ module := `X86FloatTest.NativeCheckFixture }] {} (loadExts := true)
    (level := .private)
  let fx := `X86FloatTest.NativeFixture
  let (_, fprobs) ← nativeIRProblems envF (· == `X86FloatTest.NativeCheckFixture)
    [fx ++ `entryOk, fx ++ `entryBad]
  let expected := [`leak, `helper, `leakConv, `entryBad].map (fx ++ ·)
  let wrong := [`entryOk, `viaEntry, `leakDeep].map (fx ++ ·)
  let missed := expected.filter (!fprobs.contains ·)
  let spurious := fprobs.toList.filter (wrong.contains ·)
  IO.println s!"native check fixture: {fprobs.size} problems reported, missed {missed}, spurious {spurious}"
  return if missed.isEmpty && spurious.isEmpty then 0 else 1

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  if args == ["fixture"] then return ← fixture
  let env ← importModules #[{ module := `IEEEFloat }, { module := `X86Float },
    { module := `X86Float.Legacy }, { module := `AArch64Float },
    { module := `IEEEFloat.Core.LeanFloatSInt }, { module := `X86Float.LeanFloatSInt },
    { module := `AArch64Float.LeanFloatSInt }, { module := `X86FloatTest.NativeUse }]
    {} (loadExts := true) (level := .private)
  let ours := fun (m : Name) =>
    m.getRoot == `X86Float || m.getRoot == `IEEEFloat || m.getRoot == `AArch64Float
  let (nRoots, probs) ← nativeIRProblems env ours
  IO.println s!"native path, compiled call graph: {nRoots} compiled declarations of the libraries, \
    {nativeEntryPoints.length} entry points, {probs.size} problems"
  let mut bad := probs.size
  let decls := irDecls env
  for (caller, entry) in mustCall do
    match decls.get? caller with
    | none => IO.println s!"{caller}: no IR declaration"; bad := bad + 1
    | some (_, d) =>
      if !(irCallees env d).contains entry then
        IO.println s!"{caller} does not call the native entry point {entry}: calls {irCallees env d}"
        bad := bad + 1
  IO.println s!"native path reached: {mustCall.length} compiled callers checked"
  return if bad == 0 then 0 else 1
