/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# The compiled AArch64 C view runs the implementation, not the specification

Run by `scripts/audit.sh` (`lake -d tests env lean --run`).  For each wrapper of
`AArch64Float.C.Double`/`AArch64Float.C.Single` in the fixed list
`wrappers` (the operations backed by the A64 API; chosen independently of
their bodies, so that a wrapper rewritten to call the specification
directly still fails), requires its compiled IR declaration, walks the compiled IR call graph of
`import AArch64Float` and checks that it reaches the reference
implementation (`AArch64Float.Ref`), the fast implementation
(`AArch64Float.Fast`, with `Fast.F64` and the rest, `AArch64Float.F128.Fast`
and `AArch64Float.C.LongDouble.Fast`) or a native entry point
(`AArch64Float.Native`), and never an API function compiled without its
`@[csimp]` hook nor the specification (`AArch64Float.Spec`).  A wrapper
compiled in a module where the hooks are not visible calls the API
function itself, which runs the rational specification.

The target-independent part of the view (`hooked`: the ordinary-C
`toInt32?` … `toUInt64?`, classification, and the sign operations of
`IEEEFloat.C.Double`/`IEEEFloat.C.Single`) has `@[csimp]` hooks of its own
(`IEEEFloat/C/Types.lean`); for each, the check requires the
hook and walks the compiled call graph of its replacement in the same way.
The walk continues through implementation code, so a specification call
behind an implementation helper is still found
(`HardwareFloatTest.A64CsimpCheckFixture`, a negative case that must be
reported).  Last, the compiled definitions of
`HardwareFloatTest.A64CNarrowRuntime` (a `module` importing only
`AArch64Float.C`) must reach the implementation and never the
specification: the hooks are visible through the narrow import.
-/

open Lean

/-- The implementation: the reference and fast integer code, the native
entry points, and the word-level functions of the value types
(`IEEEFloat.F64.Fast`, `IEEEFloat.F32.Fast`) and of the target-independent
C view (`IEEEFloat.C.Double.Fast`, `IEEEFloat.C.Single.Fast`), which the
walk enters too, so that a specification call behind one is still found. -/
def isImpl (n : Name) : Bool :=
  (`AArch64Float.Ref).isPrefixOf n || (`AArch64Float.Fast).isPrefixOf n ||
    (`AArch64Float.F128.Fast).isPrefixOf n || (`AArch64Float.C.LongDouble.Fast).isPrefixOf n ||
    (`AArch64Float.Native).isPrefixOf n || (`IEEEFloat.F64.Fast).isPrefixOf n ||
    (`IEEEFloat.F32.Fast).isPrefixOf n || (`IEEEFloat.C.Double.Fast).isPrefixOf n ||
    (`IEEEFloat.C.Single.Fast).isPrefixOf n

/-- The C-view sign operations: `neg` and `fabs` are the value types' own
(`F64.neg`, `F64.abs`), whose compiled code is already the word operation,
with or without the C view's hook, and may be inlined to no call at all;
`copysign` is a bit operation whose unhooked code calls no specification
either. -/
def wordOps : List String := ["neg", "fabs", "copysign"]

def isApi (n : Name) : Bool :=
  [`AArch64Float.F16, `AArch64Float.F32, `AArch64Float.F64].any (·.isPrefixOf n)

/-- The C-view operations that must run the implementation, per format. -/
def ops : List String :=
  ["add", "sub", "mul", "div", "sqrt", "fma", "fmin", "fmax", "eq", "ne", "lt",
   "le", "gt", "ge", "cmpPred", "ofInt32", "ofInt64", "ofUInt32", "ofUInt64", "ofInt128", "ofUInt128", "toInt32AnnexF",
   "toInt64AnnexF", "toUInt32AnnexF", "toUInt64AnnexF", "rint", "rintWith", "nearbyint",
   "nearbyintWith", "trunc", "truncWith", "floor", "floorWith", "ceil", "ceilWith", "round",
   "roundWith", "roundeven", "roundevenWith", "lrint", "lrintWith", "llrint", "llrintWith"]

/-- The exactly specified library functions (`AArch64Float/C/Libm.lean`), with
and without their flags. -/
def libmOps : List String :=
  ["fmod", "remainder", "remquo", "frexp", "ldexp", "scalbn", "scalbln", "ilogb", "logb", "nextafter",
   "nexttoward", "fdim"].flatMap fun o => [o, o ++ "With"]

def wrappers : List Name :=
  (ops ++ libmOps ++ ["toFloat"]).map (fun o => `AArch64Float.C.Double ++ o.toName) ++
    (ops ++ libmOps ++ ["toDouble"]).map (fun o => `AArch64Float.C.Single ++ o.toName)

/-- A library-function wrapper of `wrappers`. -/
def isLibmWrapper (c : Name) : Bool := libmOps.contains c.getString!

/-- The binary64 and binary32 specifications of the library functions
(`AArch64Float.Libm.F64`, `Libm.F32`), whose own compiled code (which the
hooks bypass) the libm classifier must flag. -/
def libmSpecDecls : List Name :=
  ["fmod", "remainder", "remquo", "frexp", "scalbn", "ilogb", "logb", "nextafter", "nexttoward",
   "fdim"].flatMap fun o =>
    [`AArch64Float.Libm.F64 ++ (o ++ "With").toName, `AArch64Float.Libm.F32 ++ (o ++ "With").toName]

/-- The target-independent C-view operations, with their own `@[csimp]` hook, per format. -/
def hookedOps : List String :=
  ["toInt32?", "toInt64?", "toUInt32?", "toUInt64?", "signbit", "isnan", "isinf", "isfinite",
   "isnormal", "fpclassify", "neg", "fabs", "copysign"]

def hooked : List Name :=
  hookedOps.map (fun o => `IEEEFloat.C.Double ++ o.toName) ++
    hookedOps.map (fun o => `IEEEFloat.C.Single ++ o.toName)

/-- Does the compiled code of `c` reach the implementation, and which slow
declarations does it call? -/
def walk (env : Environment) (c : Name) (d : IR.Decl) (slow : Name → Bool := fun _ => false) :
    Bool × List Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := (IR.collectUsedDecls env [d]).toList.filter (· != c)
  let mut reachesImpl := false
  let mut reachesSlow : List Name := []
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    -- keep walking through implementation code: it must not call the
    -- specification either
    if isImpl n then reachesImpl := true
    -- `Spec.nzcv` is the `NZCV` encoding table (four constants), not the
    -- specification of an operation
    if isApi n || ((`AArch64Float.Spec).isPrefixOf n && !(`AArch64Float.Spec.nzcv).isPrefixOf n) || slow n then
      reachesSlow := n :: reachesSlow; continue
    match IR.findEnvDecl env n with
    | some d => todo := (IR.collectUsedDecls env [d]).toList.filter (· != n) ++ todo
    | none => pure ()
  return (reachesImpl, reachesSlow)

/-- The decoded-value and specification layers of the core, which the hooks
replace. -/
def isCoreSlow (n : Name) : Bool :=
  (`IEEEFloat.Spec).isPrefixOf n || (`IEEEFloat.Bits).isPrefixOf n || n == `IEEEFloat.decode ||
    (`IEEEFloat.Value).isPrefixOf n

/-- The rational layer the library functions' hooks replace: `Rat` and the
specifications of `IEEEFloat/C/LibmSpec.lean`. -/
def isLibmSlow (n : Name) : Bool :=
  (`Rat).isPrefixOf n || [`IEEEFloat.C.remGen, `IEEEFloat.C.remQuot, `IEEEFloat.C.remquoQuot,
    `IEEEFloat.C.frexp, `IEEEFloat.C.scalbn, `IEEEFloat.C.logb, `IEEEFloat.C.logbInt, `IEEEFloat.C.ilogb,
    `IEEEFloat.C.nextafter, `IEEEFloat.C.nexttoward, `IEEEFloat.C.cmpAcross, `IEEEFloat.C.fdim,
    `IEEEFloat.Spec.cmp, `IEEEFloat.Spec.sub].any (·.isPrefixOf n)

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  -- the narrow-import module's IR was compiled under its own import
  -- (`AArch64Float.C` only); loading it beside `AArch64Float` does not change it
  let env ← importModules #[{ module := `AArch64Float }, { module := `HardwareFloatTest.A64CsimpCheckFixture },
    { module := `HardwareFloatTest.A64CNarrowRuntime }] {} (loadExts := true) (level := .private)
  let mut checked := 0
  let mut bad := 0
  for c in wrappers do
    let some root := IR.findEnvDecl env c
      | bad := bad + 1; IO.println s!"compiled {c}: no IR declaration"; continue
    checked := checked + 1
    -- a library function must also reach no `Rat` and no specification of
    -- `IEEEFloat/C/LibmSpec.lean`, nor the rational comparison or subtraction
    let (reachesImpl, reachesSlow) := walk env c root (if isLibmWrapper c then isLibmSlow else fun _ => false)
    if !reachesImpl || !reachesSlow.isEmpty then
      bad := bad + 1
      IO.println s!"compiled {c}: reaches the implementation {reachesImpl}, calls {reachesSlow}"
  IO.println s!"AArch64 C view compiled through the implementation: {wrappers.length - bad} of {wrappers.length}"
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut hbad := 0
  for c in hooked do
    let some e := csimp.find? c
      | hbad := hbad + 1; IO.println s!"{c}: no @[csimp] hook"; continue
    let some d := IR.findEnvDecl env e.toDeclName
      | hbad := hbad + 1; IO.println s!"{c}: hook target {e.toDeclName} has no IR declaration"; continue
    let (impl, slow) := walk env e.toDeclName d isCoreSlow
    -- the target is itself the implementation, or reaches it
    let impl := impl || isImpl e.toDeclName
    if !impl || !slow.isEmpty then
      hbad := hbad + 1
      IO.println s!"{c} (hook {e.toDeclName}): reaches the implementation {impl}, calls {slow}"
  IO.println s!"AArch64 C view hooks compiled through the implementation: {hooked.length - hbad} of {hooked.length}"
  -- the walk detects the specification: the wrappers that are not API calls
  -- call it in their own compiled code (which the hooks bypass)
  for c in hooked.filter (fun c => !ops.contains c.getString! && !wordOps.contains c.getString!) do
    if let some d := IR.findEnvDecl env c then
      if (walk env c d isCoreSlow).2.isEmpty then
        hbad := hbad + 1
        IO.println s!"{c}: the walk finds no specification call in the unhooked wrapper"
  -- the libm classifier detects the rational specifications: each one's own
  -- compiled code calls one
  for c in libmSpecDecls do
    match IR.findEnvDecl env c with
    | some d =>
      if (walk env c d isLibmSlow).2.isEmpty then
        hbad := hbad + 1
        IO.println s!"{c}: the libm classifier finds no rational call in the specification"
    | none => hbad := hbad + 1; IO.println s!"{c}: no IR declaration"
  -- negative case: a specification call behind an implementation-named helper
  match IR.findEnvDecl env `AArch64Float.Fast.AuditFixture.caller with
  | some d =>
    if (walk env `AArch64Float.Fast.AuditFixture.caller d isCoreSlow).2.isEmpty then
      hbad := hbad + 1
      IO.println "the walk misses a specification call behind an implementation-named helper"
  | none => hbad := hbad + 1; IO.println "fixture: no IR declaration"
  -- the narrow import `AArch64Float.C`: a downstream module's compiled calls
  -- reach the implementation, never the specification
  let envN := env
  let some idx := envN.getModuleIdx? `HardwareFloatTest.A64CNarrowRuntime
    | IO.println "narrow import: module not loaded"; return 1
  let narrow := envN.header.moduleData[idx.toNat]!.constNames.toList.filter fun n =>
    (`HardwareFloatTest.A64CNarrowRuntime).isPrefixOf n && !n.isInternal && (IR.findEnvDecl envN n).isSome
  let mut nbad := 0
  for c in narrow do
    let some d := IR.findEnvDecl envN c | continue
    -- `dAdd` and `dCmpPred`/`sCmpPred` call an API operation (`add`, `cmp`),
    -- whose reference fallback (taken only when inputs are flushed) uses the
    -- core's decoded values; the others must avoid them altogether
    let viaApi := ["dAdd", "dCmpPred", "sCmpPred"].contains c.getString!
    -- the classification and sign operations compile to word operations on
    -- the field, inlined: no slow call is the requirement
    let word := ["dSignbit", "dIsnan", "dIsinf", "dIsfinite", "dIsnormal", "dNeg", "dFabs", "sIsnan",
      "sIsnormal", "sFabs"].contains c.getString!
    -- the library functions run integer code on the decoded fields (`IEEEFloat/Fast/Libm.lean`):
    -- they must reach no `Rat` and no specification of `IEEEFloat/C/LibmSpec.lean`
    let libm := ["dFmod", "dRemquo", "dFrexp", "dScalbn", "dIlogb", "dNextafter", "dFdim", "sRemainder",
      "sLogb", "sNexttoward"].contains c.getString!
    let (impl, slow) := walk envN c d
      (if viaApi then fun _ => false else if libm then isLibmSlow else isCoreSlow)
    if (!impl && !word) || !slow.isEmpty then
      nbad := nbad + 1
      IO.println s!"narrow import: compiled {c}: reaches the implementation {impl}, calls {slow}"
  IO.println s!"AArch64 C view under `import AArch64Float.C`: {narrow.length - nbad} of {narrow.length} \
    downstream calls compiled through the implementation"
  return if bad == 0 && checked == wrappers.length && hbad == 0 && nbad == 0 && narrow.length ≥ 21
    then 0 else 1
