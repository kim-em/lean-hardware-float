/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Compiled callers of `C.Double` and `C.Single` run integer or host code

Run by `scripts/audit.sh` (`lake -d tests env lean --run`), after the probe modules
are built.  The probes are downstream `module`s that each import one
supported entry module and call every entry point of `X86Float.C.Double`
and `X86Float.C.Single` it provides, with the target-independent part
`IEEEFloat.C.Double` and `IEEEFloat.C.Single` (`IEEEFloat/C/Types.lean`), one definition per entry point:

* `HardwareFloatTest/CViewProbeFull.lean`: `import X86Float`;
* `HardwareFloatTest/CViewProbeC.lean`: the narrow import `X86Float.C`, which
  re-exports the hooks of `X86Float/C/Fast.lean` with the definitions of
  `X86Float/C/Basic.lean` and `X86Float/CmpPred.lean`;
* `HardwareFloatTest/CViewProbeFastC.lean`: the narrow import `X86Float.C.Fast`
  (the integer hooks without the native path).

The check walks the whole compiled IR call graph of each probe definition,
as the compiler produced it under that probe's imports, whatever
`@[csimp]` substitutions it applied.  A *rational node* is a declaration
under `Rat`, `IEEEFloat.Spec` or `IEEEFloat.Ref`, one of the x86
specification definitions in `X86Float.SSE` (`sseSpecFns`: `min`, `max`, the
FMA3 forms, `scaleB`), or one of the specification functions of the C view
(`specFns`), with their compiled auxiliaries.  The integer helpers in
`X86Float.SSE` (`rflags`, `cmpDenormal`) are walked like other code.  Reaching one fails the
check: there is no fallback allowlist, so no rational fallback is allowed
anywhere below an entry point.  An entry compiled without its hooks calls
its own definition, which runs the specification, and is reported.  Where
the entry has a kernel (`kernelOf`), the walk must reach it (or its
`_redArg` form, the compiled kernel without its erased arguments), and each
kernel is walked the same way on its own.

The special values are handled by integer helpers: the square root
(`Fast.sqrtSN`, binary32 and binary64 have no tiny square root,
`sqrtExpOk_of`) handles NaNs, zeros, infinities and negative
operands in `UInt64` and runs the kernel for every other operand, and a
format conversion (`Fast.convertU`) sends `±0`, `±∞` and NaNs to
`Fast.convertZIN`, which has no rounding path.  `fma` takes a zero addend
with a finite nonzero product to `mulFin`.

The check also requires, in the environment of `import X86Float`, the exact
first `@[csimp]` target of each hooked entry (`hooked`), so that a change
of route is noticed.

**Completeness.**  An *entry point* is a public, non-internal `def` or
`opaque` of either namespace that has compiled code or a `@[csimp]` hook
(so a `noncomputable def` made executable by a hook counts).  Each probe
must call every entry point defined in a module it imports.  The only
exclusions are by exact name (`contractDecls`): the decidability instances
of the C contract, `instDecidableBinPermitted`, `instDecidableUnPermitted`
and `instDecidableFmaPermitted` of both views, and
`C.Double.instDecidableToFloatPermitted` and
`C.Single.instDecidableToDoublePermitted`.  They decide whether a result
is permitted by comparing it with the target-independent reference, so
they run the specification by design.
-/

open Lean

def cd (s : String) : Name := `X86Float.C.Double ++ s.toName
def cs (s : String) : Name := `X86Float.C.Single ++ s.toName

/-- The specifications of the exactly specified library functions
(`IEEEFloat/C/LibmSpec.lean`), over `Rat`. -/
def libmSpecFns : List Name :=
  [`IEEEFloat.C.remQuot, `IEEEFloat.C.remGen, `IEEEFloat.C.fmod, `IEEEFloat.C.remainder,
   `IEEEFloat.C.remquoQuot, `IEEEFloat.C.remquo, `IEEEFloat.C.frexp, `IEEEFloat.C.scalbn,
   `IEEEFloat.C.logbInt, `IEEEFloat.C.logb, `IEEEFloat.C.ilogb, `IEEEFloat.C.nextafter,
   `IEEEFloat.C.cmpAcross, `IEEEFloat.C.nexttoward, `IEEEFloat.C.fdim]

/-- The `…With` forms of the library functions (`X86Float/C/Libm.lean`), each
hooked to its integer form in `X86Float.C.Fast`. -/
def libmWith : List String :=
  ["fmodWith", "remainderWith", "remquoWith", "frexpWith", "ldexpWith", "scalbnWith", "scalblnWith",
   "ilogbWith", "logbWith", "nextafterWith", "nexttowardWith", "fdimWith"]

/-- The specification functions of the C view. -/
def specFns : List Name :=
  [`X86Float.C.toUIntAnnexF, `IEEEFloat.C.fmin, `IEEEFloat.C.fmax] ++ libmSpecFns

/-- `n` is a specification function or one of its compiled auxiliaries. -/
def specOf : Name → Bool
  | .anonymous => false
  | n@(.str p _) => specFns.contains n || specOf p
  | n@(.num p _) => specFns.contains n || specOf p

/-- The x86 specification definitions in `X86Float.SSE`, rational like the
rest of the specification.  The other `SSE` definitions (`rflags`,
`cmpDenormal`, `cvttLo`/`cvttHi`) are integer helpers and are walked. -/
def sseSpecFns : List Name :=
  [`X86Float.SSE.min, `X86Float.SSE.max, `X86Float.SSE.fmadd132, `X86Float.SSE.fmadd213,
   `X86Float.SSE.fmadd231, `X86Float.SSE.scaleB]

/-- `n` is one of `sseSpecFns` or a compiled auxiliary of one. -/
def sseSpec : Name → Bool
  | .anonymous => false
  | n@(.str p _) => sseSpecFns.contains n || sseSpec p
  | n@(.num p _) => sseSpecFns.contains n || sseSpec p

def isRational (n : Name) : Bool :=
  specOf n || sseSpec n || (`Rat).isPrefixOf n || (`IEEEFloat.Spec).isPrefixOf n ||
    (`IEEEFloat.Ref).isPrefixOf n

/-- The kernel each entry point must reach, by its base name.  The signed
Annex F conversions inline their kernel `Fast.cvttW` (`@[inline]`), so they
have none to reach; `cvttW` is walked on its own in `kernels`. -/
def kernelOf : String → Name
  | "sqrt" => `X86Float.Fast.sqrtSN
  | "fma" => `X86Float.Fast.fmaU
  | "toFloat" | "toDouble" => `X86Float.Fast.convertU
  | "toUInt32AnnexF" | "toUInt64AnnexF" => `IEEEFloat.Fast.toUIntAnnexFU
  | _ => .anonymous

/-- For one of the two views (`C.Double` with `F64` and the conversion
`toFloat`, or `C.Single` with `F32` and `toDouble`): each hooked entry and
its exact hook target under `import X86Float`. -/
def hookedOf (view api : Name) (conv : String × String) : List (Name × Name) :=
  let ns (s : String) : Name := `X86Float.C ++ view ++ s.toName
  let shared (s : String) : Name := `IEEEFloat.C ++ view ++ s.toName
  let nat (s : String) : Name := `X86Float.Native ++ api ++ s.toName
  let fast (s : String) : Name := `X86Float.Fast ++ api ++ s.toName
  let cview (s : String) : Name := `X86Float.C.Fast ++ view ++ s.toName
  let sharedFast (s : String) : Name := `IEEEFloat.C ++ view ++ `Fast ++ s.toName
  let vt (s : String) : Name := `IEEEFloat ++ api ++ `Fast ++ s.toName
  (["add", "sub", "mul", "div", "sqrt", "fma", "ofInt32", "ofInt64", "ofUInt32", "ofUInt64"].map
    fun o => (ns o, nat o)) ++
  ([("neg", "neg"), ("fabs", "abs"), ("signbit", "sign"), ("isnan", "isNaN"),
    ("isinf", "isInf"), ("isfinite", "isFinite"), ("isnormal", "isNormal")].map fun (o, t) =>
    (shared o, vt t)) ++
  (["copysign", "fpclassify", "toInt32?", "toInt64?", "toUInt32?", "toUInt64?"].map fun o =>
    (shared o, sharedFast o)) ++
  ([("eq", "eq"), ("lt", "lt"), ("le", "le"), ("ofInt128", "ofInt128"), ("ofUInt128", "ofUInt128"),
    conv, ("toInt32AnnexF", "cvtt32With"), ("toInt64AnnexF", "cvtt64With")].map fun (o, t) =>
    (ns o, fast t)) ++
  ((["fmin", "fmax", "ne", "gt", "ge", "toUInt32AnnexF", "toUInt64AnnexF"] ++ libmWith).map
    fun o => (ns o, cview o))

def hooked : List (Name × Name) :=
  hookedOf `Double `F64 ("toFloat", "toF32") ++ hookedOf `Single `F32 ("toDouble", "toF64")

/-- The decidability instances of the C contract, not entry points. -/
def contractDecls : List Name :=
  ["instDecidableBinPermitted", "instDecidableUnPermitted", "instDecidableFmaPermitted"].flatMap
    (fun o => [cd o, cs o]) ++
  [cd "instDecidableToFloatPermitted", cs "instDecidableToDoublePermitted"]

/-- The probe modules (`HardwareFloatTest/CViewProbe*.lean`). -/
def probes : List Name :=
  [`HardwareFloatTest.CViewProbeFull, `HardwareFloatTest.CViewProbeC, `HardwareFloatTest.CViewProbeFastC]

/-- The kernels, each walked on its own. -/
def kernels : List Name :=
  [`X86Float.Fast.sqrtSN, `X86Float.Fast.convertU, `X86Float.Fast.fmaU, `X86Float.Fast.cvttW,
   `IEEEFloat.Fast.toUIntAnnexFU]

/-- The x86 view and its target-independent part (`IEEEFloat/C/Types.lean`),
without the latter's word-level forms. -/
def inView (n : Name) : Bool :=
  (`X86Float.C.Double).isPrefixOf n || (`X86Float.C.Single).isPrefixOf n ||
    (((`IEEEFloat.C.Double).isPrefixOf n || (`IEEEFloat.C.Single).isPrefixOf n) &&
      !(`IEEEFloat.C.Double.Fast).isPrefixOf n && !(`IEEEFloat.C.Single.Fast).isPrefixOf n)

structure Walk where
  /-- Every declaration reached. -/
  seen : NameSet := {}
  /-- The rational nodes reached, with a call path. -/
  rational : Array (Name × List Name) := #[]

/-- Walk the whole compiled call graph from `c`: a rational callee is
recorded as a violation, and every other callee is walked. -/
def walk (env : Environment) (c : Name) : Walk := Id.run do
  let mut w : Walk := {}
  let mut todo : List (Name × List Name) := [(c, [])]
  while !todo.isEmpty do
    let (n, path) := todo.head!
    todo := todo.tail!
    if w.seen.contains n then continue
    w := { w with seen := w.seen.insert n }
    let some d := IR.findEnvDecl env n | continue
    for callee in (IR.collectUsedDecls env [d]).toList do
      if callee == n then continue
      if isRational callee then
        w := { w with rational := w.rational.push (callee, n :: path) }
      else todo := (callee, n :: path) :: todo
  return w

/-- Report a walk's violations and a missing kernel; the number of problems. -/
def report (what : Name) (w : Walk) (kern : Name) : IO Nat := do
  let mut bad := 0
  for (r, path) in w.rational do
    bad := bad + 1
    IO.println s!"{what} reaches {r}: {(r :: path).reverse}"
  -- the compiler may reach a kernel through its `_redArg` form (erased arguments)
  if !kern.isAnonymous && !w.seen.contains kern && !w.seen.contains (kern ++ `_redArg) then
    bad := bad + 1; IO.println s!"compiled {what} does not reach the kernel {kern}"
  return bad

/-- The modules imported by `m`, transitively, with `m`. -/
def importClosure (env : Environment) (m : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [m]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdx? n | continue
    for imp in env.header.moduleData[i.toNat]!.imports do todo := imp.module :: todo
  return seen

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules ((`X86Float :: probes).toArray.map ({ module := · })) {}
    (loadExts := true) (level := .private)
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut bad := 0
  -- the classifier itself: the SSE specification is rational, its integer helpers are not
  for (n, r) in [(`X86Float.SSE.min, true), (`X86Float.SSE.fmadd231._redArg, true),
      (`X86Float.SSE.scaleB, true), (`IEEEFloat.Spec.add, true), (`X86Float.SSE.rflags, false),
      (`X86Float.SSE.cmpDenormal, false), (`X86Float.intIndefinite, false),
      (`IEEEFloat.C.remGen, true), (`IEEEFloat.Fast.Libm.remGen, false)] do
    if isRational n != r then
      bad := bad + 1; IO.println s!"classifier: {n} rational = {!r}"
  -- the exact first hook of each hooked entry under `import X86Float`
  for (c, t) in hooked do
    match csimp.find? c with
    | some e =>
      if e.toDeclName != t then
        bad := bad + 1; IO.println s!"{c}: hook target {e.toDeclName}, expected {t}"
    | none => bad := bad + 1; IO.println s!"{c}: no @[csimp] hook"
  -- the entry points
  let mut entries : Array Name := #[]
  for (n, ci) in env.constants.toList do
    unless inView n do continue
    unless ci matches .defnInfo _ || ci matches .opaqueInfo _ do continue
    if n.isInternal || isPrivateName n || contractDecls.contains n then continue
    unless (IR.findEnvDecl env n).isSome || csimp.contains n do continue
    entries := entries.push n
  -- the probes' compiled callers
  let mut calls := 0
  for pm in probes do
    let closure := importClosure env pm
    let mut called : NameSet := {}
    for (n, ci) in env.constants.toList do
      unless moduleOf env n == pm do continue
      let .defnInfo d := ci | continue
      if n.isInternal || (IR.findEnvDecl env n).isNone then continue
      let targets := d.value.getUsedConstants.filter fun c => entries.contains c
      let some e := targets[0]? | continue
      called := called.insert e
      calls := calls + 1
      let w := walk env n
      bad := bad + (← report n w (kernelOf (e.componentsRev.head!.toString)))
    for e in entries do
      if closure.contains (moduleOf env e) && !called.contains e then
        bad := bad + 1
        IO.println s!"{pm} does not call the entry point {e} (add a probe definition)"
  for kern in kernels do
    if (IR.findEnvDecl env kern).isNone then
      bad := bad + 1; IO.println s!"kernel {kern} has no IR declaration"; continue
    bad := bad + (← report kern (walk env kern) .anonymous)
  IO.println s!"C.Double and C.Single: {entries.size} entry points, {calls} compiled probe calls \
    under {probes.length} imports and {kernels.length} kernels walked, no fallback: {bad} problems"
  return if bad == 0 then 0 else 1
