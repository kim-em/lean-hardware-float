/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Compiled callers of `C.Double` and `C.Single` run integer or host code

Run by `scripts/audit.sh` (`lake env lean --run`), after the probe modules
are built.  The probes are downstream `module`s that each import one
supported entry module and call every entry point of `X86Float.C.Double`
and `X86Float.C.Single` it provides, one definition per entry point:

* `X86FloatTest/CViewProbeFull.lean`: `import X86Float`;
* `X86FloatTest/CViewProbeC.lean`: the narrow import `X86Float.C`, which
  re-exports the hooks of `X86Float/Fast/C.lean` with the definitions of
  `X86Float/C/Basic.lean` and `X86Float/CmpPred.lean`;
* `X86FloatTest/CViewProbeFastC.lean`: the narrow import `X86Float.Fast.C`
  (the integer hooks without the native path).

The check walks the whole compiled IR call graph of each probe definition,
as the compiler produced it under that probe's imports, whatever
`@[csimp]` substitutions it applied.  A *rational node* is a declaration
under `Rat`, `IEEEFloat.Spec`, `X86Float.Spec`, `IEEEFloat.Ref` or
`X86Float.Ref`, or one of the specification functions of the C view
(`specFns`, with their compiled auxiliaries).  Reaching one fails the
check: there is no fallback allowlist, so no rational fallback is allowed
anywhere below an entry point.  An entry compiled without its hooks calls
its own definition, which runs the specification, and is reported.  Where
the entry has a kernel (`kernelOf`), the walk must reach it (or its
`_redArg` form, the compiled kernel without its erased arguments), and each
kernel is walked the same way on its own.

The special values that used to fall back to the reference are integer
helpers: the square root (`Fast.sqrtSN`, binary32 and binary64 have no tiny
square root, `sqrtExpOk_of`) handles NaNs, zeros, infinities and negative
operands in `UInt64` and runs the kernel for every other operand, and a
format conversion (`Fast.convertU`) sends `±0`, `±∞` and NaNs to
`Fast.convertZIN`, which has no rounding path.  `fma` takes a zero addend
with a finite nonzero product to `mulFin`.

One declaration under the rational prefixes is integer code and is walked
like any other (`integerDecls`): `X86Float.Spec.intIndefinite` (`2^(w-1)`,
the integer indefinite of `cvttsd2si`, under `toInt32AnnexF` and
`toInt64AnnexF`).  It must be reached, and the walk checks that it reaches
no rational code.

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

/-- The specification functions of the C view. -/
def specFns : List Name :=
  [`X86Float.C.toUIntAnnexF, `IEEEFloat.C.fmin, `IEEEFloat.C.fmax]

/-- `n` is a specification function or one of its compiled auxiliaries. -/
def specOf : Name → Bool
  | .anonymous => false
  | n@(.str p _) => specFns.contains n || specOf p
  | n@(.num p _) => specFns.contains n || specOf p

/-- Integer code under the rational prefixes, walked like any other
declaration. -/
def integerDecls : List Name := [`X86Float.Spec.intIndefinite]

def isRational (n : Name) : Bool :=
  !integerDecls.contains n && (specOf n || (`Rat).isPrefixOf n || (`IEEEFloat.Spec).isPrefixOf n ||
    (`X86Float.Spec).isPrefixOf n || (`IEEEFloat.Ref).isPrefixOf n || (`X86Float.Ref).isPrefixOf n)

/-- The kernel each entry point must reach, by its base name. -/
def kernelOf : String → Name
  | "sqrt" => `X86Float.Fast.sqrtSN
  | "fma" => `X86Float.Fast.fmaU
  | "toFloat" | "toDouble" => `X86Float.Fast.convertU
  | "toInt32AnnexF" | "toInt64AnnexF" => `X86Float.Fast.cvttU
  | "toUInt32AnnexF" | "toUInt64AnnexF" => `IEEEFloat.Fast.toUIntAnnexFU
  | _ => .anonymous

/-- For one of the two views (`C.Double` with `F64` and the conversion
`toFloat`, or `C.Single` with `F32` and `toDouble`): each hooked entry and
its exact hook target under `import X86Float`. -/
def hookedOf (view api : Name) (conv : String × String) : List (Name × Name) :=
  let ns (s : String) : Name := `X86Float.C ++ view ++ s.toName
  let nat (s : String) : Name := `X86Float.Native ++ api ++ s.toName
  let fast (s : String) : Name := `X86Float.Fast ++ api ++ s.toName
  let cview (s : String) : Name := `X86Float.Fast.CView ++ view ++ s.toName
  (["add", "sub", "mul", "div", "sqrt", "fma", "ofInt32", "ofInt64", "ofUInt32", "ofUInt64"].map
    fun o => (ns o, nat o)) ++
  ([("eq", "eq"), ("lt", "lt"), ("le", "le"), ("neg", "neg"), ("fabs", "abs"),
    ("signbit", "signbit"), ("isnan", "isNaN"), ("isinf", "isInf"), ("isfinite", "isFinite"),
    ("ofInt128", "ofInt128"), ("ofUInt128", "ofUInt128"), ("toInt32?", "toInt32?"),
    ("toInt64?", "toInt64?"), ("toUInt32?", "toUInt32?"), ("toUInt64?", "toUInt64?"), conv,
    ("toInt32AnnexF", "cvtt32With"), ("toInt64AnnexF", "cvtt64With")].map fun (o, t) =>
    (ns o, fast t)) ++
  (["copysign", "fmin", "fmax", "fpclassify", "ne", "gt", "ge", "toUInt32AnnexF",
    "toUInt64AnnexF"].map fun o => (ns o, cview o))

def hooked : List (Name × Name) :=
  hookedOf `Double `F64 ("toFloat", "toF32") ++ hookedOf `Single `F32 ("toDouble", "toF64")

/-- The decidability instances of the C contract, not entry points. -/
def contractDecls : List Name :=
  ["instDecidableBinPermitted", "instDecidableUnPermitted", "instDecidableFmaPermitted"].flatMap
    (fun o => [cd o, cs o]) ++
  [cd "instDecidableToFloatPermitted", cs "instDecidableToDoublePermitted"]

/-- The probe modules (`X86FloatTest/CViewProbe*.lean`). -/
def probes : List Name :=
  [`X86FloatTest.CViewProbeFull, `X86FloatTest.CViewProbeC, `X86FloatTest.CViewProbeFastC]

/-- The kernels, each walked on its own. -/
def kernels : List Name :=
  [`X86Float.Fast.sqrtSN, `X86Float.Fast.convertU, `X86Float.Fast.fmaU, `X86Float.Fast.cvttU,
   `IEEEFloat.Fast.toUIntAnnexFU]

def inView (n : Name) : Bool := (`X86Float.C.Double).isPrefixOf n || (`X86Float.C.Single).isPrefixOf n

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
  let mut integerSeen : NameSet := {}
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
      integerSeen := integerDecls.foldl (fun a i => if w.seen.contains i then a.insert i else a) integerSeen
      bad := bad + (← report n w (kernelOf (e.componentsRev.head!.toString)))
    for e in entries do
      if closure.contains (moduleOf env e) && !called.contains e then
        bad := bad + 1
        IO.println s!"{pm} does not call the entry point {e} (add a probe definition)"
  for n in integerDecls do
    if !integerSeen.contains n then
      bad := bad + 1; IO.println s!"integer declaration {n} is not reached (stale entry)"
  for kern in kernels do
    if (IR.findEnvDecl env kern).isNone then
      bad := bad + 1; IO.println s!"kernel {kern} has no IR declaration"; continue
    bad := bad + (← report kern (walk env kern) .anonymous)
  IO.println s!"C.Double and C.Single: {entries.size} entry points, {calls} compiled probe calls \
    under {probes.length} imports and {kernels.length} kernels walked, no fallback: {bad} problems"
  return if bad == 0 then 0 else 1
