/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Compiled callers of `AArch64Float.F128` run integer code only

Run by `scripts/audit.sh` (`lake env lean --run`), after the probe modules
are built.  The probes are downstream `module`s that each import one
supported entry module and call every entry point of the binary128 API, one
definition per entry point (generated from `AArch64Float/F128/Basic.lean`):

* `X86FloatTest/F128ProbeFull.lean`: `import AArch64Float`;
* `X86FloatTest/F128ProbeNarrow.lean`: `import AArch64Float.F128`.

The check walks the whole compiled IR call graph of each probe definition,
as the compiler produced it under that probe's imports.  A *rational node*
is a declaration under `Rat`, `IEEEFloat.Spec`, `IEEEFloat.Ref`,
`AArch64Float.Spec`, `AArch64Float.Ref` or `IEEEFloat.Value`, one of
`IEEEFloat.decode`, `decodeFields`, `encode` and `encodeFields`, or any
declaration of the API namespace itself (an entry compiled without its hook
calls its own definition, and the policy definitions build their NaNs with
`encode`).  Reaching one fails the check.  There is no fallback allowlist:
the only declarations under those prefixes that may be reached are the
integer helpers named in `integerDecls` (none at present).  Each walk must
also reach the entry's exact hook target.

The check also requires, in the environment of `import AArch64Float`, the
exact first `@[csimp]` target of each entry (`hookTarget`).

**Completeness.**  An *entry point* is a public, non-internal `def` or
`opaque` of the namespace with compiled code or a `@[csimp]` hook.  Each
probe must call every entry point.  The only exclusions are by exact name
(`policyDecls`): the format and the policy, which are data, not operations.

**Bite tests.**  `X86FloatTest/F128CsimpFixture.lean` imports
`AArch64Float.F128.Basic` without the hooks; the check must report its
`noHook` (an entry compiled without its hook) and its `behindHelper` (the
specification behind a helper named inside the fast namespace).  It must
also report a wrong expected hook target and a probe set with one entry
left out.

To add the C view `AArch64Float.C.LongDouble`, add a `View` to `views` with
its namespace, probes, hook targets and excluded names.
-/

open Lean

/-- One API namespace under test. -/
structure View where
  ns : Name
  /-- The probe modules. -/
  probes : List Name
  /-- The exact first hook target of each entry, by base name. -/
  hookTarget : String → Name
  /-- Declarations of the namespace that are not entry points. -/
  excluded : List Name

def f128 (s : String) : Name := `AArch64Float.F128 ++ s.toName

/-- The format and the policy of `AArch64Float.F128`: data, not operations. -/
def policyDecls : List Name :=
  ["fmt", "T", "f128Policy", "f128SqrtPolicy", "softDefaultNaN", "selectNaN3", "nanRulesWith",
   "nanRules", "saturateSign"].map f128

def views : List View :=
  [{ ns := `AArch64Float.F128
     probes := [`X86FloatTest.F128ProbeFull, `X86FloatTest.F128ProbeNarrow]
     hookTarget := fun s => `AArch64Float.Fast.F128 ++ s.toName
     excluded := policyDecls }]

/-- Integer code under the rational prefixes, walked like any other
declaration (each must be reached). -/
def integerDecls : List Name := []

def ratPrefixes : List Name :=
  [`Rat, `IEEEFloat.Spec, `IEEEFloat.Ref, `AArch64Float.Spec, `AArch64Float.Ref, `IEEEFloat.Value]
  ++ views.map (·.ns)

def ratNames : List Name :=
  [`IEEEFloat.decode, `IEEEFloat.decodeFields, `IEEEFloat.encode, `IEEEFloat.encodeFields]

def isRational (n : Name) : Bool :=
  !integerDecls.contains n &&
    (ratNames.contains n || ratPrefixes.any (·.isPrefixOf n))

structure Walk where
  seen : NameSet := {}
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

/-- Report a walk's violations and a missing target; the number of problems. -/
def report (quiet : Bool) (what : Name) (w : Walk) (target : Name) : IO Nat := do
  let mut bad := 0
  for (r, path) in w.rational do
    bad := bad + 1
    unless quiet do IO.println s!"{what} reaches {r}: {(r :: path).reverse}"
  if !target.isAnonymous && !w.seen.contains target && !w.seen.contains (target ++ `_redArg) then
    bad := bad + 1
    unless quiet do IO.println s!"compiled {what} does not reach its hook target {target}"
  return bad

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def baseName (n : Name) : String := n.componentsRev.head!.toString (escape := false)

/-- The entry points of a view. -/
def entriesOf (env : Environment) (v : View) : Array Name := Id.run do
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut out := #[]
  for (n, ci) in env.constants.toList do
    unless n.getPrefix == v.ns do continue
    unless ci matches .defnInfo _ || ci matches .opaqueInfo _ do continue
    if n.isInternal || isPrivateName n || v.excluded.contains n then continue
    unless (IR.findEnvDecl env n).isSome || csimp.contains n do continue
    out := out.push n
  return out

/-- The exact first hook of each entry. -/
def checkHooks (quiet : Bool) (env : Environment) (entries : Array Name) (target : String → Name) :
    IO Nat := do
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut bad := 0
  for c in entries do
    let t := target (baseName c)
    match csimp.find? c with
    | some e =>
      if e.toDeclName != t then
        bad := bad + 1
        unless quiet do IO.println s!"{c}: hook target {e.toDeclName}, expected {t}"
    | none =>
      bad := bad + 1
      unless quiet do IO.println s!"{c}: no @[csimp] hook"
  return bad

/-- Walk the compiled probe definitions of module `pm`; `skip` leaves out the
probes of the named entries (the completeness bite test). -/
def checkProbe (quiet : Bool) (env : Environment) (v : View) (entries : Array Name) (pm : Name)
    (skip : List Name := []) : IO (Nat × Nat) := do
  let mut bad := 0
  let mut calls := 0
  let mut called : NameSet := {}
  for (n, ci) in env.constants.toList do
    unless moduleOf env n == pm do continue
    let .defnInfo d := ci | continue
    if n.isInternal || (IR.findEnvDecl env n).isNone then continue
    let targets := d.value.getUsedConstants.filter fun c => entries.contains c
    let some e := targets[0]? | continue
    if skip.contains e then continue
    called := called.insert e
    calls := calls + 1
    bad := bad + (← report quiet n (walk env n) (v.hookTarget (baseName e)))
  for e in entries do
    if !called.contains e then
      bad := bad + 1
      unless quiet do IO.println s!"{pm} does not call the entry point {e} (add a probe definition)"
  return (bad, calls)

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods := `AArch64Float :: `X86FloatTest.F128CsimpFixture :: views.flatMap (·.probes)
  let env ← importModules (mods.toArray.map ({ module := · })) {} (loadExts := true) (level := .private)
  let mut bad := 0
  let mut total := 0
  let mut calls := 0
  for v in views do
    let entries := entriesOf env v
    total := total + entries.size
    bad := bad + (← checkHooks false env entries v.hookTarget)
    for pm in v.probes do
      let (b, c) ← checkProbe false env v entries pm
      bad := bad + b
      calls := calls + c
  for n in integerDecls do
    -- every listed integer helper must still be reached by some probe
    let reached ← views.anyM fun v => v.probes.anyM fun pm => do
      return env.constants.toList.any fun (p, _) =>
        moduleOf env p == pm && (walk env p).seen.contains n
    if !reached then
      bad := bad + 1; IO.println s!"integer declaration {n} is not reached (stale entry)"
  -- bite tests: each must be reported
  let mut bite := 0
  let some v := views.head? | return 3
  let entries := entriesOf env v
  let fx := `X86FloatTest.F128CsimpFixture.noHook
  if (← report true fx (walk env fx) (v.hookTarget "add")) == 0 then
    bite := bite + 1; IO.println "bite: the unhooked call in the fixture is not reported"
  let fh := `AArch64Float.Fast.F128.AuditFixture.behindHelper
  if (walk env fh).rational.isEmpty then
    bite := bite + 1; IO.println "bite: the specification behind the fixture helper is not reported"
  if (← checkHooks true env entries fun s => `AArch64Float.Fast.F128 ++ (s ++ "X").toName) <
      entries.size then
    bite := bite + 1; IO.println "bite: a wrong expected hook target is not reported"
  let some e0 := entries[0]? | return 3
  if let some pm := v.probes.head? then
    if (← checkProbe true env v entries pm [e0]).1 == 0 then
      bite := bite + 1; IO.println s!"bite: a probe set without {e0} is not reported"
  IO.println s!"F128: {total} entry points, {calls} compiled probe calls under \
    {(views.map (·.probes.length)).sum} imports, no fallback: {bad} problems, {bite} failed bite tests"
  return if bad == 0 && bite == 0 then 0 else 1
