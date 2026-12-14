/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# The compiled AArch64 C view runs the implementation, not the specification

Run by `scripts/audit.sh` (`lake env lean --run`).  For each wrapper of
`AArch64Float.C.Double`/`AArch64Float.C.Single` in the fixed list
`wrappers` (the operations backed by the A64 API; chosen independently of
their bodies, so that a wrapper rewritten to call the specification
directly still fails), requires its compiled IR declaration, walks the compiled IR call graph of
`import AArch64Float` and checks that it reaches the reference
implementation (`AArch64Float.RefAPI`) or the fast implementation
(`AArch64Float.FastAPI`, `AArch64Float.Fast`), and never an API function compiled without its
`@[csimp]` hook nor the specification (`AArch64Float.Spec`).  A wrapper
compiled in a module where the hooks are not visible calls the API
function itself, which runs the rational specification.

The wrappers that are not API calls (`hooked`: the ordinary-C `toInt32?` …
`toUInt64?`, classification, and the sign operations) have `@[csimp]` hooks
of their own (`AArch64Float/C/Fast.lean`); for each, the check requires the
hook and walks the compiled call graph of its replacement in the same way.
-/

open Lean

def isImpl (n : Name) : Bool :=
  (`AArch64Float.RefAPI).isPrefixOf n || (`AArch64Float.FastAPI).isPrefixOf n ||
    (`AArch64Float.Fast).isPrefixOf n

def isApi (n : Name) : Bool :=
  [`AArch64Float.F16, `AArch64Float.F32, `AArch64Float.F64].any (·.isPrefixOf n)

/-- The C-view operations that must run the implementation, per format. -/
def ops : List String :=
  ["add", "sub", "mul", "div", "sqrt", "fma", "neg", "fabs", "fmin", "fmax", "eq", "ne", "lt",
   "le", "gt", "ge", "ofInt32", "ofInt64", "ofUInt32", "ofUInt64", "toInt32AnnexF",
   "toInt64AnnexF", "toUInt32AnnexF", "toUInt64AnnexF"]

def wrappers : List Name :=
  (ops ++ ["toFloat"]).map (fun o => `AArch64Float.C.Double ++ o.toName) ++
    (ops ++ ["toDouble"]).map (fun o => `AArch64Float.C.Single ++ o.toName)

/-- The C-view operations with their own `@[csimp]` hook, per format. -/
def hookedOps : List String :=
  ["toInt32?", "toInt64?", "toUInt32?", "toUInt64?", "signbit", "isnan", "isinf", "isfinite",
   "isnormal", "fpclassify", "neg", "fabs"]

def hooked : List Name :=
  hookedOps.map (fun o => `AArch64Float.C.Double ++ o.toName) ++
    hookedOps.map (fun o => `AArch64Float.C.Single ++ o.toName)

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
    if isImpl n then reachesImpl := true; continue
    if isApi n || (`AArch64Float.Spec).isPrefixOf n || slow n then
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

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `AArch64Float }] {} (loadExts := true) (level := .private)
  let mut checked := 0
  let mut bad := 0
  for c in wrappers do
    let some root := IR.findEnvDecl env c
      | bad := bad + 1; IO.println s!"compiled {c}: no IR declaration"; continue
    checked := checked + 1
    let mut seen : NameSet := {}
    let mut todo := (IR.collectUsedDecls env [root]).toList.filter (· != c)
    let mut reachesImpl := false
    let mut reachesSlow : List Name := []
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if isImpl n then reachesImpl := true; continue
      if isApi n || (`AArch64Float.Spec).isPrefixOf n then reachesSlow := n :: reachesSlow; continue
      match IR.findEnvDecl env n with
      | some d => todo := (IR.collectUsedDecls env [d]).toList.filter (· != n) ++ todo
      | none => pure ()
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
  for c in hooked.filter (fun c => !ops.contains c.getString!) do
    if let some d := IR.findEnvDecl env c then
      if (walk env c d isCoreSlow).2.isEmpty then
        hbad := hbad + 1
        IO.println s!"{c}: the walk finds no specification call in the unhooked wrapper"
  return if bad == 0 && checked == wrappers.length && hbad == 0 then 0 else 1
