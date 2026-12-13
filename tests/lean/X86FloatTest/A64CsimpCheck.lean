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
  return if bad == 0 && checked == wrappers.length then 0 else 1
