/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# The compiled x87 arithmetic and comparisons run the fast kernels

Run by `scripts/audit.sh` (`lake env lean --run`).  For each public
operation of `X86Float/X87/Arith.lean`, requires a `@[csimp]` hook whose
target is its `X86Float.X87.Fast` counterpart, and walks the compiled IR
call graph of `import X86Float` from that target: it must reach the
operation's kernel (`addW`, `mulW`, `divW`, `sqrtW`, `fmaW`, `cmpW`, all
`@[noinline]` so that they stay visible; `ftst` of a normal reads only the
sign and has none).  The walk stops at the
specification fallbacks (`X86Float.X87.*` outside `Fast`, `X86Float.Spec`,
`IEEEFloat.Spec`, the reference implementations, `Rat`), which the fast
versions call on operands other than normals.  It also walks each kernel
and requires that it reaches none of them: the kernels run integer code
only, apart from the reference rounding `rndSlow` that `rndX` calls for a
subnormal result just below the normal range and for an all-ones
truncation that carries; the kernel walk stops there.
-/

open Lean

def k (s : String) : Name := `X86Float.X87.Fast ++ s.toName

/-- Each operation and the kernel it must reach. -/
def roots : List (String × Name) :=
  [("add", k "addW"), ("sub", k "addW"), ("mul", k "mulW"), ("div", k "divW"),
   ("sqrt", k "sqrtW"), ("fma", k "fmaW"), ("fsqrt", k "sqrtW")] ++
  (["arith", "arithReg", "arithM32", "arithM64", "arithInt"].flatMap fun o =>
    [(o, k "addW"), (o, k "mulW"), (o, k "divW")]) ++
  (["compare", "fcom", "fucom", "fcomi", "fucomi", "fcomM32", "fcomM64", "cmpPredWith",
    "cmpPred"].map fun o => (o, k "cmpW")) ++
  -- `ftst` of a normal is decided by its sign alone: no kernel, the hook only
  [("ftst", .anonymous)]

def kernels : List Name := ["addW", "mulW", "divW", "sqrtW", "fmaW", "cmpW"].map k

def isSlow (n : Name) : Bool :=
  ((`X86Float.X87).isPrefixOf n && !(`X86Float.X87.Fast).isPrefixOf n) ||
    (`X86Float.Spec).isPrefixOf n || (`IEEEFloat.Spec).isPrefixOf n || (`Rat).isPrefixOf n ||
    (`X86Float.Ref).isPrefixOf n || (`IEEEFloat.Ref).isPrefixOf n

/-- Walk the compiled call graph from `c`, stopping at slow declarations:
the declarations reached, and the slow ones among them. -/
def walk (env : Environment) (c : Name) (d : IR.Decl) (stop : List Name := []) :
    NameSet × List Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := (IR.collectUsedDecls env [d]).toList.filter (· != c)
  let mut slow : List Name := []
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if stop.contains n then continue
    if isSlow n then slow := n :: slow; continue
    match IR.findEnvDecl env n with
    | some d => todo := (IR.collectUsedDecls env [d]).toList.filter (· != n) ++ todo
    | none => pure ()
  return (seen, slow)

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `X86Float }] {} (loadExts := true) (level := .private)
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut bad := 0
  for (o, kern) in roots do
    let c := `X86Float.X87 ++ o.toName
    let t := `X86Float.X87.Fast ++ o.toName
    match csimp.find? c with
    | some e =>
      if e.toDeclName != t then
        bad := bad + 1; IO.println s!"{c}: hook target {e.toDeclName}, expected {t}"; continue
    | none => bad := bad + 1; IO.println s!"{c}: no @[csimp] hook"; continue
    let some d := IR.findEnvDecl env t
      | bad := bad + 1; IO.println s!"{c}: hook target {t} has no IR declaration"; continue
    let (seen, _) := walk env t d
    if !kern.isAnonymous && !seen.contains kern then
      bad := bad + 1; IO.println s!"compiled {c} does not reach the kernel {kern}"
  for kern in kernels do
    let some d := IR.findEnvDecl env kern
      | bad := bad + 1; IO.println s!"kernel {kern} has no IR declaration"; continue
    let (_, slow) := walk env kern d [k "rndSlow"]
    if !slow.isEmpty then
      bad := bad + 1; IO.println s!"kernel {kern} calls {slow}"
  let total := roots.length + kernels.length
  IO.println s!"x87 arithmetic and comparisons compiled through the fast kernels: \
    {total - bad} of {total}"
  return if bad == 0 then 0 else 1
