/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# The compiled 128-bit integer conversions run integer code only

Run by `scripts/audit.sh` (`lake env lean --run`).  For each 128-bit
integer-to-float conversion of the x86 and AArch64 API and C views
(`ofInt128`, `ofUInt128`, and the `…With` forms), walks the compiled IR call
graph of `import X86Float` / `import AArch64Float` from the target of its
`@[csimp]` hook (what every compiled call to it runs; the function's own
body is the specification), or, for the AArch64 C view, compiled where the
API hooks are visible, from its own compiled code and requires that it reaches the fast implementation and never
the specification (`X86Float.Spec`, `AArch64Float.Spec`, `IEEEFloat.Spec`),
an API function compiled without its hook, nor `Rat`.  On x86 it must not
reach the reference implementation either: the conversion has no fallback,
large magnitudes take the sticky-compression kernel
(`IEEEFloat.Fast.ofNatMagW`).
-/

open Lean

def x86Roots : List Name :=
  (["ofInt128", "ofUInt128", "ofInt128With", "ofUInt128With"].flatMap fun o =>
    [`X86Float.F32 ++ o.toName, `X86Float.F64 ++ o.toName]) ++
  (["ofInt128", "ofUInt128"].flatMap fun o =>
    [`X86Float.C.Single ++ o.toName, `X86Float.C.Double ++ o.toName])

def a64Roots : List Name :=
  (["ofInt128", "ofUInt128", "ofInt128With", "ofUInt128With"].flatMap fun o =>
    [`AArch64Float.F32 ++ o.toName, `AArch64Float.F64 ++ o.toName]) ++
  (["ofInt128", "ofUInt128"].flatMap fun o =>
    [`AArch64Float.C.Single ++ o.toName, `AArch64Float.C.Double ++ o.toName])

def isApi (n : Name) : Bool :=
  [`X86Float.F32, `X86Float.F64, `AArch64Float.F32, `AArch64Float.F64].any (·.isPrefixOf n)

def isSlow (refOk : Bool) (n : Name) : Bool :=
  isApi n || (`X86Float.Spec).isPrefixOf n || (`AArch64Float.Spec).isPrefixOf n ||
    (`IEEEFloat.Spec).isPrefixOf n || (`Rat).isPrefixOf n ||
    (!refOk && ((`X86Float.Ref).isPrefixOf n || (`IEEEFloat.Ref).isPrefixOf n))

/-- Walk the compiled call graph from `c`: does it reach `impl`, and which
slow declarations does it call? -/
def walk (env : Environment) (c : Name) (d : IR.Decl) (impl : Name → Bool) (slow : Name → Bool) :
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
    if impl n then reachesImpl := true
    if slow n then reachesSlow := n :: reachesSlow; continue
    match IR.findEnvDecl env n with
    | some d => todo := (IR.collectUsedDecls env [d]).toList.filter (· != n) ++ todo
    | none => pure ()
  return (reachesImpl, reachesSlow)

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `X86Float }, { module := `AArch64Float }] {}
    (loadExts := true) (level := .private)
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut bad := 0
  -- x86: no reference fallback at all; AArch64: the reference is reached only
  -- for a format the fast kernels do not handle (`Good f` false)
  for (roots, impl, refOk) in [(x86Roots, (`X86Float.Fast).isPrefixOf, false),
      (a64Roots, fun n => (`AArch64Float.FastAPI).isPrefixOf n || (`AArch64Float.Fast).isPrefixOf n, true)] do
    for c in roots do
      -- the AArch64 C view is compiled where the API hooks are visible, so its
      -- own compiled code is what runs; everything else runs its hook's target
      let ownCode := (`AArch64Float.C).isPrefixOf c
      let t ← if ownCode then pure c else
        match csimp.find? c with
        | some e => pure e.toDeclName
        | none => bad := bad + 1; IO.println s!"{c}: no @[csimp] hook"; continue
      let some d := IR.findEnvDecl env t
        | bad := bad + 1; IO.println s!"{c}: hook target {t} has no IR declaration"; continue
      let (i, s) := walk env t d impl (isSlow refOk)
      let i := i || impl t
      if !i || !s.isEmpty then
        bad := bad + 1
        IO.println s!"compiled {c}: reaches the fast implementation {i}, calls {s}"
  IO.println s!"128-bit integer conversions compiled through integer code: \
    {x86Roots.length + a64Roots.length - bad} of {x86Roots.length + a64Roots.length}"
  return if bad == 0 then 0 else 1
