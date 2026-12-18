/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Compiled A64 conversions run the integer AHP hook

Run by `scripts/audit.sh` (`lake -d tests env lean --run`).  The specification's
alternative half-precision hook (`AArch64Float.ahpHook`, `toAHP`,
`fromAHPTop`) rounds over `Rat`; `AArch64Float/Ref/AHP.lean` proves the
integer `AArch64Float.Ref.ahpHookInt` equal to it and installs it with
`@[csimp]` on `ahpHook`, `aarch64Policy` and `fcvtPolicy`.  This check
walks the compiled IR call graph of `import AArch64Float` from every
compiled declaration of the implementation (`AArch64Float.Ref.*` and the
fast layers `AArch64Float.Fast`, `AArch64Float.F128.Fast` and
`AArch64Float.C.LongDouble.Fast`), and requires that none of them reaches the specification's
hook or the policies that carry it, and that the conversions to and from
half (`AArch64Float.Ref.fcvt`) reach the integer hook.
-/

open Lean

/-- The `Rat` hook and the specification policies carrying it. -/
def forbidden : List Name :=
  [`AArch64Float.ahpHook, `AArch64Float.toAHP, `AArch64Float.fromAHPTop,
   `AArch64Float.aarch64Policy, `AArch64Float.fcvtPolicy]

def isForbidden (n : Name) : Bool := forbidden.any (·.isPrefixOf n)

/-- The implementation's compiled declarations, the roots of the walk. -/
def isRoot (n : Name) : Bool :=
  [`AArch64Float.Ref, `AArch64Float.Fast, `AArch64Float.F128.Fast,
    `AArch64Float.C.LongDouble.Fast].any
    (·.isPrefixOf n)

/-- Every declaration reachable from `root` in the compiled IR. -/
def reach (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : List Name := [root]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if isForbidden n then continue
    match IR.findEnvDecl env n with
    | some d => todo := (IR.collectUsedDecls env [d]).toList ++ todo
    | none => pure ()
  return seen

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `AArch64Float }] {} (loadExts := true) (level := .private)
  let roots := env.constants.fold (init := #[]) fun acc n _ =>
    if isRoot n && (IR.findEnvDecl env n).isSome then acc.push n else acc
  let mut bad := 0
  for r in roots do
    let s := reach env r
    let hit := forbidden.filter fun n => s.toList.any fun m => n.isPrefixOf m
    if !hit.isEmpty then
      bad := bad + 1
      if bad ≤ 20 then IO.println s!"compiled {r} reaches the Rat AHP hook through {hit}"
  -- the conversions do reach the integer hook
  let fcvt := reach env `AArch64Float.Ref.fcvt
  let integer := fcvt.toList.any (`AArch64Float.Ref.toAHPInt).isPrefixOf &&
    fcvt.toList.any (`AArch64Float.Ref.fromAHPTopInt).isPrefixOf
  if !integer then IO.println "compiled AArch64Float.Ref.fcvt does not reach AArch64Float.Ref.toAHPInt/fromAHPTopInt"
  IO.println s!"A64 AHP hook compiled in integer arithmetic: {roots.size - bad} of {roots.size} \
    implementation declarations clean, Ref.fcvt reaches the integer hook: {integer}"
  return if bad == 0 && integer && roots.size > 0 then 0 else 1
