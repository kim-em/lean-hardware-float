/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Compiled callers of the x86 binary16 and bfloat16 API run integer code

Run by `scripts/audit.sh` (`lake -d tests env lean --run`), after
`HardwareFloatTest.NativeNarrowX86Half` is built.  The probe is a downstream
`module` that imports only `X86Float.APIHalf` and calls every hooked
function of `X86Float.F16` and `X86Float.BF16`, one definition `p_<name>`
per function.

* **Hooks.**  In the environment of `import X86Float`, each function of
  `entries` has the exact `@[csimp]` target `X86Float.Fast.<T>.<name>`
  (`X86Float/Fast/CsimpHalf.lean`).
* **Completeness.**  Every public, non-internal `def` of either namespace
  with compiled code or a hook is in `entries` or is one of the constants
  `fmt` and `defaultNaN`, and has a probe definition.
* **Routing.**  The whole compiled IR call graph of each probe definition,
  as compiled under the narrow import, reaches its hook target (or the
  target's `_redArg` form) and no *rational node*: a declaration under
  `Rat`, `IEEEFloat.Spec` or `IEEEFloat.Ref`, or one of the x86
  specification definitions `X86Float.SSE.min`/`max`.  There is no fallback
  allowlist: the fast implementation handles every operand in integer code.
* **Bite test.**  The API functions' own compiled code (built before their
  hooks) runs the specification and must be reported.
-/

open Lean

def types : List Name := [`F16, `BF16]

def entries : List String :=
  ["addWith", "add", "subWith", "sub", "mulWith", "mul", "divWith", "div", "sqrtWith", "sqrt",
   "fmaWith", "fma", "minWith", "min", "maxWith", "max", "cmp", "ucomi", "comi", "cmpRflags",
   "eq", "lt", "le", "unordered", "ofInt32With", "ofInt64With", "ofUInt32With", "ofUInt64With",
   "ofInt32", "ofInt64", "ofUInt32", "ofUInt64", "toInt32?", "toInt64?", "toUInt32?", "toUInt64?",
   "toF32With", "toF32", "toF64With", "toF64", "ofF32With", "ofF32", "ofF64With", "ofF64"]

/-- The constants of each namespace, which need no hook. -/
def constants : List String := ["fmt", "defaultNaN"]

/-- `n` is `X86Float.SSE.min`/`max` or a compiled auxiliary of one. -/
def sseSpec : Name → Bool
  | .anonymous => false
  | n@(.str p _) => n == `X86Float.SSE.min || n == `X86Float.SSE.max || sseSpec p
  | .num p _ => sseSpec p

def isRational (n : Name) : Bool :=
  sseSpec n || (`Rat).isPrefixOf n || (`IEEEFloat.Spec).isPrefixOf n ||
    (`IEEEFloat.Ref).isPrefixOf n

structure Walk where
  /-- Every declaration reached. -/
  seen : NameSet := {}
  /-- The rational nodes reached, with a call path. -/
  rational : Array (Name × List Name) := #[]

/-- Walk the whole compiled call graph from `c`: a rational callee is
recorded, every other callee is walked. -/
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

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `X86Float }, { module := `HardwareFloatTest.NativeNarrowX86Half }]
    {} (loadExts := true) (level := .private)
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut bad := 0
  -- the classifier
  for (n, r) in [(`X86Float.SSE.min, true), (`IEEEFloat.Spec.add, true), (`IEEEFloat.Ref.add, true),
      (`Rat.add, true), (`X86Float.SSE.rflags, false), (`X86Float.Fast.addS, false)] do
    if isRational n != r then
      bad := bad + 1; IO.println s!"classifier: {n} rational = {!r}"
  -- bite test: the definitions are compiled before their hooks
  for t in types do
    if (walk env (`X86Float ++ t ++ `addWith)).rational.isEmpty then
      bad := bad + 1; IO.println s!"bite test: the walk of X86Float.{t}.addWith reports nothing"
  let mut calls := 0
  for t in types do
    let ns := `X86Float ++ t
    -- completeness
    for (n, ci) in env.constants.toList do
      unless n.getPrefix == ns do continue
      unless ci matches .defnInfo _ || ci matches .opaqueInfo _ do continue
      if n.isInternal || isPrivateName n then continue
      unless (IR.findEnvDecl env n).isSome || csimp.contains n do continue
      let s := n.componentsRev.head!.toString
      unless entries.contains s || constants.contains s do
        bad := bad + 1; IO.println s!"{n}: neither hooked nor a constant (add it to the probe and this check)"
    for e in entries do
      let fn := ns ++ e.toName
      let target := `X86Float.Fast ++ t ++ e.toName
      match csimp.find? fn with
      | some h =>
        if h.toDeclName != target then
          bad := bad + 1; IO.println s!"{fn}: hook target {h.toDeclName}, expected {target}"
      | none => bad := bad + 1; IO.println s!"{fn}: no @[csimp] hook"
      let probe := `HardwareFloatTest.NativeNarrowX86Half ++ t ++ ("p_" ++ e).toName
      if (IR.findEnvDecl env probe).isNone then
        bad := bad + 1; IO.println s!"{probe}: no compiled probe"; continue
      calls := calls + 1
      let w := walk env probe
      for (r, path) in w.rational do
        bad := bad + 1
        IO.println s!"{probe} reaches {r}: {(r :: path).reverse}"
      if !w.seen.contains target && !w.seen.contains (target ++ `_redArg) then
        bad := bad + 1; IO.println s!"compiled {probe} does not reach its hook target {target}"
  IO.println s!"x86 binary16/bfloat16 API: {types.length * entries.length} functions hooked, {calls} \
    compiled probe calls under `import X86Float.APIHalf`, integer code only: {bad} problems"
  return if bad == 0 then 0 else 1
