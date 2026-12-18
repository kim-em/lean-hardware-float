/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Compiled callers of the value types run word-level code

Run by `scripts/audit.sh` (`lake -d tests env lean --run`), after
`HardwareFloatTest.ValueTypesProbe` is built.  The probe is a downstream
`module` that imports only `IEEEFloat.Types` and calls each
architecture-neutral function of `F16`, `BF16`, `F32`, `F64` and `F128`
(`entries`), one definition per function.

The check requires the exact `@[csimp]` target of each function,
`IEEEFloat.<T>.Fast.<name>`, and walks the whole compiled IR call graph of
each probe definition.  A *decoder node* is a declaration under
`IEEEFloat.Bits`, `IEEEFloat.Value`, `IEEEFloat.decode`, `IEEEFloat.Spec`
or `IEEEFloat.Ref`, or under `Rat` except for `toRat?`, whose result is a
`Rat`.  Reaching one fails the check: an entry compiled without its hook
calls its own definition, which runs the generic decoder on a `Nat`.  As
a bite test, the definitions' own compiled code (built before their
hooks) must be reported.
-/

open Lean

def types : List Name := [`F16, `BF16, `F32, `F64, `F128]

def entries : List String :=
  ["cls", "isNaN", "isSNaN", "isQNaN", "isInf", "isZero", "isFinite", "isSubnormal", "isNormal",
   "sign", "toRat?", "neg", "abs"]

def isDecoder (allowRat : Bool) (n : Name) : Bool :=
  (!allowRat && (`Rat).isPrefixOf n) || (`IEEEFloat.Bits).isPrefixOf n ||
    (`IEEEFloat.Value).isPrefixOf n || (`IEEEFloat.decode).isPrefixOf n ||
    (`IEEEFloat.Spec).isPrefixOf n || (`IEEEFloat.Ref).isPrefixOf n

/-- The decoder nodes reached from `c`, with a call path. -/
def walk (env : Environment) (allowRat : Bool) (c : Name) : Array (Name × List Name) := Id.run do
  let mut seen : NameSet := {}
  let mut bad : Array (Name × List Name) := #[]
  let mut todo : List (Name × List Name) := [(c, [])]
  while !todo.isEmpty do
    let (n, path) := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some d := IR.findEnvDecl env n | continue
    for callee in (IR.collectUsedDecls env [d]).toList do
      if callee == n then continue
      if isDecoder allowRat callee then bad := bad.push (callee, n :: path)
      else todo := (callee, n :: path) :: todo
  return bad

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `HardwareFloatTest.ValueTypesProbe }] {}
    (loadExts := true) (level := .private)
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut bad := 0
  let mut calls := 0
  -- the classifier
  for (n, r) in [(`IEEEFloat.Bits.isNaN, true), (`IEEEFloat.decode, true),
      (`IEEEFloat.Fast.isNaNU, false), (`Rat.ofInt, true)] do
    if isDecoder false n != r then
      bad := bad + 1; IO.println s!"classifier: {n} decoder = {!r}"
  -- bite test: the definitions themselves are compiled before their hooks,
  -- so their own code runs the decoder and must be reported
  for t in types do
    if (walk env false (`IEEEFloat ++ t ++ `isNaN)).isEmpty then
      bad := bad + 1; IO.println s!"bite test: the walk of {t}.isNaN reports nothing"
  for t in types do
    for e in entries do
      let fn := `IEEEFloat ++ t ++ e.toName
      let target := `IEEEFloat ++ t ++ `Fast ++ e.toName
      match csimp.find? fn with
      | some h =>
        if h.toDeclName != target then
          bad := bad + 1; IO.println s!"{fn}: hook target {h.toDeclName}, expected {target}"
      | none => bad := bad + 1; IO.println s!"{fn}: no @[csimp] hook"
      let probe := `HardwareFloatTest.ValueTypesProbe ++ t ++ ("p_" ++ e).toName
      if (IR.findEnvDecl env probe).isNone then
        bad := bad + 1; IO.println s!"{probe}: no compiled probe"; continue
      calls := calls + 1
      for (r, path) in walk env (e == "toRat?") probe do
        bad := bad + 1
        IO.println s!"{probe} reaches {r}: {(r :: path).reverse}"
  IO.println s!"value types: {types.length * entries.length} functions hooked, {calls} compiled \
    probe calls under `import IEEEFloat.Types`, word-level only: {bad} problems"
  return if bad == 0 then 0 else 1
