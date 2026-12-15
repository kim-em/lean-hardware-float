/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# The compiled `C.Double` and `C.Single` views run integer or host code

Run by `scripts/audit.sh` (`lake env lean --run`).  For each entry point of
`X86Float.C.Double` and `X86Float.C.Single` (`X86Float/C.lean`,
`X86Float/CmpPred.lean`), requires the `@[csimp]` hook it must have, with
its exact target (`X86Float.Native` for the operations the host runs,
`X86Float.Fast` otherwise), and walks the whole compiled IR call graph of
`import X86Float` from that target (from the entry's own code for the
entries without a hook).  Where a kernel is named, the walk must reach it
(or its `_redArg` form, the compiled kernel without its erased arguments).

A *rational node* is a declaration under `Rat`, `IEEEFloat.Spec`,
`X86Float.Spec`, `IEEEFloat.Ref` or `X86Float.Ref`, or one of the
specification functions of the C view (`specFns`, with their compiled
auxiliaries).  Reaching one fails the check, unless it is reached through
a fallback on the entry's allowlist.  The allowlist holds exact names.  The
walk records that a fallback was reached and does not descend into it, but
it walks every other callee of the caller, including the code after the
call.  Every listed fallback must actually be reached, so a stale entry is
reported.  Each kernel is walked the same way, with its own allowlist.

The fallbacks and the inputs that reach them:

* `X86Float.Ref.sqrt` (from `X86Float.Fast.sqrtU`, under `sqrt`): an
  operand that is not finite, nonzero and positive (the guard also requires
  `sqrtExpOk`, which every positive finite binary32 or binary64 operand
  passes).  From `C.Double.sqrt`/`C.Single.sqrt`, compiled as
  `Native.F64.sqrt`/`Native.F32.sqrt`, the integer path runs only for a NaN
  operand or a NaN host result, so the inputs that reach the fallback are
  the NaNs (quiet or signalling, either sign) and the negative operands
  other than `-0` (negative normals, negative subnormals, `-∞`).  The host
  computes `±0` and `+∞`.
* `X86Float.Ref.convert` (from `X86Float.Fast.convertU`, under
  `C.Double.toFloat` and `C.Single.toDouble`): an operand that is not
  finite and nonzero, that is `±0`, `±∞` and every NaN.

`fma` has no fallback: its integer path (`Fast.fmaU`, reached from
`Native.F64.fma`/`Native.F32.fma` for a NaN operand or result) takes a zero
addend with a finite nonzero product to the multiplication kernel `mulFin`.
`toUInt32AnnexF`/`toUInt64AnnexF` (kernel `IEEEFloat.Fast.toUIntAnnexFU`)
have none either: every input runs integer code.

One declaration under the rational prefixes is integer code and is walked
like any other (`integerDecls`): `X86Float.Spec.intIndefinite` (`2^(w-1)`,
the integer indefinite of `cvttsd2si`, under `toInt32AnnexF` and
`toInt64AnnexF`).  It must be reached, and the walk checks that it reaches
no rational code.

Every definition of the two namespaces that has compiled code must be a
root, or one of the decidability instances of the C contract
(`contractDecls`: `BinPermitted`, `UnPermitted`, `FmaPermitted` and the
conversion's), which decide whether a result is permitted by comparing it
with the target-independent reference and so run the specification by
design.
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

def sqrtFb : List Name := [`X86Float.Ref.sqrt]
def convFb : List Name := [`X86Float.Ref.convert]

/-- For one of the two views (`C.Double` with `F64` and the conversion
`toFloat`, or `C.Single` with `F32` and `toDouble`): each hooked entry, its
hook target, the kernel it must reach (`.anonymous` for none) and its
allowed fallbacks. -/
def hookedOf (view api : Name) (conv : String × String) : List (Name × Name × Name × List Name) :=
  let ns (s : String) : Name := `X86Float.C ++ view ++ s.toName
  let nat (s : String) : Name := `X86Float.Native ++ api ++ s.toName
  let fast (s : String) : Name := `X86Float.Fast ++ api ++ s.toName
  let cview (s : String) : Name := `X86Float.Fast.CView ++ view ++ s.toName
  (["add", "sub", "mul", "div", "ofInt32", "ofInt64", "ofUInt32", "ofUInt64"].map fun o =>
    (ns o, nat o, Name.anonymous, ([] : List Name))) ++
  [(ns "sqrt", nat "sqrt", `X86Float.Fast.sqrtU, sqrtFb),
   (ns "fma", nat "fma", `X86Float.Fast.fmaU, [])] ++
  ([("eq", "eq"), ("lt", "lt"), ("le", "le"), ("neg", "neg"), ("fabs", "abs"),
    ("signbit", "signbit"), ("isnan", "isNaN"), ("isinf", "isInf"), ("isfinite", "isFinite"),
    ("ofInt128", "ofInt128"), ("ofUInt128", "ofUInt128"), ("toInt32?", "toInt32?"),
    ("toInt64?", "toInt64?"), ("toUInt32?", "toUInt32?"), ("toUInt64?", "toUInt64?")].map fun (o, t) =>
    (ns o, fast t, Name.anonymous, ([] : List Name))) ++
  [(ns conv.1, fast conv.2, `X86Float.Fast.convertU, convFb),
   (ns "toInt32AnnexF", fast "cvtt32With", `X86Float.Fast.cvttU, []),
   (ns "toInt64AnnexF", fast "cvtt64With", `X86Float.Fast.cvttU, [])] ++
  (["copysign", "fmin", "fmax", "fpclassify", "ne", "gt", "ge"].map fun o =>
    (ns o, cview o, Name.anonymous, ([] : List Name))) ++
  (["toUInt32AnnexF", "toUInt64AnnexF"].map fun o =>
    (ns o, cview o, `IEEEFloat.Fast.toUIntAnnexFU, ([] : List Name)))

def hooked : List (Name × Name × Name × List Name) :=
  hookedOf `Double `F64 ("toFloat", "toF32") ++ hookedOf `Single `F32 ("toDouble", "toF64")

/-- Entries without a hook, walked from their own compiled code. -/
def direct : List (Name × Name × List Name) :=
  [(cd "cmpPred", .anonymous, []), (cs "cmpPred", .anonymous, []),
   (cs "ofUInt128InRange", .anonymous, []), (cs "ofUInt128RoundsFinite", .anonymous, [])]

/-- The decidability instances of the C contract, not roots. -/
def contractDecls : List Name :=
  ["instDecidableBinPermitted", "instDecidableUnPermitted", "instDecidableFmaPermitted"].flatMap
    (fun o => [cd o, cs o]) ++
  [cd "instDecidableToFloatPermitted", cs "instDecidableToDoublePermitted"]

/-- Each kernel and its allowed fallbacks. -/
def kernels : List (Name × List Name) :=
  [(`X86Float.Fast.sqrtU, sqrtFb), (`X86Float.Fast.convertU, convFb), (`X86Float.Fast.fmaU, []),
   (`X86Float.Fast.cvttU, []), (`IEEEFloat.Fast.toUIntAnnexFU, [])]

structure Walk where
  /-- Every declaration reached. -/
  seen : NameSet := {}
  /-- The allowed fallbacks reached. -/
  fallbacks : NameSet := {}
  /-- The rational nodes reached outside the fallbacks, with a call path. -/
  rational : Array (Name × List Name) := #[]

/-- Walk the whole compiled call graph from `c`: a callee on `allowed` is
recorded and not entered, a rational callee is recorded as a violation, and
every other callee is walked. -/
def walk (env : Environment) (c : Name) (allowed : List Name) : Walk := Id.run do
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
      if allowed.contains callee then
        w := { w with fallbacks := w.fallbacks.insert callee }
      else if isRational callee then
        w := { w with rational := w.rational.push (callee, n :: path) }
      else todo := (callee, n :: path) :: todo
  return w

/-- Report a walk's violations and stale fallbacks; the number of problems. -/
def report (what : Name) (w : Walk) (allowed : List Name) : IO Nat := do
  let mut bad := 0
  for (r, path) in w.rational do
    bad := bad + 1
    IO.println s!"{what} reaches {r} outside its fallbacks: {(r :: path).reverse}"
  for f in allowed do
    if !w.fallbacks.contains f then
      bad := bad + 1; IO.println s!"{what}: listed fallback {f} is not reached (stale entry)"
  return bad

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `X86Float }] {} (loadExts := true) (level := .private)
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut bad := 0
  let mut integerSeen : NameSet := {}
  let mut walked : List (Name × Name × List Name) := []
  for (c, t, kern, allowed) in hooked do
    match csimp.find? c with
    | some e =>
      if e.toDeclName != t then
        bad := bad + 1; IO.println s!"{c}: hook target {e.toDeclName}, expected {t}"; continue
    | none => bad := bad + 1; IO.println s!"{c}: no @[csimp] hook"; continue
    walked := (t, kern, allowed) :: walked
  for (c, kern, allowed) in direct do
    if csimp.contains c then
      bad := bad + 1; IO.println s!"{c}: unexpected @[csimp] hook (add it to the hooked roots)"
    walked := (c, kern, allowed) :: walked
  for (c, kern, allowed) in walked.reverse do
    if (IR.findEnvDecl env c).isNone then
      bad := bad + 1; IO.println s!"{c} has no IR declaration"; continue
    let w := walk env c allowed
    integerSeen := integerDecls.foldl (fun a n => if w.seen.contains n then a.insert n else a) integerSeen
    -- the compiler may reach a kernel through its `_redArg` form (erased arguments)
    if !kern.isAnonymous && !w.seen.contains kern && !w.seen.contains (kern ++ `_redArg) then
      bad := bad + 1; IO.println s!"compiled {c} does not reach the kernel {kern}"
    bad := bad + (← report c w allowed)
  for n in integerDecls do
    if !integerSeen.contains n then
      bad := bad + 1; IO.println s!"integer declaration {n} is not reached (stale entry)"
  for (kern, allowed) in kernels do
    if (IR.findEnvDecl env kern).isNone then
      bad := bad + 1; IO.println s!"kernel {kern} has no IR declaration"; continue
    bad := bad + (← report kern (walk env kern allowed) allowed)
  -- every compiled definition of the two views is a root or a contract instance
  let roots := hooked.map (·.1) ++ direct.map (·.1) ++ contractDecls
  for (n, ci) in env.constants.toList do
    unless (`X86Float.C.Double).isPrefixOf n || (`X86Float.C.Single).isPrefixOf n do continue
    unless ci matches .defnInfo _ do continue
    if n.isInternal || (IR.findEnvDecl env n).isNone || roots.contains n then continue
    bad := bad + 1; IO.println s!"{n} has compiled code but is not checked (add it to the roots)"
  let total := hooked.length + direct.length + kernels.length
  IO.println s!"C.Double and C.Single compiled through the fast or host implementation, \
    rational code only through the listed fallbacks: {bad} problems in {total} roots"
  return if bad == 0 then 0 else 1
