/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# The compiled x87 arithmetic and comparisons run the fast kernels

Run by `scripts/audit.sh` (`lake env lean --run`).  For each public
operation of `X86Float/X87/Arith.lean`, requires a `@[csimp]` hook whose
target is its `X86Float.X87.Fast` counterpart, and walks the whole compiled
IR call graph of `import X86Float` from that target.  The walk must reach
the operation's kernel (`addW`, `mulW`, `divW`, `sqrtW`, `fmaW`, `cmpW`,
all `@[noinline]` so that they stay visible; `ftst` of a normal reads only
the sign and has none).

A *rational node* is a declaration under `Rat`, `IEEEFloat.Spec`,
`X86Float.Spec`, `IEEEFloat.Ref` or `X86Float.X87.Ref`, or one of the
specification functions of `X86Float/X87/Arith.lean` and
`X86Float/X87/Spec.lean` (`specFns`, with their compiled auxiliaries).
Reaching one fails the check, unless it is reached through a fallback on
the operation's allowlist.  The allowlist holds exact names.  The walk
records that a fallback was reached and does not descend into it, but it
walks every other callee of the caller, including the code after the call.
Every listed fallback must actually be reached, so a stale entry is
reported.  Each kernel is walked the same way; its only allowed fallback is
`rndSlow`.

The fallbacks and the inputs that reach them:

* `Fast.rndSlow` (the reference rounding `Ref.roundBits`, from `rndX`): a
  result exponent of -16384 or -16383 (subnormal, just below the normal
  range), and a truncation of all ones whose rounding carries into the
  next binade.  Overflow and smaller results are rounded without it.
* `Fast.arithRef` (`Ref.add`, `Ref.sub`, `Ref.mul`, `Ref.div`): two
  supported operands of which one is a zero, an infinity or a NaN; an
  exact zero sum (`x + (-x)`); a binary32, binary64 or integer memory
  operand outside the fast loads.  An unsupported register gives the
  indefinite without it.
* `Fast.sqrtRef` (`Ref.sqrt`): a zero, infinity, NaN or denormal register,
  and any square root of an operand (the `sqrt` form) that is marked or
  not normal.  A negative normal or pseudo-denormal gives the indefinite
  without it.
* `Fast.fmaSlow` (`Ref.fma`, `C1` from its integer sum): an operand that is
  a zero, an infinity or a NaN, and a sum whose addend is 65 quanta above
  the product with the opposite sign (cancellation of a term at `2^128`).
* `X87.compare`: any pair of comparison operands that are not both
  normal registers (zeros, infinities, NaNs, denormals, pseudo-denormals,
  unsupported encodings), and a memory operand of the `fcom m32/m64`
  forms when the register is not normal.
* `X87.fcomM32`, `X87.fcomM64`: a zero, subnormal, infinite or NaN memory
  operand of `fcom m32fp`/`fcom m64fp`.
* `X87.mem32`, `X87.mem64` (`widenMem`, `Spec.convert`): the binary32 or
  binary64 memory operand of `arithM32`/`arithM64` when it is a zero,
  subnormal, infinity or NaN, or when the register operand sends the pair
  to `arithRef`; the same for `fcomM32`/`fcomM64` through `X87.compare`.
* `X87.memInt` (`Spec.ofInt`): the integer operand of `arithInt` when the
  register operand is not handled by the kernels.
* `X87.Ref.fld32`, `X87.Ref.fld64`: inside `Fast.fld32`/`Fast.fld64` for
  an infinite or NaN source; the memory forms call the fast loads only for
  a normal source, so these never run from them.
* `X87.Ref.ofInt`: inside `Fast.fild`'s `ofInt` for a magnitude of at
  least `2^64`, which an `m16int`, `m32int` or `m64int` operand never has.
* `X87.ftst`: an `ST(0)` that is not a normal register.  Its compiled
  constant `ftst._closed_0` (`IEEEFloat.Spec.zero`) lies inside it.

The policy closure `x86Policy._lam_5 -> X86Float.Spec.intIndefinite` is
reached only inside these fallbacks, so no constant needs an allowance.
-/

open Lean

def k (s : String) : Name := `X86Float.X87.Fast ++ s.toName
def x (s : String) : Name := `X86Float.X87 ++ s.toName

/-- The specification functions of `X86Float/X87/Arith.lean` and
`X86Float/X87/Spec.lean` that compute values (not the bit-level helpers
`ofCanon`, `reg`, `markDE`, `unsupportedResult`, `cmpOutcome`). -/
def specFns : List Name :=
  ["roundedUp", "roundedUpInt", "fldFrom", "fld32", "fld64", "fstTo", "fst32", "fst64", "ofInt",
   "fild", "fist", "fisttp", "widenMem", "mem32", "mem64", "memInt", "arith2", "add", "sub", "mul",
   "div", "sqrt", "fma", "arith", "arithReg", "arithM32", "arithM64", "arithInt", "fsqrt",
   "compare", "fcom", "fcomM32", "fcomM64", "fucom", "ftst", "fcomi", "fucomi", "cmpPredWith",
   "cmpPred"].map x

/-- `n` is a specification function or one of its compiled auxiliaries. -/
def specOf : Name → Bool
  | .anonymous => false
  | n@(.str p _) => specFns.contains n || specOf p
  | n@(.num p _) => specFns.contains n || specOf p

def isRational (n : Name) : Bool :=
  specOf n || (`Rat).isPrefixOf n || (`IEEEFloat.Spec).isPrefixOf n ||
    (`X86Float.Spec).isPrefixOf n || (`IEEEFloat.Ref).isPrefixOf n || (`X86Float.X87.Ref).isPrefixOf n

def arithFb : List Name := [k "rndSlow", k "arithRef"]

/-- Each operation, the kernel it must reach, and its allowed fallbacks. -/
def roots : List (String × Name × List Name) :=
  [("add", k "addW", arithFb), ("sub", k "addW", arithFb), ("mul", k "mulW", arithFb),
   ("div", k "divW", arithFb), ("sqrt", k "sqrtW", [k "sqrtRef"]),
   ("fma", k "fmaW", [k "rndSlow", k "fmaSlow"]), ("fsqrt", k "sqrtW", [k "sqrtRef"])] ++
  (["arith", "arithReg"].flatMap fun o =>
    [(o, k "addW", arithFb), (o, k "mulW", arithFb), (o, k "divW", arithFb)]) ++
  ([("arithM32", [x "mem32", x "Ref.fld32"]), ("arithM64", [x "mem64", x "Ref.fld64"]),
    ("arithInt", [x "memInt", x "Ref.ofInt"])].flatMap fun (o, fb) =>
    [(o, k "addW", arithFb ++ fb), (o, k "mulW", arithFb ++ fb), (o, k "divW", arithFb ++ fb)]) ++
  (["compare", "fcom", "fucom", "fcomi", "fucomi", "cmpPredWith", "cmpPred"].map fun o =>
    (o, k "cmpW", [x "compare"])) ++
  [("fcomM32", k "cmpW", [x "compare", x "fcomM32", x "mem32", x "Ref.fld32"]),
   ("fcomM64", k "cmpW", [x "compare", x "fcomM64", x "mem64", x "Ref.fld64"]),
   -- `ftst` of a normal is decided by its sign alone: no kernel, the hook only
   ("ftst", .anonymous, [x "ftst"])]

/-- Each kernel and its allowed fallbacks. -/
def kernels : List (Name × List Name) :=
  [(k "addW", [k "rndSlow"]), (k "mulW", [k "rndSlow"]), (k "divW", [k "rndSlow"]),
   (k "sqrtW", []), (k "fmaW", [k "rndSlow"]), (k "cmpW", [])]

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
  for (o, kern, allowed) in roots do
    let c := `X86Float.X87 ++ o.toName
    let t := `X86Float.X87.Fast ++ o.toName
    match csimp.find? c with
    | some e =>
      if e.toDeclName != t then
        bad := bad + 1; IO.println s!"{c}: hook target {e.toDeclName}, expected {t}"; continue
    | none => bad := bad + 1; IO.println s!"{c}: no @[csimp] hook"; continue
    if (IR.findEnvDecl env t).isNone then
      bad := bad + 1; IO.println s!"{c}: hook target {t} has no IR declaration"; continue
    let w := walk env t allowed
    if !kern.isAnonymous && !w.seen.contains kern then
      bad := bad + 1; IO.println s!"compiled {c} does not reach the kernel {kern}"
    bad := bad + (← report t w allowed)
  for (kern, allowed) in kernels do
    if (IR.findEnvDecl env kern).isNone then
      bad := bad + 1; IO.println s!"kernel {kern} has no IR declaration"; continue
    bad := bad + (← report kern (walk env kern allowed) allowed)
  let total := roots.length + kernels.length
  IO.println s!"x87 arithmetic and comparisons compiled through the fast kernels, \
    rational code only through the listed fallbacks: {bad} problems in {total} roots"
  return if bad == 0 then 0 else 1
