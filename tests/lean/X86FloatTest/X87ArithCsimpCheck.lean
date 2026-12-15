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

* `X87.Ref.fstTo` (`Fast.fst32`/`Fast.fst64`, and the C view's
  `toFloat`/`toDouble`): an infinite or NaN register.
* `X87.Ref.fist` (`Fast.fist`, `Fast.fisttp`, and the C view's Annex F
  `toInt32AnnexF`/`toInt64AnnexF`): an infinite or NaN register (all-ones
  biased exponent), or a width outside `[1, 64]`.

The C view's unsigned Annex F conversions (`toUInt32AnnexF`,
`toUInt64AnnexF`, kernel `toUIntAnnexFFin`) and `fmin`/`fmax` (two normal
registers by `cmpW` on their fields, any other pair by
`IEEEFloat.Fast.cmpKeyB`, the comparison on the sign-magnitude keys) have
no fallback: every input runs integer code.

The roots are the operations of `X86Float/X87/Arith.lean` (through their
hooks), the environment wrappers of `X86Float/X87/Env.lean` (`arithRegEnv`
and the others, compiled with the hooks in scope), and the entry points of
`X86Float.C.LongDouble` (through their own hooks where they are written
over the specification, directly otherwise).

Two declarations under the rational prefixes are integer code and are
walked like any other (`integerDecls`): `X86Float.Spec.intIndefinite`
(`2^(w-1)`, the integer indefinite of the stores to integers) and
`X86Float.X87.Ref.fxamOf` (the `fxam` class of an encoding class, the
table under `Fast.fxamClass`).  Each must be reached, and the walk checks
that neither reaches rational code.  The policy closure
`x86Policy._lam_5 -> X86Float.Spec.intIndefinite` is one such reach.
-/

open Lean

def k (s : String) : Name := `X86Float.X87.Fast ++ s.toName
def x (s : String) : Name := `X86Float.X87 ++ s.toName
def ld (s : String) : Name := `X86Float.C.LongDouble ++ s.toName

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

/-- Integer code under the rational prefixes, walked like any other
declaration. -/
def integerDecls : List Name := [`X86Float.Spec.intIndefinite, x "Ref.fxamOf"]

def isRational (n : Name) : Bool :=
  !integerDecls.contains n && (specOf n || (`Rat).isPrefixOf n || (`IEEEFloat.Spec).isPrefixOf n ||
    (`X86Float.Spec).isPrefixOf n || (`IEEEFloat.Ref).isPrefixOf n || (`X86Float.X87.Ref).isPrefixOf n)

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

def m32Fb : List Name := [x "mem32", x "Ref.fld32"]
def m64Fb : List Name := [x "mem64", x "Ref.fld64"]
def intFb : List Name := [x "memInt", x "Ref.ofInt"]

/-- Entry points without a hook, walked from their own compiled code: the
environment wrappers (`X86Float.X87.…Env`) and the `C.LongDouble` entries
written over the instructions; each with the kernel it must reach (none
for the conversions and bit operations) and its allowed fallbacks. -/
def direct : List (Name × Name × List Name) :=
  [(x "fld32Env", .anonymous, [x "Ref.fld32"]), (x "fld64Env", .anonymous, [x "Ref.fld64"]),
   (x "fst32Env", .anonymous, [x "Ref.fstTo"]), (x "fst64Env", .anonymous, [x "Ref.fstTo"]),
   (x "fildEnv", .anonymous, [x "Ref.ofInt"]), (x "fistEnv", .anonymous, [x "Ref.fist"]),
   (x "fisttpEnv", .anonymous, [x "Ref.fist"]),
   (x "fchsEnv", .anonymous, []), (x "fabsEnv", .anonymous, []), (x "fxamEnv", .anonymous, []),
   (x "fsqrtEnv", k "sqrtW", [k "sqrtRef"]), (x "fmaEnv", k "fmaW", [k "rndSlow", k "fmaSlow"]),
   (x "fcomEnv", k "cmpW", [x "compare"]), (x "fucomEnv", k "cmpW", [x "compare"]),
   (x "fcomiEnv", k "cmpW", [x "compare"]), (x "fucomiEnv", k "cmpW", [x "compare"]),
   (x "fcomM32Env", k "cmpW", [x "compare", x "fcomM32"] ++ m32Fb),
   (x "fcomM64Env", k "cmpW", [x "compare", x "fcomM64"] ++ m64Fb),
   (x "ftstEnv", .anonymous, [x "ftst"])] ++
  ([("arithEnv", []), ("arithRegEnv", []), ("arithM32Env", m32Fb), ("arithM64Env", m64Fb),
    ("arithIntEnv", intFb)].flatMap fun (o, fb) =>
    [k "addW", k "mulW", k "divW"].map fun kern => (x o, kern, arithFb ++ fb)) ++
  (["eq", "ne", "lt", "le", "gt", "ge"].map fun o => (ld o, k "cmpW", [x "compare"])) ++
  [(ld "ofFloat", .anonymous, [x "Ref.fld32"]), (ld "ofDouble", .anonymous, [x "Ref.fld64"]),
   (ld "ofInt32", .anonymous, [x "Ref.ofInt"]), (ld "ofInt64", .anonymous, [x "Ref.ofInt"]),
   (ld "ofUInt32", .anonymous, [x "Ref.ofInt"]),
   (ld "ofUInt64", k "addW", [x "Ref.ofInt"] ++ arithFb ++ m32Fb),
   (ld "ofInt128", .anonymous, [x "Ref.ofInt"]), (ld "ofUInt128", .anonymous, [x "Ref.ofInt"])] ++
  (["toInt32?", "toInt64?", "toUInt32?", "toUInt64?", "toInt128?", "toUInt128?", "neg", "fabs",
    "copysign", "signbit", "fpclassify", "isnan", "isinf", "isfinite"].map fun o =>
    (ld o, .anonymous, []))

/-- The `C.LongDouble` entries written over the specification: each must be
hooked to the named target, which is walked as the operations are. -/
def ldHooked : List (String × String × Name × List Name) :=
  [("add", "addFast", k "addW", arithFb), ("sub", "subFast", k "addW", arithFb),
   ("mul", "mulFast", k "mulW", arithFb), ("div", "divFast", k "divW", arithFb),
   ("sqrt", "sqrtFast", k "sqrtW", [k "sqrtRef"]),
   ("fma", "fmaFast", k "fmaW", [k "rndSlow", k "fmaSlow"]),
   ("toFloat", "toFloatFast", .anonymous, [x "Ref.fstTo"]),
   ("toDouble", "toDoubleFast", .anonymous, [x "Ref.fstTo"]),
   ("toInt32AnnexF", "toInt32AnnexFFast", .anonymous, [x "Ref.fist"]),
   ("toInt64AnnexF", "toInt64AnnexFFast", .anonymous, [x "Ref.fist"]),
   ("toUInt32AnnexF", "toUInt32AnnexFFast", ld "toUIntAnnexFFin", []),
   ("toUInt64AnnexF", "toUInt64AnnexFFast", ld "toUIntAnnexFFin", []),
   ("fmin", "fminFast", `IEEEFloat.Fast.cmpKeyB, []),
   ("fmax", "fmaxFast", `IEEEFloat.Fast.cmpKeyB, [])]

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
  let mut integerSeen : NameSet := {}
  let hooked := (roots.map fun (o, kern, allowed) =>
      (`X86Float.X87 ++ o.toName, `X86Float.X87.Fast ++ o.toName, kern, allowed)) ++
    ldHooked.map fun (o, t, kern, allowed) => (ld o, ld t, kern, allowed)
  for (c, t, kern, allowed) in hooked do
    match csimp.find? c with
    | some e =>
      if e.toDeclName != t then
        bad := bad + 1; IO.println s!"{c}: hook target {e.toDeclName}, expected {t}"; continue
    | none => bad := bad + 1; IO.println s!"{c}: no @[csimp] hook"; continue
    if (IR.findEnvDecl env t).isNone then
      bad := bad + 1; IO.println s!"{c}: hook target {t} has no IR declaration"; continue
    let w := walk env t allowed
    integerSeen := integerDecls.foldl (fun a n => if w.seen.contains n then a.insert n else a) integerSeen
    if !kern.isAnonymous && !w.seen.contains kern then
      bad := bad + 1; IO.println s!"compiled {c} does not reach the kernel {kern}"
    bad := bad + (← report t w allowed)
  for (c, kern, allowed) in direct do
    if (IR.findEnvDecl env c).isNone then
      bad := bad + 1; IO.println s!"{c} has no IR declaration"; continue
    let w := walk env c allowed
    integerSeen := integerDecls.foldl (fun a n => if w.seen.contains n then a.insert n else a) integerSeen
    if !kern.isAnonymous && !w.seen.contains kern then
      bad := bad + 1; IO.println s!"compiled {c} does not reach the kernel {kern}"
    bad := bad + (← report c w allowed)
  for n in integerDecls do
    if !integerSeen.contains n then
      bad := bad + 1; IO.println s!"integer declaration {n} is not reached (stale entry)"
  for (kern, allowed) in kernels do
    if (IR.findEnvDecl env kern).isNone then
      bad := bad + 1; IO.println s!"kernel {kern} has no IR declaration"; continue
    bad := bad + (← report kern (walk env kern allowed) allowed)
  let total := hooked.length + direct.length + kernels.length
  IO.println s!"x87 arithmetic and comparisons compiled through the fast kernels, \
    rational code only through the listed fallbacks: {bad} problems in {total} roots"
  return if bad == 0 then 0 else 1
