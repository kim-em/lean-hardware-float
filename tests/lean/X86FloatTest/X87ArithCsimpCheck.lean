/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Compiled callers of the x87 entry points run the fast kernels

Run by `scripts/audit.sh` (`lake env lean --run`), after the probe modules
are built.

## Entry points and probes

An *entry point* is every public, non-internal `def` or `opaque` under
`X86Float.X87` (less its implementation namespaces `Fast` and `Ref`) or
`X86Float.C.LongDouble`, or defined in `X86Float/Consumer/X87.lean`, that
has compiled code or a `@[csimp]` hook, less the exact names of `specOnly`.
A `noncomputable` definition with a hook is an entry point, and so is an
`opaque`.  Any other public definition in scope must be erased by the
compiler (a type former, a recursor, a `noConfusion`, a matcher, a
projection, a `ctorIdx`) or be listed by exact name in `noCode` (empty).

`specOnly`, the definitions that run the specification by design:

* the helpers of `X87/Spec/Basic.lean` and `X87/Arith/Basic.lean` without a
  fast counterpart, under hooked operations: `roundedUp`, `roundedUpInt`,
  `fldFrom`, `fstTo`, `toInt?`, `toIntRound?`, `widenMem`, `mem32`,
  `mem64`, `memInt`, `arith2`;
* the operation semantics of `X87/Theory.lean` and `X87/TheoryArith.lean`:
  `fistOp`, `fstOp`, `toIntOp`, `toIntRoundOp`, `ArithOp.exact`,
  `ArithOp.spec`, `arithOut`, `intBits`, `nanResult`;
* the rounding at a precision control and the written-out operations of
  `X87/PC/Basic.lean`, and the exact result with its tininess and bias
  adjustment (same file), under the hooked operations and
  instructions: `pcRoundBits`, `pcFinite`, `addBitsP`, `subBitsP`,
  `mulBitsP`, `divBitsP`, `sqrtBitsP`, `sqrtChooseTie`, `pcSqrtPos`,
  `arithExact`, `pcTiny`, `rebiasResult`;
* the literal parser and the printer, routed and checked by
  `LiteralCsimpCheck.lean`: `ofCLiteral?`, `ofCLiteralWith?`,
  `ofCLiteralWithImpl?`, `ofSignedLiteral?`, `ofSignedLiteralImpl?`,
  `decCharsOf`, `decCharsOfFast`, `toDecChars`, `toShortestDecimal`,
  `toShortestDecimalImpl`;
* the C contract of `C.LongDouble`: `BinOp.eval87`, `UnOp.eval87`,
  `fmaOp`, `storeOp`, `toIntAnnexFOp`, `toUIntAnnexFOp`, and the
  decidability instances `instDecidable{Bin,Un,Fma,ToFloat,ToDouble,
  OfFloat,OfDouble,ToIntAnnexF}Permitted`.

A *probe module* (`tests/lean/X86FloatTest/X87Probe*.lean`, written by
`--gen`) imports one public module (`X86Float`, `X86Float.X87.Spec`,
`X86Float.X87.Arith`, `X86Float.X87.Env`, `X86Float.C.LongDouble`,
`X86Float.C.LongDouble.Permitted`, `X86Float.Consumer.X87`,
`X86Float.X87.Policy`, `X86Float.X87.Literal`, `X86Float.X87.Print`,
`X86Float.X87.Theory`, `X86Float.X87.TheoryArith`, `X86Float.X87.PC`,
`X86Float.X87.Exec`, `X86Float.X87.TheoryExec`) and defines one
`def p_… := @e` for each entry point `e` in its import closure, compiled as
a downstream caller would be, with the hooks that import brings.  The check
walks the compiled code of each such definition, and fails when a probe
misses an entry point it can see (stale probes).  Each generated probe must
be `@e` itself, and its compiled code must call `e` or the target of `e`'s
hook (or its `_redArg`/`_boxed` form), or, where the compiler inlined it,
reach every declaration that the compiled code of `e` or of the target
calls, other than compiled constants (`_closed`, `_boxed_const`), which the
probe has under its own names.

## Hooks and the module closure

`hooked` lists the exact first `@[csimp]` target of each hooked entry point
under `import X86Float`; a hooked entry point missing from it fails.  Every
module of the library whose import closure contains an entry point's module
must also contain the module of its hook (the defs modules `defsModules`,
`X87/Spec/Basic.lean`, `X87/Arith/Basic.lean`, `X87/PC/Basic.lean`,
`X87/Exec/Basic.lean`, the `Fast` modules, `Ref`, `CsimpArith`, `CsimpPC`
and `CsimpExec`, are below the hooks and are not imported by any public
module on their own).

## The walk

A *rational node* is a declaration under `Rat`, `IEEEFloat.Spec`,
`IEEEFloat.Ref` or `X86Float.X87.Ref`, one of the x86 specification
definitions in `X86Float.SSE` (`sseSpecFns`), or a specification function
(`specFns`), with their compiled auxiliaries.  The
walk follows the whole IR call graph from the probe definition; reaching a
rational node fails, unless it is reached through a fallback listed for
the entry point (`routes`, exact names).  A fallback is recorded and not
entered; every other callee is walked.  Compiled closed terms (`_closed_N`)
are walked whatever their name.  The walk must reach the entry point's
kernels (`@[noinline]`), and every listed fallback must be reached by some
probe (a stale entry fails).  The kernels are walked on their own, with
only `rndSlow` allowed (`rndSlowP` for the kernels at single and double,
`addWP`, `mulWP`, `divWP`; none for `sqrtWP`).

The memory forms `Fast.arithM32`, `Fast.arithM64` and `Fast.arithInt`
(`lazyMem`) must not call their memory operand (`X87.mem32`, `mem64`,
`memInt`) themselves: they pass it to `slowO` as a closure, which reads it
only for a supported register, so an unsupported register runs no memory
fallback.

The integer declarations under the rational prefixes (`integerDecls`:
`X86Float.X87.Ref.fxamOf`, `IEEEFloat.Ref.cmp`, `IEEEFloat.Ref.sint`, with their auxiliaries) are
walked like any other, and each must be reached.

## The fallbacks

Each fallback is a field of `X87Paths.FB`; its path classifier and pin
theorems (`tests/lean/X86FloatTest/X87Paths.lean`) say which inputs run
it, and the block `x87-paths` of `lake test`
(`tests/lean/X86FloatTest/X87PathCount.lean`) checks over the x87 corpus
and the random hardware operands that it runs only on its documented
classes, that each class is exercised, and that normal operands reach it
only in the classes marked (normal).

* `Fast.rndSlow`: `R1` result exponent -16384 or -16383 (normal);
  `R2` a 64-bit truncation of all ones in the normal range (normal).
  Pins `rndXk_pin`, `rndXk_in`, `roundIn_pin`, `twoWk_rnd`,
  `arithRegK_rnd`, `arithM32K_rnd`, `arithM64K_rnd`, `arithIntK_rnd`,
  `opBK_rnd`, `ofIntWk_rnd`, `ofIntK_rnd`, `fildK_rnd`, `fmaK_rnd`.
* `Fast.arithRef`: `A1` a zero, infinite or NaN operand (or a marked or
  unsupported operand of `opB`); `A2` an exact zero result (normal).
  Pins `twoWk_slow`, `twoWk_in`, `arithRegK_ref`, `arithM32K_ref`,
  `arithM64K_ref`, `arithIntK_ref`, `opBK_ref`.
* `X87.mem32`, `X87.mem64`: `M1` a zero, subnormal, infinite or NaN memory
  operand; `M2` a normal one with a pair for `arithRef` (normal); `M3`
  (`fcom m32fp`/`m64fp`) a normal one against a register that is not
  normal.  Pins `arithM32K_mem`, `arithM64K_mem`, `fcomM32K_cmp`,
  `fcomM64K_cmp`.
* `X87.memInt`: `M2` an integer operand with a pair for `arithRef`
  (normal).  Pin `arithIntK_mem`.
* `Fast.sqrtRef`: `S1` a zero, infinite, NaN or denormal register; `S2` a
  marked or unsupported operand (the `sqrt` form); `S3` a positive normal
  register with an even biased exponent and a significand of all ones,
  whose root `⌊√N⌋` would be `2^64 - 1` (normal).  Pins `oneW_slow`,
  `oneW_in`, `fsqrtK_ref`, `sqrtK_ref`.
* `Fast.fmaSlow`: `F1` a zero, infinite, NaN or unsupported operand
  (from the encodings); `F2` the addend 65 quanta above the product with the
  opposite sign (normal); `F3` an exact zero result (normal).  Pin
  `fmaK_slow`.
* `X87.compare`: `C1` an operand that is not a normal register (or is
  marked).  Pins `cmpRegW_slow`, `cmpRegW_in`, `fcomK_cmp`,
  `compareK_cmp`, `fcomM32K_cmp`, `fcomM64K_cmp`.
* `X87.fcomM32`, `X87.fcomM64`: `D1` a zero, subnormal, infinite or NaN
  memory operand.  Pins `fcomM32K_fcom`, `fcomM64K_fcom`.
* `X87.Ref.fist`: `W1` a width outside `[1, 64]` (`fist`, `fisttp` and
  their environment forms for a width that is not a constant).  Pin
  `fistK_ref`.
* `X87.Ref.ofInt`: `I1` a magnitude of at least `2^128` (`ofInt`, `fild`
  of a width above 128).  Pins `ofIntK_ref`, `fildK_ref`.

The fallbacks of precision control and the `exec…`
instructions are the fields of `X87PathsPC.FBP`, with skeletons and pins
in `tests/lean/X86FloatTest/X87PathsPC.lean`, counted by the block
`x87-pc-paths` (`tests/lean/X86FloatTest/X87PathCountPC.lean`) over the
20d observation reports and random operands at every precision control,
rounding mode and six mask settings.  At precision control extended the
PC entry points are the 20c dispatch (the fallbacks above).

* `Fast.rndSlowP` (single, double): `P1` the rounding input's exponent
  outside `[-16382, 16383]` (normal); `P2` its top `p` bits all ones
  (normal).  Pins `rndXPk_pin`, `rndXPk_in`, `roundInP_pin`, `twoWPk_rnd`,
  `arithRegPk_rnd`, `arithM32Pk_rnd`, `arithM64Pk_rnd`, `arithIntPk_rnd`,
  `opBPk_rnd`, the dispatch pins `arithRegPCk_rnd`, `arithM32PCk_rnd`,
  `arithM64PCk_rnd`, `arithIntPCk_rnd`, `arithPCk_rnd`, and in the
  bias-adjusted result `rndXAk_pin`, `rebiasWk_rnd`, `stepK_rnd`,
  `stepReg_rnd`, `stepM32_rnd`, `stepM64_rnd`, `stepInt_rnd`.
* `Fast.arithRefP`: `B1` a zero, infinite, NaN or unsupported operand (a
  special memory operand, a marked operand of the operand form); `B2` an
  exact zero result (normal).  Pins `twoWPk_slow`, `twoWPk_in`,
  `arithRegPk_ref`, `arithM32Pk_ref`, `arithM64Pk_ref`, `arithIntPk_ref`,
  `opBPk_ref` and the dispatch pins `…PCk_ref`.
* `X87.mem32`, `X87.mem64`, `X87.memInt` under precision control: `M1` a
  special memory operand; `M2` a normal one with a register that is not
  finite and nonzero, or an exact zero (normal).  Pins `arithM32Pk_mem`,
  `arithM64Pk_mem`, `arithIntPk_mem`, `arithM32PCk_mem`, `arithM64PCk_mem`,
  `arithIntPCk_mem`, `stepK_op`, `stepM32_mem`, `stepM64_mem`,
  `stepInt_mem`.
* `Fast.sqrtRefP`: `Q1` a zero, infinite, NaN, denormal or unsupported
  register; `Q2` a marked or unsupported operand (operand form); `Q3` a
  positive normal register whose root has its top `p` bits all ones
  (normal).  Pins `oneWP_slow`, `fsqrtPk_ref`, `sqrtBPk_ref`,
  `fsqrtPCk_ref`, `sqrtPCk_ref`.
* `Fast.tinySlow`: `T1` an exact result at exponent `emin - 1` (normal).
  Pins `tinyAk_pin`, `tinyWk_tiny`, `stepK_tinySlow`, `storeTinyWk_tiny`,
  `stepFstK_tiny`.
* `Fast.tinyRef`: `U1` a special memory operand, `U2` a register operand
  (or an operand's canonical register, for `execArith`) that is not finite
  and nonzero (underflow unmasked).  Pins `tinyWk_slow`, `stepK_tinyRef`,
  `stepOK_tinyRef`.
* `Fast.rebiasRef`: under the underflow branch (a tiny result, underflow
  unmasked) `V1` a special memory operand, `V2` a register operand that is
  not finite and nonzero; under the overflow branch (overflow unmasked)
  `V3` a special memory operand, `V4` such a register operand.  Pins
  `rebiasWk_slow`, `stepK_rebiasRef`, `stepOK_rebiasRef`.
* `Fast.storeTinyRef`: `E1` a stored register that is not finite and
  nonzero (underflow unmasked).  Pins `storeTinyWk_ref`, `stepFstK_ref`.
* `Fast.rndSlow` in the bias-adjusted result at extended: `R2`.  Pins
  `rndXAk_base`, `rebiasWk_base`, `stepK_base`, `stepReg_baseRnd`,
  `stepM32_baseRnd`, `stepM64_baseRnd`.

The operand form `execArith` has its own skeleton (`stepOK`, `tinyOk`,
`rebiasOk`, `execArith_k`) and pins (`stepOK_tinyRef`, `stepOK_tinySlow`,
`stepOK_rebiasRef`, `stepOK_rnd`, `stepOK_base`, `stepOp_rnd`,
`stepOp_baseRnd`), counted on marked and unmarked operands and on
unsupported ones (which read no fallback).

`resolveF_congr` states that the `exec…` resolution forces the tininess
thunk only past the invalid, zero-divide, denormal and overflow exceptions
with underflow unmasked, and the bias-adjusted result only for an
unmasked overflow or an unmasked underflow on a tiny result.

The skeleton equations (`_k`, `rfl` or by cases) tie each pin to the
compiled function.  The infinite and NaN cases of `fst32`/`fst64`
(`fstMax`), `fist` (the indefinite), `fld32`/`fld64` (`fldMax`), `ftst` of
a register that is not normal (`ftstOp`, the integer `IEEEFloat.Ref.cmp`
against the zero), and `ofInt` below `2^128` (`ofIntW`, through `rndX`)
run integer helpers, proved equal to the specification, and have no
fallback.  The C view's `toUInt32AnnexF`/`toUInt64AnnexF` (kernel
`toUIntAnnexFFin`) and `fmin`/`fmax` (`cmpW`, else
`IEEEFloat.Fast.cmpKeyB`) have none either.

## Bite tests

A probe that mentions its entry point only in an unused `let` and returns
a constant fails both probe conditions.  `--probe M` adds a probe module
`M` (built first), for checking that the check fails: a hook that sends `X87.add` back to the specification (hook
target, module closure and walk all fail), a caller under
`X86Float.X87.Arith.Basic` alone (the walk reaches `X87.add`), an `opaque`
entry point implemented by the specification, a `noncomputable` entry
point hooked to the specification, and a `noncomputable` definition in
scope without a hook (`noCode`); for precision control and `exec…`, a hook that sends
`execArithReg` back to a spec-written definition, a caller under
`X86Float.X87.Exec.Basic` alone, and an unhooked `noncomputable`
definition.
-/

open Lean

def k (s : String) : Name := `X86Float.X87.Fast ++ s.toName
def x (s : String) : Name := `X86Float.X87 ++ s.toName
def ld (s : String) : Name := `X86Float.C.LongDouble ++ s.toName
def cn (s : String) : Name := `X86Float.Consumer ++ s.toName

/-! ## Entry points -/

/-- The definitions under the entry namespaces that run the specification by
design and are not entry points (exact names). -/
def specOnly : List Name :=
  -- the specification helpers of `X87/Spec/Basic.lean` and `X87/Arith/Basic.lean`
  -- that have no fast counterpart: the operations built on them are hooked
  (["roundedUp", "roundedUpInt", "fldFrom", "fstTo", "toInt?", "toIntRound?", "widenMem", "mem32",
    "mem64", "memInt", "arith2"].map x) ++
  -- the operation semantics of `X87/Theory.lean` and `X87/TheoryArith.lean`
  (["fistOp", "fstOp", "toIntOp", "toIntRoundOp", "ArithOp.exact", "ArithOp.spec", "arithOut",
    "intBits", "nanResult"].map x) ++
  -- the rounding at a precision control and the written-out operations of `X87/PC/Basic.lean`,
  -- and the exact result and its tininess and bias adjustment (same file), under
  -- the hooked operations and instructions
  (["pcRoundBits", "pcFinite", "addBitsP", "subBitsP", "mulBitsP", "divBitsP", "sqrtBitsP",
    "sqrtChooseTie", "pcSqrtPos", "arithExact", "pcTiny", "rebiasResult"].map x) ++
  -- the literal parser and the printer, routed and checked by `LiteralCsimpCheck.lean`
  (["ofCLiteral?", "ofCLiteralWith?", "ofCLiteralWithImpl?", "ofSignedLiteral?",
    "ofSignedLiteralImpl?", "decCharsOf", "decCharsOfFast", "toDecChars", "toShortestDecimal",
    "toShortestDecimalImpl"].map x) ++
  -- the C contract of `C.LongDouble`: the operator semantics the contract is stated over,
  -- and the decidability instances, which compare with the target-independent reference
  (["BinOp.eval87", "UnOp.eval87", "fmaOp", "storeOp", "toIntAnnexFOp", "toUIntAnnexFOp",
    "instDecidableBinPermitted", "instDecidableUnPermitted", "instDecidableFmaPermitted",
    "instDecidableToFloatPermitted", "instDecidableToDoublePermitted",
    "instDecidableOfFloatPermitted", "instDecidableOfDoublePermitted",
    "instDecidableToIntAnnexFPermitted"].map ld)

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- `n` is under an entry namespace: `X86Float.X87` without its `Fast` and
`Ref` implementation namespaces, `X86Float.C.LongDouble`, or defined in
`X86Float/Consumer/X87.lean`. -/
def inScope (env : Environment) (n : Name) : Bool :=
  ((`X86Float.X87).isPrefixOf n && !(`X86Float.X87.Fast).isPrefixOf n &&
    !(`X86Float.X87.Ref).isPrefixOf n) ||
  (`X86Float.C.LongDouble).isPrefixOf n || moduleOf env n == `X86Float.Consumer.X87

/-- The entry points: every public, non-internal `def` or `opaque` in scope
with compiled code or a `@[csimp]` hook, less `specOnly`. -/
def entryPoints (env : Environment) (extra : List Name := []) : Array Name := Id.run do
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut es : Array Name := #[]
  for (n, ci) in env.constants.toList do
    unless inScope env n || extra.contains n do continue
    unless ci matches .defnInfo _ || ci matches .opaqueInfo _ do continue
    if n.isInternal || isPrivateName n || specOnly.contains n then continue
    unless (IR.findEnvDecl env n).isSome || csimp.contains n do continue
    es := es.push n
  return es.qsort (·.toString < ·.toString)

/-- A type former: its type, under the binders, is a sort (erased by the
compiler, so no code to route). -/
def isTypeFormer : Expr → Bool
  | .forallE _ _ b _ => isTypeFormer b
  | .sort _ => true
  | _ => false

/-- The `noncomputable` definitions in scope without a hook, by design (exact
names): none. -/
def noCode : List Name := []

/-- `T.ctorIdx` of an inductive `T` (compiled inline). -/
def isInductiveAux (env : Environment) : Name → Bool
  | .str p "ctorIdx" => (env.find? p).any (· matches .inductInfo _)
  | _ => false

/-- The public definitions and opaques in scope that are neither entry
points nor type formers: no compiled code and no `@[csimp]` hook (the
`noncomputable` definitions without a hook). -/
def noCodeDecls (env : Environment) : Array Name := Id.run do
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut es : Array Name := #[]
  for (n, ci) in env.constants.toList do
    unless inScope env n do continue
    unless ci matches .defnInfo _ || ci matches .opaqueInfo _ do continue
    if n.isInternal || isPrivateName n || specOnly.contains n then continue
    if (IR.findEnvDecl env n).isSome || csimp.contains n || isTypeFormer ci.type then continue
    if isAuxRecursor env n || isNoConfusion env n || Meta.isMatcherCore env n ||
      env.isProjectionFn n || isInductiveAux env n then continue
    es := es.push n
  return es.qsort (·.toString < ·.toString)

/-- The name of the probe definition of entry point `e`. -/
def probeDefName (e : Name) : String := s!"p_{"_".intercalate (e.components.map toString)}"

/-- The probe modules and the one module each imports. -/
def probes : List (Name × Name) :=
  [(`X87ProbeFull, `X86Float), (`X87ProbeSpec, `X86Float.X87.Spec),
   (`X87ProbeArith, `X86Float.X87.Arith), (`X87ProbeEnv, `X86Float.X87.Env),
   (`X87ProbeLongDouble, `X86Float.C.LongDouble),
   (`X87ProbePermitted, `X86Float.C.LongDouble.Permitted),
   (`X87ProbeConsumer, `X86Float.Consumer.X87), (`X87ProbePolicy, `X86Float.X87.Policy),
   (`X87ProbeLiteral, `X86Float.X87.Literal), (`X87ProbePrint, `X86Float.X87.Print),
   (`X87ProbeTheory, `X86Float.X87.Theory), (`X87ProbeTheoryArith, `X86Float.X87.TheoryArith),
   (`X87ProbePC, `X86Float.X87.PC), (`X87ProbeExec, `X86Float.X87.Exec),
   (`X87ProbeTheoryExec, `X86Float.X87.TheoryExec)]

def probeModule (p : Name) : Name := `X86FloatTest ++ p

/-- The modules that hold definitions without their hooks: the definitions
of `X87/Spec/Basic.lean` and `X87/Arith/Basic.lean`, and the reference and
fast implementation modules below the hook modules.  Every other module of
the library that imports an entry point's module also imports its hook. -/
def defsModules : List Name :=
  [`X86Float.X87.Spec.Basic, `X86Float.X87.Arith.Basic, `X86Float.X87.Ref,
   `X86Float.X87.FastBasic, `X86Float.X87.FastRound, `X86Float.X87.FastConv, `X86Float.X87.FastOfInt,
   `X86Float.X87.FastStore, `X86Float.X87.FastInt, `X86Float.X87.FastAdd, `X86Float.X87.FastMul,
   `X86Float.X87.FastDiv, `X86Float.X87.FastSqrt, `X86Float.X87.FastArith, `X86Float.X87.FastFma,
   `X86Float.X87.FastCmp, `X86Float.X87.CsimpArith, `X86Float.X87.PC.Basic, `X86Float.X87.Exec.Basic,
   `X86Float.X87.FastPCRound, `X86Float.X87.FastPC, `X86Float.X87.FastPCSqrt, `X86Float.X87.FastExec,
   `X86Float.X87.CsimpPC, `X86Float.X87.CsimpExec]

/-- The modules imported by `m`, transitively, with `m`. -/
def importClosure (env : Environment) (m : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [m]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdx? n | continue
    for imp in env.header.moduleData[i.toNat]!.imports do todo := imp.module :: todo
  return seen

/-! ## Routes -/

/-- The exact first `@[csimp]` target of each hooked entry point. -/
def hooked : List (Name × Name) :=
  (["add", "arith", "arithInt", "arithM32", "arithM64", "arithReg", "cmpPred", "cmpPredWith",
    "compare", "div", "fcom", "fcomM32", "fcomM64", "fcomi", "fma", "fsqrt", "ftst", "fucom",
    "fucomi", "mul", "sqrt", "sub", "cls", "fabs", "fchs", "fild", "fist", "fisttp", "fld32",
    "fld64", "fst32", "fst64", "fxam", "fxamClass", "ofInt", "ofInt128With", "ofInt64", "ofUInt128With",
    "ofUInt64", "toInt128?", "toInt16?", "toInt32?", "toInt64?", "toUInt128?", "toUInt16?",
    "toUInt32?", "toUInt64?", "addBitsPC", "subBitsPC", "mulBitsPC", "divBitsPC", "sqrtBitsPC",
    "addPC", "subPC", "mulPC", "divPC", "sqrtPC", "arithPC", "arithRegPC", "arithM32PC",
    "arithM64PC", "arithIntPC", "fsqrtPC", "execArith", "execArithReg", "execArithM32",
    "execArithM64", "execArithInt", "execFst32", "execFst64", "storeTiny"].map fun o => (x o, k o)) ++
  (["add", "sub", "mul", "div", "sqrt", "fma", "toFloat", "toDouble", "toInt32AnnexF",
    "toInt64AnnexF", "toUInt32AnnexF", "toUInt64AnnexF", "fmin", "fmax"].map fun o =>
    (ld o, ld (o ++ "Fast")))

def arithFb : List Name := [k "rndSlow", k "arithRef"]
def sqrtFb : List Name := [k "sqrtRef"]
def fmaFb : List Name := [k "rndSlow", k "fmaSlow"]
def cmpFb : List Name := [x "compare"]
def m32Fb : List Name := [x "mem32"]
def m64Fb : List Name := [x "mem64"]
def intFb : List Name := [x "memInt", x "Ref.ofInt"]
def arithK : List Name := [k "addW", k "mulW", k "divW"]
def pcFb : List Name := arithFb ++ [k "rndSlowP", k "arithRefP"]
def pcK : List Name := arithK ++ [k "addWP", k "mulWP", k "divWP"]
def pcSqrtFb : List Name := sqrtFb ++ [k "sqrtRefP"]
def execFb : List Name := pcFb ++ [k "tinySlow", k "tinyRef", k "rebiasRef"]
def storeFb : List Name := [k "tinySlow", k "storeTinyRef"]

/-- Each entry point with a kernel or a fallback: the kernels its compiled
code must reach and the fallbacks it may reach.  Any other entry point must
reach no rational node at all. -/
def routes : List (Name × List Name × List Name) :=
  ([("add", [k "addW"]), ("sub", [k "addW"]), ("mul", [k "mulW"]), ("div", [k "divW"]),
    ("arith", arithK), ("arithReg", arithK), ("arithEnv", arithK), ("arithRegEnv", arithK)].map
    fun (o, ks) => (x o, ks, arithFb)) ++
  ([("arithM32", m32Fb), ("arithM64", m64Fb), ("arithInt", intFb), ("arithM32Env", m32Fb),
    ("arithM64Env", m64Fb), ("arithIntEnv", intFb)].map fun (o, fb) => (x o, arithK, arithFb ++ fb)) ++
  (["sqrt", "fsqrt", "fsqrtEnv"].map fun o => (x o, [k "sqrtW"], sqrtFb)) ++
  (["fma", "fmaEnv"].map fun o => (x o, [k "fmaW"], fmaFb)) ++
  (["compare", "fcom", "fucom", "fcomi", "fucomi", "cmpPredWith", "cmpPred", "fcomEnv", "fucomEnv",
    "fcomiEnv", "fucomiEnv"].map fun o => (x o, [k "cmpW"], cmpFb)) ++
  ([("fcomM32", m32Fb), ("fcomM64", m64Fb), ("fcomM32Env", m32Fb), ("fcomM64Env", m64Fb)].map
    fun (o, fb) => (x o, [k "cmpW"], cmpFb ++ [x (o.replace "Env" "")] ++ fb)) ++
  (["fild", "ofInt", "fildEnv"].map fun o => (x o, [k "ofIntBig"], [k "rndSlow", x "Ref.ofInt"])) ++
  (["ofInt128With", "ofUInt128With"].map fun o => (x o, [k "ofIntBig"], [k "rndSlow"])) ++
  ([("fist", [x "Ref.fist"]), ("fisttp", [x "Ref.fist"]), ("fistEnv", [x "Ref.fist"]),
    ("fisttpEnv", [x "Ref.fist"])].map fun (o, fb) => (x o, [], fb)) ++
  ([("add", [k "addW"], arithFb), ("sub", [k "addW"], arithFb), ("mul", [k "mulW"], arithFb),
    ("div", [k "divW"], arithFb), ("sqrt", [k "sqrtW"], sqrtFb), ("fma", [k "fmaW"], fmaFb),
    ("addFast", [k "addW"], arithFb), ("subFast", [k "addW"], arithFb),
    ("mulFast", [k "mulW"], arithFb), ("divFast", [k "divW"], arithFb),
    ("sqrtFast", [k "sqrtW"], sqrtFb), ("fmaFast", [k "fmaW"], fmaFb),
    ("ofInt128", [k "ofIntBig"], [k "rndSlow"]), ("ofUInt128", [k "ofIntBig"], [k "rndSlow"]),
    ("toUInt32AnnexF", [ld "toUIntAnnexFFin"], []), ("toUInt64AnnexF", [ld "toUIntAnnexFFin"], []),
    ("fmin", [`IEEEFloat.Fast.cmpKeyB], []), ("fmax", [`IEEEFloat.Fast.cmpKeyB], []),
    ("ofUInt64", [k "addW"], arithFb ++ m32Fb)] ++
   (["eq", "ne", "lt", "le", "gt", "ge"].map fun o => (o, [k "cmpW"], cmpFb))).map
    (fun (o, ks, fb) => (ld o, ks, fb)) ++
  -- precision control (`X87/PC/Basic.lean`) and the full control word (`X87/Exec/Basic.lean`)
  ([("addPC", [k "addW", k "addWP"]), ("subPC", [k "addW", k "addWP"]),
    ("mulPC", [k "mulW", k "mulWP"]), ("divPC", [k "divW", k "divWP"]),
    ("addBitsPC", [k "addW", k "addWP"]), ("subBitsPC", [k "addW", k "addWP"]),
    ("mulBitsPC", [k "mulW", k "mulWP"]), ("divBitsPC", [k "divW", k "divWP"]),
    ("arithPC", pcK), ("arithRegPC", pcK)].map fun (o, ks) => (x o, ks, pcFb)) ++
  ([("arithM32PC", m32Fb), ("arithM64PC", m64Fb), ("arithIntPC", intFb)].map fun (o, fb) =>
    (x o, pcK, pcFb ++ fb)) ++
  (["sqrtPC", "fsqrtPC", "sqrtBitsPC", "execFsqrt"].map fun o =>
    (x o, [k "sqrtW", k "sqrtWP"], pcSqrtFb)) ++
  (["execArith", "execArithReg"].map fun o => (x o, pcK, execFb)) ++
  ([("execArithM32", m32Fb), ("execArithM64", m64Fb), ("execArithInt", intFb)].map fun (o, fb) =>
    (x o, pcK, execFb ++ fb)) ++
  (["execFst32", "execFst64", "storeTiny"].map fun o => (x o, [], storeFb)) ++
  [(x "execFist", [], [x "Ref.fist"]), (x "execFisttp", [], [x "Ref.fist"]),
   (x "execFild", [k "ofIntBig"], [k "rndSlow", x "Ref.ofInt"])] ++
  (["execFcom", "execFucom", "execFcomi", "execFucomi"].map fun o => (x o, [k "cmpW"], cmpFb)) ++
  ([("execFcomM32", "fcomM32", m32Fb), ("execFcomM64", "fcomM64", m64Fb)].map
    fun (o, f, fb) => (x o, [k "cmpW"], cmpFb ++ [x f] ++ fb)) ++
  [(cn "u64ToF80With", [k "addW"], arithFb ++ m32Fb),
   (cn "f80ToU64Seq", [k "addW", k "cmpW"], arithFb ++ cmpFb),
   (cn "f80ToU64With", [k "addW", k "cmpW"], arithFb ++ cmpFb),
   (cn "fistTruncEnv", [], [x "Ref.fist"])]

def routeOf (e : Name) : List Name × List Name :=
  match routes.find? (·.1 == e) with
  | some (_, ks, fb) => (ks, fb)
  | none => ([], [])

/-- Each kernel and its allowed fallbacks, walked on its own. -/
def kernels : List (Name × List Name) :=
  [(k "addW", [k "rndSlow"]), (k "mulW", [k "rndSlow"]), (k "divW", [k "rndSlow"]),
   (k "sqrtW", []), (k "fmaW", [k "rndSlow"]), (k "cmpW", []), (k "ofIntBig", [k "rndSlow"]),
   (k "addWP", [k "rndSlowP"]), (k "mulWP", [k "rndSlowP"]), (k "divWP", [k "rndSlowP"]),
   (k "sqrtWP", [])]

/-- The memory forms and the memory operand that `slowO` forces only for a
supported register. -/
def lazyMem : List (Name × Name) :=
  [(k "arithM32", x "mem32"), (k "arithM64", x "mem64"), (k "arithInt", x "memInt")]

/-! ## Rational nodes -/

/-- The specification functions of `X87/Spec/Basic.lean` and
`X87/Arith/Basic.lean` that compute values (not the bit-level helpers
`ofCanon`, `reg`, `markDE`, `unsupportedResult`, `cmpOutcome`), and the
spec-only definitions. -/
def specFns : List Name :=
  ["fld32", "fld64", "fst32", "fst64", "ofInt", "fild", "fist", "fisttp", "add", "sub", "mul",
   "div", "sqrt", "fma", "arith", "arithReg", "arithM32", "arithM64", "arithInt", "fsqrt",
   "compare", "fcom", "fcomM32", "fcomM64", "fucom", "ftst", "fcomi", "fucomi", "cmpPredWith",
   "cmpPred", "addBitsPC", "subBitsPC", "mulBitsPC", "divBitsPC", "sqrtBitsPC", "addPC", "subPC",
   "mulPC", "divPC", "sqrtPC", "arithPC", "arithRegPC", "arithM32PC", "arithM64PC", "arithIntPC",
   "fsqrtPC", "execArith", "execArithReg", "execArithM32", "execArithM64", "execArithInt",
   "execFst32", "execFst64", "storeTiny"].map x ++ specOnly ++ [`X86Float.C.toUIntAnnexF, `IEEEFloat.C.fmin, `IEEEFloat.C.fmax]

/-- `n` is a specification function or one of its compiled auxiliaries. -/
def specOf : Name → Bool
  | .anonymous => false
  | n@(.str p _) => specFns.contains n || specOf p
  | n@(.num p _) => specFns.contains n || specOf p

/-- Integer code under the rational prefixes, walked like any other
declaration (with its compiled auxiliaries). -/
def integerDecls : List Name :=
  [x "Ref.fxamOf", `IEEEFloat.Ref.cmp, `IEEEFloat.Ref.sint]

/-- `n` is one of `ns` or a compiled auxiliary of one. -/
def under (ns : List Name) : Name → Bool
  | .anonymous => false
  | n@(.str p _) => ns.contains n || under ns p
  | n@(.num p _) => ns.contains n || under ns p

/-- A compiled closed term (`_closed_N`) is a value, not a function: it is
walked, and its code is checked, whatever its name. -/
def isClosed : Name → Bool
  | .str _ s => s.startsWith "_closed"
  | _ => false

/-- The x86 specification definitions in `X86Float.SSE`, rational like the
rest of the specification.  The other `SSE` definitions (`rflags`,
`cmpDenormal`, `cvttLo`/`cvttHi`) are integer helpers and are walked. -/
def sseSpecFns : List Name :=
  [`X86Float.SSE.min, `X86Float.SSE.max, `X86Float.SSE.fmadd132, `X86Float.SSE.fmadd213,
   `X86Float.SSE.fmadd231, `X86Float.SSE.scaleB]

def isRational (n : Name) : Bool :=
  !isClosed n && !under integerDecls n &&
    (specOf n || under sseSpecFns n || (`Rat).isPrefixOf n || (`IEEEFloat.Spec).isPrefixOf n ||
    (`IEEEFloat.Ref).isPrefixOf n || (`X86Float.X87.Ref).isPrefixOf n)

/-! ## The walk -/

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

/-- The walk reached `t` (or its compiled `_redArg`/`_boxed` forms), as a
walked callee, a fallback or a rational node. -/
def calls? (w : Walk) (t : Name) : Bool :=
  [t, t ++ `_redArg, t ++ `_boxed].any fun t =>
    w.seen.contains t || w.fallbacks.contains t || w.rational.any (·.1 == t)

/-- A compiled constant: a closed term or a boxed constant, under any name. -/
def isAuxConst (n : Name) : Bool :=
  n.components.any fun c => match c with
    | .str _ s => s.startsWith "_closed" || s.startsWith "_boxed_const"
    | _ => false

/-- The compiled code of `t` was inlined into the walked code: `t` has
compiled code, and the walk reached every declaration it calls (other than
its compiled constants, which the caller has under its own names). -/
def inlinedIn (env : Environment) (w : Walk) (t : Name) : Bool :=
  match IR.findEnvDecl env t with
  | none => false
  | some d =>
    (IR.collectUsedDecls env [d]).toList.all fun c => isAuxConst c || c == t || calls? w c

def reaches (w : Walk) (kern : Name) : Bool :=
  w.seen.contains kern || w.seen.contains (kern ++ `_redArg)

/-- Report a walk's violations and missing kernels; the number of problems. -/
def report (what : Name) (w : Walk) (kerns : List Name) : IO Nat := do
  let mut bad := 0
  for (r, path) in w.rational do
    bad := bad + 1
    IO.println s!"{what} reaches {r} outside its fallbacks: {(r :: path).reverse}"
  for kern in kerns do
    if !reaches w kern then
      bad := bad + 1; IO.println s!"compiled {what} does not reach the kernel {kern}"
  return bad

/-! ## Probe generation -/

def probeSource (env : Environment) (p imp : Name) (es : Array Name) : String := Id.run do
  let mut s := s!"/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import {imp}

/-!
# Compiled callers of the x87 entry points under `import {imp}`

A downstream `module` that imports only `{imp}` and calls every x87 entry
point it provides, one definition per entry point.  Written by
`lake env lean --run tests/lean/X86FloatTest/X87ArithCsimpCheck.lean --gen`;
`X87ArithCsimpCheck.lean` walks the compiled code of each definition.  Test
code only.
-/

public section

namespace X86FloatTest.{p}

"
  let cl := importClosure env imp
  for e in es do
    if cl.contains (moduleOf env e) then
      s := s ++ s!"def «{probeDefName e}» := @{e}\n"
  return s ++ s!"\nend X86FloatTest.{p}\n"

/-! ## The check -/

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  if args.head? == some "--nocode" then
    let env ← importModules #[{ module := `X86Float }] {} (loadExts := true) (level := .private)
    for n in noCodeDecls env do IO.println s!"{n} {moduleOf env n}"
    return 0
  if args.head? == some "--gen" then
    let env ← importModules (probes.toArray.map ({ module := ·.2 })) {} (loadExts := true)
      (level := .private)
    let es := entryPoints env
    for (p, imp) in probes do
      IO.FS.writeFile s!"tests/lean/X86FloatTest/{p}.lean" (probeSource env p imp es)
    IO.println s!"wrote {probes.length} probe modules for {es.size} entry points"
    return 0
  -- `--probe M` adds a probe module (the bite tests)
  let extraProbes := match args with
    | ["--probe", m] => [m.toName]
    | _ => []
  let env ← importModules ((`X86Float :: (probes.map (probeModule ·.1)) ++ extraProbes).toArray.map
    ({ module := · })) {} (loadExts := true) (level := .private)
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut bad := 0
  -- the classifier itself: the SSE specification is rational, its integer helpers are not
  for (n, r) in [(`X86Float.SSE.min, true), (`X86Float.SSE.fmadd231._redArg, true),
      (`X86Float.SSE.scaleB, true), (`IEEEFloat.Spec.add, true), (`X86Float.SSE.rflags, false),
      (`X86Float.SSE.cmpDenormal, false), (`X86Float.intIndefinite, false)] do
    if isRational n != r then
      bad := bad + 1; IO.println s!"classifier: {n} rational = {!r}"
  let es := entryPoints env
  -- every other public definition or opaque in scope is erased (a type
  -- former, a recursor, a matcher, a projection) or listed in `noCode`
  let nc := noCodeDecls env
  for n in nc do
    if !noCode.contains n then
      bad := bad + 1
      IO.println s!"{n} has no compiled code and no @[csimp] hook (hook it, or list it in `noCode`)"
  for n in noCode do
    if !nc.contains n then bad := bad + 1; IO.println s!"{n}: listed in `noCode` but not such a declaration (stale entry)"
  -- the exact first hook target of each hooked entry under `import X86Float`
  for (c, t) in hooked do
    match csimp.find? c with
    | some e =>
      if e.toDeclName != t then
        bad := bad + 1; IO.println s!"{c}: hook target {e.toDeclName}, expected {t}"
    | none => bad := bad + 1; IO.println s!"{c}: no @[csimp] hook"
  for e in es do
    if csimp.contains e && !hooked.any (·.1 == e) then
      bad := bad + 1; IO.println s!"{e}: hooked entry point missing from `hooked`"
  for (e, _) in routes do
    if !es.contains e then
      bad := bad + 1; IO.println s!"{e}: routed name is not an entry point (stale entry)"
  -- every library module that imports an entry point's module imports its hook
  let mods := env.header.moduleNames.filter fun m =>
    (`X86Float).isPrefixOf m && !defsModules.contains m
  for m in mods do
    let cl := importClosure env m
    for e in es do
      let some h := csimp.find? e | continue
      if cl.contains (moduleOf env e) && !cl.contains (moduleOf env h.thmName) then
        bad := bad + 1
        IO.println s!"{m} imports {e} without its hook {h.thmName} (module {moduleOf env h.thmName})"
  -- the probes' compiled callers
  -- each generated probe definition by its name
  let probeOf : Std.HashMap String Name :=
    es.foldl (fun m e => m.insert (probeDefName e) e) {}
  let mut integerSeen : NameSet := {}
  let mut reached : Std.HashMap Name NameSet := {}
  let mut calls := 0
  let allProbes := probes.map (probeModule ·.1) ++ extraProbes
  for pm in allProbes do
    let closure := importClosure env pm
    let mut called : NameSet := {}
    for (n, ci) in env.constants.toList do
      unless moduleOf env n == pm do continue
      let .defnInfo d := ci | continue
      if n.isInternal then continue
      -- the designated entry point of a generated probe, by its name; in a
      -- hand-written probe module (`--probe`), the first entry point used
      let some e := (probeOf.get? n.getString!).orElse fun _ =>
          if probes.any (probeModule ·.1 == pm) then none
          else (d.value.getUsedConstants.filter es.contains)[0]? | continue
      called := called.insert e
      if (IR.findEnvDecl env n).isNone then
        bad := bad + 1; IO.println s!"{n} has no compiled code"; continue
      calls := calls + 1
      let (kerns, allowed) := routeOf e
      let w := walk env n allowed
      -- a generated probe is `@e` itself, and its compiled code calls `e`
      -- or `e`'s hook target, or (inlined) everything the compiled target calls
      if probeOf.contains n.getString! && !(d.value matches .const _ _ && d.value.constName! == e) then
        bad := bad + 1; IO.println s!"{n}: the probe is not the entry point {e} itself"
      let targets := e :: (match csimp.find? e with | some h => [h.toDeclName] | none => [])
      unless targets.any (fun t => calls? w t || inlinedIn env w t) do
        bad := bad + 1
        IO.println s!"{n}: the compiled code does not call {e}{if targets.length > 1 then s!" or its hook target {targets[1]!}" else ""}"
      reached := reached.insert e (w.fallbacks.foldl (·.insert ·) (reached.getD e {}))
      integerSeen := integerDecls.foldl (fun a i => if w.seen.contains i then a.insert i else a) integerSeen
      bad := bad + (← report n w kerns)
    for e in es do
      if closure.contains (moduleOf env e) && !called.contains e then
        bad := bad + 1
        IO.println s!"{pm} does not call the entry point {e} (regenerate the probes with --gen)"
  -- every listed fallback is reached
  for (e, _, fb) in routes do
    for f in fb do
      if !(reached.getD e {}).contains f then
        bad := bad + 1; IO.println s!"{e}: listed fallback {f} is not reached (stale entry)"
  for n in integerDecls do
    if !integerSeen.contains n then
      bad := bad + 1; IO.println s!"integer declaration {n} is not reached (stale entry)"
  for (kern, allowed) in kernels do
    if (IR.findEnvDecl env kern).isNone then
      bad := bad + 1; IO.println s!"kernel {kern} has no IR declaration"; continue
    let w := walk env kern allowed
    bad := bad + (← report kern w [])
    for f in allowed do
      if !w.fallbacks.contains f then
        bad := bad + 1; IO.println s!"{kern}: listed fallback {f} is not reached (stale entry)"
  -- the memory forms read the memory operand only for a supported register:
  -- their compiled code passes it to `slowO` as a closure and never calls it
  for (f, m) in lazyMem do
    let some d := IR.findEnvDecl env f | bad := bad + 1; IO.println s!"{f} has no IR declaration"
    if (IR.collectUsedDecls env [d]).contains m then
      bad := bad + 1; IO.println s!"{f} calls {m} itself, before `slowO` checks the register"
  IO.println s!"x87: {es.size} entry points, {calls} compiled probe calls under \
    {allProbes.length} imports, {nc.size} declarations without code, {mods.size} modules with \
    their hooks and {kernels.length} kernels walked, rational code only through the listed \
    fallbacks: {bad} problems"
  return if bad == 0 then 0 else 1
