/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import AArch64Float
import HardwareFloatTest.Gen

/-!
# Comparison with a predicate argument

`cmpPred` (IEEE 754-2019 §5.11) of the x86 `F32`/`F64` API and C view and
of the A64 `F16`/`F32`/`F64` API and C view (`C.Double`, `C.Single`).  Known answers (`#guard`, run
compiled, and `decide +kernel`), and, in `lake -d tests test` (block `cmppred`), the
compiled `cmpPred` and `cmpPredWith` on every pair of the edge-case corpus
and every predicate against `IEEEFloat.CmpPred.spec` (defined from the
specification's `Spec.eq`/`lt`/`le`/`unordered`, which have no `@[csimp]`
hook) and the flags of `IEEEFloat.Spec.compare` (quiet for `unordered` and
`ordered`, which §5.11 defines only in the quiet form).  The same block
checks the named A64 comparisons `F16`/`F32`/`F64.eq`, `lt`, `le`,
`unordered` and their `…With` and `…Env` forms (`checkNamed`: in several
FPCR settings, trap enables included, and two trap implementations, against
`finish` of the specification and against `cmpPredEnv`), and the A64 C
operators `==`, `!=`, `<`, `<=`, `>`, `>=` of `double`, `float` and
`long double` (`checkCOps`); and the predicate algebra (`not`, `swap`,
`isOrdered`, `rel`, `ieeeName`) on compiled code (`checkLaws`).
-/

namespace HardwareFloatTest.CmpPredTest

open IEEEFloat

def preds : List CmpPred :=
  [.eq, .ne, .lt, .le, .gt, .ge, .ult, .ule, .ugt, .uge, .unordered, .ordered]

/-- The predicates that hold, as a string, for display. -/
def holding (g : CmpPred → Bool) : String := toString ((preds.filter g).map reprStr)

/-! ## Known answers -/

-- 1 < 2 (binary64): `ne lt le ult ule ordered`
#guard (preds.filter (X86Float.F64.cmpPred · (.ofBits 0x3FF0000000000000#64) (.ofBits 0x4000000000000000#64))) ==
  [.ne, .lt, .le, .ult, .ule, .ordered]
-- NaN against 1: every ordered predicate false, `ne` and the unordered-or ones true
#guard (preds.filter (X86Float.F64.cmpPred · (.ofBits 0x7FF8000000000000#64) (.ofBits 0x3FF0000000000000#64))) ==
  [.ne, .ult, .ule, .ugt, .uge, .unordered]
#guard (preds.filter (AArch64Float.F64.cmpPred · (.ofBits 0x3FF0000000000000#64) (.ofBits 0x7FF0000000000001#64))) ==
  [.ne, .ult, .ule, .ugt, .uge, .unordered]
-- -0 = +0
#guard (preds.filter (AArch64Float.F32.cmpPred · (.ofBits 0x80000000#32) (.ofBits 0#32))) ==
  [.eq, .le, .ge, .ule, .uge, .ordered]
#guard (preds.filter (X86Float.F32.cmpPred · (.ofBits 0x80000000#32) (.ofBits 0#32))) ==
  [.eq, .le, .ge, .ule, .uge, .ordered]
-- +∞ > max finite (binary16)
#guard (preds.filter (AArch64Float.F16.cmpPred · (.ofBits 0x7C00#16) (.ofBits 0x7BFF#16))) ==
  [.ne, .gt, .ge, .ugt, .uge, .ordered]
-- `!(a >= b)` is `ult`, not `lt`
#guard AArch64Float.C.Double.cmpPred .ult (.ofBits 0x7FF8000000000000#64) (.ofBits 0#64)
#guard !AArch64Float.C.Double.cmpPred .lt (.ofBits 0x7FF8000000000000#64) (.ofBits 0#64)
#guard X86Float.C.Single.cmpPred .ne (.ofBits 0x7FC00000#32) (.ofBits 0x7FC00000#32)
-- flags: quiet `ne` of a quiet NaN raises nothing; signalling `lt` raises invalid
#guard X86Float.F64.cmpPredWith false .ne (.ofBits 0x7FF8000000000000#64) (.ofBits 0#64) == (true, {})
#guard (X86Float.F64.cmpPredWith true .lt (.ofBits 0x7FF8000000000000#64) (.ofBits 0#64)).2.invalid
#guard (AArch64Float.F32.cmpPredWith false .eq (.ofBits 0x7F800001#32) (.ofBits 0#32)).2.invalid
#guard !(AArch64Float.F32.cmpPredWith false .eq (.ofBits 0x7FC00000#32) (.ofBits 0#32)).2.invalid
-- `unordered` and `ordered` are quiet only (compareQuietUnordered, compareQuietOrdered):
-- the signalling choice does not raise invalid for a quiet NaN
#guard X86Float.F64.cmpPredWith true .unordered (.ofBits 0x7FF8000000000000#64) (.ofBits 0#64) == (true, {})
#guard !(AArch64Float.F64.cmpPredWith true .ordered
  (.ofBits 0x7FF8000000000000#64) (.ofBits 0#64)).2.invalid
#guard (AArch64Float.F64.cmpPredWith true .eq
  (.ofBits 0x7FF8000000000000#64) (.ofBits 0#64)).2.invalid
-- the IEEE operation names
#guard CmpPred.ieeeName .lt true == "compareSignalingLess"
#guard CmpPred.ieeeName .ule false == "compareQuietNotGreater"
#guard CmpPred.ieeeName .ult true == "compareSignalingLessUnordered"
#guard CmpPred.ieeeName .unordered true == "compareQuietUnordered"
#guard CmpPred.ieeeName .ordered false == "compareQuietOrdered"
#guard (preds.flatMap fun p => [p.ieeeName false, p.ieeeName true]).eraseDups.length == 22
-- under FZ a subnormal compares equal to zero
#guard (AArch64Float.F32.cmpPredEnv { fz := true } false .eq (.ofBits 1#32) (.ofBits 0#32)).result? == some true
#guard !AArch64Float.F32.cmpPred .eq (.ofBits 1#32) (.ofBits 0#32)

example : X86Float.F64.cmpPred .uge (.ofBits 0x7FF8000000000000#64) (.ofBits 0#64) = true := by decide +kernel
example : AArch64Float.F16.cmpPred .ne (.ofBits 0x3C00#16) (.ofBits 0x3C00#16) = false := by decide +kernel

/-! ## Against the specification, compiled -/

/-- The result and flags of a completed outcome (a trap gives `(false, {})`;
`checkFmt`'s `outcome` check fails it). -/
def okPair : AArch64Float.Outcome Bool → Bool × Flags
  | .ok v fl => (v, fl)
  | .trap _ _ => (false, {})

/-- Every pair of `xs`, every predicate, both flag forms: (checks, failures). -/
def checkFmt {α : Type} (name : String) (f : Format) (P : Policy) (xs : List UInt64)
    (api : CmpPred → α → α → Bool)
    (apiWith : Bool → CmpPred → α → α → Bool × Flags)
    (mk : UInt64 → α) (cast : α → Bits f)
    (outcome : Option (Bool → CmpPred → α → α → AArch64Float.Outcome Bool) := none) :
    IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  for x in xs do
    for y in xs do
      let a := mk x
      let b := mk y
      for p in preds do
        let want := CmpPred.spec P f p (cast a) (cast b)
        for s in [false, true] do
          checked := checked + 1
          -- §5.11 has only quiet `unordered` and `ordered`
          let s' := s && p != .unordered && p != .ordered
          let wantFl := (IEEEFloat.Spec.compare P f s' (cast a) (cast b)).2
          let completed := match outcome with
            | some o => o s p a b == .ok want wantFl
            | none => true
          if api p a b != want || apiWith s p a b != (want, wantFl) || !completed then
            bad := bad + 1
            if bad ≤ 5 then
              IO.println s!"FAIL {name} {reprStr p} signaling={s} {x} {y}: \
                {api p a b} {(apiWith s p a b).1}, expected {want}"
  IO.println s!"  {name}: {checked} checked, {bad} failures"
  return (checked, bad)


/-! ## The named A64 comparisons and the C comparison operators -/

/-- The named comparisons of one A64 format: `eq`, `lt`, `le`, `unordered`
with their `…With` and `…Env` forms, and `cmpPredEnv`. -/
structure A64Named (α : Type) where
  plain : CmpPred → α → α → Bool
  with_ : CmpPred → α → α → Bool × Flags
  env : CmpPred → AArch64Float.Env → α → α → AArch64Float.TrapImpl → AArch64Float.Outcome Bool
  cmpPredEnv : AArch64Float.Env → Bool → CmpPred → α → α → AArch64Float.TrapImpl →
    AArch64Float.Outcome Bool

/-- The predicates of the named A64 comparisons, each with the flags it
takes: `eq` and `unordered` quiet (`fcmp`), `lt` and `le` signalling
(`fcmpe`). -/
def namedPreds : List (CmpPred × Bool) := [(.eq, false), (.lt, true), (.le, true), (.unordered, false)]

/-- The environments of the named-comparison check: FPCR = 0, flushing,
the invalid trap, the input-denormal trap under flushing, default NaN with
round toward zero, and both traps. -/
def namedEnvs : List AArch64Float.Env :=
  [.default, { fz := true, fz16 := true }, { ioe := true }, { fz := true, fz16 := true, ide := true },
   { dn := true, rmode := .rz }, { ioe := true, ide := true, fz := true, fz16 := true }]

/-- Two trap implementations: the default, and the one that differs in
every choice. -/
def namedImpls : List AArch64Float.TrapImpl :=
  [{}, { reportAll := true, writeUntrapped := false, restoreFPSR := false }]

/-- Every pair of `xs` in every environment of `namedEnvs` and trap
implementation of `namedImpls`: the `…Env` form against `finish` of the
specification's predicate (`CmpPred.spec` at `aarch64Policy env`) with the
flags of `IEEEFloat.Spec.compare`, and against `cmpPredEnv` (which runs
`fcmp`/`fcmpe`); in the default environment the plain and `…With` forms
against the specification.  Returns (checks, failures). -/
def checkNamed {α : Type} (name : String) (f : Format) (xs : List UInt64) (o : A64Named α)
    (mk : UInt64 → α) (cast : α → Bits f) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  for env in namedEnvs do
    let P := AArch64Float.aarch64Policy env
    for x in xs do
      for y in xs do
        let a := mk x
        let b := mk y
        for (p, s) in namedPreds do
          let v := CmpPred.spec P f p (cast a) (cast b)
          let fl := (IEEEFloat.Spec.compare P f s (cast a) (cast b)).2
          if env == .default then
            checked := checked + 2
            if o.plain p a b != v || o.with_ p a b != (v, fl) then
              bad := bad + 1
              if bad ≤ 5 then
                IO.println s!"FAIL {name} {reprStr p} {x} {y}: {o.plain p a b} {repr (o.with_ p a b)}, \
                  expected {v} {repr fl}"
          for impl in namedImpls do
            checked := checked + 2
            let want := AArch64Float.finish impl env false (v, fl)
            let got := o.env p env a b impl
            if got != want || o.cmpPredEnv env s p a b impl != want then
              bad := bad + 1
              if bad ≤ 5 then
                IO.println s!"FAIL {name} {reprStr p}Env {repr env} {x} {y}: {repr got}, \
                  expected {repr want}"
  IO.println s!"  {name} eq/lt/le/unordered (+With, Env): {checked} checked, {bad} failures"
  return (checked, bad)

def namedF16 : A64Named F16 where
  plain
    | .eq => AArch64Float.F16.eq | .lt => AArch64Float.F16.lt | .le => AArch64Float.F16.le
    | _ => AArch64Float.F16.unordered
  with_
    | .eq => AArch64Float.F16.eqWith | .lt => AArch64Float.F16.ltWith
    | .le => AArch64Float.F16.leWith | _ => AArch64Float.F16.unorderedWith
  env
    | .eq => fun e a b i => AArch64Float.F16.eqEnv e a b i
    | .lt => fun e a b i => AArch64Float.F16.ltEnv e a b i
    | .le => fun e a b i => AArch64Float.F16.leEnv e a b i
    | _ => fun e a b i => AArch64Float.F16.unorderedEnv e a b i
  cmpPredEnv e s p a b i := AArch64Float.F16.cmpPredEnv e s p a b i

def namedF32 : A64Named F32 where
  plain
    | .eq => AArch64Float.F32.eq | .lt => AArch64Float.F32.lt | .le => AArch64Float.F32.le
    | _ => AArch64Float.F32.unordered
  with_
    | .eq => AArch64Float.F32.eqWith | .lt => AArch64Float.F32.ltWith
    | .le => AArch64Float.F32.leWith | _ => AArch64Float.F32.unorderedWith
  env
    | .eq => fun e a b i => AArch64Float.F32.eqEnv e a b i
    | .lt => fun e a b i => AArch64Float.F32.ltEnv e a b i
    | .le => fun e a b i => AArch64Float.F32.leEnv e a b i
    | _ => fun e a b i => AArch64Float.F32.unorderedEnv e a b i
  cmpPredEnv e s p a b i := AArch64Float.F32.cmpPredEnv e s p a b i

def namedF64 : A64Named F64 where
  plain
    | .eq => AArch64Float.F64.eq | .lt => AArch64Float.F64.lt | .le => AArch64Float.F64.le
    | _ => AArch64Float.F64.unordered
  with_
    | .eq => AArch64Float.F64.eqWith | .lt => AArch64Float.F64.ltWith
    | .le => AArch64Float.F64.leWith | _ => AArch64Float.F64.unorderedWith
  env
    | .eq => fun e a b i => AArch64Float.F64.eqEnv e a b i
    | .lt => fun e a b i => AArch64Float.F64.ltEnv e a b i
    | .le => fun e a b i => AArch64Float.F64.leEnv e a b i
    | _ => fun e a b i => AArch64Float.F64.unorderedEnv e a b i
  cmpPredEnv e s p a b i := AArch64Float.F64.cmpPredEnv e s p a b i

/-- The C comparison operators `==`, `!=`, `<`, `<=`, `>`, `>=` of one C
type, as `(predicate, operator)`. -/
def cOps {α : Type} (eq ne lt le gt ge : α → α → Bool) : List (CmpPred × (α → α → Bool)) :=
  [(.eq, eq), (.ne, ne), (.lt, lt), (.le, le), (.gt, gt), (.ge, ge)]

/-- The C operators of one type on every pair of `xs` against
`CmpPred.spec`.  Returns (checks, failures). -/
def checkCOps {α : Type} (name : String) (f : Format) (P : Policy) (xs : List (BitVec f.width))
    (ops : List (CmpPred × (α → α → Bool))) (mk : BitVec f.width → α) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  for x in xs do
    for y in xs do
      for (p, op) in ops do
        checked := checked + 1
        let want := CmpPred.spec P f p x y
        if op (mk x) (mk y) != want then
          bad := bad + 1
          if bad ≤ 5 then IO.println s!"FAIL {name} {reprStr p} {x.toHex} {y.toHex}: expected {want}"
  IO.println s!"  {name} == != < <= > >=: {checked} checked, {bad} failures"
  return (checked, bad)

/-- binary128 operands: zeros, subnormals, normals around 1, the largest
finite, infinities, quiet and signalling NaNs of both signs. -/
def corpus128 : List (BitVec 128) :=
  [0, 0x80000000000000000000000000000000, 1, 0x80000000000000000000000000000001,
   0x0000FFFFFFFFFFFFFFFFFFFFFFFFFFFF, 0x00010000000000000000000000000000,
   0x3FFF0000000000000000000000000000, 0xBFFF0000000000000000000000000000,
   0x3FFF0000000000000000000000000001, 0x40000000000000000000000000000000,
   0x7FFEFFFFFFFFFFFFFFFFFFFFFFFFFFFF, 0xFFFEFFFFFFFFFFFFFFFFFFFFFFFFFFFF,
   0x7FFF0000000000000000000000000000, 0xFFFF0000000000000000000000000000,
   0x7FFF8000000000000000000000000000, 0xFFFF8000000000000000000000000001,
   0x7FFF0000000000000000000000000001, 0xFFFF0000000000000000000000000002]

/-- The named A64 comparisons and the A64 C comparison operators.  Returns
(checks, failures). -/
def checkA64Named : IO (Nat × Nat) := do
  let c64 := floatCorpus ⟨11, 53⟩
  let c32 := floatCorpus ⟨8, 24⟩
  let c16 := floatCorpus ⟨5, 11⟩
  let P0 := AArch64Float.aarch64Policy .default
  let rs ← [
    checkNamed "a64 F16" Format.binary16 c16 namedF16 (fun x => ⟨x.toUInt16⟩) F16.toBits,
    checkNamed "a64 F32" Format.binary32 c32 namedF32 (fun x => ⟨x.toUInt32⟩) F32.toBits,
    checkNamed "a64 F64" Format.binary64 c64 namedF64 (fun x => ⟨x⟩) F64.toBits,
    checkCOps "a64 C double" Format.binary64 P0 (c64.map (BitVec.ofNat 64 ·.toNat))
      (cOps AArch64Float.C.Double.eq AArch64Float.C.Double.ne AArch64Float.C.Double.lt
        AArch64Float.C.Double.le AArch64Float.C.Double.gt AArch64Float.C.Double.ge) F64.ofBits,
    checkCOps "a64 C float" Format.binary32 P0 (c32.map (BitVec.ofNat 32 ·.toNat))
      (cOps AArch64Float.C.Single.eq AArch64Float.C.Single.ne AArch64Float.C.Single.lt
        AArch64Float.C.Single.le AArch64Float.C.Single.gt AArch64Float.C.Single.ge) F32.ofBits,
    checkCOps "a64 C long double" Format.binary128 AArch64Float.F128.f128Policy corpus128
      (cOps AArch64Float.C.LongDouble.eq AArch64Float.C.LongDouble.ne AArch64Float.C.LongDouble.lt
        AArch64Float.C.LongDouble.le AArch64Float.C.LongDouble.gt AArch64Float.C.LongDouble.ge)
      IEEEFloat.F128.ofBits].mapM id
  return rs.foldl (fun (c, f) (c', f') => (c + c', f + f')) (0, 0)

/-! ## The predicate algebra, compiled

On every pair of the binary16 edge-case corpus, under the x86 and the A64
policies, for every predicate: `p.not` is the negation (`holds_not`),
`p.swap` exchanges the operands (`holds_swap`), `p.holds` of the four-way
`CmpPred.rel` is the predicate (`spec_eq_holds`), and with a NaN operand
exactly the ordered predicates (`isOrdered`) are false; and the §5.11
operation names of `ieeeName`, the `isOrdered` table and the `Inhabited`
instance, as known answers. -/

/-- The §5.11 names: quiet and signalling (`unordered` and `ordered` are quiet only). -/
def ieeeNames : List (CmpPred × String × String) := [
  (.eq, "compareQuietEqual", "compareSignalingEqual"),
  (.ne, "compareQuietNotEqual", "compareSignalingNotEqual"),
  (.lt, "compareQuietLess", "compareSignalingLess"),
  (.le, "compareQuietLessEqual", "compareSignalingLessEqual"),
  (.gt, "compareQuietGreater", "compareSignalingGreater"),
  (.ge, "compareQuietGreaterEqual", "compareSignalingGreaterEqual"),
  (.ult, "compareQuietLessUnordered", "compareSignalingLessUnordered"),
  (.ule, "compareQuietNotGreater", "compareSignalingNotGreater"),
  (.ugt, "compareQuietGreaterUnordered", "compareSignalingGreaterUnordered"),
  (.uge, "compareQuietNotLess", "compareSignalingNotLess"),
  (.unordered, "compareQuietUnordered", "compareQuietUnordered"),
  (.ordered, "compareQuietOrdered", "compareQuietOrdered")]

/-- Returns (checks, failures). -/
def checkLaws : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  let c16 := (floatCorpus ⟨5, 11⟩).map fun x => (BitVec.ofNat 16 x.toNat : Bits Format.binary16)
  for (pn, P) in [("x86", X86Float.x86Policy), ("a64", AArch64Float.aarch64Policy .default)] do
    for a in c16 do
      for b in c16 do
        let r := CmpPred.rel P Format.binary16 a b
        for p in preds do
          let want := CmpPred.spec P Format.binary16 p a b
          checked := checked + 1
          let ok := CmpPred.spec P Format.binary16 p.not a b == !want &&
            CmpPred.spec P Format.binary16 p.swap b a == want &&
            p.holds r == want &&
            (!(Bits.isNaN (f := Format.binary16) a || Bits.isNaN (f := Format.binary16) b) || want == !p.isOrdered)
          if !ok then
            bad := bad + 1
            if bad ≤ 5 then IO.println s!"FAIL laws {pn} {reprStr p} {a.toNat} {b.toNat}"
  for (p, q, s) in ieeeNames do
    checked := checked + 1
    if p.ieeeName false != q || p.ieeeName true != s then
      bad := bad + 1; IO.println s!"FAIL ieeeName {reprStr p}: {p.ieeeName false} {p.ieeeName true}"
  let kats := [preds.filter CmpPred.isOrdered == [.eq, .lt, .le, .gt, .ge, .ordered],
    (default : CmpPred) == .eq,
    preds.map CmpPred.not == [.ne, .eq, .uge, .ugt, .ule, .ult, .ge, .gt, .le, .lt, .ordered, .unordered],
    preds.map CmpPred.swap == [.eq, .ne, .gt, .ge, .lt, .le, .ugt, .uge, .ult, .ule, .unordered, .ordered]]
  checked := checked + kats.length
  let kb := (kats.filter (! ·)).length
  if kb != 0 then IO.println s!"FAIL predicate tables: {kb}"
  bad := bad + kb
  IO.println s!"  predicate algebra: {checked} checked, {bad} failures"
  return (checked, bad)

/-- Returns (checks, failures). -/
def check : IO (Nat × Nat) := do
  IO.println "cmpPred against the specification"
  let c64 := floatCorpus ⟨11, 53⟩
  let c32 := floatCorpus ⟨8, 24⟩
  let c16 := floatCorpus ⟨5, 11⟩
  let ez : AArch64Float.Env := { fz := true, fz16 := true }
  let rs ← [
    checkFmt "x86 F64" Format.binary64 X86Float.x86Policy c64 X86Float.F64.cmpPred
      X86Float.F64.cmpPredWith (fun x => ⟨x⟩) F64.toBits,
    checkFmt "x86 F32" Format.binary32 X86Float.x86Policy c32 X86Float.F32.cmpPred
      X86Float.F32.cmpPredWith (fun x => ⟨x.toUInt32⟩) F32.toBits,
    checkFmt "a64 F64" Format.binary64 (AArch64Float.aarch64Policy .default) c64
      AArch64Float.F64.cmpPred AArch64Float.F64.cmpPredWith (fun x => ⟨x⟩) F64.toBits,
    checkFmt "a64 F32" Format.binary32 (AArch64Float.aarch64Policy .default) c32
      AArch64Float.F32.cmpPred AArch64Float.F32.cmpPredWith (fun x => ⟨x.toUInt32⟩) F32.toBits,
    checkFmt "a64 F16" Format.binary16 (AArch64Float.aarch64Policy .default) c16
      AArch64Float.F16.cmpPred AArch64Float.F16.cmpPredWith (fun x => ⟨x.toUInt16⟩) F16.toBits,
    -- with flushing: `cmpPredEnv` only (`cmpPred` and `cmpPredWith` are the default environment)
    checkFmt "a64 F32 FZ" Format.binary32 (AArch64Float.aarch64Policy ez) c32
      (fun p a b => (okPair (AArch64Float.F32.cmpPredEnv ez false p a b)).1)
      (fun s p a b => okPair (AArch64Float.F32.cmpPredEnv ez s p a b)) (fun x => ⟨x.toUInt32⟩) F32.toBits
      (some fun s p a b => AArch64Float.F32.cmpPredEnv ez s p a b),
    checkFmt "a64 F64 FZ" Format.binary64 (AArch64Float.aarch64Policy ez) c64
      (fun p a b => (okPair (AArch64Float.F64.cmpPredEnv ez false p a b)).1)
      (fun s p a b => okPair (AArch64Float.F64.cmpPredEnv ez s p a b)) (fun x => ⟨x⟩) F64.toBits
      (some fun s p a b => AArch64Float.F64.cmpPredEnv ez s p a b),
    checkFmt "a64 F16 FZ16" Format.binary16 (AArch64Float.aarch64Policy ez) c16
      (fun p a b => (okPair (AArch64Float.F16.cmpPredEnv ez false p a b)).1)
      (fun s p a b => okPair (AArch64Float.F16.cmpPredEnv ez s p a b)) (fun x => ⟨x.toUInt16⟩) F16.toBits
      (some fun s p a b => AArch64Float.F16.cmpPredEnv ez s p a b),
    checkFmt "x86 C double" Format.binary64 X86Float.x86Policy c64 X86Float.C.Double.cmpPred
      X86Float.F64.cmpPredWith (fun x => ⟨x⟩) F64.toBits,
    checkFmt "x86 C float" Format.binary32 X86Float.x86Policy c32 X86Float.C.Single.cmpPred
      X86Float.F32.cmpPredWith (fun x => ⟨x.toUInt32⟩) F32.toBits,
    checkFmt "a64 C float" Format.binary32 (AArch64Float.aarch64Policy .default) c32
      AArch64Float.C.Single.cmpPred AArch64Float.F32.cmpPredWith (fun x => ⟨x.toUInt32⟩) F32.toBits,
    checkA64Named,
    checkLaws].mapM id
  return rs.foldl (fun (c, f) (c', f') => (c + c', f + f')) (0, 0)

end HardwareFloatTest.CmpPredTest
