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
`ordered`, which §5.11 defines only in the quiet form).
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
    checkFmt "a64 F16 FZ16" Format.binary16 (AArch64Float.aarch64Policy ez) c16
      (fun p a b => (okPair (AArch64Float.F16.cmpPredEnv ez false p a b)).1)
      (fun s p a b => okPair (AArch64Float.F16.cmpPredEnv ez s p a b)) (fun x => ⟨x.toUInt16⟩) F16.toBits
      (some fun s p a b => AArch64Float.F16.cmpPredEnv ez s p a b),
    checkFmt "x86 C double" Format.binary64 X86Float.x86Policy c64 X86Float.C.Double.cmpPred
      X86Float.F64.cmpPredWith (fun x => ⟨x⟩) F64.toBits,
    checkFmt "x86 C float" Format.binary32 X86Float.x86Policy c32 X86Float.C.Single.cmpPred
      X86Float.F32.cmpPredWith (fun x => ⟨x.toUInt32⟩) F32.toBits,
    checkFmt "a64 C float" Format.binary32 (AArch64Float.aarch64Policy .default) c32
      AArch64Float.C.Single.cmpPred AArch64Float.F32.cmpPredWith (fun x => ⟨x.toUInt32⟩) F32.toBits].mapM id
  return rs.foldl (fun (c, f) (c', f') => (c + c', f + f')) (0, 0)

end HardwareFloatTest.CmpPredTest
