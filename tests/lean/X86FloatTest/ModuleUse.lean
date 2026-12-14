/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float
meta import X86Float

/-!
# Downstream use from a `module`

A consumer whose files are `module`s (Kraken's are) can only import modules:
it is the `module` header that makes Lean reject an import of a non-module
file (Lake's `requiresModuleSystem` setting is only a warning setting).
This file is itself a `module` importing `X86Float`, and checks what such a
consumer relies on:

* definitions are exposed (`@[expose]`), so `rfl` and `unfold` see through
  the API to the specification;
* `decide +kernel` evaluates the API on concrete bit patterns (no
  `native_decide`); plain `decide` and `rfl` reduce some cases
  (classification, NaN results such as `∞ − ∞`) but usually get stuck in
  the rational arithmetic of finite results, with or without the module
  system;
* `#guard` runs the compiled API at elaboration time, which needs
  `meta import X86Float` as well (the module system's rule for evaluating
  code at elaboration time); ordinary runtime code is checked by
  `X86FloatTest.ModuleRuntime` and `X86FloatTest.RuntimeCheck`;
* the helper lemmas (`F64.addEnv_default`, `F64.cvtt32_of_toInt32?`, …)
  apply;
* pre-split equation lemmas that Lean generated on first use still
  elaborate (`X86Float.round.eq_def`, `X86Float.Bits.cls.eq_1`, …; all of
  them are checked by `X86FloatTest/NameCheck.lean`), and `unfold` of a
  moved definition still unfolds every occurrence.

It is compiled as part of `lake build unittests` (imported by
`X86FloatTest.Main`).
-/

open X86Float

namespace X86FloatTest.ModuleUse

/-! ## Definitions unfold -/

example (a b : BitVec 64) : F64.add a b = (F64.addWith .nearestEven a b).1 := rfl
example (a b : BitVec 64) : F64.addWith .nearestEven a b = Spec.add Format.binary64 .nearestEven a b := by
  unfold F64.addWith; rfl
example (a b : BitVec 32) : C.Single.add a b = F32.add a b := rfl
example : Env.default.mode = .nearestEven := rfl

/-! ## Kernel evaluation on concrete bit patterns -/

-- 1 + 1 = 2
example : F64.add 0x3FF0000000000000#64 0x3FF0000000000000#64 = 0x4000000000000000#64 := by
  decide +kernel
-- 1.5 * 1.5 = 2.25
example : F64.mul 0x3FF8000000000000#64 0x3FF8000000000000#64 = 0x4002000000000000#64 := by
  decide +kernel
-- 1 / 3 in binary32, rounded to nearest even
example : F32.div 0x3F800000#32 0x40400000#32 = 0x3EAAAAAB#32 := by decide +kernel
-- with its flags: precision only
example : F32.divWith .nearestEven 0x3F800000#32 0x40400000#32 =
    (0x3EAAAAAB#32, { precision := true }) := by decide +kernel
-- sqrt 4 = 2
example : F32.sqrt 0x40800000#32 = 0x40000000#32 := by decide +kernel
-- fma 1 1 1 = 2
example : F64.fma 0x3FF0000000000000#64 0x3FF0000000000000#64 0x3FF0000000000000#64 =
    0x4000000000000000#64 := by decide +kernel
-- 0.1 + 0.2 = 0.30000000000000004
example : F64.add 0x3FB999999999999A#64 0x3FC999999999999A#64 = 0x3FD3333333333334#64 := by
  decide +kernel
-- (int32_t) 3.5 = 3
example : F64.cvtt32 0x400C000000000000#64 = 3#32 := by decide +kernel
-- the default NaN of an invalid operation: inf - inf
example : F64.sub 0x7FF0000000000000#64 0x7FF0000000000000#64 = 0xFFF8000000000000#64 := by
  decide +kernel
-- in the environment: the default environment, and with precision unmasked (MXCSR `0x0F80`) a
-- fault
example : F64.addEnv Env.default 0x3FF0000000000000#64 0x3FF0000000000000#64 =
    .ok 0x4000000000000000#64 {} := by decide +kernel
example : F32.divEnv (Env.ofMXCSR 0x0F80) 0x3F800000#32 0x40400000#32 =
    .fault { precision := true } := by decide +kernel
-- plain `decide` and `rfl` reduce classification and NaN results
example : F64.isNaN 0x7FF8000000000000#64 = true := by decide
example : F32.isInf 0xFF800000#32 = true := by decide
example : F64.sub 0x7FF0000000000000#64 0x7FF0000000000000#64 = 0xFFF8000000000000#64 := by decide
example : F64.sub 0x7FF0000000000000#64 0x7FF0000000000000#64 = 0xFFF8000000000000#64 := by rfl

/-! ## Compiled evaluation -/

#guard F64.add 0x3FF0000000000000#64 0x3FF0000000000000#64 == 0x4000000000000000#64
#guard F32.sqrt 0x40800000#32 == 0x40000000#32
#guard F64.addEnv Env.default 0x3FF0000000000000#64 0x3FF0000000000000#64 ==
  .ok 0x4000000000000000#64 {}

/-! ## The helper lemmas -/

example (a b : BitVec 64) : (F64.addEnv Env.default a b).result? = some (F64.add a b) := by
  simp [Outcome.result?]
example (a b : BitVec 32) : (F32.mulEnv Env.default a b).result? = some (F32.mul a b) := by
  simp [Outcome.result?]
example {d : BitVec 64} {n : Int32} (h : C.Double.toInt32? d = some n) :
    F64.cvtt32 d = n.toBitVec := C.Double.cvtt32_of_toInt32? h
example {d : BitVec 32} {n : Int64} (h : F32.toInt64? d = some n) :
    F32.cvtt64 d = n.toBitVec := F32.cvtt64_of_toInt64? h

/-! ## Equation lemmas of moved definitions -/

example := @X86Float.round.eq_def
example := @X86Float.Format.width.eq_def
example := @X86Float.Bits.cls.eq_1
example := @X86Float.Bits.cls.eq_def
example := @X86Float.Value.negate.eq_def
example := @X86Float.Spec.neg.eq_def

example {f : Format} (a : Bits f) : Spec.neg f (Spec.neg f a) = a := by
  unfold Spec.neg
  guard_target =ₛ a ^^^ Bits.signMask f ^^^ Bits.signMask f = a
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/- The generated `eq_def` theorems (scripts/gen-aliases.sh) keep the
parameter names of the core `eq_def`, so named arguments work, and its
`dsimp` attributes (here `backward_defeq`). -/
example := X86Float.Bits.bexp.eq_def (f := Format.binary32)
example := X86Float.Fast.roundCore.eq_def (rm := .nearestEven) (neg := false)
example := X86Float.LitConv.tinyMant.eq_def (rm := .up)
set_option backward.defeqAttrib.useBackward true in
example (rm : RoundingMode) (h : X86Float.LitConv.tinyMant rm = 5) : True := by
  dsimp only [X86Float.LitConv.tinyMant.eq_def] at h
  trivial
set_option backward.defeqAttrib.useBackward true in
example (a b : IEEEFloat.ExtRat) (h : X86Float.ExtRat.le a b) : True := by
  dsimp only [X86Float.ExtRat.le.eq_def] at h
  trivial

/-! ## The x86 C lemmas keep their pre-split argument lists -/

example (op : X86Float.C.BinOp) (a b r : Bits Format.binary64) :=
  X86Float.C.BinOp.permitted_iff op a b r
example (op : X86Float.C.UnOp) (a r : Bits Format.binary32) := X86Float.C.UnOp.permitted_iff op a r
example (x y z r : Bits Format.binary64) := X86Float.C.fmaPermitted_iff x y z r
example (a : Bits Format.binary64) (r : Bits Format.binary32) :=
  X86Float.C.convertPermitted_iff Format.binary64 Format.binary32 a r
example (a : Bits Format.binary64) :=
  X86Float.C.convertEval_permitted Format.binary64 Format.binary32 Format.binary32_wf a
example {f : Format} (hf : f.WF) (op : X86Float.C.BinOp) (a b r : Bits f) :=
  haveI : f.IsWF := ⟨hf⟩
  X86Float.C.BinOp.permitted_iff op a b r
-- and as `simp` rules at the concrete formats
example (op : X86Float.C.BinOp) (a b r : Bits Format.binary64)
    (h : if (a.isSNaN || b.isSNaN) then True
      else if op.zeroTie a b then r = a ∨ r = b
      else if (X86Float.C.BinOp.eval Format.binary64 op a b).isNaN then r.isQNaN = true
      else r = X86Float.C.BinOp.eval Format.binary64 op a b) :
    X86Float.C.BinOp.Permitted op a b r := by
  simpa only [X86Float.C.BinOp.permitted_iff] using h
example (op : X86Float.C.UnOp) (a r : Bits Format.binary32)
    (h : X86Float.C.UnOp.Permitted op a r) :
    if a.isSNaN then True
      else if op.isExact then r = X86Float.C.UnOp.eval Format.binary32 op a
      else if (X86Float.C.UnOp.eval Format.binary32 op a).isNaN then r.isQNaN = true
      else r = X86Float.C.UnOp.eval Format.binary32 op a := by
  simpa only [X86Float.C.UnOp.permitted_iff] using h
example (x y z r : Bits Format.binary16)
    (h : X86Float.C.FmaPermitted x y z r) :
    if (x.isSNaN || y.isSNaN || z.isSNaN) then True
      else if (X86Float.C.fmaEval Format.binary16 x y z).isNaN then r.isQNaN = true
      else r = X86Float.C.fmaEval Format.binary16 x y z := by
  simpa only [X86Float.C.fmaPermitted_iff] using h
example (a : Bits Format.binary64) (r : Bits Format.binary32)
    (h : X86Float.C.ConvertPermitted Format.binary64 Format.binary32 a r) :
    if a.isSNaN then True
      else if h : Format.binary64 = Format.binary32 then r = h ▸ a
      else if (X86Float.C.convertEval Format.binary64 Format.binary32 a).isNaN then r.isQNaN = true
      else r = X86Float.C.convertEval Format.binary64 Format.binary32 a := by
  simpa only [X86Float.C.convertPermitted_iff] using h

end X86FloatTest.ModuleUse
