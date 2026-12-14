/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float
meta import AArch64Float

open IEEEFloat

/-!
# The AArch64 C view from a downstream `module`

As `X86FloatTest.ModuleUse` for the x86 view: a `module` importing
`AArch64Float` sees through the C view to the A64 instructions (`rfl`,
`unfold`), evaluates it in the kernel (`decide +kernel`), runs it at
elaboration time (`#guard`, which needs `meta import`), and applies the
permitted-result and consumer theorems.
-/

open IEEEFloat AArch64Float

namespace X86FloatTest.A64CModuleUse

/-! ## Definitions unfold -/

example (a b : BitVec 64) : C.Double.add a b = F64.add a b := rfl
example (a b : BitVec 64) : C.Double.fmin a b = (Spec.fminnm Format.binary64 Env.default a b).1 := rfl
example (a b : BitVec 32) : C.Single.fmax a b = F32.maxnm a b := rfl
example (a : BitVec 64) : C.Double.toInt32AnnexF a = Spec.fcvtzs Format.binary64 Env.default 32 a := by
  unfold C.Double.toInt32AnnexF F64.cvtzs32With; rfl
example (a b : BitVec 64) : C.binEval Env.default Format.binary64 .add a b = C.Double.add a b :=
  C.Double.eval_add a b

/-! ## Kernel evaluation -/

example : C.Double.add 0x3FF0000000000000#64 0x3FF0000000000000#64 = 0x4000000000000000#64 := by
  decide +kernel
example : C.Single.fmin 0x7FC00000#32 0xBF800000#32 = 0xBF800000#32 := by decide +kernel

/-! ## Compiled evaluation at elaboration time -/

#guard C.Double.add 0x3FF0000000000000#64 0x3FF0000000000000#64 == 0x4000000000000000#64
#guard C.Double.fmin 0x3FF0000000000000#64 0x7FF8000000000000#64 == 0x3FF0000000000000#64
#guard C.Double.fmax 0x8000000000000000#64 0#64 == 0#64
#guard C.Double.div 0#64 0#64 == 0x7FF8000000000000#64
#guard C.Double.toInt32AnnexF 0x7FF8000000000000#64 == (0#32, { invalid := true })
#guard C.Double.toUInt64AnnexF 0xBFF0000000000000#64 == (0#64, { invalid := true })
#guard C.Single.ofUInt32 0xFFFFFFFF#32 == 0x4F800000#32
#guard C.Double.lt 0x3FF0000000000000#64 0x4000000000000000#64
#guard !C.Double.eq 0x7FF8000000000000#64 0x7FF8000000000000#64
#guard C.Double.fpclassify 1#64 == .subnormal
#guard decide (C.Double.BinPermitted .fmin 0x3FF0000000000000#64 0x7FF8000000000000#64
  (C.Double.fmin 0x3FF0000000000000#64 0x7FF8000000000000#64))
#guard !decide (C.Double.BinPermitted .fmin 0x3FF0000000000000#64 0x7FF8000000000000#64
  0x7FF8000000000000#64)

/-! ## The theorems apply -/

example (a b : C.Double.T) : C.Double.BinPermitted .fmin a b (C.Double.fmin a b) :=
  (C.Double.a64_permitted a b a).2.2.2.2.1
example (a : C.Single.T) :
    IEEEFloat.C.ToIntPermitted (f := Format.binary32) false 64 a (C.Single.toUInt64AnnexF a).1
      (C.Single.toUInt64AnnexF a).2 :=
  (C.Single.annexF_permitted a a).2.2.2.2
example (n : BitVec 64) :
    C.Double.ofUInt64 n =
      (IEEEFloat.Spec.ofInt IEEEFloat.C.refPolicy Format.binary64 .nearestEven (n.toNat : Int)).1 :=
  Consumer.Double.ofUInt64_eq n
example {a : C.Double.T} {u : UInt64} (h : C.Double.toUInt64? a = some u) :
    (C.Double.toUInt64AnnexF a).1 = u.toBitVec :=
  (Consumer.Double.toUInt64AnnexF_of_toUInt64? h).1

/-! ## Premises per operation -/

-- `fneg`, `fabs`: no FPCR premise
example (env : Env) (a : BitVec 64) :
    (IEEEFloat.C.UnOp.Permitted (f := Format.binary64) .neg) a (C.unEval env Format.binary64 .neg a) :=
  C.fneg_permitted (f := Format.binary64) env a
-- `fminnm`: any rounding mode, no flushing in the format (`FZ` for double)
example (a b : BitVec 64) :
    (IEEEFloat.C.BinOp.Permitted (f := Format.binary64) .fmin) a b
      (C.binEval { rmode := .rp, fz16 := true } Format.binary64 .fmin a b) :=
  C.fminnm_permitted Format.binary64_wf _ (C.noFlush_binary64 rfl) a b
-- `fadd` on double with `FZ16` set: only `FZ` matters
example (a b : BitVec 64) :
    (IEEEFloat.C.BinOp.Permitted (f := Format.binary64) .add) a b
      (C.binEval { fz16 := true } Format.binary64 .add a b) :=
  C.binEval_permitted Format.binary64_wf _ rfl (C.noFlush_binary64 rfl) .add a b
-- `fcvt` double to float with `AHP` set; float to double in any rounding mode
example (a : BitVec 64) :
    IEEEFloat.C.ConvertPermitted Format.binary64 Format.binary32 a
      (C.convertEval { ahp := true } Format.binary64 Format.binary32 a) :=
  C.convertEval_permitted_of_ne_half Format.binary64_wf Format.binary32_wf (by decide) (by decide)
    (by decide) _ rfl rfl a
example (a : BitVec 32) :
    IEEEFloat.C.ConvertPermitted Format.binary32 Format.binary64 a
      (C.convertEval { rmode := .rz, ahp := true } Format.binary32 Format.binary64 a) :=
  C.convertEval_permitted_widen _ rfl a
-- `scvtf` is the reference, flags included, under `FZ` and `UFE`
example (x : BitVec 64) :
    Spec.scvtf Format.binary64 { fz := true, ufe := true } x =
      IEEEFloat.Spec.ofInt IEEEFloat.C.refPolicy Format.binary64 .nearestEven x.toInt :=
  Consumer.scvtf_ref Format.binary64_wf _ x

/-! ## NaN relation -/

example (env : Env) {a b a' b' : BitVec 64}
    (ha : IEEEFloat.C.NaNRel (f := Format.binary64) a a')
    (hb : IEEEFloat.C.NaNRel (f := Format.binary64) b b') :
    IEEEFloat.C.NaNRel (Spec.fadd Format.binary64 env a b).1 (Spec.fadd Format.binary64 env a' b').1 :=
  C.NaNRel.fadd Format.binary64_wf env ha hb

end X86FloatTest.A64CModuleUse
