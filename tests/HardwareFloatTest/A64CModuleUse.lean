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

As `HardwareFloatTest.ModuleUse` for the x86 view: a `module` importing
`AArch64Float` sees through the C view to the A64 instructions (`rfl`,
`unfold`), evaluates it in the kernel (`decide +kernel`), runs it at
elaboration time (`#guard`, which needs `meta import`), and applies the
permitted-result and consumer theorems.
-/

open IEEEFloat AArch64Float

namespace HardwareFloatTest.A64CModuleUse

/-! ## Definitions unfold -/

example (a b : F64) : C.Double.add a b = F64.add a b := rfl
example (a b : F64) :
    (C.Double.fmin a b).toBits = (Spec.fminnm Format.binary64 Env.default a.toBits b.toBits).1 := rfl
example (a b : F32) : C.Single.fmax a b = F32.maxnm a b := rfl
example (a : F64) : (C.Double.toInt32AnnexF a).1.toBitVec =
    (Spec.fcvtzs Format.binary64 Env.default 32 a.toBits).1 := by
  unfold C.Double.toInt32AnnexF F64.cvtzs32With; rfl
example (a b : F64) :
    C.binEval Env.default Format.binary64 .add a.toBits b.toBits = (C.Double.add a b).toBits :=
  C.Double.eval_add a b

/-! ## Kernel evaluation -/

example : C.Double.add (.ofBits 0x3FF0000000000000#64) (.ofBits 0x3FF0000000000000#64) =
    .ofBits 0x4000000000000000#64 := by
  decide +kernel
example : C.Single.fmin (.ofBits 0x7FC00000#32) (.ofBits 0xBF800000#32) = .ofBits 0xBF800000#32 := by
  decide +kernel

/-! ## Compiled evaluation at elaboration time -/

#guard C.Double.add (.ofBits 0x3FF0000000000000#64) (.ofBits 0x3FF0000000000000#64) ==
  .ofBits 0x4000000000000000#64
#guard C.Double.fmin (.ofBits 0x3FF0000000000000#64) (.ofBits 0x7FF8000000000000#64) ==
  .ofBits 0x3FF0000000000000#64
#guard C.Double.fmax (.ofBits 0x8000000000000000#64) (.ofBits 0#64) == .ofBits 0#64
#guard C.Double.div (.ofBits 0#64) (.ofBits 0#64) == .ofBits 0x7FF8000000000000#64
#guard C.Double.toInt32AnnexF (.ofBits 0x7FF8000000000000#64) == (0, { invalid := true })
#guard C.Double.toUInt64AnnexF (.ofBits 0xBFF0000000000000#64) == (0, { invalid := true })
#guard C.Single.ofUInt32 0xFFFFFFFF == .ofBits 0x4F800000#32
#guard C.Double.lt (.ofBits 0x3FF0000000000000#64) (.ofBits 0x4000000000000000#64)
#guard !C.Double.eq (.ofBits 0x7FF8000000000000#64) (.ofBits 0x7FF8000000000000#64)
#guard C.Double.fpclassify (.ofBits 1#64) == .subnormal
#guard decide (C.Double.BinPermitted .fmin (.ofBits 0x3FF0000000000000#64) (.ofBits 0x7FF8000000000000#64)
  (C.Double.fmin (.ofBits 0x3FF0000000000000#64) (.ofBits 0x7FF8000000000000#64)))
#guard !decide (C.Double.BinPermitted .fmin (.ofBits 0x3FF0000000000000#64) (.ofBits 0x7FF8000000000000#64)
  (.ofBits 0x7FF8000000000000#64))

/-! ## The theorems apply -/

example (a b : C.Double.T) : C.Double.BinPermitted .fmin a b (C.Double.fmin a b) :=
  (C.Double.a64_permitted a b a).2.2.2.2.1
example (a : C.Single.T) :
    IEEEFloat.C.ToIntPermitted (f := Format.binary32) false 64 a.toBits
      (C.Single.toUInt64AnnexF a).1.toBitVec (C.Single.toUInt64AnnexF a).2 :=
  (C.Single.annexF_permitted a a).2.2.2.2
example (n : UInt64) :
    C.Double.ofUInt64 n = F64.ofBits
      (IEEEFloat.Spec.ofInt IEEEFloat.C.refPolicy Format.binary64 .nearestEven (n.toNat : Int)).1 :=
  Consumer.Double.ofUInt64_eq n
example {a : C.Double.T} {u : UInt64} (h : C.Double.toUInt64? a = some u) :
    (C.Double.toUInt64AnnexF a).1 = u :=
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

/-! ## `lrintl` and `llrintl`

One conversion in the rounding direction (C11 F.10.6.5), not `rintl`
followed by a conversion: `2^63 - 0.5` rounds to `2^63` in the nearest
modes and upward, which is out of range, so the result is invalid without
inexact.  Each row is the operand's bits, the direction, the integer, and
the invalid and inexact flags; the compiled kernel (`lrintFast`, through
the `@[csimp]` hook) and the specification (`Spec.toInt`) both give it. -/

#guard
  let pos : BitVec 128 := 0x403DFFFFFFFFFFFFFFFE000000000000#128  -- 2^63 - 0.5
  let neg : BitVec 128 := 0xC03E0000000000000001000000000000#128  -- -2^63 - 0.5
  let rows : List (BitVec 128 × RoundingMode × Int × Bool × Bool) :=
    [(pos, .nearestEven, 2 ^ 63 - 1, true, false), (pos, .nearestAway, 2 ^ 63 - 1, true, false),
     (pos, .up, 2 ^ 63 - 1, true, false), (pos, .down, 2 ^ 63 - 1, false, true),
     (pos, .towardZero, 2 ^ 63 - 1, false, true),
     (neg, .nearestEven, -2 ^ 63, false, true), (neg, .nearestAway, -2 ^ 63, true, false),
     (neg, .up, -2 ^ 63, false, true), (neg, .down, -2 ^ 63, true, false),
     (neg, .towardZero, -2 ^ 63, false, true),
     (0x3FFF8000000000000000000000000000#128, .nearestEven, 2, false, true)]  -- 1.5
  rows.all fun (a, rm, v, inv, inx) =>
    let r := C.LongDouble.lrintWith rm (F128.ofBits a)
    let l := C.LongDouble.llrintWith rm (F128.ofBits a)
    let s := Spec.toInt F128.f128Policy F128.fmt rm true 64 a
    r.1.toInt == v && r.2.invalid == inv && r.2.precision == inx &&
      l.1.toInt == v && l.2.invalid == inv && l.2.precision == inx &&
      s.1.toInt == v && s.2.invalid == inv && s.2.precision == inx

/-! ## The whole C view under `open AArch64Float.C`

The target-independent operations (`IEEEFloat.C.Double.isnan` …) are
exported into `AArch64Float.C.Double` and `AArch64Float.C.Single`, so after
`open AArch64Float.C` they resolve beside the A64 operations. -/

section
open AArch64Float.C
example (a : F64) : Double.isnan a = IEEEFloat.C.Double.isnan a := rfl
example (a b : F64) : Double.add a b = AArch64Float.C.Double.add a b := rfl
example (a : F64) : Double.toInt32? a = IEEEFloat.C.Double.toInt32? a := rfl
example (a : F32) : Single.fpclassify a = IEEEFloat.C.Single.fpclassify a := rfl
example (a b : F32) : Single.fmax a b = AArch64Float.C.Single.fmax a b := rfl
#guard Double.isnan ⟨0x7FF8000000000000⟩ && !Double.isnan (Double.add ⟨0⟩ ⟨0⟩)
#guard Single.toInt32? ⟨0x40400000⟩ == some 3
end

end HardwareFloatTest.A64CModuleUse
