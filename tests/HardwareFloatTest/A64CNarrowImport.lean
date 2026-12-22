/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C
public import AArch64Float.C.Permitted
public import AArch64Float.Consumer

open IEEEFloat

/-!
# The AArch64 C view under a narrow import

A downstream `module` importing only the C-view modules (not
`AArch64Float`) can use the view, its permitted-result theorems and the
consumer facts.
-/

open AArch64Float

namespace HardwareFloatTest.A64CNarrowImport

example (a b : C.Double.T) : C.Double.fmin a b = F64.minnm a b := rfl
example : C.Double.fmin (.ofBits 0x3FF0000000000000#64) (.ofBits 0x7FF8000000000000#64) =
    .ofBits 0x3FF0000000000000#64 := by
  decide +kernel
example (a b c : C.Single.T) : C.Single.FmaPermitted a b c (C.Single.fma a b c) :=
  (C.Single.a64_permitted a b c).2.2.2.2.2.2.2.1
example {f : IEEEFloat.Format} (hf : f.WF) (env : Env) (h : env.fz = false) (h16 : env.fz16 = false)
    (hdn : env.dn = false) {a b : IEEEFloat.Bits f} (ha : a.isSNaN = false) (hb : b.isSNaN = false) :
    (Spec.fminnm f env a b).1 = IEEEFloat.C.fmin a b :=
  Consumer.fminnm_eq_fmin hf env h h16 hdn ha hb
example {a : C.Double.T} (h : C.Double.toInt64? a = none) :
    C.Double.toInt64AnnexF a = (Int64.ofBitVec (saturate (f := IEEEFloat.Format.binary64) true 64 a.toBits).1,
      (saturate (f := IEEEFloat.Format.binary64) true 64 a.toBits).2) :=
  Consumer.Double.toInt64AnnexF_of_none h

-- the `printf` conversions
example (cs : IEEEFloat.Printf.ConvSpec) (a : IEEEFloat.F64) (b : IEEEFloat.F32) (c : IEEEFloat.F128) :
    List String :=
  [AArch64Float.C.formatDouble cs a, AArch64Float.C.formatFloatWith .up cs b,
    AArch64Float.C.formatLongDouble cs c]

end HardwareFloatTest.A64CNarrowImport
