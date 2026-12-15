/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Add
public import IEEEFloat.Fast.Conv

open IEEEFloat

@[expose] public section

/-!
# Fast conversions: between formats, and from integers

The kernels are the core's policy-generic `IEEEFloat.Fast.convertFinW` and
`ofMagW` (`IEEEFloat/Fast/Conv.lean`) at the x86 rounding choices: tininess
after rounding, no exact-tiny underflow, no output flushing, and the
denormal flag.  The x86 specifications are the core ones at `x86Policy`,
whose references `Ref.convert x86Policy` and `Ref.finiteIntP x86Policy` are
`Ref.convert` and `Ref.finiteInt` by definition.
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

open Ref

/-- Format conversion on `UInt64` encodings. -/
def convertU (src dst : Format) (Cs Cd : Consts) (rm : RoundingMode) (ua : UInt64) :
    UInt64 × Flags :=
  if finNZ Cs (bexpU Cs ua) (fracU Cs ua) then
    IEEEFloat.Fast.convertFinW Cs Cd .afterRounding false none true rm ua
  else
    let r := Ref.convert src dst rm (BitVec.ofNat _ ua.toNat)
    (r.1.toNat.toUInt64, r.2)

/-- Round `(-1)^neg · mag` (`mag < 2^64`): the core kernel at the x86
rounding choices. -/
@[inline] def ofMagU (C : Consts) (rm : RoundingMode) (neg : Bool) (mag : UInt64) : UInt64 × Flags :=
  IEEEFloat.Fast.ofMagW C .afterRounding false none rm neg mag

/-- Integer to float: a magnitude below `2^64` directly, a larger one (from
128-bit integers) through the core's sticky compression to 63 bits
(`IEEEFloat.Fast.ofNatMagW`). -/
def ofIntU (_f : Format) (C : Consts) (rm : RoundingMode) (n : Int) : UInt64 × Flags :=
  if n.natAbs < 2 ^ 64 then ofMagU C rm (decide (n < 0)) n.natAbs.toUInt64
  else IEEEFloat.Fast.ofNatMagW C .afterRounding false none rm (decide (n < 0)) n.natAbs

section
variable {f : Format}

theorem convertU_eq {src dst : Format} (hs : Good src) (hd : Good dst) (rm : RoundingMode)
    (a : Bits src) :
    (BitVec.ofNat dst.width (convertU src dst (Consts.of src) (Consts.of dst) rm a.toNat.toUInt64).1.toNat,
      (convertU src dst (Consts.of src) (Consts.of dst) rm a.toNat.toUInt64).2) =
      Ref.convert src dst rm a := by
  unfold convertU
  split
  · rename_i h
    exact IEEEFloat.Fast.convertFinW_eq x86Policy hs hd rm a h rfl rfl
  · simp [toU_toNat hs, toU_toNat hd]

theorem ofMagU_eq (hf : Good f) (rm : RoundingMode) (neg : Bool) (mag : UInt64) :
    (BitVec.ofNat f.width (ofMagU (Consts.of f) rm neg mag).1.toNat, (ofMagU (Consts.of f) rm neg mag).2)
      = finiteInt f rm (if neg ∧ mag.toNat ≠ 0 then -(mag.toNat : Int) else mag.toNat) 0 false :=
  IEEEFloat.Fast.ofMagW_spec x86Policy hf rm neg mag

theorem ofIntU_eq (hf : Good f) (rm : RoundingMode) (n : Int) :
    (BitVec.ofNat f.width (ofIntU f (Consts.of f) rm n).1.toNat, (ofIntU f (Consts.of f) rm n).2)
      = Ref.ofInt f rm n := by
  unfold ofIntU
  split
  · rename_i h
    rw [ofMagU_eq hf]
    unfold Ref.ofInt
    congr 1
    rw [toNat_toUInt64_of_lt h]
    by_cases hn : n < 0
    · simp [hn]; lia
    · simp [hn]; lia
  · exact IEEEFloat.Fast.ofIntWP_eq x86Policy hf rm n

end

end Fast
end X86Float
