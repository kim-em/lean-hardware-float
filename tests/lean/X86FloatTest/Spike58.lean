/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float

/-!
# Spike: binary64 as `structure F64 where bits : UInt64`

A throwaway prototype of a value type around `UInt64`, with the
specification left on `BitVec 64`.  Each public function is defined by the
specification through `toBits`/`ofBits`; the fast entry points read and
pack the `UInt64` field directly; the `@[csimp]` hooks are proved from the
existing `BitVec` hooks.
-/

open IEEEFloat X86Float

namespace Spike58

structure F64 where
  bits : UInt64
deriving DecidableEq

namespace F64

abbrev fmt : Format := Format.binary64

/-- The bit pattern, as the specification sees it. -/
@[inline] def toBits (x : F64) : BitVec 64 := x.bits.toBitVec
/-- The value with bit pattern `b`. -/
@[inline] def ofBits (b : BitVec 64) : F64 := ⟨UInt64.ofBitVec b⟩

@[simp] theorem toBits_ofBits (b : BitVec 64) : (ofBits b).toBits = b := rfl
@[simp] theorem ofBits_toBits (x : F64) : ofBits x.toBits = x := rfl
@[ext] theorem ext {x y : F64} (h : x.toBits = y.toBits) : x = y := by
  cases x; cases y; congr; exact UInt64.toBitVec_inj.1 h
theorem toBits_inj {x y : F64} : x.toBits = y.toBits ↔ x = y := ⟨ext, fun h => h ▸ rfl⟩

/-- A pair with a value result, as the specification returns it. -/
@[inline] def lift (r : BitVec 64 × Flags) : F64 × Flags := (ofBits r.1, r.2)

/-! ## The public API, defined by the specification -/

def addWith (rm : RoundingMode) (a b : F64) : F64 × Flags := lift (Spec.add fmt rm a.toBits b.toBits)
def add (a b : F64) : F64 := (addWith .nearestEven a b).1
def subWith (rm : RoundingMode) (a b : F64) : F64 × Flags := lift (Spec.sub fmt rm a.toBits b.toBits)
def sub (a b : F64) : F64 := (subWith .nearestEven a b).1
def mulWith (rm : RoundingMode) (a b : F64) : F64 × Flags := lift (Spec.mul fmt rm a.toBits b.toBits)
def mul (a b : F64) : F64 := (mulWith .nearestEven a b).1
def divWith (rm : RoundingMode) (a b : F64) : F64 × Flags := lift (Spec.div fmt rm a.toBits b.toBits)
def div (a b : F64) : F64 := (divWith .nearestEven a b).1
def sqrtWith (rm : RoundingMode) (a : F64) : F64 × Flags := lift (Spec.sqrt fmt rm a.toBits)
def sqrt (a : F64) : F64 := (sqrtWith .nearestEven a).1
def fmaWith (rm : RoundingMode) (x y z : F64) : F64 × Flags :=
  lift (Spec.fma fmt rm x.toBits y.toBits z.toBits)
def fma (x y z : F64) : F64 := (fmaWith .nearestEven x y z).1
def cmp (a b : F64) : Spec.Cmp := Spec.cmp fmt a.toBits b.toBits
def ucomi (a b : F64) : Spec.Cmp × Flags := Spec.ucomi fmt a.toBits b.toBits
def isNaN (a : F64) : Bool := Bits.isNaN (f := fmt) a.toBits
def toRat? (a : F64) : Option Rat := Bits.toRat? (f := fmt) a.toBits
/-- The integer result stays a `BitVec 32` here (small, so never boxed). -/
def cvtt32With (a : F64) : BitVec 32 × Flags := Spec.cvtt fmt 32 a.toBits
def cvtt32 (a : F64) : BitVec 32 := (cvtt32With a).1
/-- A 64-bit integer result as `UInt64`, so that negative results are not big `Nat`s. -/
def cvtt64With (a : F64) : UInt64 × Flags :=
  let r := Spec.cvtt fmt 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
def toInt64? (a : F64) : Option Int64 := (Spec.toInt? fmt (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits).map Int64.ofInt
def addEnv (env : Env) (a b : F64) : Outcome F64 :=
  match EnvOps.add Format.binary64 env a.toBits b.toBits with
  | .ok r fl => .ok (ofBits r) fl
  | .fault fl => .fault fl

/-! ## Fast entry points on the field -/

namespace Fast
open X86Float.Fast IEEEFloat.Fast

@[inline] def out (r : UInt64 × Flags) : F64 × Flags := (⟨r.1⟩, r.2)
def addWith (rm : RoundingMode) (a b : F64) : F64 × Flags :=
  out (addS Format.binary64 C64 rm a.bits b.bits)
def add (a b : F64) : F64 := (addWith .nearestEven a b).1
def ucomi (a b : F64) : Spec.Cmp × Flags :=
  (cmpU C64 a.bits b.bits, cmpFlags C64 (isSNaNU C64 a.bits || isSNaNU C64 b.bits) a.bits b.bits)
def cmp (a b : F64) : Spec.Cmp := cmpU C64 a.bits b.bits
def cvtt32With (a : F64) : BitVec 32 × Flags := cvttU C64 32 a.bits
/-- Reuses `cvttU`, whose `BitVec 64` result is a big `Nat` for negative results. -/
def cvtt64With (a : F64) : UInt64 × Flags :=
  let r := cvttU C64 64 a.bits; (UInt64.ofBitVec r.1, r.2)
def toInt64? (a : F64) : Option Int64 := toInt64OptU C64 a.bits

end Fast

/-! The `UInt64` field read in the existing integer entries. -/
theorem toNat_toUInt64 (a : F64) : a.toBits.toNat.toUInt64 = a.bits := by
  simp [toBits]

@[csimp] theorem addWith_eq_fast : @addWith = @Fast.addWith := by
  funext rm a b
  have h := congrFun (congrFun (congrFun X86Float.F64.addWith_eq_fast rm) a.toBits) b.toBits
  simp only [X86Float.F64.addWith, X86Float.Fast.F64.addWith, X86Float.Fast.F64.out,
    toNat_toUInt64] at h
  simp only [addWith, lift, h, Fast.addWith, Fast.out]; rfl
@[csimp] theorem add_eq_fast : @add = @Fast.add := by
  funext a b; simp only [add, Fast.add, addWith_eq_fast]
@[csimp] theorem ucomi_eq_fast : @ucomi = @Fast.ucomi := by
  funext a b
  have h := congrFun (congrFun X86Float.F64.ucomi_eq_fast a.toBits) b.toBits
  simp only [X86Float.F64.ucomi, X86Float.Fast.F64.ucomi, X86Float.Fast.F64.cmp,
    toNat_toUInt64] at h
  exact h
@[csimp] theorem cmp_eq_fast : @cmp = @Fast.cmp := by
  funext a b
  have h := congrFun (congrFun X86Float.F64.cmp_eq_fast a.toBits) b.toBits
  simp only [X86Float.F64.cmp, X86Float.Fast.F64.cmp, toNat_toUInt64] at h
  exact h
@[csimp] theorem cvtt32With_eq_fast : @cvtt32With = @Fast.cvtt32With := by
  funext a
  have h := congrFun X86Float.F64.cvtt32With_eq_fast a.toBits
  simp only [X86Float.F64.cvtt32With, X86Float.Fast.F64.cvtt32With, toNat_toUInt64] at h
  exact h
@[csimp] theorem cvtt64With_eq_fast : @cvtt64With = @Fast.cvtt64With := by
  funext a
  have h := congrFun X86Float.F64.cvtt64With_eq_fast a.toBits
  simp only [X86Float.F64.cvtt64With, X86Float.Fast.F64.cvtt64With, toNat_toUInt64] at h
  simp only [cvtt64With, h, Fast.cvtt64With]
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.toInt64? := by
  funext a
  have h := congrFun X86Float.F64.toInt64?_eq_fast a.toBits
  simp only [X86Float.F64.toInt64?, X86Float.Fast.F64.toInt64?, toNat_toUInt64] at h
  exact h

/-! ## The native entry point -/

namespace Native
open IEEEFloat.Fast

@[noinline] def add (a b : F64) : F64 :=
  if nan64 a.bits || nan64 b.bits then Fast.add a b else
  let r := (Float.ofBits a.bits + Float.ofBits b.bits).toBits
  if nan64 r then Fast.add a b else ⟨r⟩

end Native

theorem add_eq_bv (a b : F64) : add a b = ofBits (X86Float.F64.add a.toBits b.toBits) := rfl
theorem fast_add_eq_bv (a b : F64) : Fast.add a b = ofBits (X86Float.Fast.F64.add a.toBits b.toBits) := by
  rw [← add_eq_fast, add_eq_bv, X86Float.F64.add_eq_fast]

@[csimp] theorem add_eq_native : @add = @Native.add := by
  funext a b
  rw [add_eq_bv, X86Float.F64.add_eq_native]
  simp only [Native.F64.add, Native.add, IEEEFloat.Fast.toU64_eq, toBits, fast_add_eq_bv]
  split
  · rfl
  · split <;> rfl

/-! ## Public theorems, restated -/

/-- The Lean `Float` bridge: the bits of `add` are core's sum when it is not a NaN. -/
theorem add_eq_float (a b : F64)
    (h : Bits.isNaN (f := fmt) (Float.ofBits a.bits + Float.ofBits b.bits).toBits.toBitVec = false) :
    add a b = ⟨(Float.ofBits a.bits + Float.ofBits b.bits).toBits⟩ := by
  rw [add_eq_bv, X86Float.F64.add_eq_float a.toBits b.toBits h]; rfl

/-- Specification form. -/
theorem toBits_add (a b : F64) : (add a b).toBits = (Spec.add fmt .nearestEven a.toBits b.toBits).1 := rfl

/-- The C view: `add` is a result Annex F permits. -/
theorem add_permitted (a b : F64) : C.Double.BinPermitted .add a.toBits b.toBits (add a b).toBits :=
  C.BinOp.eval_permitted Format.binary64_wf .add a.toBits b.toBits

/-- A concrete `cvttsd2si` fact, from the `BitVec` one. -/
theorem cvtt32With_intMin : cvtt32With ⟨0xC1E0000000000000⟩ = (0x80000000#32, {}) :=
  X86Float.F64.cvtt32With_intMin

end F64

/-! ## (a)-style: a `UInt64` native subset next to the `BitVec` API -/
namespace U
open IEEEFloat.Fast

@[noinline] def add (a b : UInt64) : UInt64 :=
  if nan64 a || nan64 b then UInt64.ofBitVec (X86Float.Fast.F64.add a.toBitVec b.toBitVec) else
  let r := (Float.ofBits a + Float.ofBits b).toBits
  if nan64 r then UInt64.ofBitVec (X86Float.Fast.F64.add a.toBitVec b.toBitVec) else r

end U

end Spike58
