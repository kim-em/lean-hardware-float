/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float

/-!
# x87 bit examples

The bit examples of docs/SPEC.md §23, checked against the compiled x87 API
on `X86Float.X87.Ext` (`lake -d tests test` block `x87-examples`).  Every expected
value was observed on an AMD EPYC 9R14 with x87 instructions.  Encodings
are written as the 16-bit sign-and-exponent and the 64-bit significand.
-/
namespace HardwareFloatTest
namespace X87Examples

open IEEEFloat X86Float X87

/-- The x87 value with sign-and-exponent word `se` and significand `m`. -/
def x80 (se : Nat) (m : Nat) : Ext := Ext.ofBits (BitVec.ofNat 80 (se * 2 ^ 64 + m))

/-- The status as a string: the six flags, then `C1`. -/
def stStr (s : Status) : String :=
  let b (n : String) (v : Bool) := if v then n ++ " " else ""
  (b "IE" s.flags.invalid ++ b "DE" s.flags.denormal ++ b "ZE" s.flags.divByZero ++
    b "OE" s.flags.overflow ++ b "UE" s.flags.underflow ++ b "PE" s.flags.precision ++
    b "C1" s.c1).trimAscii.toString

/-- One example: a name, the computed result and status as strings, and the
expected ones. -/
structure Ex where
  name : String
  got : String × String
  want : String × String

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def ex32 (name : String) (r : F32 × Status) (want : Nat) (st : String) : Ex :=
  ⟨name, (hex r.1.toBits.toNat, stStr r.2), (hex want, st)⟩
def ex64 (name : String) (r : F64 × Status) (want : Nat) (st : String) : Ex :=
  ⟨name, (hex r.1.toBits.toNat, stStr r.2), (hex want, st)⟩
def ex80 (name : String) (r : Ext × Status) (want : Ext) (st : String) : Ex :=
  ⟨name, (hex r.1.toBits.toNat, stStr r.2), (hex want.toBits.toNat, st)⟩
/-- An integer result, printed in decimal (`Int16`/`Int32`/`Int64` print signed). -/
def exInt {α : Type} [ToString α] (name : String) (r : α × Status) (want : Int)
    (st : String) : Ex :=
  ⟨name, (toString r.1, stStr r.2), (toString want, st)⟩

def examples : List Ex := [
  ex32 "fst32 rn pseudo-denormal: UE PE, no DE"
    (Ext.toF32With .nearestEven (x80 0x0000 0x8000000000000001))
    0 "UE PE",
  ex32 "fst32 rn unnormal: default NaN, IE"
    (Ext.toF32With .nearestEven (x80 0x3FFF 0x4000000000000000))
    0xFFC00000 "IE",
  ex32 "fst32 rn signalling NaN" (Ext.toF32With .nearestEven (x80 0x7FFF 0x8000000000000005))
    0x7FC00000 "IE",
  ex80 "fld32 smallest subnormal: DE" (Ext.ofF32With (F32.ofBits 0x00000001))
    (x80 0x3F6A 0x8000000000000000) "DE",
  ex80 "fld32 signalling NaN" (Ext.ofF32With (F32.ofBits 0x7F800001))
    (x80 0x7FFF 0xC000010000000000) "IE",
  ex80 "fld64 smallest subnormal: DE" (Ext.ofF64With (F64.ofBits 0x0000000000000001))
    (x80 0x3BCD 0x8000000000000000) "DE",
  ex80 "fld64 signalling NaN" (Ext.ofF64With (F64.ofBits 0xFFF0000000000001))
    (x80 0xFFFF 0xC000000000000800) "IE",
  ex64 "fst64 rn 2^-1022 (1 - 2^-64): no UE"
    (Ext.toF64With .nearestEven (x80 0x3C00 0xFFFFFFFFFFFFFFFF))
    0x0010000000000000 "PE C1",
  ex32 "fst32 down -(1 + 2^-24): C1" (Ext.toF32With .down (x80 0xBFFF 0x8000008000000000))
    0xBF800001 "PE C1",
  ex32 "fst32 up 2^-200" (Ext.toF32With .up (x80 0x3F37 0x8000000000000000)) 0x00000001 "UE PE C1",
  ex32 "fst32 tz 2^200: largest finite, no C1"
    (Ext.toF32With .towardZero (x80 0x40C7 0x8000000000000000))
    0x7F7FFFFF "OE PE",
  ex32 "fst32 rn 2^200: infinity, C1" (Ext.toF32With .nearestEven (x80 0x40C7 0x8000000000000000))
    0x7F800000 "OE PE C1",
  exInt "fist rn 32 -1.5" (Ext.cvt32With .nearestEven (x80 0xBFFF 0xC000000000000000)) (-2) "PE C1",
  exInt "fist rn 16 32768: indefinite" (Ext.cvt16With .nearestEven (x80 0x400E 0x8000000000000000))
    (-32768) "IE",
  exInt "fistp 16 quiet NaN: indefinite"
    (Ext.cvt16With .nearestEven (x80 0x7FFF 0xC000000000000000))
    (-32768) "IE",
  exInt "fisttp 16 quiet NaN: indefinite" (Ext.cvtt16With (x80 0x7FFF 0xC000000000000000))
    (-32768) "IE",
  exInt "fisttp 16 just below -32768" (Ext.cvtt16With (x80 0xC00E 0x8000100000000000))
    (-32768) "PE",
  exInt "fisttp 16 -32769.5: indefinite" (Ext.cvtt16With (x80 0xC00E 0x8001800000000000))
    (-32768) "IE",
  exInt "fisttp 16 -32768: valid, no IE" (Ext.cvtt16With (x80 0xC00E 0x8000000000000000))
    (-32768) "",
  ex80 "fild 64 -2^63" (Ext.ofInt64 Int64.minValue, {}) (x80 0xC03E 0x8000000000000000) "",
  ⟨"fxam pseudo-denormal", (reprStr (x80 0x0000 0x8000000000000001).fxam, ""),
    (reprStr (FxamClass.denormal, false), "")⟩,
  ⟨"fxam unnormal", (reprStr (x80 0x3FFF 0x4000000000000000).fxam, ""),
    (reprStr (FxamClass.unsupported, false), "")⟩,
  ex80 "fchs unnormal" ((x80 0x3FFF 0x4000000000000000).neg, {}) (x80 0xBFFF 0x4000000000000000) "",
  ⟨"indefinite", (hex Ext.indefinite.toBits.toNat, ""),
    (hex (x80 0xFFFF 0xC000000000000000).toBits.toNat, "")⟩]

/-- Block `x87-examples`: (checked, failures). -/
def check (quiet : Bool := false) : IO (Nat × Nat) := do
  let mut fails := 0
  for e in examples do
    if e.got != e.want then
      fails := fails + 1
      IO.println s!"FAIL x87 example {e.name}: got {e.got} want {e.want}"
    else if !quiet then
      IO.println s!"ok   x87 example {e.name}"
  return (examples.length, fails)

end X87Examples
end HardwareFloatTest
