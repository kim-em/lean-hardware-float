/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import HardwareFloatTest.X87Examples

/-!
# x87 `fscale`, `fxtract`, `fprem` and `fprem1` bit examples

Known answers for the four instructions of docs/SPEC.md §31, checked against
the compiled API on `X86Float.X87.Ext` (`lake -d tests test` block
`x87-scale-examples`).  Each expected value is worked out by hand from the
Intel SDM Vol. 2 pages `FSCALE`, `FXTRACT`, `FPREM` and `FPREM1` (their
Operation sections and Tables 3-33, 3-34 and 3-36) and, where the SDM
leaves the rule open, from the rules of §31 settled on the test machine.
Encodings are written as the 16-bit sign-and-exponent and the 64-bit
significand.  The remainder examples print the condition codes as
`C3 C2 C1 C0`, with `-` for a code left unchanged.
-/
namespace HardwareFloatTest
namespace X87ScaleExamples

open IEEEFloat X86Float X87 X87Examples

def one : Ext := x80 0x3FFF 0x8000000000000000
def two : Ext := x80 0x4000 0x8000000000000000
def three : Ext := x80 0x4000 0xC000000000000000
def seven : Ext := x80 0x4001 0xE000000000000000
def zero : Ext := x80 0x0000 0
def negZero : Ext := x80 0x8000 0
def inf : Ext := x80 0x7FFF 0x8000000000000000
def negInf : Ext := x80 0xFFFF 0x8000000000000000
def unnormal : Ext := x80 0x3FFF 0x4000000000000000
def pseudoDen : Ext := x80 0x0000 0x8000000000000001
def qnan1 : Ext := x80 0x7FFF 0xC000000000000001
def snan5 : Ext := x80 0x7FFF 0x8000000000000005
def indef : Ext := x80 0xFFFF 0xC000000000000000
def minDen : Ext := x80 0x0000 0x0000000000000001

def rn : RoundingMode := .nearestEven

/-- A two-register result of `fxtract`. -/
def exPair (name : String) (r : (Ext × Ext) × Status) (s e : Ext) (st : String) : Ex :=
  ⟨name, (hex r.1.1.toBits.toNat ++ " " ++ hex r.1.2.toBits.toNat, stStr r.2),
    (hex s.toBits.toNat ++ " " ++ hex e.toBits.toNat, st)⟩

/-- The condition codes `C3 C2 C1 C0` of a remainder, `-` where unchanged. -/
def codeStr (c : RemCodes) : String :=
  let b (v : Bool) := if v then "1" else "0"
  match c.c3c0 with
  | some (c3, c0) => b c3 ++ b c.c2 ++ b c.status.c1 ++ b c0
  | none => "-" ++ b c.c2 ++ b c.status.c1 ++ "-"

/-- A remainder result: the value, the flags and the condition codes. -/
def exRem (name : String) (r : Ext × RemCodes) (want : Ext) (st codes : String) : Ex :=
  ⟨name, (hex r.1.toBits.toNat, stStr { r.2.status with c1 := false } ++ " " ++ codeStr r.2),
    (hex want.toBits.toNat, st ++ " " ++ codes)⟩

/-- `N = 63` for every exponent difference: the most a partial step may reduce. -/
def n63 : PartialN := fun _ => 63

def examples : List Ex := [
  -- fscale
  ex80 "fscale 1 by 2.5: 4" (Ext.fscaleWith rn one (x80 0x4000 0xA000000000000000)) (x80 0x4001 0x8000000000000000) "",
  ex80 "fscale 1 by -2.5: 1/4" (Ext.fscaleWith rn one (x80 0xC000 0xA000000000000000))
    (x80 0x3FFD 0x8000000000000000) "",
  ex80 "fscale 3 by 0.75: 3" (Ext.fscaleWith rn three (x80 0x3FFE 0xC000000000000000)) three "",
  ex80 "fscale 1 by 2^257: infinity" (Ext.fscaleWith rn one (x80 0x4100 0x8000000000000000)) inf
    "OE PE C1",
  ex80 "fscale 1 by 2^257 toward zero: largest finite"
    (Ext.fscaleWith .towardZero one (x80 0x4100 0x8000000000000000)) (x80 0x7FFE 0xFFFFFFFFFFFFFFFF)
    "OE PE",
  ex80 "fscale -1 by the largest finite: -infinity, nearest"
    (Ext.fscaleWith rn (x80 0xBFFF 0x8000000000000000) (x80 0x7FFE 0xFFFFFFFFFFFFFFFF)) negInf
    "OE PE C1",
  ex80 "fscale 1 by -2^257: +0" (Ext.fscaleWith rn one (x80 0xC100 0x8000000000000000)) zero "UE PE",
  ex80 "fscale 1 by -2^257 up: the smallest denormal"
    (Ext.fscaleWith .up one (x80 0xC100 0x8000000000000000)) minDen "UE PE C1",
  ex80 "fscale -1 by -2^257 down: minus the smallest denormal"
    (Ext.fscaleWith .down (x80 0xBFFF 0x8000000000000000) (x80 0xC100 0x8000000000000000))
    (x80 0x8000 0x0000000000000001) "UE PE C1",
  ex80 "fscale 1 by -16445: the smallest denormal, exact"
    (Ext.fscaleWith rn one (x80 0xC00D 0x807A000000000000)) minDen "",
  ex80 "fscale 1.5 by -16445: a tie, to even"
    (Ext.fscaleWith rn (x80 0x3FFF 0xC000000000000000) (x80 0xC00D 0x807A000000000000))
    (x80 0x0000 0x0000000000000002) "UE PE C1",
  ex80 "fscale 1.5 by -16445 toward zero"
    (Ext.fscaleWith .towardZero (x80 0x3FFF 0xC000000000000000) (x80 0xC00D 0x807A000000000000))
    minDen "UE PE",
  ex80 "fscale 1 by a denormal: scale 0, DE" (Ext.fscaleWith rn one minDen) one "DE",
  ex80 "fscale a pseudo-denormal by 0: the canonical normal, DE"
    (Ext.fscaleWith rn pseudoDen zero) (x80 0x0001 0x8000000000000001) "DE",
  ex80 "fscale a denormal by 1: exact, DE" (Ext.fscaleWith rn minDen one) (x80 0x0000 2) "DE",
  ex80 "fscale infinity by -infinity: indefinite" (Ext.fscaleWith rn inf negInf) indef "IE",
  ex80 "fscale 0 by infinity: indefinite" (Ext.fscaleWith rn zero inf) indef "IE",
  ex80 "fscale -1 by -infinity: -0"
    (Ext.fscaleWith rn (x80 0xBFFF 0x8000000000000000) negInf) negZero "",
  ex80 "fscale a denormal by infinity: infinity, DE" (Ext.fscaleWith rn minDen inf) inf "DE",
  ex80 "fscale 0 by a denormal: 0, DE" (Ext.fscaleWith rn zero minDen) zero "DE",
  ex80 "fscale infinity by -1: infinity" (Ext.fscaleWith rn inf (x80 0xBFFF 0x8000000000000000)) inf "",
  ex80 "fscale -infinity by -infinity: indefinite"
    (Ext.fscaleWith rn negInf negInf) indef "IE",
  ex80 "fscale quiet NaN by a signalling NaN: quiet wins" (Ext.fscaleWith rn qnan1 snan5) qnan1 "IE",
  ex80 "fscale an unnormal: indefinite" (Ext.fscaleWith rn unnormal one) indef "IE",
  ex80 "fscale infinity by an unnormal: indefinite" (Ext.fscaleWith rn inf unnormal) indef "IE",
  -- fxtract
  exPair "fxtract 1: 1 and +0" (Ext.fxtractWith one) one zero "",
  exPair "fxtract 0.5: 1 and -1" (Ext.fxtractWith (x80 0x3FFE 0x8000000000000000)) one
    (x80 0xBFFF 0x8000000000000000) "",
  exPair "fxtract -12: -1.5 and 3" (Ext.fxtractWith (x80 0xC002 0xC000000000000000))
    (x80 0xBFFF 0xC000000000000000) three "",
  exPair "fxtract -0: -0 and -infinity, ZE" (Ext.fxtractWith negZero) negZero negInf "ZE",
  exPair "fxtract infinity: infinity and +infinity" (Ext.fxtractWith inf) inf inf "",
  exPair "fxtract -infinity: -infinity and +infinity" (Ext.fxtractWith negInf) negInf inf "",
  exPair "fxtract a signalling NaN: the quieted NaN twice"
    (Ext.fxtractWith snan5) (x80 0x7FFF 0xC000000000000005) (x80 0x7FFF 0xC000000000000005) "IE",
  exPair "fxtract a quiet NaN" (Ext.fxtractWith qnan1) qnan1 qnan1 "",
  exPair "fxtract the denormal 5 * 2^-16445: 1.25 and -16443, DE"
    (Ext.fxtractWith (x80 0x0000 5)) (x80 0x3FFF 0xA000000000000000) (x80 0xC00D 0x8076000000000000) "DE",
  exPair "fxtract a pseudo-denormal: exponent -16382, DE"
    (Ext.fxtractWith pseudoDen) (x80 0x3FFF 0x8000000000000001) (x80 0xC00C 0xFFF8000000000000) "DE",
  exPair "fxtract an unnormal: indefinite twice" (Ext.fxtractWith unnormal) indef indef "IE",
  -- fprem and fprem1, complete
  exRem "fprem 7 by 2: 1, Q = 3" (Ext.fpremWith seven two) one "" "1010",
  exRem "fprem1 7 by 2: -1, Q = 4 (a tie, to even)" (Ext.fprem1With seven two)
    (x80 0xBFFF 0x8000000000000000) "" "0001",
  exRem "fprem -7 by 2: -1, Q = 3" (Ext.fpremWith (x80 0xC001 0xE000000000000000) two)
    (x80 0xBFFF 0x8000000000000000) "" "1010",
  exRem "fprem 7 by -2: 1, Q = 3" (Ext.fpremWith seven (x80 0xC000 0x8000000000000000)) one "" "1010",
  exRem "fprem1 2.5 by 1: 0.5, Q = 2" (Ext.fprem1With (x80 0x4000 0xA000000000000000) one)
    (x80 0x3FFE 0x8000000000000000) "" "1000",
  exRem "fprem1 5.5 by 1: -0.5, Q = 6" (Ext.fprem1With (x80 0x4001 0xB000000000000000) one)
    (x80 0xBFFE 0x8000000000000000) "" "1001",
  exRem "fprem 6 by 3: +0, Q = 2" (Ext.fpremWith (x80 0x4001 0xC000000000000000) three) zero "" "1000",
  exRem "fprem -6 by 3: -0, Q = 2" (Ext.fpremWith (x80 0xC001 0xC000000000000000) three) negZero ""
    "1000",
  exRem "fprem 1 by 3: 1, Q = 0" (Ext.fpremWith one three) one "" "0000",
  exRem "fprem the denormals 3 by 2: 1, DE" (Ext.fpremWith (x80 0 3) (x80 0 2)) minDen "DE" "0010",
  -- partial
  exRem "fprem 2^100 by 3: partial, N = 35, 2^64" (Ext.fpremWith (x80 0x4063 0x8000000000000000) three)
    (x80 0x403F 0x8000000000000000) "" "0100",
  exRem "fprem 2^100 by 3 with N = 63: 2^36" (Ext.fpremNWith n63 (x80 0x4063 0x8000000000000000) three)
    (x80 0x4023 0x8000000000000000) "" "0100",
  exRem "fprem1 2^100 by 3: partial steps truncate" (Ext.fprem1With (x80 0x4063 0x8000000000000000) three)
    (x80 0x403F 0x8000000000000000) "" "0100",
  -- special operands
  exRem "fprem infinity by 1: indefinite, C0 C3 unchanged" (Ext.fpremWith inf one) indef "IE" "-00-",
  exRem "fprem 1 by 0: indefinite" (Ext.fpremWith one zero) indef "IE" "-00-",
  exRem "fprem 1 by infinity: 1" (Ext.fpremWith one inf) one "" "0000",
  exRem "fprem -0 by 1: -0" (Ext.fpremWith negZero one) negZero "" "0000",
  exRem "fprem a denormal by infinity: the denormal, DE" (Ext.fpremWith minDen inf) minDen "DE" "0000",
  exRem "fprem infinity by a denormal: indefinite, no DE" (Ext.fpremWith inf minDen) indef "IE" "-00-",
  exRem "fprem a quiet NaN by 1" (Ext.fpremWith qnan1 one) qnan1 "" "-00-",
  exRem "fprem1 1 by a signalling NaN: quieted" (Ext.fprem1With one snan5)
    (x80 0x7FFF 0xC000000000000005) "IE" "-00-",
  exRem "fprem an unnormal: indefinite" (Ext.fpremWith unnormal one) indef "IE" "-00-"]

/-- Block `x87-scale-examples`: (checked, failures). -/
def check (quiet : Bool := false) : IO (Nat × Nat) := do
  let mut fails := 0
  for e in examples do
    if e.got != e.want then
      fails := fails + 1
      IO.println s!"FAIL x87 scale example {e.name}: got {e.got} want {e.want}"
    else if !quiet then
      IO.println s!"ok   x87 scale example {e.name}"
  return (examples.length, fails)

end X87ScaleExamples
end HardwareFloatTest
