/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import X86FloatTest.X87Examples

/-!
# x87 arithmetic and comparison bit examples

The bit examples of docs/SPEC.md §25 (milestone 20c), checked against the
compiled x87 API (`lake test` block `x87-arith-examples`).  The expected
values are worked out by hand from the rules of PLAN.md's *x87 extended*
(Intel SDM Vol. 1 §4.8.3.5, §4.9.2, §8.2.2).  Encodings are written as the
16-bit sign-and-exponent and the 64-bit significand.
-/
namespace X86FloatTest
namespace X87ArithExamples

open IEEEFloat X86Float X87 X87Examples

def one : F80 := x80 0x3FFF 0x8000000000000000
def unnormal : F80 := x80 0x3FFF 0x4000000000000000
def pseudoInf : F80 := x80 0x7FFF 0x0000000000000000
def pseudoNaN : F80 := x80 0x7FFF 0x4000000000000001
def pseudoDen : F80 := x80 0x0000 0x8000000000000001
def zero : F80 := x80 0x0000 0x0000000000000000
def qnan1 : F80 := x80 0x7FFF 0xC000000000000001
def qnan2 : F80 := x80 0x7FFF 0xC000000000000002
def nqnan1 : F80 := x80 0xFFFF 0xC000000000000001
def snan5 : F80 := x80 0x7FFF 0x8000000000000005
def indef : F80 := x80 0xFFFF 0xC000000000000000

/-- The condition codes `C3 C2 C0` and status of a comparison, as strings. -/
def exCmp (name : String) (r : CmpOutcome) (want : String) (st : String) : Ex :=
  let b (v : Bool) := if v then "1" else "0"
  let codes := match r.codes with
    | some (c3, c2, c0) => b c3 ++ b c2 ++ b c0
    | none => "unchanged"
  ⟨name, (codes, stStr r.status), (want, st)⟩

def rn : RoundingMode := .nearestEven

def examples : List Ex := [
  ex80 "fadd unnormal + 1: indefinite" (arithReg .add rn unnormal one) indef "IE",
  ex80 "fadd 1 + unnormal: indefinite" (arithReg .add rn one unnormal) indef "IE",
  ex80 "fadd pseudo-infinity + 1: indefinite" (arithReg .add rn pseudoInf one) indef "IE",
  ex80 "fadd pseudo-NaN + 1: indefinite" (arithReg .add rn pseudoNaN one) indef "IE",
  ex80 "fadd pseudo-denormal + 1: 1, DE PE" (arithReg .add rn pseudoDen one) one "DE PE",
  ex80 "fadd pseudo-denormal + 0: the canonical normal, DE" (arithReg .add rn pseudoDen zero)
    (x80 0x0001 0x8000000000000001) "DE",
  ex80 "fadd unsupported + signalling NaN: indefinite" (arithReg .add rn unnormal snan5) indef "IE",
  ex80 "fadd quiet NaN + pseudo-denormal: no DE" (arithReg .add rn qnan1 pseudoDen) qnan1 "",
  ex80 "fdiv pseudo-denormal / 0: infinity, ZE alone" (arithReg .div rn pseudoDen zero)
    (x80 0x7FFF 0x8000000000000000) "ZE",
  ex80 "fadd larger significand (first)" (arithReg .add rn qnan2 qnan1) qnan2 "",
  ex80 "fadd larger significand (second)" (arithReg .add rn qnan1 qnan2) qnan2 "",
  ex80 "fadd equal significands: positive (first)" (arithReg .add rn nqnan1 qnan1) qnan1 "",
  ex80 "fadd equal significands: positive (second)" (arithReg .add rn qnan1 nqnan1) qnan1 "",
  ex80 "fadd quiet beats signalling (first)" (arithReg .add rn qnan1 snan5) qnan1 "IE",
  ex80 "fadd quiet beats signalling (second)" (arithReg .add rn snan5 qnan1) qnan1 "IE",
  ex80 "fsubr quiet beats signalling" (arithReg .subr rn snan5 qnan1) qnan1 "IE",
  ex80 "fadd signalling NaN + 1: quieted" (arithReg .add rn snan5 one)
    (x80 0x7FFF 0xC000000000000005) "IE",
  ex80 "fadd down -1 + -2^-64: C1 (rounded up in magnitude)"
    (arithReg .add .down (x80 0xBFFF 0x8000000000000000) (x80 0xBFBF 0x8000000000000000))
    (x80 0xBFFF 0x8000000000000001) "PE C1",
  ex80 "fadd up -1 + -2^-64: no C1"
    (arithReg .add .up (x80 0xBFFF 0x8000000000000000) (x80 0xBFBF 0x8000000000000000))
    (x80 0xBFFF 0x8000000000000000) "PE",
  ex80 "fadd m32fp signalling NaN: stays signalling, then quieted"
    (arithM32 .add rn one 0x7F800001) (x80 0x7FFF 0xC000010000000000) "IE",
  ex80 "fadd m32fp subnormal: DE" (arithM32 .add rn one 0x00000001) one "DE PE",
  ex80 "fiadd m16int -32768 to 1: exact" (arithInt .add rn 16 one (BitVec.ofInt 16 (-32768)))
    (x80 0xC00D 0xFFFE000000000000) "",
  ex80 "fisub m32int 1 from a pseudo-denormal: DE PE C1"
    (arithInt .sub rn 32 pseudoDen (1 : BitVec 32)) (x80 0xBFFF 0x8000000000000000) "DE PE C1",
  ex80 "fisubr m32int 1 with a pseudo-denormal: DE PE C1"
    (arithInt .subr rn 32 pseudoDen (1 : BitVec 32)) one "DE PE C1",
  ex80 "fidiv 1 by integer 0: infinity, ZE" (arithInt .div rn 32 one (0 : BitVec 32))
    (x80 0x7FFF 0x8000000000000000) "ZE",
  ex80 "fidiv 0 by integer 0: indefinite" (arithInt .div rn 32 zero (0 : BitVec 32)) indef "IE",
  ex80 "fimul signalling NaN by integer 3: quieted" (arithInt .mul rn 16 snan5 (3 : BitVec 16))
    (x80 0x7FFF 0xC000000000000005) "IE",
  ex80 "fsqrt 2: C1 clear (rounded down)" (fsqrt rn (x80 0x4000 0x8000000000000000))
    (x80 0x3FFF 0xB504F333F9DE6484) "PE",
  exCmp "fcom quiet NaN" (fcom qnan1 one) "111" "IE",
  exCmp "fucom quiet NaN" (fucom qnan1 one) "111" "",
  exCmp "fucom signalling NaN" (fucom snan5 one) "111" "IE",
  exCmp "fcom unnormal" (fcom unnormal one) "111" "IE",
  exCmp "fucom unnormal" (fucom unnormal one) "111" "IE",
  exCmp "fcom 1 < 2" (fcom one (x80 0x4000 0x8000000000000000)) "001" "",
  exCmp "fcom -0 = +0" (fcom (x80 0x8000 0) zero) "100" "",
  exCmp "fcom pseudo-denormal > 0: DE" (fcom pseudoDen zero) "000" "DE",
  exCmp "ftst pseudo-denormal: DE" (ftst pseudoDen) "000" "DE",
  exCmp "fcomi quiet NaN (ZF PF CF)" (fcomi qnan1 one) "111" "IE",
  exCmp "fucomi quiet NaN (ZF PF CF)" (fucomi qnan1 one) "111" ""]

/-- Block `x87-arith-examples`: (checked, failures). -/
def check (quiet : Bool := false) : IO (Nat × Nat) := do
  let mut fails := 0
  for e in examples do
    if e.got != e.want then
      fails := fails + 1
      IO.println s!"FAIL x87 arithmetic example {e.name}: got {e.got} want {e.want}"
    else if !quiet then
      IO.println s!"ok   x87 arithmetic example {e.name}"
  return (examples.length, fails)

end X87ArithExamples
end X86FloatTest
