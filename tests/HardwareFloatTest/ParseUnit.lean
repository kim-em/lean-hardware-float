import IEEEFloat.Literal.Parse
import IEEEFloat.Literal.Grammar

open IEEEFloat

/-! Unit checks for the C11 floating-constant parser (checked at build time). -/
namespace HardwareFloatTest.ParseUnit


def isSyntax : Except ParseError CLiteral → Bool
  | .error (.syntax _) => true
  | _ => false

def isLong : Except ParseError CLiteral → Bool
  | .ok l => l.type == .longDouble
  | _ => false

def ok (s : String) (k : Grammar.Kind) (m : Nat) (e : Int) (t : CType) : Bool :=
  match parseCFloat s with
  | .ok l => l == ⟨k, m, e, t⟩
  | .error _ => false

def okSigned (s : String) (neg : Bool) (l : CLiteral) : Bool :=
  match parseSigned s with
  | .ok r => r == (neg, l)
  | .error _ => false

-- Rejected.
#guard ["1", "0x1.0", "1e", ".e1", "+1.0", "-1.0", "1.0ff", "0x1p", "0x.p1", "1.0 ", "", ".",
  "0x", "0xp1", "1e+", "1.0e-f", "0x1.0e5", "1.5lf", "1.0fL", "e5", "x1p0", "0x1p1.0"].all
  (isSyntax ∘ parseCFloat)

-- Accepted.
#guard ok "1." .decimal 1 0 .double
#guard ok ".5" .decimal 5 (-1) .double
#guard ok "1e5" .decimal 1 5 .double
#guard ok "1E+5f" .decimal 1 5 .float
#guard ok "0X1P-2F" .hex 1 (-2) .float
#guard ok "0x.8p1" .hex 8 (-3) .double
#guard ok "0x1.p0" .hex 1 0 .double
#guard ok "00.e-0" .decimal 0 0 .double
#guard ok "0x1.fp3" .hex 31 (-1) .double
#guard ok "12.34e-5" .decimal 1234 (-7) .double
#guard ok "0xA.bCp+10f" .hex 0xabc 2 .float
#guard ok "0e0" .decimal 0 0 .double

-- `long double`.
#guard ["1.0l", "1.0L", "1e5l", "0x1p0L", ".5L"].all (isLong ∘ parseCFloat)
#guard ok "1.0L" .decimal 10 (-1) .longDouble
#guard okSigned "-0x1p0l" true ⟨.hex, 1, 0, .longDouble⟩

-- Signs.
#guard okSigned "-1.5" true ⟨.decimal, 15, -1, .double⟩
#guard okSigned "+0x1p0" false ⟨.hex, 1, 0, .double⟩
#guard okSigned "2.f" false ⟨.decimal, 2, 0, .float⟩
#guard ["+-1.", "--1.", "-", "+", "- 1."].all fun s =>
  match parseSigned s with | .error (.syntax _) => true | _ => false

-- Long inputs (linear time, no stack overflow).
#guard ok (String.ofList (List.replicate 100000 '1') ++ ".") .decimal
  ((10 ^ 100000 - 1) / 9) 0 .double

end HardwareFloatTest.ParseUnit
