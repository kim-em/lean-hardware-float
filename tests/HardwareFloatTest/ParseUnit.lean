import IEEEFloat
import X86Float
import HardwareFloatTest.Gen

open IEEEFloat

/-! Unit checks for the C11 floating-constant parser (the `#guard`s, checked
at build time), and the format-generic literal layer on compiled code (block
`literals`, `check`). -/
namespace HardwareFloatTest.ParseUnit

/-- `⟨e, p⟩`. -/
def formatName (f : Format) : String := s!"⟨{f.e}, {f.p}⟩"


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

-- An infinity or NaN has no shortest decimal: `toShortestDecimal` prints it
-- in the hex printer's form, never suffixed.  binary32 `+∞` is `0x7f800000`,
-- not the largest finite value `3.4028235e38`.
#guard Literal.toShortestDecimal Format.binary32 0x7f800000#32 == "inf"
#guard Literal.toShortestDecimal Format.binary32 0x7f800000#32 true == "inf"
#guard Literal.toShortestDecimal Format.binary32 0xff800000#32 true == "-inf"
#guard Literal.toShortestDecimal Format.binary32 0x7f7fffff#32 true == "3.4028235e38f"
#guard Literal.toShortestDecimal Format.binary32 0x7fc00000#32 == "qnan:0x0"
#guard Literal.toShortestDecimal Format.binary64 0xfff8000000000000#64 == "-qnan:0x0"
#guard Literal.toShortestDecimal Format.binary64 0x7ff0000000000001#64 == "snan:0x1"
#guard Literal.toShortestDecimal Format.binary16 0x7c00#16 == "inf"
#guard toString (F32.ofBits 0x7f800000#32) == Literal.toShortestDecimal Format.binary32 0x7f800000#32

/-! ## The format-generic literal layer, compiled (block `literals`)

On the accepted constants above, their signed forms and the printed strings
(`toShortestDecimal`, `toHexString`) of the binary16, binary32 and binary64
edge corpora:

* the parser with the significand as digits (`parseCFloatDs`, read by
  `DLit.toCLiteral`) and `Parse.coreDs` (read by `Parse.readCore`) against
  the exact parser (`parseCFloat_eq_ds`, `core_eq_ds`);
* `CLiteral.value` against `decimalValue`/`hexValue`, and the public
  `F64`/`F32.ofSignedLiteral?` against the generic `Bridge.signedLiteral`
  and against `readSigned` of the parsed value (`signedLiteral_ok_iff`);
* `Bridge.decimalLiteral?`, `sigDigits`, `sigDigitsNat` and
  `decimalMagnitude` on the printed decimals (the shortest decimal's
  significand digits and magnitude) and on the documented examples;
* the printers read back: `parseDecimalOutput` gives `toShortestDec`
  (with and without the `f` suffix), `readDecimalString` the encoding,
  and on an infinity or NaN `toShortestDecimal` (with and without the
  suffix) is `toHexString` and reads back through `parseHexOutput`,
  `Decimal.value` is the signed `Decimal.magnitude`, and `hexStringValue`
  (through `HexNum.value`) is the exact value;
* the small helpers (`absDiff`, `CType.toSuffix`, `Bridge.sfxType`) and the
  derived instances of `CType`, `CLiteral`, `ParseError`, `Grammar.Kind`,
  `Grammar.Suffix`, `DLit`, `Decimal` and `HexNum`, as known answers.
-/

def accepted : List String :=
  ["1.", ".5", "1e5", "1E+5f", "0X1P-2F", "0x.8p1", "0x1.p0", "00.e-0", "0x1.fp3", "12.34e-5",
    "0xA.bCp+10f", "0e0", "1.0L", "0x1p0L", "0.0120e5", "100e-3", "0.0", "1e-400", "1e400",
    "0x1p-1074", "0x1.fffffffffffffp1023", "4.9406564584124654e-324", "3.4028235e38f",
    "1.17549435e-38f", "0x1p-149f", "6.103515625e-05", "65504.0"]

def eqEx {ε α : Type} [BEq ε] [BEq α] : Except ε α → Except ε α → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

/-- The printed strings of the binary16, binary32 and binary64 edge corpora:
`(format, encoding, shortest decimal, hex)`. -/
def printed : List ((f : Format) × Bits f) :=
  ((floatCorpus ⟨5, 11⟩).map fun x => ⟨Format.binary16, BitVec.ofNat 16 x.toNat⟩) ++
  ((floatCorpus ⟨8, 24⟩).map fun x => ⟨Format.binary32, BitVec.ofNat 32 x.toNat⟩) ++
  ((floatCorpus ⟨11, 53⟩).map fun x => ⟨Format.binary64, BitVec.ofNat 64 x.toNat⟩)

def tally (what : String) (cs : List (String × Bool)) : IO (Nat × Nat) := do
  let bad := cs.filter (!·.2)
  for (n, _) in bad.take 10 do IO.println s!"  FAIL {what}: {n}"
  IO.println s!"  {what}: {cs.length} checked, {bad.length} failures"
  return (cs.length, bad.length)

def parseChecks : List (String × Bool) := Id.run do
  let mut cs : List (String × Bool) := []
  let strs := accepted ++ accepted.map ("-" ++ ·) ++ ["1", "0x1.0", "1e", "+-1.", "1.0ff", ""] ++
    (printed.flatMap fun ⟨f, b⟩ => [Literal.toShortestDecimal f b, Literal.toShortestDecimal f b true,
      Literal.toHexString f b])
  for s in strs do
    let viaDs := (parseCFloatDs s).map DLit.toCLiteral
    let viaCore := (Parse.coreDs s.toList).map Parse.readCore
    let valueOk := match parseCFloat s with
      | .ok l => l.value == (match l.kind with
          | .decimal => Literal.decimalValue l.mant l.exp
          | .hex => Literal.hexValue l.mant l.exp)
      | .error _ => true
    let signedOk := match parseSigned s with
      | .ok (neg, l) =>
        let b64 := (X86Float.F64.ofSignedLiteral? s).toOption.map (·.1.toBits)
        let b32 := (X86Float.F32.ofSignedLiteral? s).toOption.map (·.1.toBits)
        (l.type != .double || b64 == some (Literal.readSigned Format.binary64 neg l.value)) &&
        (l.type != .float || b32 == some (Literal.readSigned Format.binary32 neg l.value))
      | .error _ => true
    let bridgeOk :=
      eqEx ((X86Float.F64.ofSignedLiteral? s).map fun (x, fl) => (x.toBits, fl))
        (Literal.Bridge.signedLiteral Format.binary64 .double s) &&
      eqEx ((X86Float.F32.ofSignedLiteral? s).map fun (x, fl) => (x.toBits, fl))
        (Literal.Bridge.signedLiteral Format.binary32 .float s)
    cs := (s!"parse {s}", eqEx viaDs (parseCFloat s) && eqEx viaCore (Parse.core s.toList) &&
      valueOk && signedOk && bridgeOk) :: cs
  return cs

def printChecks : List (String × Bool) := Id.run do
  let mut cs : List (String × Bool) := []
  for ⟨f, b⟩ in printed do
    let fin := b.bexp != f.maxBExp
    let d := Literal.toShortestDec b
    let sd := Literal.toShortestDecimal f b
    let sh := Literal.toHexString f b
    let decOk := !fin || (
      Literal.parseDecimalOutput sd == some (d, false) &&
      Literal.parseDecimalOutput (Literal.toShortestDecimal f b true) == some (d, true) &&
      Literal.readDecimalString f sd == some b &&
      Literal.readSigned f d.neg d.magnitude == b &&
      d.value == (if d.neg then -d.magnitude else d.magnitude) &&
      Literal.Bridge.decimalLiteral? sd == some (d.neg, ⟨.decimal, d.m, d.e, .double⟩) &&
      Literal.Bridge.sigDigits sd == Literal.Bridge.sigDigitsNat d.m &&
      Literal.Bridge.decimalMagnitude sd == d.magnitude &&
      Literal.Bridge.decimalLiteral? sh == none && Literal.Bridge.sigDigits sh == 0 &&
      Literal.Bridge.decimalMagnitude sh == 0)
    let nonfinOk := fin || (sd == sh && Literal.toShortestDecimal f b true == sh &&
      Literal.parseHexOutput f sd == some b && Literal.parseDecimalOutput sd == none &&
      Literal.Bridge.decimalLiteral? sd == none)
    let hexOk := (!fin || Literal.hexStringValue sh == Bits.toRat? b) && nonfinOk
    cs := (s!"print {formatName f} 0x{b.toNat}", decOk && hexOk) :: cs
  -- `HexNum` and `Decimal` equality on distinct printed values
  let hs := (printed.take 40).filterMap fun ⟨f, b⟩ =>
    if b.bexp != f.maxBExp then some (Literal.parseHexNum (Literal.toHexString f b).toList) else none
  let ds := (printed.take 40).filterMap fun ⟨f, b⟩ =>
    if b.bexp != f.maxBExp then some (Literal.toShortestDec b) else none
  let distinctH := hs.zipIdx.all fun (h, i) => hs.zipIdx.all fun (h', j) => (h == h') == (i == j)
  let distinctD := ds.zipIdx.all fun (d, i) => ds.zipIdx.all fun (d', j) => (d == d') == (i == j)
  cs := cs ++ [("HexNum equality", distinctH), ("Decimal equality", distinctD)]
  return cs

def katChecks : List (String × Bool) := [
  ("sigDigits examples", [("0.0120e5", 2), ("-12.", 2), ("100e-3", 1), ("0.0", 1), ("0x1p0", 0),
      ("1", 0)].all fun (s, n) => Literal.Bridge.sigDigits s == n),
  ("sigDigitsNat", [(0, 1), (7, 1), (1200, 2), (100100, 4), (12345, 5)].all fun (m, n) =>
      Literal.Bridge.sigDigitsNat m == n),
  ("decimalMagnitude examples", Literal.Bridge.decimalMagnitude "0.0120e5" == 1200 &&
      Literal.Bridge.decimalMagnitude "-12." == 12 && Literal.Bridge.decimalMagnitude "1.5f" == 3 / 2 &&
      Literal.Bridge.decimalMagnitude "0x1p3" == 0),
  ("decimalLiteral?", Literal.Bridge.decimalLiteral? "-1.5L" == some (true, ⟨.decimal, 15, -1, .longDouble⟩) &&
      Literal.Bridge.decimalLiteral? "0x1p0" == none && Literal.Bridge.decimalLiteral? "1" == none),
  ("sfxType", Literal.Bridge.sfxType true == .float && Literal.Bridge.sfxType false == .double),
  ("signedLiteral wrong type", match Literal.Bridge.signedLiteral Format.binary64 .double "1.0f" with
      | .error (.wrongType .double .float) => true | _ => false),
  ("signedLiteral -0", eqEx (Literal.Bridge.signedLiteral Format.binary64 .double "-0.0")
      (.ok (0x8000000000000000#64, {}))),
  ("readSigned", Literal.readSigned Format.binary32 true 1 == 0xbf800000#32 &&
      Literal.readSigned Format.binary32 false (1 / 10) == 0x3dcccccd#32 &&
      Literal.readSigned Format.binary16 false 65520 == 0x7c00#16),
  ("decimalValue, hexValue", Literal.decimalValue 15 (-1) == 3 / 2 && Literal.hexValue 3 (-1) == 3 / 2 &&
      Literal.decimalValue 0 7 == 0 && Literal.hexValue 1 10 == 1024),
  ("hexStringValue", Literal.hexStringValue "0x1.8p+1" == some 3 &&
      Literal.hexStringValue "-0x0p+0" == some 0 && Literal.hexStringValue "inf" == none),
  ("HexNum value", (Literal.HexNum.value ⟨true, 1, [8], 1⟩) == -3 &&
      (Literal.HexNum.magnitude ⟨true, 1, [8], 1⟩) == 3),
  ("Decimal value", (Literal.Decimal.value ⟨true, 15, -1⟩) == -3 / 2 &&
      (Literal.Decimal.magnitude ⟨true, 15, -1⟩) == 3 / 2),
  ("readDecimalString", Literal.readDecimalString Format.binary64 "1e0" == some 0x3ff0000000000000#64 &&
      Literal.readDecimalString Format.binary64 "-0e0" == some 0x8000000000000000#64 &&
      Literal.readDecimalString Format.binary64 "1.0" == none &&
      Literal.readDecimalString Format.binary64 "0x1p0" == none),
  ("parseDecimalOutput", Literal.parseDecimalOutput "-1.25e-3f" == some (⟨true, 125, -5⟩, true) &&
      Literal.parseDecimalOutput "1e" == none && Literal.parseDecimalOutput "1.e0" == none &&
      Literal.parseDecimalOutput "1e0ff" == none),
  ("absDiff", Literal.absDiff 1 3 == 2 && Literal.absDiff 3 1 == 2 && Literal.absDiff (-1 / 2) (1 / 2) == 1 &&
      Literal.absDiff 5 5 == 0),
  ("CType.toSuffix", [CType.double, .float, .longDouble].map CType.toSuffix == [.none, .float, .long]),
  ("defaults", (default : CType) == .double && (default : CLiteral) == ⟨.decimal, 0, 0, .double⟩ &&
      (default : ParseError) == .syntax "" && (default : Grammar.Kind) == .decimal &&
      (default : Grammar.Suffix) == .none && (default : DLit).digits == [] &&
      (default : DLit).toCLiteral == ⟨.decimal, 0, 0, .double⟩),
  ("Suffix eq and repr", Grammar.Suffix.float != .long && Grammar.Suffix.none == .none &&
      reprStr Grammar.Suffix.long == "IEEEFloat.Grammar.Suffix.long"),
  ("DLit repr", reprStr ((parseCFloatDs "1.5f").toOption) ==
      "some { kind := IEEEFloat.Grammar.Kind.decimal, digits := ['1', '5'], exp := -1, type := IEEEFloat.CType.float }"),
  ("Decimal repr", reprStr (⟨false, 15, -1⟩ : Literal.Decimal) == "{ neg := false, m := 15, e := -1 }"),
  ("HexNum repr", reprStr (Literal.parseHexNum "0x1.8p+1".toList) ==
      "some { neg := false, lead := 1, frac := [8], exp := 1 }")]

/-- Returns (checks, failures). -/
def check : IO (Nat × Nat) := do
  IO.println "the format-generic literal layer"
  let rs ← [tally "parser" parseChecks, tally "printers read back" printChecks,
    tally "known answers" katChecks].mapM id
  return rs.foldl (fun (c, f) (c', f') => (c + c', f + f')) (0, 0)

end HardwareFloatTest.ParseUnit
