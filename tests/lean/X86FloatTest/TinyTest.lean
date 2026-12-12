import X86Float
import X86FloatTest.TinyOracle
import X86FloatTest.Fault
import X86FloatTest.Hex

/-!
# Exhaustive tests of the specification on tiny formats

Every operand (pair, triple) of a few tiny formats, in every rounding mode,
compared with the independent brute-force oracle `X86FloatTest.TinyOracle`:
result bits (NaN payloads and zero signs included) and all six flags.

`--fault <name>` applies a fault variant (`X86FloatTest.FaultKind`) to the
specification's outputs before comparison; the run must then fail.
-/

namespace X86FloatTest.Tiny

open X86Float

/-- Formats tested exhaustively (all well-formed). -/
def formats : List TFmt := [⟨3, 3⟩, ⟨2, 3⟩, ⟨3, 4⟩, ⟨4, 3⟩, ⟨2, 4⟩]

/-- Formats on which every fma triple is tested. -/
def fmaFormats : List TFmt := [⟨3, 3⟩, ⟨2, 3⟩, ⟨2, 4⟩]

def modes : List RoundingMode := [.nearestEven, .nearestAway, .up, .down, .towardZero, .odd]

def modeName : RoundingMode → String
  | .nearestEven => "nearestEven" | .nearestAway => "nearestAway" | .up => "up"
  | .down => "down" | .towardZero => "towardZero" | .odd => "odd"

def TFmt.fmt (t : TFmt) : Format := ⟨t.e, t.p⟩

/-- `toInt?` returning `none` is encoded as this value. -/
def noneInt : Int := -1000000007

/-- What a result is, for display and for fault injection. -/
inductive OutKind where
  /-- Bits of format `t`. -/
  | float (t : TFmt)
  /-- A `w`-bit integer (`cvtt`) or an `Option Int` (`toInt?`). -/
  | int
  /-- RFLAGS of a comparison. -/
  | cmp

def flagsNat (fl : Flags) : Nat :=
  flagIf fl.invalid IE ||| flagIf fl.denormal DE ||| flagIf fl.divByZero ZE |||
  flagIf fl.overflow OE ||| flagIf fl.underflow UE ||| flagIf fl.precision PE

def sb (t : TFmt) (n : Nat) : Bits t.fmt := BitVec.ofNat t.fmt.width n

def outF {f : Format} (r : Bits f × Flags) : Res := ⟨r.1.toNat, flagsNat r.2⟩

def outCmp (r : Spec.Cmp × Flags) : Res :=
  let c := match r.1 with | .unordered => 0x45 | .gt => 0 | .lt => 1 | .eq => 0x40
  ⟨c, flagsNat r.2⟩

/-- Apply a fault variant to the specification's outcome on `ops` (operands
of format `src`). -/
def applyFault (k : FaultKind) (kind : OutKind) (src : TFmt) (ops : List Nat)
    (spec : List Nat → Res) : Res :=
  match k with
  | .none => spec ops
  | .swap => match ops with
    | a :: b :: rest => spec (b :: a :: rest)
    | _ => spec ops
  | .ulp =>
    let r := spec ops
    match kind with
    | .float t =>
      let n := r.bits.toNat
      if t.isFinite n && !t.isZero n then { r with bits := r.bits + 1 } else r
    | .int => { r with bits := r.bits + 1 }
    | .cmp => r
  | .nanPayload =>
    let r := spec ops
    match kind with
    | .float t =>
      let n := r.bits.toNat
      if !t.isNaN n then r else
      let alt := if t == src then
          (ops.find? fun x => t.isNaN x && t.quiet x != n).map t.quiet
        else none
      { r with bits := (alt.getD (n ^^^ 1) : Nat) }
    | _ => r
  | .flag => let r := spec ops; { r with flags := r.flags ^^^ PE }
  | .zeroSign =>
    let r := spec ops
    match kind with
    | .float t =>
      let n := r.bits.toNat
      if t.isZero n then { r with bits := (t.flipSign n : Nat) } else r
    | _ => r

structure Cfg where
  fault : FaultKind := .none
  maxReport : Nat := 20
  only : Option (List String) := none
  quiet : Bool := false

structure St where
  checked : Nat := 0
  failures : Nat := 0
  reported : Nat := 0

def showRes (kind : OutKind) (r : Res) : String :=
  let b := match kind with
    | .float t => "0x" ++ toHex r.bits.toNat t.hexDigits
    | .cmp => "0x" ++ toHex r.bits.toNat 2
    | .int => if r.bits == noneInt then "none" else toString r.bits
  s!"{b} flags=0x{toHex r.flags 2}"

abbrev M := ReaderT Cfg (StateRefT St IO)

/-- Compare one case. -/
@[inline] def check (kind : OutKind) (src : TFmt) (ops : List Nat) (spec : List Nat → Res)
    (oracle : Except String Res) (describe : Unit → String) : M Unit := do
  let cfg ← read
  let got := applyFault cfg.fault kind src ops spec
  let ok := match oracle with | .ok r => r == got | .error _ => false
  if ok then
    modify fun s => { s with checked := s.checked + 1 }
  else
    let s ← get
    set { s with checked := s.checked + 1, failures := s.failures + 1,
                 reported := s.reported + 1 }
    if s.reported < cfg.maxReport then
      let exp := match oracle with
        | .ok r => showRes kind r
        | .error e => s!"ORACLE ERROR {e}"
      IO.println s!"MISMATCH {describe ()}: expected {exp}, got {showRes kind got}"

def hexOp (t : TFmt) (n : Nat) : String := "0x" ++ toHex n t.hexDigits

def descr (name : String) (t : TFmt) (rm : Option RoundingMode) (ops : List Nat) : String :=
  let m := match rm with | some m => s!" {modeName m}" | none => ""
  s!"{name} {t}{m} {" ".intercalate (ops.map (hexOp t))}"

def wanted (name : String) : M Bool := do
  match (← read).only with
  | none => return true
  | some l => return l.contains name

/-- Run a block of checks, printing a summary line. -/
def block (name : String) (fmtDesc : String) (body : M Unit) : M Unit := do
  if !(← wanted name) then return
  let s0 ← get
  let t0 ← IO.monoMsNow
  body
  let s1 ← get
  let t1 ← IO.monoMsNow
  if !(← read).quiet || s1.failures != s0.failures then
    IO.println s!"  {name} {fmtDesc}: {s1.checked - s0.checked} checked, \
      {s1.failures - s0.failures} failures ({t1 - t0} ms)"

def binop (T : Tables) (name : String) (kind : OutKind) (useRm : Bool)
    (spec : RoundingMode → Bits T.t.fmt → Bits T.t.fmt → Res)
    (oracle : RoundingMode → Nat → Nat → Except String Res) : M Unit :=
  block name (toString T.t) do
    let t := T.t
    for rm in (if useRm then modes else [.nearestEven]) do
      for a in [0:t.count] do
        for b in [0:t.count] do
          check kind t [a, b]
            (fun | [x, y] => spec rm (sb t x) (sb t y) | _ => default)
            (oracle rm a b) (fun _ => descr name t (if useRm then some rm else none) [a, b])

def unop (T : Tables) (name : String) (useRm : Bool)
    (spec : RoundingMode → Bits T.t.fmt → Res)
    (oracle : RoundingMode → Nat → Except String Res) : M Unit :=
  block name (toString T.t) do
    let t := T.t
    for rm in (if useRm then modes else [.nearestEven]) do
      for a in [0:t.count] do
        check (.float t) t [a] (fun | [x] => spec rm (sb t x) | _ => default)
          (oracle rm a) (fun _ => descr name t (if useRm then some rm else none) [a])

def fmaTest (T : Tables) : M Unit :=
  block "fma" (toString T.t) do
    let t := T.t
    for rm in modes do
      for x in [0:t.count] do
        for y in [0:t.count] do
          for z in [0:t.count] do
            check (.float t) t [x, y, z]
              (fun | [a, b, c] => outF (Spec.fma t.fmt rm (sb t a) (sb t b) (sb t c))
                   | _ => default)
              (fma T rm x y z) (fun _ => descr "fma" t rm [x, y, z])

def convertTest (S : TFmt) (D : Tables) : M Unit :=
  block "convert" s!"{S}->{D.t}" do
    for rm in modes do
      for a in [0:S.count] do
        check (.float D.t) S [a]
          (fun | [x] => outF (Spec.convert S.fmt D.t.fmt rm (sb S x)) | _ => default)
          (convert S D rm a) (fun _ => descr s!"convert->{D.t}" S rm [a])

def ofIntTest (T : Tables) : M Unit :=
  block "ofInt" (toString T.t) do
    let t := T.t
    for rm in modes do
      for i in [0:601] do
        let n : Int := (i : Int) - 300
        check (.float t) t [] (fun _ => outF (Spec.ofInt t.fmt rm n))
          (ofInt T rm n) (fun _ => s!"ofInt {t} {modeName rm} {n}")

def toIntTest (t : TFmt) : M Unit := do
  block "toInt" (toString t) do
    for w in [4, 8] do
      let ranges : List (Int × Int) :=
        [(-(2 ^ (w - 1) : Nat), 2 ^ (w - 1) - 1), (0, 2 ^ w - 1), (-3, 5)]
      for (lo, hi) in ranges do
        for a in [0:t.count] do
          let enc (o : Option Int) : Res := ⟨o.getD noneInt, 0⟩
          check .int t [a] (fun | [x] => enc (Spec.toInt? t.fmt lo hi (sb t x)) | _ => default)
            (return enc (toInt? t lo hi a)) (fun _ => descr s!"toInt?[{lo},{hi}]" t none [a])
  block "cvtt" (toString t) do
    for w in [2, 3, 4, 8] do
      for a in [0:t.count] do
        check .int t [a]
          (fun | [x] => let r := Spec.cvtt t.fmt w (sb t x); ⟨r.1.toNat, flagsNat r.2⟩
               | _ => default)
          (return cvtt t w a) (fun _ => descr s!"cvtt{w}" t none [a])

def testFormat (T : Tables) : M Unit := do
  let t := T.t
  let f := t.fmt
  binop T "add" (.float t) true (fun rm a b => outF (Spec.add f rm a b)) (add T)
  binop T "sub" (.float t) true (fun rm a b => outF (Spec.sub f rm a b)) (sub T)
  binop T "mul" (.float t) true (fun rm a b => outF (Spec.mul f rm a b)) (mul T)
  binop T "div" (.float t) true (fun rm a b => outF (Spec.div f rm a b)) (div T)
  binop T "min" (.float t) false (fun _ a b => outF (Spec.min f a b)) (fun _ a b => return min T a b)
  binop T "max" (.float t) false (fun _ a b => outF (Spec.max f a b)) (fun _ a b => return max T a b)
  binop T "ucomi" .cmp false (fun _ a b => outCmp (Spec.ucomi f a b)) (fun _ a b => return ucomi T a b)
  binop T "comi" .cmp false (fun _ a b => outCmp (Spec.comi f a b)) (fun _ a b => return comi T a b)
  unop T "sqrt" true (fun rm a => outF (Spec.sqrt f rm a)) (sqrt T)
  unop T "neg" false (fun _ a => ⟨(Spec.neg f a).toNat, 0⟩) (fun _ a => return neg T a)
  unop T "abs" false (fun _ a => ⟨(Spec.abs f a).toNat, 0⟩) (fun _ a => return abs T a)
  ofIntTest T
  toIntTest t

/-- Run every tiny-format test.  Returns the process exit code: 0 pass,
1 mismatches, 3 oracle self-test failure, 4 nothing checked. -/
def run (cfg : Cfg) : IO UInt32 := do
  let tables := formats.map mkTables
  for T in tables do
    if !T.sorted then
      -- an internal oracle error, not a mismatch of the specification
      IO.println s!"TOTAL checked=0 failures=0 errors=1 (oracle self-test failed: {T.t} not sorted)"
      return 3
  let prog : M Unit := do
    for T in tables do
      IO.println s!"tiny format {T.t}"
      testFormat T
      if fmaFormats.contains T.t then fmaTest T
    IO.println "tiny conversions"
    for S in formats do
      for D in tables do
        convertTest S D
  let ((), st) ← (prog.run cfg).run {}
  IO.println s!"TOTAL checked={st.checked} failures={st.failures} fault={cfg.fault.name}"
  if st.checked == 0 then
    IO.println "ERROR: nothing was checked"
    return 4
  return if st.failures == 0 then 0 else 1

end X86FloatTest.Tiny
