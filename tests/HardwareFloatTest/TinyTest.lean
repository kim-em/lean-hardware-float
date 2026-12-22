import X86Float
import HardwareFloatTest.TinyOracle
import HardwareFloatTest.Fault
import HardwareFloatTest.Hex

open IEEEFloat

/-!
# Exhaustive tests of the specification on tiny formats

Every operand (pair, triple) of a few tiny formats, in every rounding mode,
compared with the independent brute-force oracle `HardwareFloatTest.TinyOracle`:
result bits (NaN payloads and zero signs included) and all six flags.

`--fault <name>` applies a fault variant (`HardwareFloatTest.FaultKind`) to the
specification's outputs before comparison; the run must then fail.
-/

namespace HardwareFloatTest.Tiny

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
    (spec : List Nat → Res) (flagMask : Nat := PE) : Res :=
  match k with
  -- `native` perturbs the native path only, which the tiny formats do not have
  | .none | .native => spec ops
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
  | .flag => let r := spec ops; { r with flags := r.flags ^^^ flagMask }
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
  /-- Run the A64 fused-instruction triples in block `a64-tiny`. -/
  a64Fused : Bool := true
  /-- The flag that the `flag` fault flips: x86 `PE`, or A64 `IXC` for
  results carrying FPSR flags. -/
  flagMask : Nat := PE

structure St where
  checked : Nat := 0
  failures : Nat := 0
  reported : Nat := 0

def showRes (kind : OutKind) (r : Res) : String :=
  if r.flags &&& FAULT != 0 then s!"FAULT flags=0x{toHex (r.flags &&& 0x3F) 2}" else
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
  let got := applyFault cfg.fault kind src ops spec cfg.flagMask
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
              (fun | [a, b, c] => outF (Spec.fma x86Policy t.fmt rm (sb t a) (sb t b) (sb t c))
                   | _ => default)
              (fma T rm x y z) (fun _ => descr "fma" t rm [x, y, z])

def convertTest (S : TFmt) (D : Tables) : M Unit :=
  block "convert" s!"{S}->{D.t}" do
    for rm in modes do
      for a in [0:S.count] do
        check (.float D.t) S [a]
          (fun | [x] => outF (Spec.convert x86Policy rm S.fmt D.t.fmt (sb S x)) | _ => default)
          (convert S D rm a) (fun _ => descr s!"convert->{D.t}" S rm [a])

def ofIntTest (T : Tables) : M Unit :=
  block "ofInt" (toString T.t) do
    let t := T.t
    for rm in modes do
      for i in [0:601] do
        let n : Int := (i : Int) - 300
        check (.float t) t [] (fun _ => outF (Spec.ofInt x86Policy t.fmt rm n))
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
          (fun | [x] => let r := Spec.toInt x86Policy t.fmt .towardZero true w (sb t x); ⟨r.1.toNat, flagsNat r.2⟩
               | _ => default)
          (return cvtt t w a) (fun _ => descr s!"cvtt{w}" t none [a])

/-- Rounding to an integral value, `Spec.roundIntegral` at `x86Policy` and
the integer kernel `IEEEFloat.Fast.roundIntegralN`, in every mode, with and
without inexact, against the oracle.  Only for formats with
`fracBits ≤ bias` (every binary interchange format), where every integer
the rounding can produce is representable; in the others (`(2,3)`,
`(2,4)`) the largest finite values round to an integer that overflows. -/
def roundIntTest (t : TFmt) : M Unit := do
  if t.fb > t.bias then return
  block "roundInt" (toString t) do
    for rm in modes do
      for exact in [true, false] do
        for a in [0:t.count] do
          check (.float t) t [a]
            (fun | [x] => outF (Spec.roundIntegral x86Policy t.fmt rm exact (sb t x)) | _ => default)
            (roundIntegral t rm exact a)
            (fun _ => descr s!"roundIntegral exact={exact}" t rm [a])
  if t.fb ≤ t.bias then
    block "roundIntN" (toString t) do
      for rm in modes do
        for exact in [true, false] do
          for a in [0:t.count] do
            check (.float t) t [a]
              (fun | [x] => outF (IEEEFloat.Fast.roundIntegralN x86Policy t.fmt rm exact (sb t x))
                   | _ => default)
              (roundIntegral t rm exact a)
              (fun _ => descr s!"roundIntegralN exact={exact}" t rm [a])

/-- binary16 as a tiny format. -/
def binary16T : TFmt := ⟨5, 11⟩

/-! ## Conversions in the MXCSR environment -/

/-- Rounding-control settings (the modes an environment can select). -/
def envModes : List RoundingMode := [.nearestEven, .up, .down, .towardZero]

def rcOf : RoundingMode → RoundingControl
  | .up => .up | .down => .down | .towardZero => .towardZero | _ => .nearest

/-- Environments for the conversion checks: all masked, each of UE, OE, PE,
DE and IE unmasked, FTZ, FTZ with UE unmasked, DAZ. -/
def envSets : List (String × EnvSet) := [
  ("masked", {}), ("unmask-ue", { masks := 0x2F }), ("unmask-oe", { masks := 0x37 }),
  ("unmask-pe", { masks := 0x1F }), ("unmask-de", { masks := 0x3D }),
  ("unmask-ie", { masks := 0x3E }), ("ftz", { ftz := true }),
  ("ftz-unmask-ue", { ftz := true, masks := 0x2F }), ("daz", { daz := true })]

def EnvSet.toEnv (e : EnvSet) (rm : RoundingMode) : Env :=
  { rc := rcOf rm, ftz := e.ftz, daz := e.daz, masks := Flags.ofNat e.masks }

/-- An environment outcome as an oracle result (faults: bits `-1`, flag `FAULT`). -/
def outEnvF {f : Format} : Outcome (Bits f) → Res
  | .ok r fl => ⟨r.toNat, flagsNat fl⟩
  | .fault fl => ⟨-1, flagsNat fl ||| FAULT⟩

def binary64T : TFmt := ⟨11, 53⟩

/-- The binary64 encoding of a dyadic rational in binary64's normal range. -/
def b64Enc (q : Rat) : Nat := Id.run do
  let a := rabs q
  let mut k : Int := 0
  while pow2 (k + 1) ≤ a do k := k + 1
  while a < pow2 k do k := k - 1
  let m := (a / pow2 (k - 52)).floor.toNat
  return binary64T.enc (q < 0) (k + 1023).toNat (m - 2 ^ 52)

/-- binary64 sources for conversions to `D`: every positive finite value of
`D` and every midpoint between neighbours (including the midpoint between
`0` and the smallest subnormal, and between the largest finite value and
the next power of two), each with its binary64 neighbours, both signs;
then binary64 extremes (`2^-1074`, `2^-1022`, the largest finite value). -/
def b64Sources (D : Tables) : List Nat := Id.run do
  let pos := (D.V.toList.map (·.q)).filter (0 < ·)
  let ulp := pow2 (D.t.emin - (D.t.p - 1 : Nat))
  let top := pow2 (D.t.bias + 1)
  let mids := (ulp / 2) :: (top + D.maxF) / 2 :: top ::
    ((pos.zip (pos.drop 1)).map fun (x, y) => (x + y) / 2)
  let mut out : List Nat := []
  for q in pos ++ mids do
    let n := b64Enc q
    for m in [n - 1, n, n + 1] do
      out := m :: (m + binary64T.signBit) :: out
  return out ++ [1, 0x0010000000000000, 0x000FFFFFFFFFFFFF, 0x7FEFFFFFFFFFFFFF,
    0x8010000000000000, 0x7FF0000000000001, 0x7FF8000000000000]

/-- Integers for conversions to tiny formats: `[-40, 40]` and `±2^k`,
`±(2^k ± 1)` up to `2^70`. -/
def envInts : List Int :=
  ((List.range 81).map fun (i : Nat) => (i : Int) - 40) ++
    (List.range 71).flatMap fun k =>
      let x : Int := 2 ^ k
      [x, x + 1, x - 1, -x, -x - 1, -x + 1]

/-- Regression cases with outcomes worked out by hand:
`2^-1022` (binary64) to `(3,3)` with underflow unmasked is exact and tiny
for the destination, so it faults with UE alone (no PE); the integer `2^32`
to `(3,3)` with overflow unmasked is exact in the unbounded exponent range,
so it faults with OE alone.  Masked, each is UE PE resp. OE PE. -/
def envKnown : List (String × Res × Res) :=
  let t : Format := Format.tiny33
  let ue : Env := { masks := ⟨true, true, true, true, false, true⟩ }
  let oe : Env := { masks := ⟨true, true, true, false, true, true⟩ }
  [("convert binary64 2^-1022 -> (3,3) unmask-ue",
     outEnvF (EnvOps.convert Format.binary64 t ue (BitVec.ofNat 64 0x0010000000000000)),
     ⟨-1, UE ||| FAULT⟩),
   ("convert binary64 2^-1022 -> (3,3) masked",
     outEnvF (EnvOps.convert Format.binary64 t {} (BitVec.ofNat 64 0x0010000000000000)),
     ⟨0, UE ||| PE⟩),
   ("ofInt 2^32 -> (3,3) unmask-oe", outEnvF (EnvOps.ofInt t oe (2 ^ 32)), ⟨-1, OE ||| FAULT⟩),
   ("ofInt 2^32 -> (3,3) masked", outEnvF (EnvOps.ofInt t {} (2 ^ 32)), ⟨0x1C, OE ||| PE⟩)]

def envTest (tables : List Tables) : M Unit :=
  block "env" "conversions" do
    for (name, got, exp) in envKnown do
      check .int ⟨3, 3⟩ [] (fun _ => got) (return exp) (fun _ => name)
    for (eName, e) in envSets do
      for rm in envModes do
        let env := e.toEnv rm
        for D in tables do
          let d := D.t
          for S in formats do
            for a in [0:S.count] do
              check (.float d) S [a]
                (fun | [x] => outEnvF (EnvOps.convert S.fmt d.fmt env (sb S x)) | _ => default)
                (envConvert S D rm e a)
                (fun _ => descr s!"convert->{d} {eName}" S rm [a])
          for a in b64Sources D do
            check (.float d) binary64T [a]
              (fun | [x] => outEnvF (EnvOps.convert Format.binary64 d.fmt env (sb binary64T x))
                   | _ => default)
              (envConvert binary64T D rm e a)
              (fun _ => descr s!"convert->{d} {eName}" binary64T rm [a])
          for n in envInts do
            check (.float d) d [] (fun _ => outEnvF (EnvOps.ofInt d.fmt env n))
              (envOfInt D rm e n) (fun _ => s!"ofInt {d} {modeName rm} {eName} {n}")

def testFormat (T : Tables) : M Unit := do
  let t := T.t
  let f := t.fmt
  binop T "add" (.float t) true (fun rm a b => outF (Spec.add x86Policy f rm a b)) (add T)
  binop T "sub" (.float t) true (fun rm a b => outF (Spec.sub x86Policy f rm a b)) (sub T)
  binop T "mul" (.float t) true (fun rm a b => outF (Spec.mul x86Policy f rm a b)) (mul T)
  binop T "div" (.float t) true (fun rm a b => outF (Spec.div x86Policy f rm a b)) (div T)
  binop T "min" (.float t) false (fun _ a b => outF (SSE.min f a b)) (fun _ a b => return min T a b)
  binop T "max" (.float t) false (fun _ a b => outF (SSE.max f a b)) (fun _ a b => return max T a b)
  binop T "ucomi" .cmp false (fun _ a b => outCmp (Spec.compare x86Policy f false a b)) (fun _ a b => return ucomi T a b)
  binop T "comi" .cmp false (fun _ a b => outCmp (Spec.compare x86Policy f true a b)) (fun _ a b => return comi T a b)
  binop T "unordered" .int false
    (fun _ a b => let r := Spec.unordered x86Policy f a b; ⟨if r.1 then 1 else 0, flagsNat r.2⟩)
    (fun _ a b => return unordered T a b)
  unop T "sqrt" true (fun rm a => outF (Spec.sqrt x86Policy f rm a)) (sqrt T)
  unop T "neg" false (fun _ a => ⟨(Spec.neg f a).toNat, 0⟩) (fun _ a => return neg T a)
  unop T "abs" false (fun _ a => ⟨(Spec.abs f a).toNat, 0⟩) (fun _ a => return abs T a)
  ofIntTest T
  toIntTest t
  roundIntTest t

/-- Run every tiny-format test, then the named `extra` checks (each
returning its numbers of checks and failures, counted in the `TOTAL`
line; selected by `--only` by name).  Returns the process exit code:
0 pass, 1 mismatches, 3 oracle self-test failure, 4 nothing checked. -/
def run (cfg : Cfg) (extra : List (String × IO (Nat × Nat)) := []) : IO UInt32 := do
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
    IO.println "tiny conversions in the MXCSR environment"
    envTest tables
    IO.println "rounding to an integral value on binary16, every encoding"
    roundIntTest binary16T
    for (name, act) in extra do
      if ← wanted name then
        let (c, f) ← act
        modify fun s => { s with checked := s.checked + c, failures := s.failures + f }
  let ((), st) ← (prog.run cfg).run {}
  IO.println s!"TOTAL checked={st.checked} failures={st.failures} fault={cfg.fault.name}"
  if st.checked == 0 then
    IO.println "ERROR: nothing was checked"
    return 4
  return if st.failures == 0 then 0 else 1

end HardwareFloatTest.Tiny
