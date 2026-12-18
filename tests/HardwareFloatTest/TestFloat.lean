import X86Float
import HardwareFloatTest.Fault
import HardwareFloatTest.Hex
import HardwareFloatTest.Rng

open IEEEFloat

/-!
# Berkeley TestFloat harness

Runs `testfloat_gen` (Berkeley TestFloat 3, BSD; built by
`scripts/fetch-testfloat.sh`) as an external oracle, parses each generated
test case and compares it with the specification at `x86Policy`.  No TestFloat or SoftFloat
code is used; only the generator's output is read.

Contract (see `tests/ORACLES.md`):
* float results: bits compared, except that when TestFloat's result is a
  NaN we only require a NaN of the same format (payloads excluded);
* float→integer (truncating, `-rminMag -exact`): when TestFloat signals
  invalid we require `Spec.toInt? = none` (the integer it returns follows
  SoftFloat's own overflow convention and is not compared); otherwise
  `toInt? = some v` with `v` equal to TestFloat's integer;
* flags: invalid, divide-by-zero, overflow, underflow, inexact compared
  exactly; our denormal-operand flag is dropped (SoftFloat has none);
* one exemption: for `mulAdd` with `±0 × ±∞` (either order) and a
  quiet-NaN addend, SoftFloat 3 raises invalid (`s_mulAddF16/32/64.c`,
  label `infProdArg`, in every specialization) while the SDM (Vol. 1
  §14.5.2, Table 14-17) and `Spec.fma` do not.  There the invalid flag is
  not compared (on either side); the result and the other flags are.
  This case is checked against hardware instead (`hwdiff`).  These cases
  are counted and reported (`ie-exempt=`), never skipped.

Underflow tininess is detected after rounding (`-tininessafter`, the x86
rule).
-/
namespace HardwareFloatTest.TestFloat
open X86Float

/-! ## Function table -/

/-- An operand or result kind on the generator interface. -/
inductive Arg where
  | float (f : Format) (name : String)
  | int (signed : Bool) (w : Nat)
  | bool
  /-- An x87 80-bit extended encoding (`X86Float.X87.Ext.toBits`, TestFloat's
  `extF80`: 20 hex digits, sign and exponent then the 64-bit significand
  with its explicit integer bit). -/
  | x80

def Arg.isFloat : Arg → Bool | .float .. => true | _ => false

/-- Our side's outcome: result bits (`none` only for a float→integer
conversion with no value, i.e. `toInt? = none`) and MXCSR flags. -/
structure Ours where
  result : Option Nat
  flags : Nat
deriving Repr, Inhabited, BEq

structure Func where
  /-- testfloat_gen function name. -/
  name : String
  args : List Arg
  res : Arg
  /-- Does the result depend on the rounding mode? -/
  rounding : Bool := true
  /-- Float→integer: run in `-rminMag -exact` only. -/
  toInt : Bool := false
  /-- Cases whose invalid flag is not compared (`mulAdd` `±0 × ±∞ + qNaN`,
  where SoftFloat raises invalid and the SDM does not; see the module doc). -/
  ieExempt : Array Nat → Bool := fun _ => false
  /-- If set, the rounding modes (testfloat_gen names) the function runs
  in, instead of the default set (used for the x87 functions, which have
  the four x87 rounding modes, and whose conversions to integer run in
  each of them). -/
  modeSet : Option (List String) := none
  /-- Cases not checked here but counted (`excluded=`): x87 operands that
  are not canonical encodings, which are checked against hardware. -/
  excluded : Array Nat → Bool := fun _ => false
  /-- For `extF80`: the rounding precision (`-precision32`, `-precision64`;
  `none` is testfloat_gen's default, 80). -/
  rp : Option Nat := none
  eval : RoundingMode → Array Nat → Ours

/-- The name a function is selected by (`--funcs`, `--exclude`): the
testfloat_gen name, with `/rp32` or `/rp64` for a rounding precision. -/
def Func.key (fn : Func) : String :=
  match fn.rp with
  | some p => s!"{fn.name}/rp{p}"
  | none => fn.name

def bits (f : Format) (x : Nat) : Bits f := BitVec.ofNat _ x

def outF {f : Format} (r : Bits f × Flags) : Ours := ⟨some r.1.toNat, (IEEEFloat.Flags.toNat r.2)⟩

def outB (r : Bool × Flags) : Ours := ⟨some (if r.1 then 1 else 0), (IEEEFloat.Flags.toNat r.2)⟩

def signedOf (w x : Nat) : Int := if x < 2 ^ (w - 1) then x else (x : Int) - 2 ^ w

/-- Spec form of float→integer with range `[lo, hi]` at width `w`. -/
def toIntOurs (f : Format) (signed : Bool) (w : Nat) (a : Bits f) : Ours :=
  let (lo, hi) : Int × Int :=
    if signed then (-(2 ^ (w - 1) : Int), 2 ^ (w - 1) - 1) else (0, 2 ^ w - 1)
  match Spec.toInt? f lo hi a with
  | none => ⟨none, Flags.toNat { invalid := true }⟩
  | some t => ⟨some (BitVec.ofInt w t).toNat,
      Flags.toNat { precision := decide ((t : Rat) ≠ (decode a).rat) }⟩

/-! Comparison predicates not in the specification, built from `Spec.cmp`
(test model only). -/

def eqSignaling (f : Format) (a b : Bits f) : Bool × Flags :=
  (Spec.cmp f a b == .eq, { invalid := a.isNaN || b.isNaN })
def ltQuiet (f : Format) (a b : Bits f) : Bool × Flags :=
  (Spec.cmp f a b == .lt, { invalid := a.isSNaN || b.isSNaN })
def leQuiet (f : Format) (a b : Bits f) : Bool × Flags :=
  (Spec.cmp f a b == .lt || Spec.cmp f a b == .eq, { invalid := a.isSNaN || b.isSNaN })

def formats : List (Format × String) :=
  [(Format.binary16, "f16"), (Format.binary32, "f32"), (Format.binary64, "f64")]

def ints : List (Bool × Nat × String) :=
  [(true, 32, "i32"), (true, 64, "i64"), (false, 32, "ui32"), (false, 64, "ui64")]

def intOf (signed : Bool) (w x : Nat) : Int := if signed then signedOf w x else x

/-- `x × y + z` with one of `x, y` a zero and the other an infinity, and `z`
a quiet NaN: SoftFloat raises invalid here, the SDM does not. -/
def zeroInfQNaN (f : Format) (x y z : Nat) : Bool :=
  let vx := decode (bits f x)
  let vy := decode (bits f y)
  ((vx.isZero && vy.isInf) || (vx.isInf && vy.isZero)) && (decode (bits f z)).isQNaN

def funcsFor (f : Format) (n : String) : List Func :=
  let F := Arg.float f n
  let a1 (g : Bits f → Bits f × Flags) : RoundingMode → Array Nat → Ours :=
    fun _ v => outF (g (bits f v[0]!))
  [ { name := s!"{n}_add", args := [F, F], res := F,
      eval := fun rm v => outF (Spec.add x86Policy f rm (bits f v[0]!) (bits f v[1]!)) },
    { name := s!"{n}_sub", args := [F, F], res := F,
      eval := fun rm v => outF (Spec.sub x86Policy f rm (bits f v[0]!) (bits f v[1]!)) },
    { name := s!"{n}_mul", args := [F, F], res := F,
      eval := fun rm v => outF (Spec.mul x86Policy f rm (bits f v[0]!) (bits f v[1]!)) },
    { name := s!"{n}_div", args := [F, F], res := F,
      eval := fun rm v => outF (Spec.div x86Policy f rm (bits f v[0]!) (bits f v[1]!)) },
    { name := s!"{n}_sqrt", args := [F], res := F,
      eval := fun rm v => a1 (Spec.sqrt x86Policy f rm) rm v },
    { name := s!"{n}_mulAdd", args := [F, F, F], res := F,
      eval := fun rm v => outF (Spec.fma x86Policy f rm (bits f v[0]!) (bits f v[1]!) (bits f v[2]!))
      ieExempt := fun v => zeroInfQNaN f v[0]! v[1]! v[2]! },
    { name := s!"{n}_eq", args := [F, F], res := .bool, rounding := false,
      eval := fun _ v => outB (Spec.eq x86Policy f (bits f v[0]!) (bits f v[1]!)) },
    { name := s!"{n}_le", args := [F, F], res := .bool, rounding := false,
      eval := fun _ v => outB (Spec.le x86Policy f (bits f v[0]!) (bits f v[1]!)) },
    { name := s!"{n}_lt", args := [F, F], res := .bool, rounding := false,
      eval := fun _ v => outB (Spec.lt x86Policy f (bits f v[0]!) (bits f v[1]!)) },
    { name := s!"{n}_eq_signaling", args := [F, F], res := .bool, rounding := false,
      eval := fun _ v => outB (eqSignaling f (bits f v[0]!) (bits f v[1]!)) },
    { name := s!"{n}_le_quiet", args := [F, F], res := .bool, rounding := false,
      eval := fun _ v => outB (leQuiet f (bits f v[0]!) (bits f v[1]!)) },
    { name := s!"{n}_lt_quiet", args := [F, F], res := .bool, rounding := false,
      eval := fun _ v => outB (ltQuiet f (bits f v[0]!) (bits f v[1]!)) } ] ++
  (formats.filter (·.2 != n)).map (fun (g, m) =>
    { name := s!"{n}_to_{m}", args := [F], res := .float g m,
      eval := fun rm v => outF (Spec.convert x86Policy rm f g (bits f v[0]!)) }) ++
  ints.map (fun (s, w, m) =>
    { name := s!"{m}_to_{n}", args := [.int s w], res := F,
      eval := fun rm v => outF (Spec.ofInt x86Policy f rm (intOf s w v[0]!)) }) ++
  ints.map (fun (s, w, m) =>
    { name := s!"{n}_to_{m}", args := [F], res := .int s w, toInt := true,
      eval := fun _ v => toIntOurs f s w (bits f v[0]!) })

def funcs : List Func := formats.flatMap fun (f, n) => funcsFor f n

/-- Rounding modes with their testfloat_gen options. -/
def modes : List (RoundingMode × String) :=
  [(.nearestEven, "near_even"), (.towardZero, "minMag"), (.down, "min"), (.up, "max"),
   (.nearestAway, "near_maxMag"), (.odd, "odd")]

/-! ## Flags and fault injection -/

/-- SoftFloat's exception byte (inexact 1, underflow 2, overflow 4,
infinite 8, invalid 16) as MXCSR bits (IE 1, ZE 4, OE 8, UE 16, PE 32). -/
def sfToMxcsr (b : Nat) : Nat :=
  (if b &&& 16 != 0 then 1 else 0) + (if b &&& 8 != 0 then 4 else 0) +
  (if b &&& 4 != 0 then 8 else 0) + (if b &&& 2 != 0 then 16 else 0) +
  (if b &&& 1 != 0 then 32 else 0)

def fIsNaN (f : Format) (x : Nat) : Bool := (bits f x).isNaN
def fIsZero (f : Format) (x : Nat) : Bool := (decode (bits f x)).isZero
def fIsFiniteNonzero (f : Format) (x : Nat) : Bool :=
  match decode (bits f x) with
  | .finite _ be m => be != 0 || m != 0
  | _ => false

/-- The class of an 80-bit x87 encoding. -/
def xCls (x : Nat) : XClass := XBits.cls (f := Format.x87) (BitVec.ofNat 80 x)
def xIsNaN (x : Nat) : Bool := xCls x == .canonical .qnan || xCls x == .canonical .snan
def xIsZero (x : Nat) : Bool := xCls x == .canonical .zero
def xIsFiniteNonzero (x : Nat) : Bool :=
  xCls x == .canonical .normal || xCls x == .canonical .subnormal

/-- Our side, with a fault variant applied (see `FaultKind`). -/
def evalFault (k : FaultKind) (fn : Func) (rm : RoundingMode) (v : Array Nat) : Ours :=
  match k with
  -- `native` perturbs the native path only, which TestFloat does not run
  | .none | .native => fn.eval rm v
  | .swap => fn.eval rm (if v.size ≥ 2 then (v.set! 0 v[1]!).set! 1 v[0]! else v)
  | .flag => let o := fn.eval rm v; { o with flags := o.flags ^^^ 0x20 }
  | .ulp =>
    let o := fn.eval rm v
    match fn.res, o.result with
    | .float f _, some r => if fIsFiniteNonzero f r then { o with result := some (r + 1) } else o
    | .x80, some r => if xIsFiniteNonzero r then { o with result := some (r ^^^ 1) } else o
    | .int _ w, some r => { o with result := some ((r + 1) % 2 ^ w) }
    | _, _ => o
  | .nanPayload =>
    let o := fn.eval rm v
    match fn.res, o.result with
    | .float f _, some r => if fIsNaN f r then { o with result := some (r ^^^ 1) } else o
    | .x80, some r => if xIsNaN r then { o with result := some (r ^^^ 1) } else o
    | _, _ => o
  | .zeroSign =>
    let o := fn.eval rm v
    match fn.res, o.result with
    | .float f _, some r =>
      if fIsZero f r then { o with result := some (r ^^^ 2 ^ (f.width - 1)) } else o
    | .x80, some r => if xIsZero r then { o with result := some (r ^^^ 2 ^ 79) } else o
    | _, _ => o

/-! ## Checking one case -/

def argDigits : Arg → Nat
  | .float f _ => f.width / 4
  | .int _ w => w / 4
  | .bool => 1
  | .x80 => 20

/-- Compare a parsed case; `none` if it agrees, else a description.  For
the documented exemption (`Func.ieExempt`) the invalid flag is not
compared. -/
def check (k : FaultKind) (fn : Func) (rm : RoundingMode) (ops : Array Nat) (exp expFl : Nat) :
    Option String :=
  let o := evalFault k fn rm ops
  let eFl := sfToMxcsr expFl
  let adj := fn.ieExempt ops
  let eFl := if adj then eFl &&& 0x3E else eFl
  -- drop the denormal-operand flag, and IE where exempt
  let oFl := o.flags &&& (if adj then 0x3C else 0x3D)
  let resOk := match fn.res, o.result with
    | .float f _, some r => if fIsNaN f exp then fIsNaN f r else r == exp
    | .x80, some r => if xIsNaN exp then xIsNaN r else r == exp
    | .int .., r => if eFl &&& 1 != 0 then r.isNone else r == some exp
    | .bool, some r => r == exp
    | _, none => false
  if resOk && oFl == eFl then none else
  let d := argDigits fn.res
  let ourR := match o.result with | some r => toHex r d | none => "none"
  some s!"ops={" ".intercalate (ops.toList.zip fn.args |>.map fun (x, a) => toHex x (argDigits a))} \
    testfloat={toHex exp d} flags={toHex eFl 2}{if adj then " (IE not compared)" else ""} \
    ours={ourR} flags={toHex oFl 2}"

/-! ## Running the generator -/

structure Config where
  gen : System.FilePath := "tests/.lake/testfloat/testfloat_gen"
  /-- Cases requested per function and mode (raised to the generator's
  minimum); `0` means the minimum, i.e. one full level-1 sweep. -/
  n : Nat := 0
  level : Nat := 1
  seed : Nat := 1
  /-- If nonzero, check a seeded uniform random sample of about this many
  of each run's cases instead of all of them. -/
  sample : Nat := 0
  fault : FaultKind := .none
  funcs : Option (List String) := none
  exclude : List String := []
  modes : Option (List String) := none
  jobs : Nat := 4
  maxReport : Nat := 5
  quiet : Bool := false
  /-- `x86` (the default: the specification at `x86Policy`, tininess after rounding),
  `a64` (`HardwareFloatTest.TestFloatA64`: tininess before rounding) or `f128`
  (`HardwareFloatTest.TestFloatF128`: binary128, tininess before rounding). -/
  arch : String := "x86"
  /-- For `a64`: `spec` or `ref`; for `f128`: `spec` or `api`. -/
  model : String := "spec"
  /-- The function table (set from `arch` and `model` by the main program). -/
  table : List Func := HardwareFloatTest.TestFloat.funcs

structure Job where
  fn : Func
  rm : RoundingMode
  rmName : String

def Job.label (j : Job) : String :=
  s!"{j.fn.name} -r{j.rmName}{match j.fn.rp with | some p => s!" -precision{p}" | none => ""}"

structure JobResult where
  generated : Nat := 0
  checked : Nat := 0
  failures : Nat := 0
  /-- Cases checked with the invalid flag exempt (`Func.ieExempt`). -/
  exempt : Nat := 0
  /-- Cases not checked (`Func.excluded`). -/
  excluded : Nat := 0
  reports : Array String := #[]
  error : Option String := none
  ms : Nat := 0

def genArgs (cfg : Config) (j : Job) (n : Nat) : Array String :=
  #["-seed", toString cfg.seed, "-level", toString cfg.level, "-n", toString n,
    (if cfg.arch == "a64" || cfg.arch == "f128" then "-tininessbefore" else "-tininessafter"), s!"-r{j.rmName}"] ++ (if j.fn.toInt then #["-exact"] else #[]) ++
    (match j.fn.rp with | some p => #[s!"-precision{p}"] | none => #[]) ++
    #[j.fn.name]

/-- Ask the generator for its minimum case count (it refuses fewer). -/
def minCases (cfg : Config) (j : Job) : IO (Except String Nat) := do
  let out ← IO.Process.output { cmd := cfg.gen.toString, args := genArgs cfg j 1 }
  if out.exitCode == 0 then return .ok 1
  match out.stderr.splitOn "minimum is " with
  | [_, s] => match (s.takeWhile Char.isDigit).toString.toNat? with
    | some m => return .ok m
    | none => return .error out.stderr
  | _ => return .error out.stderr

def parseTok (s : String) : Option Nat := ofHex? s

def runJob (cfg : Config) (j : Job) : IO JobResult := do
  let t0 ← IO.monoMsNow
  let mn ← match ← minCases cfg j with
    | .ok m => pure m
    | .error e => return { error := some s!"{j.label}: testfloat_gen: {e.trimAscii}" }
  let n := max cfg.n mn
  let spawnArgs : IO.Process.SpawnArgs :=
    { cmd := cfg.gen.toString, args := genArgs cfg j n
      stdout := .piped, stderr := .piped, stdin := .null }
  let child ← IO.Process.spawn spawnArgs
  let nArgs := j.fn.args.length
  let mut r : JobResult := {}
  let mut g := Rng.ofSeed (Rng.deriveSeed cfg.seed.toUInt64 j.label)
  repeat
    let line ← child.stdout.getLine
    if line.isEmpty then break
    r := { r with generated := r.generated + 1 }
    if cfg.sample != 0 && cfg.sample < n then
      let (x, g') := g.below n
      g := g'
      if x ≥ cfg.sample then continue
    let toks := (line.trimAscii.toString.splitOn " ").toArray
    if toks.size != nArgs + 2 then
      r := { r with error := some s!"{j.label}: bad line: {line.trimAscii}" }
      break
    let some vals := toks.mapM parseTok
      | r := { r with error := some s!"{j.label}: bad line: {line.trimAscii}" }; break
    if j.fn.excluded (vals.extract 0 nArgs) then
      r := { r with excluded := r.excluded + 1 }
      continue
    r := { r with checked := r.checked + 1 }
    if j.fn.ieExempt (vals.extract 0 nArgs) then r := { r with exempt := r.exempt + 1 }
    match check cfg.fault j.fn j.rm (vals.extract 0 nArgs) vals[nArgs]! vals[nArgs + 1]! with
    | none => pure ()
    | some msg =>
      r := { r with failures := r.failures + 1 }
      if r.reports.size < cfg.maxReport then
        r := { r with reports := r.reports.push s!"MISMATCH {j.label} seed={cfg.seed}: {msg}" }
  -- On a malformed line the rest of the output is not read: stop the
  -- generator (it could otherwise block on a full stdout pipe and never
  -- exit), drain what it already wrote, and reap it.  The job reports an
  -- infrastructure error either way.
  if r.error.isSome then
    try child.kill catch _ => pure ()
    discard <| child.stdout.readToEnd
  let err ← child.stderr.readToEnd
  let code ← child.wait
  if code != 0 && r.error.isNone then
    r := { r with error := some s!"{j.label}: testfloat_gen exited {code}: {err.trimAscii}" }
  if r.error.isNone && r.generated != n then
    r := { r with error := some s!"{j.label}: expected {n} cases, got {r.generated}" }
  let t1 ← IO.monoMsNow
  return { r with ms := t1 - t0 }

/-- The rounding modes of the A64 FPCR (`RMode`). -/
def a64Modes : List String := ["near_even", "minMag", "min", "max"]

def selectJobs (cfg : Config) : List Job :=
  let fs := cfg.table.filter fun fn =>
    cfg.funcs.all (·.contains fn.key) && !cfg.exclude.contains fn.key
  let a64 := cfg.arch == "a64"
  fs.flatMap fun fn =>
    -- x86: float to integer only truncating (`cvtt*`); A64: the five
    -- instruction rounding modes (`fcvtz* fcvtn* fcvta* fcvtm* fcvtp*`)
    -- x87 (`Func.modeSet`): the listed modes, narrowed by `--modes`
    let ms : List (RoundingMode × String) := if let some l := fn.modeSet then
        modes.filter fun (m : RoundingMode × String) =>
          l.contains m.2 && (!fn.rounding || cfg.modes.all (·.contains m.2))
      else if fn.toInt then
        (if a64 then modes.filter (·.2 != "odd") else modes.filter (·.2 == "minMag"))
      else if fn.rounding then
        (if a64 then modes.filter (a64Modes.contains ·.2) else modes)
      else modes.filter (·.2 == "near_even")
    let ms := if fn.modeSet.isSome then ms else ms.filter fun m =>
      !fn.rounding || (fn.toInt && !a64) || cfg.modes.all (·.contains m.2)
    ms.map fun (rm, s) => ⟨fn, rm, s⟩

def run (cfg : Config) : IO UInt32 := do
  let jobs := (selectJobs cfg).toArray
  IO.println s!"testfloat: arch={cfg.arch} model={cfg.model} gen={cfg.gen} level={cfg.level} n={cfg.n} seed={cfg.seed} \
    sample={cfg.sample} fault={cfg.fault.name} jobs={jobs.size}"
  if jobs.isEmpty then IO.println "ERROR: no functions selected"; return 2
  let t0 ← IO.monoMsNow
  let mut checked := 0
  let mut failures := 0
  let mut exempt := 0
  let mut excluded := 0
  let mut errors := 0
  let mut reported := 0
  let mut i := 0
  while i < jobs.size do
    let batch := jobs.extract i (i + max 1 cfg.jobs)
    i := i + batch.size
    let tasks ← batch.mapM fun j => IO.asTask (runJob cfg j) .dedicated
    for (j, t) in batch.zip tasks do
      let r ← match ← IO.wait t with
        | .ok r => pure r
        | .error e => pure { error := some s!"{j.label}: {e}" }
      if let some e := r.error then
        IO.println s!"ERROR {e}"
        errors := errors + 1
      for m in r.reports do
        if reported < 4 * cfg.maxReport then
          IO.println m
          reported := reported + 1
      if !cfg.quiet then
        IO.println s!"{j.label}: generated={r.generated} checked={r.checked} \
          failures={r.failures} ie-exempt={r.exempt}{if r.excluded > 0 then s!" excluded={r.excluded}" else ""} time={r.ms}ms"
      checked := checked + r.checked
      exempt := exempt + r.exempt
      excluded := excluded + r.excluded
      failures := failures + r.failures
  let t1 ← IO.monoMsNow
  IO.println s!"TOTAL checked={checked} failures={failures} ie-exempt={exempt} excluded={excluded} errors={errors} \
    time={(t1 - t0) / 1000}s"
  -- exit status: 0 pass, 1 mismatches only, 2 usage, 3 infrastructure
  -- (generator missing or failing, malformed lines), 4 nothing checked
  if errors > 0 then return 3
  if checked == 0 then IO.println "ERROR: nothing was checked"; return 4
  return if failures == 0 then 0 else 1

partial def parseArgs (args : List String) (cfg : Config := {}) : Except String Config :=
  let nat (k v : String) (r : List String) (set : Nat → Config) :=
    match v.toNat? with
    | some n => parseArgs r (set n)
    | none => .error s!"bad {k} {v}"
  match args with
  | [] => .ok cfg
  | "--gen" :: v :: r => parseArgs r { cfg with gen := v }
  | "--n" :: v :: r => nat "--n" v r fun n => { cfg with n := n }
  | "--level" :: v :: r => nat "--level" v r fun n => { cfg with level := n }
  | "--seed" :: v :: r => nat "--seed" v r fun n => { cfg with seed := n }
  | "--sample" :: v :: r => nat "--sample" v r fun n => { cfg with sample := n }
  | "--jobs" :: v :: r => nat "--jobs" v r fun n => { cfg with jobs := n }
  | "--max-report" :: v :: r => nat "--max-report" v r fun n => { cfg with maxReport := n }
  | "--fault" :: v :: r => match FaultKind.ofString? v with
    | some k => parseArgs r { cfg with fault := k }
    | none => .error s!"unknown fault {v}"
  | "--funcs" :: v :: r => parseArgs r { cfg with funcs := some (v.splitOn ",") }
  | "--exclude" :: v :: r => parseArgs r { cfg with exclude := v.splitOn "," }
  | "--modes" :: v :: r => parseArgs r { cfg with modes := some (v.splitOn ",") }
  | "--quiet" :: r => parseArgs r { cfg with quiet := true }
  | "--arch" :: v :: r =>
    if v == "x86" || v == "a64" || v == "f128" then parseArgs r { cfg with arch := v }
    else .error s!"unknown --arch {v}"
  | "--model" :: v :: r =>
    if v == "spec" || v == "ref" || v == "api" then parseArgs r { cfg with model := v }
    else .error s!"unknown --model {v}"
  | a :: _ => .error s!"unknown argument {a}"

end HardwareFloatTest.TestFloat
