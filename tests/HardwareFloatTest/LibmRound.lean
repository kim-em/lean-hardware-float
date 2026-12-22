/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import AArch64Float
import HardwareFloatTest.Process
import HardwareFloatTest.Rng
import HardwareFloatTest.Fault
import Std.Data.HashMap

open IEEEFloat

/-!
# The C library's rounding functions against the C contract

`lake -d tests exe libmround [--n N] [--seed S] [--fault ulp|flag|zerosign]
[--fault-view] [--quiet] [--max-report K]`: the C library's `rint`, `nearbyint`, `trunc`,
`floor`, `ceil`, `round`, `roundeven`, `lrint` and `llrint` at `float`,
`double` and `long double`, called as a black box by the oracle
`tests/libm/round_oracle.c` (built by `make -C tests/libm`) under each
rounding direction, on a corpus of edge cases and `N` random operands per
function, type and direction.

Each answer of the C library, and the answer of this library's C view of
the host (`X86Float.C` where `long double` is the x87 format,
`AArch64Float.C` where it is binary128), is checked against the contract
(`IEEEFloat.C.RoundPermitted`, `IEEEFloat.C.LrintPermitted`, and for the
x87 `long double` `X86Float.C.LongDouble.RoundPermittedL` and
`LrintPermittedL`), which fixes the value of a result that is not a NaN,
a NaN for a quiet NaN, and the flags C11 fixes.  The two answers must
also agree: the same bits for a result that is not a NaN, a NaN for a
NaN, and for `lrint` and `llrint` the same invalid flag and, in range, the
same integer.  The choices C11 leaves open are reported without failing:
whether `ceil`, `floor`, `round` and `trunc` raise inexact for a
non-integral operand, and the value of `lrint` or `llrint` out of range.

`--fault` perturbs the C library's answers before the checks, or with
`--fault-view` this library's answers (`ulp`: a finite nonzero result
moves one ulp, or an integer result by one; `flag`: inexact flipped;
`zerosign`: the sign of a zero result flipped); the run must then fail.
With `--fault-view --fault flag` only the contract check on this
library's answer can see the fault, since the agreement check compares
values, not flags.

Prints `TOTAL checked=N failures=F errors=E`; exit status 0 (pass), 1
(mismatches), 2 (usage), 3 (missing or failing oracle), 4 (nothing
checked).
-/

namespace HardwareFloatTest.LibmRound

open IEEEFloat.C (RoundFn)

/-! ## Formats -/

/-- A `float`, `double` or `long double` encoding: its width, exponent
bits, and whether the significand's integer bit is explicit (x87). -/
structure W where
  ty : Char
  width : Nat
  ebits : Nat
  explicit : Bool := false

namespace W
variable (w : W)
/-- Stored significand bits (with the integer bit for the x87 format). -/
def fb : Nat := w.width - 1 - w.ebits
/-- Precision. -/
def p : Nat := if w.explicit then w.fb else w.fb + 1
def bias : Nat := 2 ^ (w.ebits - 1) - 1
def maxBE : Nat := 2 ^ w.ebits - 1
def enc0 (s : Bool) (be sig : Nat) : Nat := (if s then 2 ^ (w.width - 1) else 0) + be * 2 ^ w.fb + sig
def be (x : Nat) : Nat := x / 2 ^ w.fb % 2 ^ w.ebits
def sig (x : Nat) : Nat := x % 2 ^ w.fb
/-- The significand without the explicit integer bit. -/
def frac (x : Nat) : Nat := if w.explicit then w.sig x % 2 ^ (w.fb - 1) else w.sig x
def isNaN (x : Nat) : Bool := w.be x == w.maxBE && w.frac x != 0
def isZero (x : Nat) : Bool := w.be x == 0 && w.sig x == 0
def isFinite (x : Nat) : Bool := w.be x != w.maxBE
def signBit : Nat := 2 ^ (w.width - 1)
/-- The leading bit of a nonzero significand: the integer bit of a normal
x87 encoding, else none. -/
def lead (be : Nat) : Nat := if w.explicit && be != 0 then 2 ^ (w.fb - 1) else 0
def inf (s : Bool) : Nat := w.enc0 s w.maxBE (w.lead 1)
def zero (s : Bool) : Nat := w.enc0 s 0 0
def qnan (s : Bool) : Nat := w.enc0 s w.maxBE (w.lead 1 + 2 ^ (w.fb - 1 - (if w.explicit then 1 else 0)))
def snan (s : Bool) : Nat := w.enc0 s w.maxBE (w.lead 1 + 1)
def minSub (s : Bool) : Nat := w.enc0 s 0 1
def maxSub (s : Bool) : Nat :=
  w.enc0 s 0 (2 ^ (if w.explicit then w.fb - 1 else w.fb) - 1)
def maxFinite (s : Bool) : Nat := w.enc0 s (w.maxBE - 1) (2 ^ w.fb - 1)

/-- `n · 2^k` exactly, `n > 0`, when it is a normal number of the format. -/
def enc (s : Bool) (n : Nat) (k : Int) : Option Nat :=
  let L := Nat.log2 n + 1
  let e : Int := (L : Int) - 1 + k + w.bias
  if n == 0 || L > w.p || e < 1 || e ≥ w.maxBE then none else
  let sig := if w.explicit then n * 2 ^ (w.fb - L) else (n - 2 ^ (L - 1)) * 2 ^ (w.fb - (L - 1))
  some (w.enc0 s e.toNat sig)

/-- A canonical encoding: the x87 integer bit set exactly for a nonzero
biased exponent. -/
def canon (x : Nat) : Nat :=
  if !w.explicit then x else
  let j := 2 ^ (w.fb - 1)
  let s := x / w.signBit % 2 == 1
  let be := w.be x
  w.enc0 s be ((w.sig x % j) + (if be != 0 then j else 0))
end W

def wf : W := ⟨'f', 32, 8, false⟩
def wd : W := ⟨'d', 64, 11, false⟩
def wx87 : W := ⟨'l', 80, 15, true⟩
def w128 : W := ⟨'l', 128, 15, false⟩

/-! ## Queries -/

def fnNames : List String :=
  ["rint", "nearbyint", "trunc", "floor", "ceil", "round", "roundeven", "lrint", "llrint"]

def fnOf? : String → Option RoundFn
  | "rint" => some .rint | "nearbyint" => some .nearbyint | "trunc" => some .trunc
  | "floor" => some .floor | "ceil" => some .ceil | "round" => some .round
  | "roundeven" => some .roundeven | _ => none

def modes : List (Char × RoundingMode) :=
  [('n', .nearestEven), ('u', .up), ('d', .down), ('z', .towardZero)]

structure Query where
  fn : String
  w : W
  m : Char
  rm : RoundingMode
  a : Nat

def hexW (digits : Nat) (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (digits - s.length) ++ s

def Query.render (q : Query) : String :=
  s!"{q.fn} {q.w.ty} {q.m} {hexW (q.w.width / 4) q.a}"

/-! ## Operands -/

abbrev Gen := StateM Rng

def randBelow (n : Nat) : Gen Nat := modifyGet fun g => g.below n
def randBool : Gen Bool := return (← randBelow 2) == 1
def randBits (n : Nat) : Gen Nat := do
  let mut x := 0
  for _ in [0:(n + 63) / 64] do
    let (r, g) := (← get).next
    set g
    x := x * 2 ^ 64 + r.toNat
  return x % 2 ^ n

/-- The edge cases of a format: zeros, subnormals, the smallest normal,
the halfway cases and the other fractions around small integers, the
largest values with a fraction, the integers around `2^(p-1)`, `2^31` and
`2^63` (the ends of the `long` range), the largest finite value, the
infinities and the NaNs, all of both signs. -/
def corpus (w : W) : List Nat := Id.run do
  let mut out : List Nat := []
  for s in [false, true] do
    out := out ++ [w.zero s, w.minSub s, w.maxSub s, w.maxFinite s, w.inf s, w.qnan s, w.snan s]
    let vals : List (Nat × Int) :=
      [(1, -1074), (1, -126), (1, -16382), (1, -3), (1, -2), (1, -1), (3, -2), (1, 0), (5, -2),
       (3, -1), (7, -2), (2, 0), (5, -1), (3, 0), (7, -1), (9, -1), (11, -1),
       (2 ^ (w.p - 1) - 1, -1), (2 ^ w.p - 1, -1), (2 ^ (w.p - 1) + 1, -1),
       (1, (w.p : Int) - 1), (2 ^ (w.p - 1) + 1, 0), (2 ^ w.p - 1, 0), (1, w.p),
       (1, 31), (2 ^ 31 - 1, 0), (2 ^ 32 + 1, -1), (1, 62), (1, 63), (1, 64),
       (2 ^ 63 - 1, 0), (2 ^ 64 - 1, -1), (2 ^ 63 + 1, 0), (2 ^ 64 + 1, -1), (2 ^ 63 * 2 + 3, -1)]
    for (n, k) in vals do
      if let some x := w.enc s n k then out := out ++ [x]
  return out

/-- A random operand: any encoding, a value with an exponent from -2 to
`p + 2`, an odd multiple of `1/2`, or one around the ends of the `long`
range. -/
def randOp (w : W) : Gen Nat := do
  match ← randBelow 5 with
  | 0 => return w.canon (← randBits w.width)
  | 1 =>
    let e := (← randBelow (w.p + 5)) + w.bias - 2
    let s ← randBool
    return w.canon (w.enc0 s e (← randBits w.fb))
  | 2 =>
    let L := (← randBelow (w.p - 1)) + 1
    let n := 2 * (← randBits L) + 1
    return ((w.enc (← randBool) n (-1)).getD 0)
  | 3 =>
    let n := 2 ^ 63 + (← randBelow 2049) - 1024
    return ((w.enc (← randBool) n (-((← randBelow 3 : Nat) : Int))).getD 0)
  | _ =>
    let e := (← randBelow 8) + w.bias + 60
    return w.canon (w.enc0 (← randBool) e (← randBits w.fb))

/-! ## The models -/

def flagsOfNat (n : Nat) : Flags :=
  { invalid := n &&& 1 != 0, divByZero := n &&& 4 != 0, overflow := n &&& 8 != 0,
    underflow := n &&& 16 != 0, precision := n &&& 32 != 0 }

def flagsNat (fl : Flags) : Nat :=
  (if fl.invalid then 1 else 0) + (if fl.divByZero then 4 else 0) + (if fl.overflow then 8 else 0) +
    (if fl.underflow then 16 else 0) + (if fl.precision then 32 else 0)

/-- The host's view of one function at one type: the result bits and flags
of the `…With` form, and whether the library's answer is permitted. -/
structure View where
  run : RoundingMode → Nat → Nat × Flags
  permitted : RoundingMode → Nat → Nat → Flags → Bool

section
variable {α : Type}

def floatView (fmt : Format) (w : W) (ofB : BitVec w.width → α) (toB : α → Nat)
    (g : RoundingMode → α → α × Flags) (fn : RoundFn) : View where
  run rm a := let r := g rm (ofB (BitVec.ofNat _ a)); (toB r.1, r.2)
  permitted rm a r fl :=
    decide (IEEEFloat.C.RoundPermitted fn rm (BitVec.ofNat fmt.width a) (BitVec.ofNat fmt.width r) fl)

def lrintView (fmt : Format) (w : W) (ofB : BitVec w.width → α)
    (g : RoundingMode → α → Int64 × Flags) : View where
  run rm a := let r := g rm (ofB (BitVec.ofNat _ a)); (r.1.toBitVec.toNat, r.2)
  permitted rm a r fl :=
    decide (IEEEFloat.C.LrintPermitted rm 64 (BitVec.ofNat fmt.width a) (BitVec.ofNat 64 r) fl)

end

namespace X86
open X86Float X86Float.C

def dbl : String → Option (RoundingMode → F64 → F64 × Flags)
  | "rint" => some Double.rintWith | "nearbyint" => some Double.nearbyintWith
  | "trunc" => some Double.truncWith | "floor" => some Double.floorWith
  | "ceil" => some Double.ceilWith | "round" => some Double.roundWith
  | "roundeven" => some Double.roundevenWith | _ => none
def sgl : String → Option (RoundingMode → F32 → F32 × Flags)
  | "rint" => some Single.rintWith | "nearbyint" => some Single.nearbyintWith
  | "trunc" => some Single.truncWith | "floor" => some Single.floorWith
  | "ceil" => some Single.ceilWith | "round" => some Single.roundWith
  | "roundeven" => some Single.roundevenWith | _ => none
def ld : String → Option (RoundingMode → X87.Ext → X87.Ext × Flags)
  | "rint" => some LongDouble.rintWith | "nearbyint" => some LongDouble.nearbyintWith
  | "trunc" => some LongDouble.truncWith | "floor" => some LongDouble.floorWith
  | "ceil" => some LongDouble.ceilWith | "round" => some LongDouble.roundWith
  | "roundeven" => some LongDouble.roundevenWith | _ => none

def ext (a : Nat) : X87.Ext := X87.Ext.ofBits (BitVec.ofNat 80 a)

def view (fn : String) (ty : Char) : Option View := do
  match fnOf? fn, ty with
  | some f, 'd' => return floatView Format.binary64 wd F64.ofBits (·.toBits.toNat) (← dbl fn) f
  | some f, 'f' => return floatView Format.binary32 wf F32.ofBits (·.toBits.toNat) (← sgl fn) f
  | some f, 'l' =>
    let g ← ld fn
    return { run := fun rm a => let r := g rm (ext a); (r.1.toBits.toNat, r.2)
             permitted := fun rm a r fl => decide (LongDouble.RoundPermittedL f rm (ext a) (ext r) fl) }
  | none, 'd' =>
    let g := if fn == "lrint" then Double.lrintWith else Double.llrintWith
    return lrintView Format.binary64 wd F64.ofBits g
  | none, 'f' =>
    let g := if fn == "lrint" then Single.lrintWith else Single.llrintWith
    return lrintView Format.binary32 wf F32.ofBits g
  | none, 'l' =>
    let g := if fn == "lrint" then LongDouble.lrintWith else LongDouble.llrintWith
    return { run := fun rm a => let r := g rm (ext a); (r.1.toBitVec.toNat, r.2)
             permitted := fun rm a r fl =>
               decide (LongDouble.LrintPermittedL rm (ext a) (BitVec.ofNat 64 r) fl) }
  | _, _ => none

end X86

namespace A64
open AArch64Float AArch64Float.C

def dbl : String → Option (RoundingMode → F64 → F64 × Flags)
  | "rint" => some Double.rintWith | "nearbyint" => some Double.nearbyintWith
  | "trunc" => some Double.truncWith | "floor" => some Double.floorWith
  | "ceil" => some Double.ceilWith | "round" => some Double.roundWith
  | "roundeven" => some Double.roundevenWith | _ => none
def sgl : String → Option (RoundingMode → F32 → F32 × Flags)
  | "rint" => some Single.rintWith | "nearbyint" => some Single.nearbyintWith
  | "trunc" => some Single.truncWith | "floor" => some Single.floorWith
  | "ceil" => some Single.ceilWith | "round" => some Single.roundWith
  | "roundeven" => some Single.roundevenWith | _ => none
def ld : String → Option (RoundingMode → F128 → F128 × Flags)
  | "rint" => some LongDouble.rintWith | "nearbyint" => some LongDouble.nearbyintWith
  | "trunc" => some LongDouble.truncWith | "floor" => some LongDouble.floorWith
  | "ceil" => some LongDouble.ceilWith | "round" => some LongDouble.roundWith
  | "roundeven" => some LongDouble.roundevenWith | _ => none

def view (fn : String) (ty : Char) : Option View := do
  match fnOf? fn, ty with
  | some f, 'd' => return floatView Format.binary64 wd F64.ofBits (·.toBits.toNat) (← dbl fn) f
  | some f, 'f' => return floatView Format.binary32 wf F32.ofBits (·.toBits.toNat) (← sgl fn) f
  | some f, 'l' => return floatView Format.binary128 w128 F128.ofBits (·.toBits.toNat) (← ld fn) f
  | none, 'd' =>
    let g := if fn == "lrint" then Double.lrintWith else Double.llrintWith
    return lrintView Format.binary64 wd F64.ofBits g
  | none, 'f' =>
    let g := if fn == "lrint" then Single.lrintWith else Single.llrintWith
    return lrintView Format.binary32 wf F32.ofBits g
  | none, 'l' =>
    let g := if fn == "lrint" then LongDouble.lrintWith else LongDouble.llrintWith
    return lrintView Format.binary128 w128 F128.ofBits g
  | _, _ => none

end A64

/-! ## The run -/

structure Cfg where
  n : Nat := 2000
  seed : UInt64 := 1
  fault : FaultKind := .none
  /-- Apply the fault to this library's view instead of the C library. -/
  faultView : Bool := false
  quiet : Bool := false
  maxReport : Nat := 10

def oraclePath : System.FilePath := "tests/.lake/libm/round-oracle"

/-- The fault on one answer: the result `r` (of format `w`, or a 64-bit
integer for `lrint`) and its flags. -/
def applyFault (k : FaultKind) (w : W) (isInt : Bool) (r fl : Nat) : Nat × Nat :=
  match k with
  | .ulp =>
    if isInt then ((r + 1) % 2 ^ 64, fl)
    else if w.isFinite r && !w.isZero r then (r + 1, fl) else (r, fl)
  | .flag => (r, fl ^^^ 0x20)
  | .zeroSign => if !isInt && w.isZero r then (r ^^^ w.signBit, fl) else (r, fl)
  | _ => (r, fl)

def parseHex? (s : String) : Option Nat :=
  s.foldl (fun acc c => acc.bind fun a =>
    if c.isDigit then some (16 * a + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (16 * a + (c.toNat - 'a'.toNat + 10)) else none) (some 0)

def run (cfg : Cfg) : IO UInt32 := do
  unless ← oraclePath.pathExists do
    IO.eprintln s!"oracle {oraclePath} not found: run `make -C tests/libm`"
    return 3
  let info ← outputWithInput oraclePath.toString ""
  let ldbl := (info.stdout.trimAscii.toString.dropPrefix? "I ldbl=").map (·.toString.toNat?)
  let some (some ldbl) := ldbl | IO.eprintln s!"oracle: no info line ({info.stdout})"; return 3
  let (wl, view?) ← match ldbl with
    | 64 => pure (wx87, X86.view)
    | 113 => pure (w128, A64.view)
    | _ => IO.eprintln s!"long double with {ldbl} significand bits: no view"; return 3
  IO.println s!"libmround: long double {if ldbl == 64 then "x87" else "binary128"}, \
    n={cfg.n} seed={cfg.seed} fault={cfg.fault.name}"
  -- the queries
  let mut qs : Array Query := #[]
  let mut g := Rng.ofSeed cfg.seed
  for w in [wf, wd, wl] do
    for fn in fnNames do
      for (m, rm) in modes do
        for a in corpus w do qs := qs.push { fn, w, m, rm, a }
        for _ in [0:cfg.n] do
          let (a, g') := (randOp w).run g
          g := g'
          qs := qs.push { fn, w, m, rm, a }
  let input := String.intercalate "\n" (qs.toList.map Query.render) ++ "\n"
  let out ← outputWithInput oraclePath.toString input
  if out.exitCode != 0 then
    IO.eprintln s!"oracle exited with {out.exitCode}: {out.stderr}"
    return 3
  let lines := (out.stdout.splitOn "\n").drop 1 |>.filter (· ≠ "")
  if lines.length != qs.size then
    IO.eprintln s!"oracle: {lines.length} answers for {qs.size} queries"
    return 3
  let mut checked := 0
  let mut failures := 0
  let mut errors := 0
  let mut reported := 0
  -- the open choices: (function and type, inexact raised for a fraction)
  let mut openInexact : Std.HashMap String (Nat × Nat) := {}
  let mut lrintOut : Std.HashMap String Nat := {}
  for (q, line) in qs.toList.zip lines do
    let parts := line.splitOn " "
    let some (r0, fl0) := (match parts with
      | ["R", r, fl] => do return (← parseHex? r, ← parseHex? fl)
      | _ => none) | errors := errors + 1; continue
    let some v := view? q.fn q.w.ty | errors := errors + 1; continue
    let isInt := (fnOf? q.fn).isNone
    let (r, fl) := if cfg.faultView then (r0, fl0) else applyFault cfg.fault q.w isInt r0 fl0
    let lf := flagsOfNat fl
    let (mine0, myFl0) := v.run q.rm q.a
    let (mine, myFlN) :=
      if cfg.faultView then applyFault cfg.fault q.w isInt mine0 (flagsNat myFl0)
      else (mine0, flagsNat myFl0)
    let myFl := flagsOfNat myFlN
    -- both answers must be permitted: the C library's and this library's view
    let permitted := v.permitted q.rm q.a r lf
    let minePermitted := v.permitted q.rm q.a mine myFl
    -- the same value as this library's view, except where C leaves it open:
    -- `lrint` out of range (both raise invalid), and NaN payloads (both NaN)
    let nanIn := q.w.isNaN q.a
    let sameValue :=
      if isInt then lf.invalid == myFl.invalid && (myFl.invalid || r == mine)
      else if nanIn then q.w.isNaN r && q.w.isNaN mine
      else r == mine
    let tag := s!"{q.fn}{q.w.ty}"
    if isInt && myFl.invalid && lf.invalid then
      lrintOut := lrintOut.insert s!"{tag} 0x{hexW 16 r}" 0
    if !isInt && !nanIn && q.fn != "rint" && q.fn != "nearbyint" && q.fn != "roundeven" && q.w.isFinite q.a && mine != q.a then
      let (c, k) := openInexact.getD tag (0, 0)
      openInexact := openInexact.insert tag (c + 1, k + (if lf.precision then 1 else 0))
    checked := checked + 1
    if !permitted || !minePermitted || !sameValue then
      failures := failures + 1
      if reported < cfg.maxReport then
        reported := reported + 1
        IO.println s!"MISMATCH {q.render}: library 0x{hexW (if isInt then 16 else q.w.width / 4) r} \
          flags {hexW 2 fl}, permitted {permitted}; this library's view \
          0x{hexW (if isInt then 16 else q.w.width / 4) mine} flags {hexW 2 (flagsNat myFl)}, \
          permitted {minePermitted}"
  unless cfg.quiet do
    for (tag, (c, k)) in openInexact.toList do
      IO.println s!"  open: {tag} raises inexact on {k} of {c} operands with a fraction"
    let vals := lrintOut.toList.map (·.1)
    IO.println s!"  open: lrint/llrint out of range return {vals.length} distinct (function, value) \
      pairs: {vals.take 6}"
  IO.println s!"TOTAL checked={checked} failures={failures} errors={errors}"
  if errors > 0 then return 3
  if checked == 0 then return 4
  return if failures == 0 then 0 else 1

def parseArgs : List String → Cfg → Except String Cfg
  | [], c => .ok c
  | "--n" :: v :: r, c => match v.toNat? with
    | some n => parseArgs r { c with n } | none => .error s!"bad --n {v}"
  | "--seed" :: v :: r, c => match v.toNat? with
    | some n => parseArgs r { c with seed := n.toUInt64 } | none => .error s!"bad --seed {v}"
  | "--max-report" :: v :: r, c => match v.toNat? with
    | some n => parseArgs r { c with maxReport := n } | none => .error s!"bad --max-report {v}"
  | "--fault" :: v :: r, c => match FaultKind.ofString? v with
    | some k =>
      if [FaultKind.ulp, .flag, .zeroSign].contains k then parseArgs r { c with fault := k }
      else .error s!"fault {v} does not apply (ulp, flag, zerosign)"
    | none => .error s!"bad --fault {v}"
  | "--quiet" :: r, c => parseArgs r { c with quiet := true }
  | "--fault-view" :: r, c => parseArgs r { c with faultView := true }
  | a :: _, _ => .error s!"unknown argument {a}"

end HardwareFloatTest.LibmRound
