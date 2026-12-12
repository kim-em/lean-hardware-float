import X86Float.Spec.Round

/-!
# Brute-force oracle for tiny formats

An oracle for every operation of `X86Float.Spec`, written independently of
it, directly from IEEE 754-2019 and the rules stated in prose in the
module documentation of `X86Float/Spec/NaN.lean` and `X86Float/Spec/Ops.lean`
(Intel SDM Vol. 1 §4.8.3.5, Table 4-7, §4.9.2).  It is meant only for
tiny formats: rounding is done by searching the explicitly enumerated set
of finite values of the format.

Nothing here calls the specification's computations (`round`, `roundToInt`,
`Rat'.log2`, `sqrtCandidates`, `decode`, ...).  The only items reused from
the library are the `RoundingMode` enumeration and nothing else.

* `V` is the set of all finite values of the format (both signs, one zero),
  sorted.  Rounding a rational `q` picks among its neighbours in `V`.
* `U` is the set of values with the same precision `p` and an exponent range
  far wider than any operation on tiny formats can reach ("unbounded
  exponent range", IEEE 754-2019 §7.4/§7.5).  Overflow and tininess are
  decided by rounding in `U`.
-/

namespace X86FloatTest.Tiny

open X86Float (RoundingMode)

/-! ## Formats and encodings -/

/-- A tiny format: `e` exponent bits, precision `p` (with the hidden bit). -/
structure TFmt where
  e : Nat
  p : Nat
deriving Repr, Inhabited, BEq

namespace TFmt

variable (t : TFmt)

def width : Nat := t.e + t.p
def fb : Nat := t.p - 1
def bias : Nat := 2 ^ (t.e - 1) - 1
/-- The all-ones biased exponent. -/
def topExp : Nat := 2 ^ t.e - 1
def emin : Int := 1 - (t.bias : Int)
def signBit : Nat := 2 ^ (t.e + t.p - 1)
def quietBit : Nat := 2 ^ (t.p - 2)
def count : Nat := 2 ^ t.width

def sgn (n : Nat) : Bool := n / t.signBit % 2 == 1
def bexp (n : Nat) : Nat := n / 2 ^ t.fb % 2 ^ t.e
def frac (n : Nat) : Nat := n % 2 ^ t.fb
def enc (s : Bool) (be m : Nat) : Nat := (if s then t.signBit else 0) + be * 2 ^ t.fb + m

def isNaN (n : Nat) : Bool := t.bexp n == t.topExp && t.frac n != 0
def isSNaN (n : Nat) : Bool := t.isNaN n && t.frac n / t.quietBit % 2 == 0
def isInf (n : Nat) : Bool := t.bexp n == t.topExp && t.frac n == 0
def isFinite (n : Nat) : Bool := t.bexp n != t.topExp
def isZero (n : Nat) : Bool := t.bexp n == 0 && t.frac n == 0
def isSub (n : Nat) : Bool := t.bexp n == 0 && t.frac n != 0

def quiet (n : Nat) : Nat := n ||| t.quietBit
def defaultNaN : Nat := t.enc true t.topExp t.quietBit
def inf (s : Bool) : Nat := t.enc s t.topExp 0
def zero (s : Bool) : Nat := t.enc s 0 0
def maxBits (s : Bool) : Nat := t.enc s (t.topExp - 1) (2 ^ t.fb - 1)
def flipSign (n : Nat) : Nat := n ^^^ t.signBit
def clearSign (n : Nat) : Nat := if t.sgn n then n - t.signBit else n

def hexDigits : Nat := (t.width + 3) / 4

instance : ToString TFmt := ⟨fun t => s!"({t.e},{t.p})"⟩

end TFmt

/-- `2^k` as a rational. -/
def pow2 (k : Int) : Rat :=
  if 0 ≤ k then ((2 ^ k.toNat : Nat) : Rat) else 1 / ((2 ^ (-k).toNat : Nat) : Rat)

def rabs (q : Rat) : Rat := if q < 0 then -q else q

def rcmp (a b : Rat) : Ordering := if a < b then .lt else if b < a then .gt else .eq

/-- The value of a finite encoding (IEEE 754-2019 §3.4):
normal `(-1)^s · 2^(E - bias) · (1 + T / 2^(p-1))`,
subnormal `(-1)^s · 2^emin · (0 + T / 2^(p-1))`. -/
def TFmt.val (t : TFmt) (n : Nat) : Rat :=
  let s : Rat := if t.sgn n then -1 else 1
  let be := t.bexp n
  let f : Rat := (t.frac n : Rat) / ((2 ^ t.fb : Nat) : Rat)
  if be == 0 then s * pow2 t.emin * f else s * pow2 ((be : Int) - t.bias) * (1 + f)

/-! ## The enumerated value sets -/

/-- A member of a value set: its rational, its encoding (in `V`), and whether
its integer significand is odd. -/
structure Entry where
  q : Rat
  bits : Nat
  odd : Bool
deriving Inhabited

structure Tables where
  t : TFmt
  /-- All finite values of `t`, ascending (one zero, encoded `+0`). -/
  V : Array Entry
  /-- Precision-`p` values with a (practically) unbounded exponent range. -/
  U : Array Entry
  maxF : Rat
  /-- `2^emin`. -/
  minNormal : Rat
  /-- Range of magnitudes for which rounding in `U` is unbounded rounding. -/
  uLo : Rat
  uHi : Rat

/-- Exponent range of `U`: `m · 2^k` with `|k| ≤ uExp` and `m` a `p`-bit
integer.  Operations on the tiny formats tested produce magnitudes within
`2^±40`. -/
def uExp : Nat := 90

def mirror (pos : Array Entry) (neg : Rat → Nat → Nat) : Array Entry :=
  (pos.extract 1 pos.size).reverse.map (fun e => { e with q := -e.q, bits := neg e.q e.bits })
    ++ pos

def mkTables (t : TFmt) : Tables := Id.run do
  let mut pos : Array Entry := #[]
  for be in [0:t.topExp] do
    for m in [0:2 ^ t.fb] do
      let n := t.enc false be m
      pos := pos.push ⟨t.val n, n, n % 2 == 1⟩
  let V := mirror pos (fun _ b => b + t.signBit)
  let mut upos : Array Entry := #[⟨0, 0, false⟩]
  for i in [0:2 * uExp + 1] do
    let k : Int := (i : Int) - uExp
    for m in [2 ^ t.fb : 2 ^ t.p] do
      upos := upos.push ⟨(m : Rat) * pow2 k, 0, m % 2 == 1⟩
  let U := mirror upos (fun _ _ => 0)
  return { t, V, U, maxF := t.val (t.maxBits false), minNormal := pow2 t.emin,
           uLo := upos[1]!.q, uHi := upos[upos.size - 1]!.q / 4 }

/-- Check that both sets are strictly increasing (a self-test of the oracle). -/
def Tables.sorted (T : Tables) : Bool :=
  let inc (a : Array Entry) := (List.range (a.size - 1)).all fun i => a[i]!.q < a[i+1]!.q
  inc T.V && inc T.U

/-- Largest `i < n` with `P i`, where `P` holds on a prefix of `[0, n)`. -/
def lastTrue (n : Nat) (P : Nat → Bool) : Option Nat := Id.run do
  if n == 0 || !P 0 then return none
  let mut lo := 0
  let mut hi := n
  while hi - lo > 1 do
    let mid := (lo + hi) / 2
    if P mid then lo := mid else hi := mid
  return some lo

/-- Choose between the neighbours `lo < x < hi` of an inexact exact value
`x` (`pos`: `x > 0`).  `near` says which neighbour is nearer (`.eq`: tie).
A missing neighbour is beyond the largest finite value. -/
def select (rm : RoundingMode) (pos : Bool) (lo hi : Option Entry) (near : Ordering) :
    Option Entry :=
  let tz := if pos then lo else hi
  let away := if pos then hi else lo
  match rm with
  | .down => lo
  | .up => hi
  | .towardZero => tz
  | .nearestEven | .nearestAway =>
    match lo, hi with
    | none, h => h
    | l, none => l
    | some l, some h =>
      match near with
      | .lt => some l
      | .gt => some h
      | .eq => if rm == .nearestAway then away else if l.odd then some h else some l
  | .odd =>
    match tz with
    | some z => if z.odd then some z else (away <|> some z)
    | none => none

/-- Round a nonzero rational in a value set. -/
def roundIn (arr : Array Entry) (rm : RoundingMode) (q : Rat) : Except String Entry := do
  let i? := lastTrue arr.size (fun i => arr[i]!.q ≤ q)
  let lo := i?.map (arr[·]!)
  if let some l := lo then
    if l.q == q then return l
  let hi := match i? with | some i => arr[i+1]? | none => arr[0]?
  let near := match lo, hi with
    | some l, some h => rcmp (q - l.q) (h.q - q)
    | _, _ => .eq
  match select rm (0 < q) lo hi near with
  | some r => return r
  | none => throw s!"roundIn: no result for {q}"

/-! ## Flags (MXCSR bit order) -/

def IE : Nat := 1
def DE : Nat := 2
def ZE : Nat := 4
def OE : Nat := 8
def UE : Nat := 16
def PE : Nat := 32

/-- An oracle outcome: result (bits, an integer, or RFLAGS) and flags. -/
structure Res where
  bits : Int
  flags : Nat
deriving Inhabited, BEq

def flagIf (b : Bool) (fl : Nat) : Nat := if b then fl else 0

/-! ## Rounding -/

/-- Round `q ≠ 0` to the format, with flags (IEEE 754-2019 §4.3, §7.4–7.6,
tininess after rounding). -/
def roundRat (T : Tables) (rm : RoundingMode) (q : Rat) : Except String Res := do
  let t := T.t
  let pos := 0 < q
  if rabs q < T.uLo || T.uHi < rabs q then throw s!"roundRat: {q} outside the range of U"
  let rU ← roundIn T.U rm q
  if T.maxF < rabs rU.q then
    let bits := match rm with
      | .nearestEven | .nearestAway => t.inf (!pos)
      | .towardZero | .odd => t.maxBits (!pos)
      | .up => if pos then t.inf false else t.maxBits true
      | .down => if pos then t.maxBits false else t.inf true
    return ⟨bits, OE ||| PE⟩
  let r ← roundIn T.V rm q
  let inexact := r.q != q
  let bits := if r.q == 0 then t.zero (!pos) else r.bits
  let tiny := rU.q != 0 && rabs rU.q < T.minNormal
  return ⟨bits, flagIf inexact PE ||| flagIf (inexact && tiny) UE⟩

/-- An exact result `q`, with zero sign `zs` if `q = 0`. -/
def exactResult (T : Tables) (rm : RoundingMode) (q : Rat) (zs : Bool) : Except String Res :=
  if q == 0 then return ⟨T.t.zero zs, 0⟩ else roundRat T rm q

def withFlags (r : Except String Res) (fl : Nat) : Except String Res :=
  r.map fun r => { r with flags := r.flags ||| fl }

/-! ## Operations -/

section ops
variable (T : Tables) (rm : RoundingMode)

/-- Denormal-operand flag of a list of operands. -/
def den (ops : List Nat) : Nat := flagIf (ops.any T.t.isSub) DE

/-- Arithmetic NaN rule: the first NaN operand quieted; invalid iff any
operand is signalling. -/
def nanProp (ops : List Nat) : Option Res :=
  (ops.find? T.t.isNaN).map fun n => ⟨T.t.quiet n, flagIf (ops.any T.t.isSNaN) IE⟩

def invalidRes : Res := ⟨T.t.defaultNaN, IE⟩

/-- `a + b` for non-NaN operands. -/
def addCore (a b : Nat) : Except String Res :=
  let t := T.t
  if t.isInf a && t.isInf b then
    return (if t.sgn a == t.sgn b then ⟨a, 0⟩ else invalidRes T)
  else if t.isInf a then return ⟨a, den T [b]⟩
  else if t.isInf b then return ⟨b, den T [a]⟩
  else
    let zs := if t.isZero a && t.isZero b && t.sgn a == t.sgn b then t.sgn a else rm == .down
    withFlags (exactResult T rm (t.val a + t.val b) zs) (den T [a, b])

def add (a b : Nat) : Except String Res :=
  match nanProp T [a, b] with
  | some r => return r
  | none => addCore T rm a b

def sub (a b : Nat) : Except String Res :=
  match nanProp T [a, b] with
  | some r => return r
  | none => addCore T rm a (T.t.flipSign b)

def mul (a b : Nat) : Except String Res :=
  let t := T.t
  match nanProp T [a, b] with
  | some r => return r
  | none =>
    let s := t.sgn a != t.sgn b
    if (t.isInf a && t.isZero b) || (t.isZero a && t.isInf b) then return invalidRes T
    else if t.isInf a then return ⟨t.inf s, den T [b]⟩
    else if t.isInf b then return ⟨t.inf s, den T [a]⟩
    else withFlags (exactResult T rm (t.val a * t.val b) s) (den T [a, b])

def div (a b : Nat) : Except String Res :=
  let t := T.t
  match nanProp T [a, b] with
  | some r => return r
  | none =>
    let s := t.sgn a != t.sgn b
    if t.isInf a && t.isInf b then return invalidRes T
    else if t.isZero a && t.isZero b then return invalidRes T
    else if t.isInf a then return ⟨t.inf s, den T [b]⟩
    else if t.isInf b then return ⟨t.zero s, den T [a]⟩
    else if t.isZero b then return ⟨t.inf s, ZE⟩
    else withFlags (exactResult T rm (t.val a / t.val b) s) (den T [a, b])

/-- Square root of `x > 0` in a value set: the largest member `r ≥ 0` with
`r² ≤ x` and the smallest with `r² ≥ x`, chosen by direction (nearest:
compare `x` with the square of the midpoint). -/
def sqrtIn (arr : Array Entry) (x : Rat) : Except String (Entry × Bool) := do
  let some i := lastTrue arr.size (fun i => arr[i]!.q < 0 || arr[i]!.q * arr[i]!.q ≤ x)
    | throw "sqrtIn: no lower candidate"
  let lo := arr[i]!
  if lo.q * lo.q == x then return (lo, true)
  let some hi := arr[i+1]? | throw s!"sqrtIn: no upper candidate for {x}"
  let mid := (lo.q + hi.q) / 2
  match select rm true (some lo) (some hi) (rcmp x (mid * mid)) with
  | some r => return (r, false)
  | none => throw "sqrtIn: no result"

def sqrt (a : Nat) : Except String Res := do
  let t := T.t
  match nanProp T [a] with
  | some r => return r
  | none =>
    if t.isInf a then return (if t.sgn a then invalidRes T else ⟨a, 0⟩)
    else if t.isZero a then return ⟨a, 0⟩
    else if t.sgn a then return invalidRes T
    else
      let x := t.val a
      let (r, exact) ← sqrtIn rm T.V x
      let (rU, _) ← sqrtIn rm T.U x
      let tiny := rabs rU.q < T.minNormal
      return ⟨r.bits, flagIf (!exact) PE ||| flagIf (!exact && tiny) UE ||| den T [a]⟩

/-- `x * y + z` with a single rounding.  NaN priority `x, y, z`; `0 × ∞` is
invalid even when `z` is a quiet NaN (then the result is `z` quieted). -/
def fma (x y z : Nat) : Except String Res := do
  let t := T.t
  let zeroInf := (t.isZero x && t.isInf y) || (t.isInf x && t.isZero y)
  match nanProp T [x, y, z] with
  | some r => return (if zeroInf then { r with flags := r.flags ||| IE } else r)
  | none =>
    if zeroInf then return invalidRes T
    let ps := t.sgn x != t.sgn y
    if t.isInf x || t.isInf y then
      if t.isInf z && t.sgn z != ps then return invalidRes T
      else return ⟨t.inf ps, den T [x, y, z]⟩
    if t.isInf z then return ⟨z, den T [x, y, z]⟩
    let prod := t.val x * t.val y
    let zs := if prod == 0 && t.isZero z && ps == t.sgn z then ps else rm == .down
    withFlags (exactResult T rm (prod + t.val z) zs) (den T [x, y, z])

/-- Ordering key: `±∞` beyond every finite value. -/
def key (a : Nat) : Rat :=
  if T.t.isInf a then (if T.t.sgn a then -(T.maxF + 1) else T.maxF + 1) else T.t.val a

/-- `none` for unordered. -/
def order (a b : Nat) : Option Ordering :=
  if T.t.isNaN a || T.t.isNaN b then none else some (rcmp (key T a) (key T b))

def cmpDen (a b : Nat) : Nat :=
  if T.t.isNaN a || T.t.isNaN b then 0 else den T [a, b]

/-- `min`: `a < b ? a : b`; NaN operands: the second, invalid. -/
def min (a b : Nat) : Res :=
  match order T a b with
  | none => ⟨b, IE⟩
  | some o => ⟨if o == .lt then a else b, cmpDen T a b⟩

def max (a b : Nat) : Res :=
  match order T a b with
  | none => ⟨b, IE⟩
  | some o => ⟨if o == .gt then a else b, cmpDen T a b⟩

/-- RFLAGS of `(u)comis*`: ZF PF CF = 111 unordered, 000 greater,
001 less, 100 equal. -/
def rflags : Option Ordering → Nat
  | none => 0x45
  | some .gt => 0
  | some .lt => 1
  | some .eq => 0x40

def ucomi (a b : Nat) : Res :=
  ⟨rflags (order T a b), flagIf (T.t.isSNaN a || T.t.isSNaN b) IE ||| cmpDen T a b⟩

def comi (a b : Nat) : Res :=
  ⟨rflags (order T a b), flagIf (T.t.isNaN a || T.t.isNaN b) IE ||| cmpDen T a b⟩

def neg (a : Nat) : Res := ⟨T.t.flipSign a, 0⟩
def abs (a : Nat) : Res := ⟨T.t.clearSign a, 0⟩

def ofInt (n : Int) : Except String Res := exactResult T rm n false

end ops

/-- Conversion from format `S` to the format of `D`. -/
def convert (S : TFmt) (D : Tables) (rm : RoundingMode) (a : Nat) : Except String Res :=
  let d := D.t
  if S.isNaN a then
    let m := S.frac a
    let m' := if S.fb ≤ d.fb then m * 2 ^ (d.fb - S.fb) else m / 2 ^ (S.fb - d.fb)
    return ⟨d.enc (S.sgn a) d.topExp (m' ||| d.quietBit), flagIf (S.isSNaN a) IE⟩
  else if S.isInf a then return ⟨d.inf (S.sgn a), 0⟩
  else if S.isZero a then return ⟨d.zero (S.sgn a), 0⟩
  else withFlags (roundRat D rm (S.val a)) (flagIf (S.isSub a) DE)

/-- Truncation toward zero of a finite value, by counting. -/
def truncate (t : TFmt) (a : Nat) : Int := Id.run do
  let x := rabs (t.val a)
  let mut k : Nat := 0
  while ((k + 1 : Nat) : Rat) ≤ x do k := k + 1
  return if t.sgn a then -(k : Int) else k

def toInt? (t : TFmt) (lo hi : Int) (a : Nat) : Option Int :=
  if !t.isFinite a then none else
  let k := truncate t a
  if lo ≤ k && k ≤ hi then some k else none

/-- `cvtts*2si` at width `w`. -/
def cvtt (t : TFmt) (w : Nat) (a : Nat) : Res :=
  match toInt? t (-(2 ^ (w - 1) : Nat)) (2 ^ (w - 1) - 1) a with
  | none => ⟨2 ^ (w - 1), IE⟩
  | some k => ⟨(k % (2 ^ w : Nat) : Int), flagIf ((k : Rat) != t.val a) PE⟩

end X86FloatTest.Tiny
