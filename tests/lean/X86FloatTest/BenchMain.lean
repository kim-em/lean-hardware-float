import X86FloatTest.Bench
open X86FloatTest X86Float

/-- The benchmark results of this run, `(name, ops/s)`. -/
initialize results : IO.Ref (Array (String × Float)) ← IO.mkRef #[]

def benchR (name : String) (n : Nat) (inputs : Array (UInt64 × UInt64 × UInt64))
    (op : UInt64 → UInt64 → UInt64 → UInt64) : IO Unit := do
  let r ← benchOp name n inputs op
  results.modify (·.push (name, r))

/-- `--check <baseline>`: each line of the baseline file is
`<name>|<target ops/s>|<recorded ops/s>`.  A result below its target fails
the run (PLAN.md's hard targets); a result below half its recorded
baseline prints a warning (runner variance is large). -/
def checkBaseline (path : System.FilePath) : IO UInt32 := do
  let txt ← IO.FS.readFile path
  let rs ← results.get
  let mut bad := 0
  for line in txt.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn "|" with
    | [nm, tgt, rec] =>
      let some t := tgt.trimAscii.toString.toNat? | IO.eprintln s!"bad baseline line {line}"; return 3
      let some r0 := rec.trimAscii.toString.toNat? | IO.eprintln s!"bad baseline line {line}"; return 3
      let nm := nm.trimAscii.toString
      match rs.find? (·.1 == nm) with
      | none => IO.println s!"MISSING {nm}: not measured"; bad := bad + 1
      | some (_, r) =>
        if r < t.toFloat then
          IO.println s!"BELOW TARGET {nm}: {r.round} ops/s < {t}"; bad := bad + 1
        else if r < r0.toFloat / 2 then
          IO.println s!"::warning::{nm}: {r.round} ops/s, under half the recorded baseline {r0}"
        else IO.println s!"ok {nm}: {r.round} ops/s (target {t}, baseline {r0})"
    | _ => IO.eprintln s!"bad baseline line {line}"; return 3
  IO.println s!"bench check: {bad} failures"
  return if bad == 0 then 0 else 1

def main (args0 : List String) : IO UInt32 := do
  let (check, args) := match args0 with
    | "--check" :: p :: rest => (some p, rest)
    | a => (none, a)
  let n := (args.head? >>= String.toNat?).getD 200000
  let finite (w : Nat) (x : UInt64) : Bool :=
    let e := if w == 64 then (x >>> 52) &&& 0x7FF else (x >>> 23) &&& 0xFF
    e != 0 && e != (if w == 64 then 0x7FF else 0xFF)
  let normalOnly := args.contains "normal"
  let filt (w : Nat) (xs : Array (UInt64 × UInt64 × UInt64)) :=
    if normalOnly then xs.filter (fun (a, b, c) => finite w a && finite w b && finite w c) else xs
  let i64 := filt 64 (randInputs .f64 4096 7)
  let i32 := filt 32 (randInputs .f32 4096 7)
  let rm := RoundingMode.nearestEven
  let only := (args.drop 1).filter (· != "normal")
  let impls := [("spec", specImpl), ("ref", refImpl)].filter
    fun (nm, _) => only.isEmpty || only.contains nm
  for (nm, I) in impls do
    benchR s!"{nm} f64 add" n i64 fun a b _ => (I.add B64 rm (b64 a) (b64 b)).1.toNat.toUInt64
    benchR s!"{nm} f64 mul" n i64 fun a b _ => (I.mul B64 rm (b64 a) (b64 b)).1.toNat.toUInt64
    benchR s!"{nm} f64 div" n i64 fun a b _ => (I.div B64 rm (b64 a) (b64 b)).1.toNat.toUInt64
    benchR s!"{nm} f64 sqrt" n i64 fun a _ _ => (I.sqrt B64 rm (b64 a)).1.toNat.toUInt64
    benchR s!"{nm} f64 fma" n i64 fun a b c => (I.fma B64 rm (b64 a) (b64 b) (b64 c)).1.toNat.toUInt64
    benchR s!"{nm} f64 sub" n i64 fun a b _ => (I.sub B64 rm (b64 a) (b64 b)).1.toNat.toUInt64
    benchR s!"{nm} f32 add" n i32 fun a b _ => (I.add B32 rm (b32 a) (b32 b)).1.toNat.toUInt64
    benchR s!"{nm} f32 mul" n i32 fun a b _ => (I.mul B32 rm (b32 a) (b32 b)).1.toNat.toUInt64
    benchR s!"{nm} f32 div" n i32 fun a b _ => (I.div B32 rm (b32 a) (b32 b)).1.toNat.toUInt64
    benchR s!"{nm} f32 sqrt" n i32 fun a _ _ => (I.sqrt B32 rm (b32 a)).1.toNat.toUInt64
    benchR s!"{nm} f32 fma" n i32 fun a b c => (I.fma B32 rm (b32 a) (b32 b) (b32 c)).1.toNat.toUInt64
    benchR s!"{nm} f64->f32" n i64 fun a _ _ => (I.convert B64 B32 rm (b64 a)).1.toNat.toUInt64
    benchR s!"{nm} f32->f64" n i32 fun a _ _ => (I.convert B32 B64 rm (b32 a)).1.toNat.toUInt64
    benchR s!"{nm} f64 ofInt64" n i64 fun a _ _ => (I.ofInt B64 rm (int64Of a)).1.toNat.toUInt64
    benchR s!"{nm} f64 cvtt64" n i64 fun a _ _ => (I.cvtt B64 64 (b64 a)).1.toNat.toUInt64
    benchR s!"{nm} f64 ucomi" n i64 fun a b _ => (I.ucomi B64 (b64 a) (b64 b)).1.rflags.toUInt64
    benchR s!"{nm} f64 min" n i64 fun a b _ => (I.min B64 (b64 a) (b64 b)).1.toNat.toUInt64
  match check with
  | some p => checkBaseline p
  | none => return 0
