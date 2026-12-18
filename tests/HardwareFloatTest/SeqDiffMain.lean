import HardwareFloatTest.SeqDiff

open HardwareFloatTest

/-- `seqdiff [--n N] [--seed S] [--driver PATH] [--quiet] [--fault swap|ulp|nan|flag|zerosign]`.
Exit status 0 (pass), 1 (mismatches), 2 (usage), 3 (driver errors), 4
(nothing checked). -/
def main (args : List String) : IO UInt32 := do
  let rec parse (args : List String) (n : Nat) (seed : UInt64) (d : System.FilePath) (q : Bool)
      (f : FaultKind) : Except String (Nat × UInt64 × System.FilePath × Bool × FaultKind) :=
    match args with
    | [] => .ok (n, seed, d, q, f)
    | "--n" :: v :: r => match v.toNat? with
      | some k => parse r k seed d q f
      | none => .error s!"bad --n {v}"
    | "--seed" :: v :: r => match v.toNat? with
      | some k => parse r n k.toUInt64 d q f
      | none => .error s!"bad --seed {v}"
    | "--driver" :: v :: r => parse r n seed v q f
    | "--quiet" :: r => parse r n seed d true f
    | "--fault" :: v :: r => match FaultKind.ofString? v with
      | some k => parse r n seed d q k
      | none => .error s!"bad --fault {v}"
    | a :: _ => .error s!"unknown argument {a}"
  match parse args 20000 1 defaultDriver false .none with
  | .error e => IO.eprintln e; return 2
  | .ok (n, seed, d, q, f) =>
    try runSeqDiff d n seed (quiet := q) (fault := f)
    catch e => IO.eprintln s!"seqdiff: infrastructure error: {e}"; return 3
