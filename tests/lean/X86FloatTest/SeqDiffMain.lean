import X86FloatTest.SeqDiff

open X86FloatTest

/-- `seqdiff [--n N] [--seed S] [--driver PATH] [--quiet]` -/
def main (args : List String) : IO UInt32 := do
  let rec parse (args : List String) (n : Nat) (seed : UInt64) (d : System.FilePath) (q : Bool) :
      Except String (Nat × UInt64 × System.FilePath × Bool) :=
    match args with
    | [] => .ok (n, seed, d, q)
    | "--n" :: v :: r => match v.toNat? with
      | some k => parse r k seed d q
      | none => .error s!"bad --n {v}"
    | "--seed" :: v :: r => match v.toNat? with
      | some k => parse r n k.toUInt64 d q
      | none => .error s!"bad --seed {v}"
    | "--driver" :: v :: r => parse r n seed v q
    | "--quiet" :: r => parse r n seed d true
    | a :: _ => .error s!"unknown argument {a}"
  match parse args 20000 1 defaultDriver false with
  | .error e => IO.eprintln e; return 2
  | .ok (n, seed, d, q) =>
    try runSeqDiff d n seed (quiet := q)
    catch e => IO.eprintln s!"seqdiff: infrastructure error: {e}"; return 3
