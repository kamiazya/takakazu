import LeanNativeFrontend.M3.Boundary

/-! Q6: print the Rust of `r2Program` and `r3Program` through the existing checked lowerings
and printer, and write the vectors with the expected words from the IR's `eval` (not from the
printer or the Rust AST). Run from the package: `lake env lean --run phase4/Emit.lean`. -/

open Evidentc LeanNativeFrontend.M3

def hex (x : BitVec 32) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  "".pushn '0' (8 - s.length) ++ s

def line (prog tag : String) (args : List (BitVec 32)) (out : Option (List (BitVec 32))) : String :=
  " ".intercalate ([prog, tag] ++ (args ++ out.getD []).map hex)

def main : IO UInt32 := do
  let .ok f2 := r2Program.toRust? "sum4_r2" | throw (IO.userError "r2Program is not checked")
  let .ok f3 := r3Program.toRust? "sum4_r3" | throw (IO.userError "r3Program is not checked")
  IO.FS.writeFile "phase4/out/sum4.rs" (f2.print ++ "\n\n" ++ f3.print ++ "\n")
  let groups := [("inside32", inside 32), ("outside32", outside 32), ("inside64", inside 64),
    ("outside64", outside 64), ("q2", [(2 ^ 31 - 1, 1, -1, 0)])]
  let lines := groups.flatMap fun (tag, vs) => vs.flatMap fun (a, b, c, d) =>
    let w2 := [a, b, c, d].map (BitVec.ofInt 32)
    let w3 := W2.args (.ofInt a) (.ofInt b) (.ofInt c) (.ofInt d)
    [line "r2" tag w2 ((r2Program.eval w2).map ([·])), line "r3" tag w3 (r3Program.eval w3)]
  IO.FS.writeFile "phase4/out/vectors.txt"
    ("# prog tag args expected (hex); expected = Ir.Program.eval / Ir.ArrayProgram.eval\n" ++
      String.join (lines.map (· ++ "\n")))
  IO.println s!"wrote {lines.length} vectors"
  return 0
