import LeanNativeFrontend.M3.Choose

/-! Q12: the Q6 run on the programs that `choose` returns, one bound per outcome. Prints the
Rust of the chosen programs through the existing checked lowerings and printer, and writes the
Q6 vectors with the expected words from the chosen programs' `eval`. Run from the package:
`lake env lean --run phase4/EmitChoose.lean`. Output in `phase4/out/choose/`. -/

open Evidentc LeanNativeFrontend.M3

def hex (x : BitVec 32) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  "".pushn '0' (8 - s.length) ++ s

def line (prog tag : String) (args : List (BitVec 32)) (out : Option (List (BitVec 32))) : String :=
  " ".intercalate ([prog, tag] ++ (args ++ out.getD []).map hex)

def main : IO UInt32 := do
  let (w1, w2, w3) : Bounds × Bounds × Bounds := (⟨30, 30, 30, 30⟩, ⟨62, 62, 62, 62⟩, ⟨63, 63, 63, 63⟩)
  let .oneWord p2 := choose w1 | throw (IO.userError "bound 30: not oneWord")
  let .twoWords p3 := choose w2 | throw (IO.userError "bound 62: not twoWords")
  let .refuse n := choose w3 | throw (IO.userError "bound 63: not refused")
  IO.println s!"bound 30: oneWord; bound 62: twoWords; bound 63: refuse (width {n})"
  let .ok f2 := p2.toRust? "sum4_r2" | throw (IO.userError "chosen Program is not checked")
  let .ok f3 := p3.toRust? "sum4_r3" | throw (IO.userError "chosen ArrayProgram is not checked")
  IO.FS.createDirAll "phase4/out/choose"
  IO.FS.writeFile "phase4/out/choose/sum4.rs" (f2.print ++ "\n\n" ++ f3.print ++ "\n")
  let groups := [("inside32", inside 32), ("outside32", outside 32), ("inside64", inside 64),
    ("outside64", outside 64), ("q2", [(2 ^ 31 - 1, 1, -1, 0)])]
  let lines := groups.flatMap fun (tag, vs) => vs.flatMap fun (a, b, c, d) =>
    let a2 := [a, b, c, d].map (BitVec.ofInt 32)
    let a3 := W2.args (.ofInt a) (.ofInt b) (.ofInt c) (.ofInt d)
    [line "r2" tag a2 ((p2.eval a2).map ([·])), line "r3" tag a3 (p3.eval a3)]
  IO.FS.writeFile "phase4/out/choose/vectors.txt"
    ("# prog tag args expected (hex); expected = eval of the program that choose returned\n" ++
      String.join (lines.map (· ++ "\n")))
  IO.println s!"wrote {lines.length} vectors"
  return 0
