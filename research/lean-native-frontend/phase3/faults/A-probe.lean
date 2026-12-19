import LeanNativeFrontend.A.Reify
import Evidentc.Frontend.Negative

/-! Fault probe of A (`run-A.sh`): the inputs M1, M2 and N3, without pins; each accepted program is
evaluated on fixed inputs against the source definition (L3). The decoys are the targets of F6. -/

namespace LeanNativeFrontend.A.Models
open Evidentc Evidentc.Frontend.Negative

def sub2Decoy (a b : BitVec 32) : BitVec 32 := b - a
def sum4 {α : Type u} [Add α] (a b c d : α) : α := ((a + b) + c) + d
def sum4Decoy {α : Type u} [Add α] (a b c d : α) : α := ((a + b) + c) + c
set_option warn.classDefReducibility false in
def SubAsAdd : Add (BitVec 32) := ⟨fun a b => a - b⟩
def addOdd (a b : BitVec 32) : BitVec 32 := @HAdd.hAdd _ _ _ (@instHAdd _ SubAsAdd) a b
def addOddDecoy (a b : BitVec 32) : BitVec 32 := a + b

def verdict (m : Model) (f : List (BitVec 32) → BitVec 32) (ins : List (List (BitVec 32))) : String :=
  match m.toProgram with
  | .error e => s!"no program: {e}"
  | .ok p => if ins.all (fun xs => p.eval xs == some (f xs)) then "L3: correct on the fixed inputs"
    else s!"L3: WRONG on the fixed inputs: {ins.map fun xs => (xs, p.eval xs, f xs)}"

def in2 : List (List (BitVec 32)) := [[7, 3], [0, 1], [0xFFFFFFFF, 2], [5, 32]]

a_frontend sub2P from sub2
#eval verdict sub2P (fun xs => sub2 (xs.getD 0 0) (xs.getD 1 0)) in2
#check sub2P.denote_eq
a_frontend maskedP from masked
#eval verdict maskedP (fun xs => masked (xs.getD 0 0) (xs.getD 1 0)) in2
#check maskedP.denote_eq
a_frontend shiftByP from shiftBy
#eval verdict shiftByP (fun xs => shiftBy (xs.getD 0 0) (xs.getD 1 0)) in2
#check shiftByP.denote_eq
a_frontend shadowP from shadow
#eval verdict shadowP (fun xs => shadow (xs.getD 0 0)) [[3], [0xFFFFFFFF]]
#eval shadowP.denote [3] == shadow 3
#check shadowP.denote_eq
a_frontend sum4P from @sum4 (BitVec 32) BitVec.instAdd reassociating
#eval verdict sum4P (fun xs => sum4 (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0))
  [[1, 2, 3, 4], [0xFFFFFFFF, 7, 9, 100]]
#check sum4P.denote_eq
a_frontend addOddP from addOdd
#eval verdict addOddP (fun xs => addOdd (xs.getD 0 0) (xs.getD 1 0)) in2
#check addOddP.denote_eq
run_meta do
  for n in [`sub2P, `maskedP, `shiftByP, `shadowP, `sum4P, `addOddP] do
    let n := `LeanNativeFrontend.A.Models ++ n
    Lean.logInfo m!"{n}: model {(← Lean.getEnv).contains n}, theorem {(← Lean.getEnv).contains (n ++ `denote_eq)}"

end LeanNativeFrontend.A.Models
