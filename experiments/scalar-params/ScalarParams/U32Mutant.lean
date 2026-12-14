import ScalarParams.U32Heat
import ScalarParams.Mutant

/-!
# Mutated lowerings of `u32` indexed programs with parameters, the negative controls

The two mutants of `ScalarParams.Mutant`, for `U32ParamProgram`: each is a wrong lowering,
written as a change of the program before the lowerings of `ScalarParams.U32Lower` (unchecked:
`U32ParamProgram.toRust`, `U32ParamProgram.toWgsl`), so that its code is printed by the same
printers and its AST evaluated in the same semantics:

* `swap`: the names of the first two parameters exchanged in the signature, the body unchanged
  (`fn f(state, q: u32, p: u32, s: u32)` for `fn f(state, p: u32, q: u32, s: u32)`). The check
  of the IR does not catch it (`U32Heat.swap_checked`): the names stay distinct and every one is
  read; only a test with different values of the two parameters does.
* `asElement`: the first parameter `x` read as an array element: the signature names it `_x` (so
  that rustc does not report it unread), and every store whose value reads `x` is preceded by
  `let x = state[<the stored index>];`. The check of the IR, applied to the mutated program,
  refuses it (`_x` is read by no statement), but the mutant is a lowering, which the check does
  not see; its code compiles and validates.

This module is not part of the lowerings: nothing here is used by the generated code.
-/

namespace ScalarParams

open Evidentc Evidentc.Ir

mutual
/-- Before each store whose value reads `n`, a load of `n` from the array at the stored index. -/
def iStmtAsElement (n : String) : Ir.IStmt → List Ir.IStmt
  | .store e v => if v.reads n then [.load n e, .store e v] else [.store e v]
  | .loop i c body => [.loop i c (iStmtsAsElement n body)]
  | s => [s]

def iStmtsAsElement (n : String) : List Ir.IStmt → List Ir.IStmt
  | [] => []
  | s :: ss => iStmtAsElement n s ++ iStmtsAsElement n ss
end

/-- The program that the mutated lowering lowers. -/
def U32ParamProgram.mutate : Mutant → U32ParamProgram → U32ParamProgram
  | .swap, p => match p.params with
    | a :: b :: rest => { p with params := b :: a :: rest }
    | _ => p
  | .asElement, p => match p.params with
    | n :: rest => { params := ("_" ++ n) :: rest, core := { p.core with body := iStmtsAsElement n p.core.body } }
    | [] => p

def U32ParamProgram.toRustMutant (m : Mutant) (name state : String) (p : U32ParamProgram) :
    Rust.U32PFnDef :=
  (U32ParamProgram.mutate m p).toRust name state

def U32ParamProgram.toWgslMutant (m : Mutant) (name state : String) (p : U32ParamProgram) :
    Wgsl.U32PFnDef :=
  (U32ParamProgram.mutate m p).toWgsl name state

/-- The check does not catch the exchange of two parameters. -/
theorem U32Heat.swap_checked : (U32ParamProgram.mutate .swap U32Heat.program).stateChecked U32Heat.stateName = true := by
  decide

-- The check of the IR refuses the program of the other mutant: its parameter `_p` is not read.
#guard (U32ParamProgram.mutate .asElement U32Heat.program).checked = false

#guard (U32ParamProgram.toRustMutant .swap U32Heat.fnName U32Heat.stateName U32Heat.program).print.startsWith
  "pub fn heat_advance(state: &mut [u32; 16], q: u32, p: u32, s: u32) {"
#guard (U32ParamProgram.toRustMutant .asElement U32Heat.fnName U32Heat.stateName U32Heat.program).print.startsWith
  "pub fn heat_advance(state: &mut [u32; 16], _p: u32, q: u32, s: u32) {"

end ScalarParams
