import ScalarParams.Wave

/-!
# Mutated lowerings of programs with parameters, the negative controls

Each mutant is a wrong lowering, written as a change of the program before the lowerings of
`ScalarParams.Lower` (unchecked: `ParamProgram.toRust`, `ParamProgram.toWgsl`), so that its
code is printed by the same printers and its AST evaluated in the same semantics:

* `swap`: the names of the first two parameters exchanged in the signature, the body
  unchanged, so the first argument is read where the second is meant and the reverse
  (`fn f(.., b: f32, a: f32, d: f32)` for `fn f(.., a: f32, b: f32, d: f32)`). The check of the
  IR does not catch it (`swap_checked`): the names stay distinct and every one is read; only a
  test with different values of the two parameters does.
* `asElement`: the first parameter `x` read as an array element: the signature names it `_x`
  (so that rustc does not report it unread), and every store whose value reads `x` is preceded
  by `let x = <array 0>[<the stored index>];`, so `x` is the cell of the first array at the
  stored index instead of the argument.

This module is not part of the lowerings: nothing here is used by the generated code.
-/

namespace ScalarParams

open Evidentc Evidentc.Ir

inductive Mutant where
  | swap
  | asElement
  deriving Repr, DecidableEq

def Mutant.ofName? : String → Option Mutant
  | "swap" => some .swap
  | "as_element" => some .asElement
  | _ => none

/-- The names of the first two parameters exchanged, their types in place. -/
def swapFirstTwo : List (String × Ir.Ty) → List (String × Ir.Ty)
  | (n₁, t₁) :: (n₂, t₂) :: rest => (n₂, t₁) :: (n₁, t₂) :: rest
  | l => l

mutual
/-- Before each store whose value reads `n`, a load of `n` from array 0 at the stored index. -/
def stmtAsElement (n : String) : Ir.FIStmt → List Ir.FIStmt
  | .store a e v => if v.reads n then [.load n 0 e, .store a e v] else [.store a e v]
  | .loop i c body => [.loop i c (stmtsAsElement n body)]
  | s => [s]

def stmtsAsElement (n : String) : List Ir.FIStmt → List Ir.FIStmt
  | [] => []
  | s :: ss => stmtAsElement n s ++ stmtsAsElement n ss
end

/-- The program that the mutated lowering lowers. -/
def ParamProgram.mutate : Mutant → ParamProgram → ParamProgram
  | .swap, p => { p with params := swapFirstTwo p.params }
  | .asElement, p => match p.params with
    | (n, t) :: rest =>
      { params := ("_" ++ n, t) :: rest, core := { p.core with body := stmtsAsElement n p.core.body } }
    | [] => p

def ParamProgram.toRustMutant (m : Mutant) (name : String) (p : ParamProgram) : Rust.PFnDef :=
  (ParamProgram.mutate m p).toRust name

def ParamProgram.toWgslMutant (m : Mutant) (name : String) (p : ParamProgram) : Wgsl.PFnDef :=
  (ParamProgram.mutate m p).toWgsl name

/-- The check does not catch the exchange of two parameters. -/
theorem swap_checked : (ParamProgram.mutate .swap Wave.program).checked = true := by decide

#guard (ParamProgram.toRustMutant .swap Wave.fnName Wave.program).print.startsWith
  "pub fn wave_step(cur: &[f32; 64], prev: &mut [f32; 64], b: f32, a: f32, d: f32) {"
#guard (ParamProgram.toRustMutant .asElement Wave.fnName Wave.program).print.startsWith
  "pub fn wave_step(cur: &[f32; 64], prev: &mut [f32; 64], _a: f32, b: f32, d: f32) {"

end ScalarParams
