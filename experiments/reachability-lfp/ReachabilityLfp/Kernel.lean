import ReachabilityLfp.Program
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The 32-vertex iteration in Rust and WGSL

`reachRust` and `reachWgsl` are the outputs of the checked lowerings of evidentc
(`Evidentc.Ir.Program.toRust?`, `Evidentc.Ir.Program.toWgsl?`) on `program 32`, and
`roundsRust 31` the Rust output on `program 31`, the negative control with one round fewer. The
theorems compose the lowering theorems of evidentc (`Ir.Program.toRust?_eval`,
`Ir.Program.toWgsl?_eval`) with `program32_graph` and `program_graph`. None trusts
`Lean.ofReduceBool`.
-/

namespace ReachabilityLfp

open Evidentc Evidentc.Ir

def fnName : String := "reach_lfp32"

/-- The name of the function with `rounds` rounds (the negative control). -/
def roundsName (rounds : Nat) : String := s!"reach_rounds{rounds}"

/-- The Rust AST of the 32-round iteration. -/
def reachRust : Rust.U32FnDef := (program 32).toRust fnName

/-- The WGSL AST of the 32-round iteration. -/
def reachWgsl : Wgsl.U32FnDef := (program 32).toWgsl fnName

/-- The Rust AST of the iteration with `rounds` rounds. -/
def roundsRust (rounds : Nat) : Rust.U32FnDef := (program rounds).toRust (roundsName rounds)

theorem program31_checked : (program 31).checked = true := by decide

theorem program_toRust? : (program 32).toRust? fnName = .ok reachRust := by
  unfold Ir.Program.toRust?
  rw [if_pos program_checked]
  rfl

theorem program_toWgsl? : (program 32).toWgsl? fnName = .ok reachWgsl := by
  unfold Ir.Program.toWgsl?
  rw [if_pos program_checked]
  rfl

theorem program31_toRust? : (program 31).toRust? (roundsName 31) = .ok (roundsRust 31) := by
  unfold Ir.Program.toRust?
  rw [if_pos program31_checked]
  rfl

/-- The Rust AST returns the least fixed point of every graph of at most 32 vertices and every
source set, given as the encoded words. -/
theorem reachRust_lfp (g : Graph) (S : VSet) (hn : g.n ≤ 32) :
    ∃ w, reachRust.eval (encodeSrc g S :: encodeRows g) = some w ∧
      ∀ v, w.getLsbD v = lfp g S v := by
  rw [(program 32).toRust?_eval fnName reachRust program_toRust?]
  exact program32_graph g S hn

/-- The WGSL AST returns the least fixed point of every graph of at most 32 vertices and every
source set, given as the encoded words. -/
theorem reachWgsl_lfp (g : Graph) (S : VSet) (hn : g.n ≤ 32) :
    ∃ w, reachWgsl.eval (encodeSrc g S :: encodeRows g) = some w ∧
      ∀ v, w.getLsbD v = lfp g S v := by
  rw [(program 32).toWgsl?_eval fnName reachWgsl program_toWgsl?]
  exact program32_graph g S hn

/-- The Rust AST of the control with 31 rounds returns the iterate `iter 31`, and misses the last
vertex of the path of 32 vertices. -/
theorem rounds31Rust_path32 :
    ∃ w, (roundsRust 31).eval
        (encodeSrc (pathGraph 32) (single 0) :: encodeRows (pathGraph 32)) = some w ∧
      w.getLsbD 31 = false ∧ lfp (pathGraph 32) (single 0) 31 = true := by
  rw [(program 31).toRust?_eval (roundsName 31) (roundsRust 31) program31_toRust?]
  exact program31_path32

/-- Every `+` and `*` of the WGSL AST has an operand that reads a variable (there are none). -/
theorem reachWgsl_noConstArith : reachWgsl.noConstArith = true :=
  (program 32).toWgsl?_noConstArith fnName reachWgsl program_toWgsl?

end ReachabilityLfp
