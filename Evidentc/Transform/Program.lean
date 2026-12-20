import Evidentc.Ir.Rewrite
import Evidentc.Transform.Pass

/-!
# The `u32` Program passes as instances of the contract

Three passes of the shared library, each built from its existing theorems and no new proof
about its semantics:

- `rewritePass`, IR to IR: `Ir.Program.rewrite` (constant folding, sharing, Horner's form), from
  `Ir.Program.rewrite_eval` and `Ir.Program.rewrite_checked`. Precondition and postcondition:
  `Ir.Program.checked`.
- `rustLower name`, IR to the Rust AST: `Ir.Program.toRust`, from `Ir.Program.toRust_eval`.
  Precondition: `Ir.Program.checked`; postcondition: none.
- `wgslLower name`, IR to the WGSL AST: `Ir.Program.toWgsl`, from `Ir.Program.toWgsl_eval`, and
  the postcondition `Wgsl.U32FnDef.noConstArith` from `Ir.Program.toWgsl_noConstArith`.

The chains `rustChain` and `wgslChain` compose the same `rewritePass` with each lowering; the
bridge is the identity, since the rewrite establishes what both lowerings require. Their
end-to-end theorems (`rustChain_eval`, `wgslChain_eval`, `wgslChain_noConstArith`) are
applications of `Pass.Exact.comp`, `Pass.Exact.eval_eq` and `Pass.establishes`.

The checked chains `rustChecked` and `wgslChecked` sequence the rewrite, which accepts every
program (`rewriteChecked`, from `Ir.Program.rewrite_eval` alone), with the lowering that tests
`Ir.Program.checked` (`Pass.toChecked`), behind the check of the function name
(`Checked.guard` with `Target.validName`); they are, as functions, the existing route
`p.rewrite.1.toRust? name` and `p.rewrite.1.toWgsl? name` (`rustChecked_run`,
`wgslChecked_run`), and the existing hand-proven theorems `Ir.Program.rewrite_toRust?_eval` and
`Ir.Program.rewrite_toWgsl?_eval` follow from the composition (`rewrite_toRust?_eval'`,
`rewrite_toWgsl?_eval'`). That, with a `Target.validName` function name, they accept every
checked program is `Checked.Accepts.comp` (`rustChecked_accepts`, `wgslChecked_accepts`).
-/

namespace Evidentc.Transform

open Evidentc

/-- The `u32` programs of the shared IR. -/
abbrev irU32 : Lang (List (BitVec 32)) (Option (BitVec 32)) := ⟨Ir.Program, Ir.Program.eval⟩

/-- The `u32` functions of the Rust AST. -/
abbrev rustU32 : Lang (List (BitVec 32)) (Option (BitVec 32)) :=
  ⟨Rust.U32FnDef, Rust.U32FnDef.eval⟩

/-- The `u32` functions of the WGSL AST. -/
abbrev wgslU32 : Lang (List (BitVec 32)) (Option (BitVec 32)) :=
  ⟨Wgsl.U32FnDef, Wgsl.U32FnDef.eval⟩

/-- The precondition of every pass here: the check of the shared IR. -/
abbrev Checked32 (p : Ir.Program) : Prop := p.checked = true

/-! ## The passes -/

def rewritePass : Pass irU32 irU32 :=
  Pass.exact (fun p => p.rewrite.1) Checked32 Checked32
    (fun p _ x => Ir.Program.rewrite_eval p x) (fun p h => Ir.Program.rewrite_checked p h)

/-- Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `rustChecked`. -/
def rustLower (name : String) : Pass irU32 rustU32 :=
  Pass.exact (fun p => p.toRust name) Checked32 (fun _ => True)
    (fun p h x => Ir.Program.toRust_eval name p h x) (fun _ _ => trivial)

/-- Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `wgslChecked`. -/
def wgslLower (name : String) : Pass irU32 wgslU32 :=
  Pass.exact (fun p => p.toWgsl name) Checked32 (fun f => f.noConstArith = true)
    (fun p h x => Ir.Program.toWgsl_eval name p h x)
    (fun p h => Ir.Program.toWgsl_noConstArith name p h)

theorem rewritePass_exact : rewritePass.Exact := Pass.exact_exact _ _ _ _ _
theorem rustLower_exact (name : String) : (rustLower name).Exact := Pass.exact_exact _ _ _ _ _
theorem wgslLower_exact (name : String) : (wgslLower name).Exact := Pass.exact_exact _ _ _ _ _

instance (name : String) : DecidablePred (rustLower name).pre :=
  fun p => inferInstanceAs (Decidable (p.checked = true))
instance (name : String) : DecidablePred (wgslLower name).pre :=
  fun p => inferInstanceAs (Decidable (p.checked = true))

/-! ## The chains: one rewrite pass, two lowerings -/

/-- Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `rustChecked`. -/
def rustChain (name : String) : Pass irU32 rustU32 :=
  rewritePass.comp (rustLower name) (fun _ h => h)

/-- Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `wgslChecked`. -/
def wgslChain (name : String) : Pass irU32 wgslU32 :=
  rewritePass.comp (wgslLower name) (fun _ h => h)

/-- Rewrite, then lower to Rust: the value of every checked program is kept, on every list of
arguments. -/
theorem rustChain_eval (name : String) (p : Ir.Program) (h : p.checked = true)
    (args : List (BitVec 32)) : (p.rewrite.1.toRust name).eval args = p.eval args :=
  (rewritePass_exact.comp (rustLower_exact name) _).eval_eq (P := rustChain name) h args

/-- Rewrite, then lower to WGSL: the value of every checked program is kept. -/
theorem wgslChain_eval (name : String) (p : Ir.Program) (h : p.checked = true)
    (args : List (BitVec 32)) : (p.rewrite.1.toWgsl name).eval args = p.eval args :=
  (rewritePass_exact.comp (wgslLower_exact name) _).eval_eq (P := wgslChain name) h args

/-- Rewrite, then lower to WGSL: the postcondition of the last pass holds of the output. -/
theorem wgslChain_noConstArith (name : String) (p : Ir.Program) (h : p.checked = true) :
    (p.rewrite.1.toWgsl name).noConstArith = true :=
  (wgslChain name).establishes p h

/-! ## The checked chains -/

/-- The rewrite as a checked pass that accepts every program: `Ir.Program.rewrite_eval` holds
without the check. -/
def rewriteChecked : Checked irU32 irU32 :=
  Checked.ofTotal (fun p => p.rewrite.1) (fun p x => Ir.Program.rewrite_eval p x)

theorem rewriteChecked_ensures : rewriteChecked.Ensures Checked32 Checked32 := by
  intro p q hp hq
  cases hq
  exact Ir.Program.rewrite_checked p hp

def rustChecked (name : String) : Checked irU32 rustU32 :=
  rewriteChecked.comp (((rustLower name).toChecked Ir.Program.uncheckedMessage).guard
    (Target.validName name) Target.invalidNameMessage)

def wgslChecked (name : String) : Checked irU32 wgslU32 :=
  rewriteChecked.comp (((wgslLower name).toChecked Ir.Program.uncheckedMessage).guard
    (Target.validName name) Target.invalidNameMessage)

/-- The checked Rust chain is the existing route. -/
theorem rustChecked_run (name : String) (p : Ir.Program) :
    (rustChecked name).run p = p.rewrite.1.toRust? name := rfl

/-- The checked WGSL chain is the existing route. -/
theorem wgslChecked_run (name : String) (p : Ir.Program) :
    (wgslChecked name).run p = p.rewrite.1.toWgsl? name := rfl

theorem rustChecked_exact (name : String) : (rustChecked name).Exact :=
  (Checked.ofTotal_exact _ _).comp (((rustLower_exact name).toChecked _).guard _ _)

theorem wgslChecked_exact (name : String) : (wgslChecked name).Exact :=
  (Checked.ofTotal_exact _ _).comp (((wgslLower_exact name).toChecked _).guard _ _)

/-- `Ir.Program.rewrite_toRust?_eval`, derived from the composition. -/
theorem rewrite_toRust?_eval' (name : String) (p : Ir.Program) (f : Rust.U32FnDef)
    (hf : p.rewrite.1.toRust? name = .ok f) (args : List (BitVec 32)) :
    f.eval args = p.eval args :=
  (rustChecked_exact name).eval_eq (S := irU32) (T := rustU32) hf args

/-- `Ir.Program.rewrite_toWgsl?_eval`, derived from the composition. -/
theorem rewrite_toWgsl?_eval' (name : String) (p : Ir.Program) (f : Wgsl.U32FnDef)
    (hf : p.rewrite.1.toWgsl? name = .ok f) (args : List (BitVec 32)) :
    f.eval args = p.eval args :=
  (wgslChecked_exact name).eval_eq (S := irU32) (T := wgslU32) hf args

/-- With a `Target.validName` function name, the checked Rust chain accepts every checked
program. -/
theorem rustChecked_accepts (name : String) (hn : Target.validName name = true) :
    (rustChecked name).Accepts Checked32 :=
  (Checked.ofTotal_accepts _ _ _).comp rewriteChecked_ensures
    (((rustLower name).toChecked_accepts _).guard hn _) (fun _ h => h)

/-- With a `Target.validName` function name, the checked WGSL chain accepts every checked
program, and what it emits for one has no const-expression `+`, `-`, `*` or `/`. -/
theorem wgslChecked_accepts (name : String) (hn : Target.validName name = true) :
    (wgslChecked name).Accepts Checked32 :=
  (Checked.ofTotal_accepts _ _ _).comp rewriteChecked_ensures
    (((wgslLower name).toChecked_accepts _).guard hn _) (fun _ h => h)

theorem wgslChecked_ensures (name : String) :
    (wgslChecked name).Ensures Checked32 (fun f => f.noConstArith = true) :=
  rewriteChecked_ensures.comp (((wgslLower name).toChecked_ensures _).guard _ _) (fun _ h => h)

end Evidentc.Transform
