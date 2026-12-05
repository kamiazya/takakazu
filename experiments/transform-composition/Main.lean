import TransformComposition
import Evidentc

/-!
Report. Prints what the checked chains (`rustChecked`, `wgslChecked`) emit for one sample
program on which the rewrite folds constants and shares a subexpression, the same through the
existing route (`p.rewrite.1.toRust?`, `p.rewrite.1.toWgsl?`) and through the lowerings without
the rewrite, the diagnostics of the checked chains for `Negative.rotlZero`, and the manifest.

Usage: `lake exe report (rust | wgsl | rust-route | wgsl-route | rust-unrewritten |
wgsl-unrewritten | rejected | manifest)`.
-/

open Evidentc Evidentc.Ir TransformComposition

/-- `(x + (6 ^ 3)) * (x + (6 ^ 3))`: the rewrite folds `6 ^ 3` to `5` and shares `x + 5`. -/
def sample : Program where
  params := ["x"]
  body := []
  result := .mul (.add (.var "x") (.xor (.lit 6) (.lit 3))) (.add (.var "x") (.xor (.lit 6) (.lit 3)))

def name : String := "sample"

def run {α : Type} (pr : α → String) (r : Except String α) : IO UInt32 :=
  match r with
  | .ok f => do IO.println (pr f); pure 0
  | .error e => do IO.eprintln e; pure 1

def say {α : Type} (label : String) (r : Except String α) : IO Unit :=
  match r with
  | .ok _ => IO.println s!"{label}: accepted"
  | .error e => IO.println s!"{label}: rejected: {e}"

def claims : List Claim := [
  ⟨"pass_composition", .proven, "TransformComposition.Pass.comp, TransformComposition.Pass.comp_run, TransformComposition.Pass.exact_exact, TransformComposition.Pass.Exact.eval_eq, TransformComposition.Pass.Exact.comp",
    "for every two passes Pass S T and Pass T U and every proof that the postcondition of the first implies the precondition of the second, the composite is a Pass S U: on every program of the first precondition, inputs related by the composed input relation give observations related by the composed observation relation, and the second postcondition holds of the output; composition keeps exactness (equal inputs give equal observations). The relation is on whole-program observations, not a step-by-step simulation"⟩,
  ⟨"checked_composition", .proven, "TransformComposition.Checked.bind_eq_ok, TransformComposition.Checked.comp, TransformComposition.Checked.Ensures.comp, TransformComposition.Checked.Accepts.comp, TransformComposition.Checked.Exact.eval_eq, TransformComposition.Checked.Exact.comp, TransformComposition.Checked.ofTotal_exact, TransformComposition.Checked.ofTotal_accepts, TransformComposition.Pass.toChecked_run_of_not, TransformComposition.Pass.toChecked_accepts, TransformComposition.Pass.toChecked_ensures, TransformComposition.Pass.Exact.toChecked",
    "for every two checked passes, their sequence relates every program it accepts to its output with no bridge; what it establishes and that it accepts every program of a precondition compose when the postcondition of the first implies the precondition of the second; a pass with a decidable precondition gives a checked pass that accepts exactly the programs of the precondition, refuses the others with its message, and keeps exactness"⟩,
  ⟨"program_passes", .proven, "TransformComposition.rewritePass_exact, TransformComposition.rustLower_exact, TransformComposition.wgslLower_exact, TransformComposition.rewriteChecked_ensures, citing Evidentc.Ir.Program.rewrite_eval, Evidentc.Ir.Program.rewrite_checked, Evidentc.Ir.Program.toRust_eval, Evidentc.Ir.Program.toWgsl_eval, Evidentc.Ir.Program.toWgsl_noConstArith",
    "the u32 rewrite Ir.Program.rewrite (IR to IR) and the lowerings Ir.Program.toRust and Ir.Program.toWgsl are exact passes with the precondition Ir.Program.checked; the rewrite establishes Ir.Program.checked and the WGSL lowering Wgsl.U32FnDef.noConstArith. Their fields are the existing theorems of the shared library; no proof about their semantics is new"⟩,
  ⟨"end_to_end_by_composition", .proven, "TransformComposition.rustChain_eval, TransformComposition.wgslChain_eval, TransformComposition.wgslChain_noConstArith, TransformComposition.rustChecked_run, TransformComposition.wgslChecked_run, TransformComposition.rustChecked_exact, TransformComposition.wgslChecked_exact, TransformComposition.rewrite_toRust?_eval', TransformComposition.rewrite_toWgsl?_eval', TransformComposition.rustChecked_accepts, TransformComposition.wgslChecked_accepts, TransformComposition.wgslChecked_ensures",
    "for every checked Ir.Program and every list of arguments, the rewrite followed by the Rust lowering, and the same rewrite pass followed by the WGSL lowering, keep the value, and the WGSL output has no const-expression +, -, * or /; the checked chains are, as functions, p.rewrite.1.toRust? and p.rewrite.1.toWgsl?, accept every checked program, and the hand-proven theorems Ir.Program.rewrite_toRust?_eval and Ir.Program.rewrite_toWgsl?_eval follow from the composition. Each end-to-end proof applies the composition theorems to the three passes"⟩,
  ⟨"negative_controls", .proven, "TransformComposition.Negative.rotlZero_not_checked, TransformComposition.Negative.no_bridge, TransformComposition.Negative.unchecked_wgsl_refuted, TransformComposition.Negative.rotlZero_rewrite_not_checked, TransformComposition.Negative.wgslChecked_rejects, TransformComposition.Negative.rustChecked_rejects",
    "no bridge exists from the identity pass, which establishes nothing, to the precondition of the WGSL lowering: x rotated left by 0 meets the one and not the other; the statement that the WGSL lowering keeps the value of every program is refuted on that program (the IR gives 1 on [1], the WGSL AST no value); the checked chains refuse that program with Ir.Program.uncheckedMessage"⟩,
  ⟨"elaboration_controls", .tested, "lake build of TransformComposition.Negative (Lean 4.19.0): two #guard_msgs blocks that require the stated elaboration errors",
    "the composition of the Rust lowering with the WGSL lowering (the WGSL lowering, a pass from the IR, where a pass from Rust is expected) and the composition of the identity pass with the WGSL lowering with the identity as the bridge (the identity's postcondition where the WGSL lowering's precondition is expected) are each rejected by the elaborator with the recorded message, with Lean 4.19.0; an elaboration error is not a theorem, and the message text is that of this Lean version"⟩,
  ⟨"emitted_code", .tested, "check.sh: `report rust` and `report wgsl` through scripts/check-generated.sh, rustc 1.97.1 --edition=2021 --crate-type lib -Dwarnings (full library build) and naga --input-kind wgsl (naga-cli 30.0.2), on x86_64 Linux",
    "for the one sample program (x + (6 ^ 3)) * (x + (6 ^ 3)), the Rust and WGSL functions that the checked chains emit are accepted by rustc 1.97.1 with -Dwarnings and validated by naga 30.0.2; their text is byte-equal to that of the existing route p.rewrite.1.toRust? and p.rewrite.1.toWgsl?, and differs from the lowering without the rewrite. One program, not a statement about others"⟩,
  ⟨"rust_semantics_faithful", .assumed, "the claim of the same name in the manifests of the experiments that use the shared lowering, for example tile-pattern",
    "Evidentc.Rust.U32FnDef.eval agrees with rustc on the emitted subset; the end-to-end theorems are about the AST"⟩,
  ⟨"wgsl_semantics_faithful", .assumed, "the claim of the same name in the manifests of the experiments that use the shared lowering, for example tile-pattern",
    "Evidentc.Wgsl.U32FnDef.eval agrees with WGSL on the emitted subset; the end-to-end theorems are about the AST"⟩,
  ⟨"printers_faithful", .assumed, "none: Evidentc.Rust.U32FnDef.print and Evidentc.Wgsl.U32FnDef.print are not proven",
    "the printed functions are the ASTs that the proofs are about"⟩,
  ⟨"not_shown", .unknown, "none",
    "not shown: approximate passes and the composition of error bounds, failure precedence, evaluation order and effects, termination, memory and environment assumptions, binding of evidence to revisions (stale evidence), the families other than Ir.Program, the other rewrites (F32Rewrite, F32DivRecip, IndexedRewrite), the per-target legality of experiments/target-capabilities as the legalization step, and whether the contract reduces the work of adding a pass or a target"⟩
]

-- Every claim id is used once.
#guard claimsWellFormed claims []

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "a contract for semantics-preserving passes and its composition, instantiated on the u32 Program rewrite and the Rust and WGSL lowerings"),
    ("claims", claimsJson 1 claims)]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["rust"] => run Rust.U32FnDef.print ((rustChecked name).run sample)
  | ["wgsl"] => run Wgsl.U32FnDef.print ((wgslChecked name).run sample)
  | ["rust-route"] => run Rust.U32FnDef.print (sample.rewrite.1.toRust? name)
  | ["wgsl-route"] => run Wgsl.U32FnDef.print (sample.rewrite.1.toWgsl? name)
  | ["rust-unrewritten"] => run Rust.U32FnDef.print (sample.toRust? name)
  | ["wgsl-unrewritten"] => run Wgsl.U32FnDef.print (sample.toWgsl? name)
  | ["rejected"] =>
    say "rotl_zero, Rust chain" ((rustChecked "rotl_zero").run Negative.rotlZero)
    say "rotl_zero, WGSL chain" ((wgslChecked "rotl_zero").run Negative.rotlZero)
    pure 0
  | ["manifest"] => IO.println manifest; pure 0
  | _ =>
    IO.eprintln ("usage: report (rust | wgsl | rust-route | wgsl-route | rust-unrewritten | " ++
      "wgsl-unrewritten | rejected | manifest)")
    pure 2
