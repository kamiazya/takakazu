import ModelFrontendModels
import Evidentc

/-!
Report. Prints the manifest of the experiment, or the typed representations (`Model`) that the
frontend read from the three definitions.

Usage: `lake exe report (manifest | models)`.
-/

open Evidentc ModelFrontend ModelFrontendModels

def claims : List Claim := [
  ⟨"generated_equals_hand_written", .proven, "ModelFrontendModels.plusPlus_toChecked, ModelFrontendModels.starStar_toChecked, ModelFrontendModels.byteEq_toChecked, ModelFrontendModels.plusPlusModel.denote_eq, ModelFrontendModels.starStarModel.denote_eq, ModelFrontendModels.byteEqModel.denote_eq",
    "the checked translation of the models that the command model_frontend reads from the Lean definitions plusPlus, starStar and byteEq returns exactly the hand-written programs Xoshiro128Output.plusPlusProgram, Xoshiro128Output.starStarProgram and SwarByteEq.program (the same parameters, let names, operations and literals), so every existing theorem about those programs applies to the generated ones; each model's denotation equals its definition on every input"⟩,
  ⟨"program_value_by_frontend", .proven, "ModelFrontendModels.plusPlusProgram_eval, ModelFrontendModels.starStarProgram_eval, ModelFrontendModels.byteEqProgram_eval, ModelFrontendModels.plusPlus_eq_reference, ModelFrontendModels.starStar_eq_reference, citing ModelFrontend.Model.toProgram_eval, Xoshiro128Output.rotateLeft_eq_rotl",
    "the three hand-written programs return their definitions on every input, by the frontend's translation theorem and the generated denote_eq theorems, with no proof about the programs; for the xoshiro128 functions the definitions equal the reference of xoshiro128-output by one rewrite with its existing lemma rotateLeft_eq_rotl, which gives the statements of Xoshiro128Output.plusPlusProgram_eval and starStarProgram_eval without their proofs"⟩,
  ⟨"existing_kernels", .proven, "ModelFrontendModels.plusPlusRust_eval, ModelFrontendModels.plusPlusWgsl_eval, ModelFrontendModels.starStarRust_eval, ModelFrontendModels.starStarWgsl_eval, ModelFrontendModels.byteEqRust_eval, ModelFrontendModels.byteEqWgsl_eval, citing ModelFrontend.Model.toRust_eval, ModelFrontend.Model.toWgsl_eval, Evidentc.Ir.Program.toRust?_eval, Evidentc.Ir.Program.toWgsl?_eval, Xoshiro128Output.plusPlusProgram_toRust?, SwarByteEq.program_toRust?",
    "the existing Rust and WGSL ASTs of the three kernels (the outputs of the existing checked lowerings on the hand-written programs) return the reference of xoshiro128-output, or the SWAR definition, on every input, by the existing lowering theorems applied to the generated programs. The statements are about the ASTs"⟩,
  ⟨"swar_specification", .proven, "ModelFrontendModels.byteEq_spec, citing SwarByteEq.program_eval",
    "the SWAR definition read by the frontend returns the byte mask SwarByteEq.matchMask of the low byte of c in w, on every pair of words; by the existing theorem SwarByteEq.program_eval applied to the generated program. It trusts Lean.ofReduceBool through that theorem's bv_decide"⟩,
  ⟨"negative_control", .proven, "ModelFrontendModels.plusPlusSwappedModel.denote_eq, ModelFrontendModels.plusPlusSwapped_ne",
    "the xoshiro128++ output with its parameters declared in the other order is read with that order, and its generated program is not the hand-written one: the equality of programs distinguishes the binding of the parameters"⟩,
  ⟨"remaining_burden", .unknown, "none: counted by reading the sources, not measured",
    "what is still written by hand for these models: the Lean definitions read by the frontend (the xoshiro128 ones restate the reference with BitVec.rotateLeft instead of its own rotl, which the frontend refuses rather than unfolds), the rewrite to the reference, and the SWAR specification proof; whether this is less work than the hand-written programs and their proofs for other models is not shown"⟩,
  ⟨"rust_semantics_faithful", .assumed, "the claim of the same name in the manifests of the experiments that use the shared lowering, for example xoshiro128-output",
    "Evidentc.Rust.U32FnDef.eval agrees with rustc on the emitted subset; the end-to-end theorems are about the AST"⟩,
  ⟨"wgsl_semantics_faithful", .assumed, "the claim of the same name in the manifests of the experiments that use the shared lowering, for example xoshiro128-output",
    "Evidentc.Wgsl.U32FnDef.eval agrees with WGSL on the emitted subset; the end-to-end theorems are about the AST"⟩
]

-- Every claim id is used once.
#guard claimsWellFormed claims []

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "the xoshiro128 output functions and the SWAR byte comparison read by the model frontend, whose generated u32 Programs are the hand-written ones"),
    ("claims", claimsJson 1 claims)]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["manifest"] => IO.println manifest; pure 0
  | ["models"] =>
    for (n, m) in [("plusPlus", plusPlusModel), ("starStar", starStarModel), ("byteEq", byteEqModel)] do
      IO.println s!"{n}: {(repr m).pretty}"
    pure 0
  | _ => IO.eprintln "usage: report (manifest | models)"; pure 2
