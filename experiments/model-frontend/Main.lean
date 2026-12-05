import ModelFrontend
import Evidentc

/-!
Report. Prints the manifest of the experiment, and the IR program that the frontend generates
for the model `Negative.sub2Model` read from `Negative.sub2`.

Usage: `lake exe report (manifest | sample)`.
-/

open Evidentc ModelFrontend

def claims : List Claim := [
  ⟨"translation_keeps_value", .proven, "ModelFrontend.Model.toProgram_eval, ModelFrontend.Body.toIr_eval, ModelFrontend.Exp.toIr_eval, ModelFrontend.lookup_agrees, ModelFrontend.agrees_paramEnv, ModelFrontend.getD_mem",
    "for every model of the term language (parameter names and a body of named lets and a result over BitVec 32), every Ir.Program that Model.toProgram returns, and every list of arguments of the length of the parameters, the program evaluates to the model's denotation; the translation refuses a name bound twice (a parameter or a let) with a diagnostic and changes no operation"⟩,
  ⟨"checked_translation_and_lowerings", .proven, "ModelFrontend.Model.toChecked_checked, ModelFrontend.Model.toChecked_toProgram, ModelFrontend.Model.toChecked_of_not_checked, ModelFrontend.Model.toChecked_lowerings, ModelFrontend.Model.toRust_eval, ModelFrontend.Model.toWgsl_eval, citing Evidentc.Ir.Program.toRust?_eval, Evidentc.Ir.Program.toWgsl?_eval",
    "the checked translation returns only programs that pass Ir.Program.checked, refuses the others with Ir.Program.uncheckedMessage and nothing else, and is accepted by both existing checked lowerings; composed with them, the Rust and WGSL ASTs return the model's denotation on every list of arguments of the length of the parameters. The end-to-end statements are about the ASTs"⟩,
  ⟨"reified_models", .proven, "ModelFrontend.Negative.sub2Model.denote_eq, ModelFrontend.Negative.shadowModel.denote_eq, ModelFrontend.Negative.shiftByModel.denote_eq, ModelFrontend.Negative.maskedModel.denote_eq",
    "for each model that the command model_frontend reads in this package, the theorem it adds, that the model's denotation equals the Lean definition on every input, is checked by the kernel; the reader itself is not proven and not trusted: a wrong read fails with a kernel error and the build fails, and an unchecked constant left by the failure would appear as its own axiom. What the theorem relates is the elaborated definition, not its author's intent"⟩,
  ⟨"negative_controls", .proven, "ModelFrontend.Negative.shadow_rejected, ModelFrontend.Negative.scopeOuter_rejected, ModelFrontend.Negative.scopeOuterNaive_refuted, ModelFrontend.Negative.sub2_program, ModelFrontend.Negative.sub2Swapped_refuted, ModelFrontend.Negative.shiftBy_program, ModelFrontend.Negative.shiftBy_refused, ModelFrontend.Negative.masked_accepted, ModelFrontend.Negative.masked_refuted",
    "a let that binds a parameter's name again is refused, not renamed, and the program that a translation without the refusal would give reads the let instead of the parameter and returns 1 where the model returns 0; the generated program of a - b keeps the order of its parameters, and a hand-written program with them exchanged (not produced by the frontend) returns another value on [1, 0]; a shift by a BitVec 32 amount is translated as written and refused by the checked translation with the IR check's message, while the masked shift that the check accepts returns 1 where the model returns 0 on (1, 32), so inserting the mask would narrow the model's domain"⟩,
  ⟨"elaboration_controls", .tested, "lake build of ModelFrontend.Negative (Lean 4.19.0): seven #guard_msgs blocks that require the stated errors; check.sh shows that the block of the call of another function fails once the call is replaced by a supported term",
    "a variable outside its scope does not elaborate in the term language; the command model_frontend refuses a parameter of type Bool, a let of type Nat, a conditional, a call of another function, a let inside an expression and a definition not written with its parameters, each with an error that names the term or parameter, with Lean 4.19.0; an elaboration error is not a theorem, and the message text is that of this Lean version"⟩,
  ⟨"reader_complete", .unknown, "none",
    "that the command accepts every Lean definition whose elaborated form is in the fragment, and that its errors point to the subterm's source position (they are reported at the command)"⟩,
  ⟨"not_shown", .unknown, "none",
    "not shown: declared failures and their order, laws, shapes, contracts and domain bounds carried to realization, abstract types and generics, conditionals, loops, several results, f32, and whether the frontend reduces the proof burden of models outside the fragment"⟩
]

-- Every claim id is used once.
#guard claimsWellFormed claims []

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "a bounded frontend from Lean definitions on BitVec 32 to a well-scoped term language and the shared u32 Program, with a translation proven to keep the value"),
    ("claims", claimsJson 1 claims)]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["manifest"] => IO.println manifest; pure 0
  | ["sample"] =>
    match Negative.sub2Model.toChecked with
    | .ok p => IO.println (repr p).pretty; pure 0
    | .error e => IO.eprintln e; pure 1
  | _ => IO.eprintln "usage: report (manifest | sample)"; pure 2
