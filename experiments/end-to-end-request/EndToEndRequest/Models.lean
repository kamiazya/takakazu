import EndToEndRequest.Targets
import ModelFrontendModels

/-!
# Requests for the models of `model-frontend-models`

Each request names a model that `model-frontend-models` read with the frontend, a target and
the guarantee exact bits. That it compiles is `compile_ok` with the existing theorems that the
checked translation returns the hand-written program (`*_toChecked`); that the artifact returns
the existing reference on every input is `compile_sound` with the `denote_eq` theorem that the
frontend added and the existing rewrite to the reference (`*_eq_reference`). Nothing about a
model's program or AST is proven here.
-/

namespace EndToEndRequest

open Evidentc ModelFrontend ModelFrontendModels

/-! ## xoshiro128 output functions -/

def plusPlusRust : CompilationRequest :=
  ⟨plusPlusModel, rustTarget, Xoshiro128Output.plusPlusFnName, .exactBits⟩

def starStarRust : CompilationRequest :=
  ⟨starStarModel, rustTarget, Xoshiro128Output.starStarFnName, .exactBits⟩

/-- The xoshiro128++ request for Rust compiles, and its artifact returns the reference of
xoshiro128-output on every input. -/
theorem plusPlusRust_e2e : ∃ art, compile plusPlusRust = .ok art ∧
    ∀ s0 s3, plusPlusRust.target.adapter.eval art.ast [s0, s3] =
      some (Xoshiro128Output.plusPlus s0 s3) := by
  have h := compile_ok (r := plusPlusRust) rfl (Model.toChecked_toProgram plusPlus_toChecked)
    (Model.toChecked_checked plusPlus_toChecked)
  refine ⟨_, h, fun s0 s3 => ?_⟩
  exact ((compile_sound h).1 [s0, s3] rfl).1.trans
    (congrArg some ((plusPlusModel.denote_eq s0 s3).trans (plusPlus_eq_reference s0 s3)))

/-- The xoshiro128** request for Rust compiles, and its artifact returns the reference of
xoshiro128-output on every input. -/
theorem starStarRust_e2e : ∃ art, compile starStarRust = .ok art ∧
    ∀ s1, starStarRust.target.adapter.eval art.ast [s1] = some (Xoshiro128Output.starStar s1) := by
  have h := compile_ok (r := starStarRust) rfl (Model.toChecked_toProgram starStar_toChecked)
    (Model.toChecked_checked starStar_toChecked)
  refine ⟨_, h, fun s1 => ?_⟩
  exact ((compile_sound h).1 [s1] rfl).1.trans
    (congrArg some ((starStarModel.denote_eq s1).trans (starStar_eq_reference s1)))

def plusPlusWgsl : CompilationRequest :=
  ⟨plusPlusModel, wgslTarget, Xoshiro128Output.plusPlusFnName, .exactBits⟩

def starStarWgsl : CompilationRequest :=
  ⟨starStarModel, wgslTarget, Xoshiro128Output.starStarFnName, .exactBits⟩

/-- The xoshiro128++ request for WGSL compiles, and its artifact returns the reference. -/
theorem plusPlusWgsl_e2e : ∃ art, compile plusPlusWgsl = .ok art ∧
    ∀ s0 s3, plusPlusWgsl.target.adapter.eval art.ast [s0, s3] =
      some (Xoshiro128Output.plusPlus s0 s3) := by
  have h := compile_ok (r := plusPlusWgsl) rfl (Model.toChecked_toProgram plusPlus_toChecked)
    (Model.toChecked_checked plusPlus_toChecked)
  refine ⟨_, h, fun s0 s3 => ?_⟩
  exact ((compile_sound h).1 [s0, s3] rfl).1.trans
    (congrArg some ((plusPlusModel.denote_eq s0 s3).trans (plusPlus_eq_reference s0 s3)))

/-- The xoshiro128** request for WGSL compiles, and its artifact returns the reference. -/
theorem starStarWgsl_e2e : ∃ art, compile starStarWgsl = .ok art ∧
    ∀ s1, starStarWgsl.target.adapter.eval art.ast [s1] = some (Xoshiro128Output.starStar s1) := by
  have h := compile_ok (r := starStarWgsl) rfl (Model.toChecked_toProgram starStar_toChecked)
    (Model.toChecked_checked starStar_toChecked)
  refine ⟨_, h, fun s1 => ?_⟩
  exact ((compile_sound h).1 [s1] rfl).1.trans
    (congrArg some ((starStarModel.denote_eq s1).trans (starStar_eq_reference s1)))

/-! ## SWAR byte comparison -/

def byteEqRust : CompilationRequest := ⟨byteEqModel, rustTarget, SwarByteEq.fnName, .exactBits⟩

def byteEqWgsl : CompilationRequest := ⟨byteEqModel, wgslTarget, SwarByteEq.fnName, .exactBits⟩

/-- The SWAR request for Rust compiles, and its artifact returns the SWAR definition that
model-frontend-models read on every pair of words. -/
theorem byteEqRust_e2e : ∃ art, compile byteEqRust = .ok art ∧
    ∀ w c, byteEqRust.target.adapter.eval art.ast [w, c] = some (byteEq w c) := by
  have h := compile_ok (r := byteEqRust) rfl (Model.toChecked_toProgram byteEq_toChecked)
    (Model.toChecked_checked byteEq_toChecked)
  exact ⟨_, h, fun w c => ((compile_sound h).1 [w, c] rfl).1.trans
    (congrArg some (byteEqModel.denote_eq w c))⟩

/-- The SWAR request for WGSL compiles, and its artifact returns the SWAR definition. -/
theorem byteEqWgsl_e2e : ∃ art, compile byteEqWgsl = .ok art ∧
    ∀ w c, byteEqWgsl.target.adapter.eval art.ast [w, c] = some (byteEq w c) := by
  have h := compile_ok (r := byteEqWgsl) rfl (Model.toChecked_toProgram byteEq_toChecked)
    (Model.toChecked_checked byteEq_toChecked)
  exact ⟨_, h, fun w c => ((compile_sound h).1 [w, c] rfl).1.trans
    (congrArg some (byteEqModel.denote_eq w c))⟩

/-! ## A mutant that both targets agree on -/

/-- xoshiro128++ with the rotation by 8 instead of 7: a wrong model, read like the right one. -/
def plusPlusMutant (s0 s3 : BitVec 32) : BitVec 32 := (s0 + s3).rotateLeft 8 + s0

model_frontend plusPlusMutantModel from plusPlusMutant

def plusPlusMutantRust : CompilationRequest :=
  ⟨plusPlusMutantModel, rustTarget, Xoshiro128Output.plusPlusFnName, .exactBits⟩

def plusPlusMutantWgsl : CompilationRequest :=
  ⟨plusPlusMutantModel, wgslTarget, Xoshiro128Output.plusPlusFnName, .exactBits⟩

/-- Both mutant requests compile, and their Rust and WGSL ASTs agree on every input: agreement
of the targets, by `compile_agree`, is no evidence for the model. -/
theorem plusPlusMutant_agree : ∃ ar aw, compile plusPlusMutantRust = .ok ar ∧
    compile plusPlusMutantWgsl = .ok aw ∧
    ∀ s0 s3, plusPlusMutantRust.target.adapter.eval ar.ast [s0, s3] =
      plusPlusMutantWgsl.target.adapter.eval aw.ast [s0, s3] := by
  have hc : plusPlusMutantModel.toChecked.isOk = true := rfl
  cases hp : plusPlusMutantModel.toChecked with
  | error e => rw [hp] at hc; cases hc
  | ok p =>
    have hr := compile_ok (r := plusPlusMutantRust) rfl (Model.toChecked_toProgram hp)
      (Model.toChecked_checked hp)
    have hw := compile_ok (r := plusPlusMutantWgsl) rfl (Model.toChecked_toProgram hp)
      (Model.toChecked_checked hp)
    exact ⟨_, _, hr, hw, fun s0 s3 => compile_agree (r₁ := plusPlusMutantRust) (r₂ := plusPlusMutantWgsl) rfl hr hw [s0, s3] rfl⟩

/-- The mutant is not the reference: on `(1, 0)` it returns another value. -/
theorem plusPlusMutant_ne : plusPlusMutant 1 0 ≠ Xoshiro128Output.plusPlus 1 0 := by decide

end EndToEndRequest
