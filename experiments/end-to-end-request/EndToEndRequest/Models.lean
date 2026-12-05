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

end EndToEndRequest
