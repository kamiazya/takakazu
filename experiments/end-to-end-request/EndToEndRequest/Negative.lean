import EndToEndRequest.Models
import TransformComposition.Negative

/-!
# Negative controls

1. **Guarantee beyond the adapter.** A tolerance in ulps (it rejects NaN words that exact bits
   accept) and a declared failure are refused with the required and the provided guarantee
   (`ulps_refused`, `declaredFailure_refused`); equality up to NaN, which exact bits imply, is
   accepted and gets the exact artifact (`nanEqual_accepted`).
2. **Model outside the fragment.** A conditional is refused by the frontend's command, so no
   model and no request exist (the `#guard_msgs` below). A model that the frontend reads but
   its translation refuses (a name bound twice) is refused with the frontend's diagnostic
   (`shadow_refused`). A model whose program the route's precondition refuses is refused with
   the check's diagnostic and the adapter's own issues: a shift by an unbounded amount, for both
   targets (`shiftBy_refused`); a rotation by 0, which Rust's legality accepts and WGSL's does
   not, for both targets, with no issue for Rust and the emulated rotation for WGSL
   (`rotlZero_refused`), and by `compile_illegal_unsupported` for WGSL (`rotlZero_wgsl_illegal`).
3. **Pass whose postcondition does not fit the adapter.** A target with the identity pass of
   `transform-composition` (it establishes `True`) before the WGSL adapter does not elaborate
   with the identity as the bridge (the second `#guard_msgs`), and no bridge exists
   (`idPass_no_bridge`): `rotlZero` meets `True` and is not legal for WGSL.
-/

namespace EndToEndRequest.Negative

open Evidentc ModelFrontend TargetCapabilities TransformComposition ConformanceHarness

/-! ## 1. Guarantee beyond the adapter -/

theorem ulps_refused :
    compile { plusPlusRust with guarantee := .ulps 0 } =
      .error (.guarantee (.ulps 0) .exactBits) :=
  compile_guarantee_unsupported rfl

theorem declaredFailure_refused :
    compile { byteEqWgsl with guarantee := .declaredFailure } =
      .error (.guarantee .declaredFailure .exactBits) :=
  compile_guarantee_unsupported rfl

theorem nanEqual_accepted : ∃ art, compile { plusPlusRust with guarantee := .nanEqual } = .ok art :=
  ⟨_, compile_ok rfl (Model.toChecked_toProgram ModelFrontendModels.plusPlus_toChecked)
    (Model.toChecked_checked ModelFrontendModels.plusPlus_toChecked)⟩

/-! ## 2. Model outside the fragment -/

def cond (x : BitVec 32) : BitVec 32 := if x < 5 then x else 0

/--
error: model_frontend: in EndToEndRequest.Negative.cond, unsupported term
  if x < 5 then x else 0
the fragment accepts parameters and earlier lets, literals, ^^^, &&&, |||, ~~~, +, -, *, /, %, <<< and >>> by a closed Nat or a BitVec 32, and BitVec.rotateLeft by a closed Nat, all of type BitVec 32
-/
#guard_msgs in
model_frontend condModel from cond

theorem shadow_refused :
    compile ⟨Negative.shadowModel, rustTarget, "shadow", .exactBits⟩ =
      .error (.frontend (boundTwiceMessage "x")) := rfl

theorem shiftBy_refused :
    compile ⟨Negative.shiftByModel, rustTarget, "shift_by", .exactBits⟩ =
        .error (.precondition Ir.Program.uncheckedMessage [⟨.shlBy, .shiftByAmountRange⟩]) ∧
      compile ⟨Negative.shiftByModel, wgslTarget, "shift_by", .exactBits⟩ =
        .error (.precondition Ir.Program.uncheckedMessage [⟨.shlBy, .shiftByAmountRange⟩]) :=
  ⟨rfl, rfl⟩

def rotlZero (x : BitVec 32) : BitVec 32 := x.rotateLeft 0

model_frontend rotlZeroModel from rotlZero

theorem rotlZero_refused :
    compile ⟨rotlZeroModel, rustTarget, "rotl_zero", .exactBits⟩ =
        .error (.precondition Ir.Program.uncheckedMessage []) ∧
      compile ⟨rotlZeroModel, wgslTarget, "rotl_zero", .exactBits⟩ =
        .error (.precondition Ir.Program.uncheckedMessage [⟨.rotl, .wgslRotationEmulation⟩]) :=
  ⟨rfl, rfl⟩

/-- The same refusal for WGSL from the general theorem: the program after the rewrite is not
legal for the WGSL adapter. -/
theorem rotlZero_wgsl_illegal :
    ∃ u, compile ⟨rotlZeroModel, wgslTarget, "rotl_zero", .exactBits⟩ = .error u :=
  compile_illegal_unsupported (p := TransformComposition.Negative.rotlZero) rfl (by decide)

/-! ## 3. Pass whose postcondition does not fit the adapter -/

/--
error: type mismatch
  h
has type
  Negative.idPass.post x✝ : Prop
but is expected to have type
  wgslOpenAdapter.legal x✝ = true : Prop
-/
#guard_msgs in
example : Target where
  adapter := wgslOpenAdapter
  pass := TransformComposition.Negative.idPass
  exact := Pass.exact_exact _ _ _ _ _
  decPre := fun _ => instDecidableTrue
  preMessage := ""
  bridge _ h := h

/-- No bridge from what the identity establishes to the WGSL adapter's legality exists. -/
theorem idPass_no_bridge :
    ¬ ∀ q, TransformComposition.Negative.idPass.post q → wgslOpenAdapter.legal q = true := by
  intro h
  have := h TransformComposition.Negative.rotlZero trivial
  revert this
  decide

end EndToEndRequest.Negative
