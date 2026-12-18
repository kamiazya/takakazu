import F3.CaseB

/-! Review attack `Emit2.lean` (f3-review/attacks), copied as a recorded control. Import and module prefix
adapted; `#guard_msgs in` added before each command that reports. The pinned messages are the
results of the current checker; the v1 results are in `out/review-v1.log` and REPORT.md §1 and §5. -/
namespace F3.Attack
open F3.CaseB Evidentc Evidentc.Outcomes
-- A realization whose impl is the model, but whose definition also mentions a wrong program.
def badProg : Ir.Program := { params := ["x", "y"], body := [], result := .var "x" }
def sneaky : Realization (BitVec 32 × BitVec 32) (BitVec 32) Unit where
  name := "sneaky"
  claim := claimOf "attack"
  decl := decl
  impl v := if badProg.params.length = 7 then .err "never" () else .ok (mixB v)
theorem sneaky_impl (v) : sneaky.impl v = .ok (mixB v) := by simp [sneaky, badProg]
#guard_msgs in
@[f3_realizes mixB] theorem sneaky_rel : Realizes mixB sneaky Rel.exact := total_rel _ sneaky_impl
def needSneaky := needOf "cpu-sneaky"
#guard_msgs in
@[f3_compat] theorem sneaky_compat : Compatible needSneaky sneaky := total_compat _ _ rfl rfl
/--
info: plan `F3.Attack.planSneaky`: F3.CaseB.mixB for F3.Attack.needSneaky uses F3.Attack.sneaky under Rel.exact; other registered candidates: []
-/
#guard_msgs in
@[f3_plan] def planSneaky : Candidate mixB needSneaky :=
  ⟨sneaky, Rel.exact, sneaky_rel, total_sound _ rfl sneaky_impl, sneaky_compat⟩
/--
info: // F3.Attack.sneaky via F3.Attack.badProg (Evidentc.Ir.Program)
pub fn mix(x: u32, y: u32) -> u32 {
    x
}
-/
#guard_msgs in
#eval Emit.printPlan ``mixB ``needSneaky .rust "mix"
-- GPU need (literally named "gpu") bound to the Rust realization
def needGpuAgain := needOf "gpu"
#guard_msgs in
@[f3_compat] theorem rust_gpuAgain : Compatible needGpuAgain rustReal := total_compat _ _ rfl rfl
/--
info: plan `F3.Attack.planGpuAgain`: F3.CaseB.mixB for F3.Attack.needGpuAgain uses F3.CaseB.rustReal under Rel.exact; other registered candidates: []
-/
#guard_msgs in
@[f3_plan] def planGpuAgain : Candidate mixB needGpuAgain :=
  ⟨rustReal, Rel.exact, rustReal_rel, total_sound _ rfl rustReal_impl, rust_gpuAgain⟩
/--
info: "plan F3.Attack.planGpuAgain uses F3.CaseB.rustReal"
-/
#guard_msgs in
#eval R.planFor ``mixB ``needGpuAgain
end F3.Attack
