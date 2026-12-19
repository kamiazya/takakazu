import F3.CaseB

/-!
# Case B control: nothing checks that a realization suits a need's target

`needGpu2` has the same contents and name string as `needGpu`. A plan that gives it the Rust
realization is accepted by the registry: a `Need` has no field that says "GPU", and `Compatible`
is about range, failures, accuracy and status only. The mismatch shows up only when the GPU
product asks for WGSL text (refused at emission, by the type of the AST).
-/

namespace F3.Control
open F3.CaseB

def needGpu2 := needOf "gpu"

@[f3_compat] theorem rustReal_gpu2 : Compatible needGpu2 rustReal := total_compat _ _ rfl rfl

/--
info: plan `F3.Control.planGpu2`: F3.CaseB.mixB for F3.Control.needGpu2 uses F3.CaseB.rustReal under Rel.exact; other registered candidates: []
-/
#guard_msgs in
@[f3_plan] def planGpu2 : Candidate mixB needGpu2 :=
  ⟨rustReal, Rel.exact, rustReal_rel, total_sound _ rfl rustReal_impl, rustReal_gpu2⟩

/--
info: refused (capability): the code F3.CaseB.mixRust is a Rust AST, not for F3.Emit.Target.wgsl
-/
#guard_msgs in
#eval Emit.printPlan ``mixB ``needGpu2 .wgsl "mix"

end F3.Control
