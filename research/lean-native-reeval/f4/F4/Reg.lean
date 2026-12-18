import F2.Registry
import F4.Exports

/-!
# Selection: registration of candidates and one explicit plan per `(model, need)` (F2 R + E + P)

The registry is F2's (`F2/Registry.lean`, byte-identical copy). This module is the only one of the
fixture that imports `Lean`; the definitions it registers live in modules that do not.
-/

namespace F4.Reg
open F2 F4.Model F4.Cpu F4.Gpu F4.Needs F4.Controls

attribute [f2_realizes F4.Model.scale] cpu_rel gpu_rel cpuGpuLeak_rel cpuProofLeak_rel
  cpuProofLeakIr_rel
attribute [f2_compat] cpu_compat_exact gpu_compat_approx cpuGpuLeak_compat cpuProofLeak_compat
  cpuProofLeakIr_compat

/--
info: plan `F4.Reg.planCpu`: F4.Model.scale for F4.Needs.needExact uses F4.Cpu.cpu; other registered candidates: []
-/
#guard_msgs in
@[f2_plan] def planCpu : Candidate scale needExact := ⟨cpu, 0, cpu_rel, cpu_sound, cpu_compat_exact⟩
/--
info: plan `F4.Reg.planGpu`: F4.Model.scale for F4.Needs.needApprox uses F4.Gpu.gpu; other registered candidates: []
-/
#guard_msgs in
@[f2_plan] def planGpu : Candidate scale needApprox := ⟨gpu, 1, gpu_rel, gpu_sound, gpu_compat_approx⟩
/--
info: plan `F4.Reg.planGpuLeak`: F4.Model.scale for F4.Controls.needGpuLeak uses F4.Controls.cpuGpuLeak; other registered candidates: []
-/
#guard_msgs in
@[f2_plan] def planGpuLeak : Candidate scale needGpuLeak :=
  ⟨cpuGpuLeak, 0, cpuGpuLeak_rel, cpuGpuLeak_sound, cpuGpuLeak_compat⟩
/--
info: plan `F4.Reg.planProofLeak`: F4.Model.scale for F4.Controls.needProofLeak uses F4.Controls.cpuProofLeak; other registered candidates: []
-/
#guard_msgs in
@[f2_plan] def planProofLeak : Candidate scale needProofLeak :=
  ⟨cpuProofLeak, 0, cpuProofLeak_rel, cpuProofLeak_sound, cpuProofLeak_compat⟩

/--
info: plan `F4.Reg.planProofLeakIr`: F4.Model.scale for F4.Controls.needProofLeakIr uses F4.Controls.cpuProofLeakIr; other registered candidates: []
-/
#guard_msgs in
@[f2_plan] def planProofLeakIr : Candidate scale needProofLeakIr :=
  ⟨cpuProofLeakIr, 0, cpuProofLeakIr_rel, cpuProofLeakIr_sound, cpuProofLeakIr_compat⟩

/-- The registered candidates for the model, before any plan is read (sorted by name). -/
def candidatesOfModel : Lean.CoreM (List Lean.Name) := do
  let es ← R.entries
  return ((es.toList.filterMap fun | .rel m r _ => if m == ``scale then some r else none | _ => none)
    |>.eraseDups.toArray.qsort (·.toString < ·.toString)).toList

/--
info: [`F4.Controls.cpuGpuLeak, `F4.Controls.cpuProofLeak, `F4.Controls.cpuProofLeakIr, `F4.Cpu.cpu, `F4.Gpu.gpu]
-/
#guard_msgs in
#eval candidatesOfModel
/--
info: "plan F4.Reg.planCpu uses F4.Cpu.cpu"
-/
#guard_msgs in
#eval R.planFor ``scale ``needExact
/--
info: "plan F4.Reg.planGpu uses F4.Gpu.gpu"
-/
#guard_msgs in
#eval R.planFor ``scale ``needApprox

end F4.Reg
