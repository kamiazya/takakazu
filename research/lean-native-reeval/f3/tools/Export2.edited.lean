import F3.CaseD.Lib
import F3.Emit

/-!
# Case D, Export 2: `luma` for a GPU product (WGSL)

This module imports the library only; it does not import `Export1`. `tools/run.sh` changes the
plan line below (`lumaW` → `lumaW2`, three names on one line) and checks that nothing of Export 1
changes.
-/

namespace F3.CaseD.Export2
open F3.CaseD

def need := needOf "export2/luma"

@[f3_compat] theorem lumaW_compat : Compatible need lumaW := total_compat _ _ rfl rfl
@[f3_compat] theorem lumaW2_compat : Compatible need lumaW2 := total_compat _ _ rfl rfl

/--
info: plan `F3.CaseD.Export2.plan`: F3.CaseD.luma for F3.CaseD.Export2.need uses F3.CaseD.lumaW2 under Rel.exact; other registered candidates: [F3.CaseD.lumaW]
-/
#guard_msgs in
@[f3_plan] def plan : Candidate luma need := ⟨lumaW2, Rel.exact, lumaW2_rel, lumaW2_sound, lumaW2_compat⟩ -- PLAN-LINE

/--
info: // F3.CaseD.lumaW2 via F3.CaseD.lumaProgram2 (Evidentc.Ir.Program)
fn luma_kernel(r: u32, g: u32, b: u32) -> u32 {
    return ((((r & 255u) << 1u) + ((g & 255u) * 5u)) + (b & 255u)) >> 3u;
}
-/
#guard_msgs in
#eval Emit.printPlan ``luma ``need .wgsl "luma_kernel"

end F3.CaseD.Export2
