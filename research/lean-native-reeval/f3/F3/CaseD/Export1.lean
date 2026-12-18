import F3.CaseD.Lib
import F3.Emit

/-!
# Case D, Export 1: `luma` for a CPU product (Rust)

This module imports the library only; it does not import `Export2`. Its edit sites are its need,
one compatibility line and one plan line.
-/

namespace F3.CaseD.Export1
open F3.CaseD

def need := needOf "export1/luma"

@[f3_compat] theorem lumaW_compat : Compatible need lumaW := total_compat _ _ rfl rfl

/--
info: plan `F3.CaseD.Export1.plan`: F3.CaseD.luma for F3.CaseD.Export1.need uses F3.CaseD.lumaW under Rel.exact; other registered candidates: []
-/
#guard_msgs in
@[f3_plan] def plan : Candidate luma need := ⟨lumaW, Rel.exact, lumaW_rel, lumaW_sound, lumaW_compat⟩

/--
info: // F3.CaseD.lumaW via F3.CaseD.lumaProgram (Evidentc.Ir.Program)
pub fn luma_kernel(r: u32, g: u32, b: u32) -> u32 {
    (r & 255u32).wrapping_mul(2u32).wrapping_add((g & 255u32).wrapping_mul(5u32)).wrapping_add(b & 255u32) >> 3u32
}
-/
#guard_msgs in
#eval Emit.printPlan ``luma ``need .rust "luma_kernel"

end F3.CaseD.Export1
