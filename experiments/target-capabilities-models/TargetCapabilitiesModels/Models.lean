import TargetCapabilities
import Xoshiro128Output
import TilePattern

/-!
# The adapters of target-capabilities on two existing models

**Same output (H4).** The adapters emit, for the programs of xoshiro128-output
(`Xoshiro128Output.plusPlusProgram`, `Xoshiro128Output.starStarProgram`: `+`, `*`, rotation)
and tile-pattern (`TilePattern.program`: constant shifts, shifts by an expression, `/`, `%`,
`select`, a loop), exactly the ASTs that those experiments emit through the shared checked
lowerings (`Xoshiro128Output.plusPlusRust` and its siblings, `TilePattern.tileRust`,
`TilePattern.tileWgsl`). `check.sh` also compares the printed text.

**Partial backend (H3).** The WGSL backend without rotation rejects xoshiro128++ with the
diagnostic `unsupported`, and decides tile-pattern, which has no rotation, exactly as the full
backend does.
-/

namespace TargetCapabilitiesModels

open Evidentc Evidentc.Ir TargetCapabilities

/-! ## Same ASTs as the existing pipeline -/

theorem plusPlus_rust :
    rustAdapter.emit rustAssumptions [] Xoshiro128Output.plusPlusFnName
      Xoshiro128Output.plusPlusProgram = .ok Xoshiro128Output.plusPlusRust :=
  rustAdapter_emit_checked _ Xoshiro128Output.plusPlusProgram_checked

theorem starStar_rust :
    rustAdapter.emit rustAssumptions [] Xoshiro128Output.starStarFnName
      Xoshiro128Output.starStarProgram = .ok Xoshiro128Output.starStarRust :=
  rustAdapter_emit_checked _ Xoshiro128Output.starStarProgram_checked

theorem tile_rust :
    rustAdapter.emit rustAssumptions [] TilePattern.fnName TilePattern.program =
      .ok TilePattern.tileRust :=
  rustAdapter_emit_checked _ TilePattern.program_checked

theorem plusPlus_wgsl :
    wgslAdapter.emit wgslAssumptions [] Xoshiro128Output.plusPlusFnName
      Xoshiro128Output.plusPlusProgram = .ok Xoshiro128Output.plusPlusWgsl :=
  wgslAdapter_emit_checked _ Xoshiro128Output.plusPlusProgram_checked

theorem starStar_wgsl :
    wgslAdapter.emit wgslAssumptions [] Xoshiro128Output.starStarFnName
      Xoshiro128Output.starStarProgram = .ok Xoshiro128Output.starStarWgsl :=
  wgslAdapter_emit_checked _ Xoshiro128Output.starStarProgram_checked

theorem tile_wgsl :
    wgslAdapter.emit wgslAssumptions [] TilePattern.fnName TilePattern.program =
      .ok TilePattern.tileWgsl :=
  wgslAdapter_emit_checked _ TilePattern.program_checked

/-! ## A partial backend -/

/-- The WGSL backend without rotation. -/
def wgslNoRotation : Backend := wgslBackend.without .rotl

/-- It rejects xoshiro128++, which rotates, with the diagnostic `unsupported`. -/
theorem noRotation_rejects_plusPlus :
    ∃ ds, legalize wgslNoRotation wgslAssumptions [] Xoshiro128Output.plusPlusProgram = .error ds ∧
      Diagnostic.unsupported .wgsl .rotl ∈ ds :=
  legalize_without_rejects wgslBackend .rotl _ _ _ (by decide)

/-- It decides tile-pattern, which does not rotate, as the full backend does, and accepts it. -/
theorem noRotation_accepts_tile :
    legalize wgslNoRotation wgslAssumptions [] TilePattern.program =
        legalize wgslBackend wgslAssumptions [] TilePattern.program ∧
      ∃ q, legalize wgslNoRotation wgslAssumptions [] TilePattern.program = .ok q := by
  have heq := legalize_without_eq wgslBackend .rotl wgslAssumptions [] TilePattern.program
    wgslBackend_consistent (by decide) (by simp)
  refine ⟨heq, ?_⟩
  unfold wgslNoRotation
  rw [heq]
  have h := wgslAdapter_emit_checked TilePattern.fnName TilePattern.program_checked
  unfold Adapter.emit at h
  split at h
  · next q hq => exact ⟨q, hq⟩
  · cases h

end TargetCapabilitiesModels
