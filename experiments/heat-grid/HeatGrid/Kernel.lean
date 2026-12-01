import HeatGrid.Model
import HeatGrid.Loop
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import Evidentc.Ir.IndexedLower

/-!
# The heat step in Rust and WGSL

Two functions per target, lowered by the checked lowerings of the evidentc library:

* `heat_step`, which takes the `n` cells and returns the `n` cells of the next state as an
  array, lowered from the unrolled program `program P` (`Evidentc.Ir.ArrayProgram.toRust?`,
  `toWgsl?`): `[u32; N]` in Rust, `array<u32, N>` in WGSL;
* `heat_advance`, which updates the cells in place with a loop over the cells, lowered from
  the indexed program `loopProgram P` (`Evidentc.Ir.IndexedProgram.toRust?`, `toWgsl?`):
  through `state: &mut [u32; N]` in Rust and `state: ptr<function, array<u32, N>>` in WGSL,
  reading and writing single cells at the indices `i + 1` and `i + 2` of the loop counter `i`
  and at constant indices.

The theorems below hold for every parameters `P` whose checked lowering succeeds (the
generator refuses the others): they compose the lowering theorems with `program_eval` (for
`heat_step`, with `P.n ≤ maxCells`) and `loopProgram_run` (for `heat_advance`, with
`1 ≤ P.n < 2^32`), so each function returns, or leaves in the array, the cells of `next P u`
on every state `u` of `P.n` cells. For WGSL, `heat_advance` does so for every outcome of an
out-of-bounds access that WGSL allows (`Evidentc.Oob`), because no index of the checked
program is out of range. `default_lowerings` shows that the lowerings succeed for
`defaultParams`, with held and with reflecting ends, and `defaultParams_stable` that its step
size meets the side condition; changing `defaultParams` to a step size that violates it fails
the build.
-/

namespace HeatGrid

open Evidentc

def stepFnName : String := "heat_step"

def advanceFnName : String := "heat_advance"

/-- The name of the state array in the in-place functions. -/
def stateName : String := "state"

/-- The parameters of the shipped kernel: 8 cells, `r = 64 / 2^8 = 1/4`, held ends. -/
def defaultParams : Params := ⟨8, 64, 8, .held⟩

theorem defaultParams_stable : defaultParams.stable := by decide

theorem defaultParams_small : defaultParams.n ≤ maxCells ∧ defaultParams.s < 32 := by decide

theorem default_lowerings :
    (program defaultParams).checked = true ∧
      (loopProgram defaultParams).stateChecked stateName = true ∧
      (program { defaultParams with boundary := .reflecting }).checked = true ∧
      (loopProgram { defaultParams with boundary := .reflecting }).stateChecked stateName = true := by
  decide

/-- The Rust function `heat_step` returns the next state on every state of `n` cells. -/
theorem stepRust_eval (P : Params) (hn : P.n ≤ maxCells) (f : Rust.ArrayFnDef)
    (hf : (program P).toRust? stepFnName = .ok f) (u : List (BitVec 32)) (hu : u.length = P.n) :
    f.eval u = some (next P u) := by
  rw [(program P).toRust?_eval stepFnName f hf, program_eval P hn u hu]

/-- The WGSL function `heat_step` returns the next state on every state of `n` cells. -/
theorem stepWgsl_eval (P : Params) (hn : P.n ≤ maxCells) (f : Wgsl.ArrayFnDef)
    (hf : (program P).toWgsl? stepFnName = .ok f) (u : List (BitVec 32)) (hu : u.length = P.n) :
    f.eval u = some (next P u) := by
  rw [(program P).toWgsl?_eval stepFnName f hf, program_eval P hn u hu]

/-- The Rust function `heat_advance`, called on an array that holds a state of `n` cells,
leaves the next state in that array. Rust panics on an index out of range, which its
semantics gives no value, so no index is out of range. -/
theorem advanceRust_run (P : Params) (h1 : 1 ≤ P.n) (hn : P.n < 2 ^ 32) (f : Rust.IndexedFnDef)
    (hf : (loopProgram P).toRust? advanceFnName stateName = .ok f) (u : List (BitVec 32))
    (hu : u.length = P.n) : f.run u = some (next P u) := by
  rw [(loopProgram P).toRust?_run advanceFnName stateName f hf, loopProgram_run P u h1 hn hu]

/-- The WGSL function `heat_advance`, called on a pointer to an array that holds a state of
`n` cells, leaves the next state in that array, for every outcome `o` of an out-of-bounds
access that the semantics is given: no access is out of range. -/
theorem advanceWgsl_run (P : Params) (h1 : 1 ≤ P.n) (hn : P.n < 2 ^ 32) (f : Wgsl.IndexedFnDef)
    (hf : (loopProgram P).toWgsl? advanceFnName stateName = .ok f) (o : Oob) (u : List (BitVec 32))
    (hu : u.length = P.n) : f.run o u = some (next P u) := by
  rw [(loopProgram P).toWgsl?_run advanceFnName stateName f hf o, loopProgram_run P u h1 hn hu]

end HeatGrid
