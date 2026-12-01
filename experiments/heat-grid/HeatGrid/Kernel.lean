import HeatGrid.Model
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The heat step in Rust and WGSL

Two functions per target, both lowered from `program P` by the checked lowerings of the
evidentc library:

* `heat_step`, which takes the `n` cells and returns the `n` cells of the next state as an
  array (`Evidentc.Ir.ArrayProgram.toRust?`, `toWgsl?`): `[u32; N]` in Rust,
  `array<u32, N>` in WGSL;
* `heat_advance`, which updates the cells in place
  (`Evidentc.Ir.ArrayProgram.toRustInPlace?`, `toWgslInPlace?`): through
  `state: &mut [u32; N]` in Rust and `state: ptr<function, array<u32, N>>` in WGSL.

The theorems below hold for every parameters `P` with `P.n ≤ maxCells` whose checked
lowering succeeds (the generator refuses the others): they compose the lowering theorems
with `program_eval`, so each function returns, or leaves in the array, the cells of
`next P u` on every state `u` of `P.n` cells. `default_lowerings` shows that the lowerings
succeed for `defaultParams`, and `defaultParams_stable` that its step size meets the side
condition; changing `defaultParams` to a step size that violates it fails the build.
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
      (program defaultParams).inPlaceChecked stateName = true := by decide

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
leaves the next state in that array. -/
theorem advanceRust_run (P : Params) (hn : P.n ≤ maxCells) (f : Rust.InPlaceFnDef)
    (hf : (program P).toRustInPlace? advanceFnName stateName = .ok f) (u : List (BitVec 32))
    (hu : u.length = P.n) : f.run u = some (next P u) := by
  rw [(program P).toRustInPlace?_run advanceFnName stateName f hf, program_eval P hn u hu]

/-- The WGSL function `heat_advance`, called on a pointer to an array that holds a state of
`n` cells, leaves the next state in that array. -/
theorem advanceWgsl_run (P : Params) (hn : P.n ≤ maxCells) (f : Wgsl.InPlaceFnDef)
    (hf : (program P).toWgslInPlace? advanceFnName stateName = .ok f) (u : List (BitVec 32))
    (hu : u.length = P.n) : f.run u = some (next P u) := by
  rw [(program P).toWgslInPlace?_run advanceFnName stateName f hf, program_eval P hn u hu]

end HeatGrid
