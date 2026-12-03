import HeatGrid.Model
import HeatGrid.Loop
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import Evidentc.Ir.IndexedLower
import Evidentc.Ir.Rewrite
import Evidentc.Ir.IndexedRewrite

/-!
# The heat step in Rust and WGSL

Two functions per target, lowered by the checked lowerings of the evidentc library:

* `heat_step`, which takes the `n` cells and returns the `n` cells of the next state as an
  array, lowered from the unrolled program `program P` after the rewrites of
  `Evidentc.Ir.ArrayProgram.rewrite` (constant folding; polynomials in one variable in Horner's form where the
  cost falls; and shared subexpressions: a product `u[j] * p` that two cells read is computed once) (`Evidentc.Ir.ArrayProgram.toRust?`,
  `toWgsl?`): `[u32; N]` in Rust, `array<u32, N>` in WGSL;
* `heat_advance`, which updates the cells in place with a loop over the cells, lowered from
  the indexed program `loopProgram P` after the rewrites of
  `Evidentc.Ir.IndexedProgram.rewrite` (the index `i + 1`, which the loop body reads and
  writes, is computed once) (`Evidentc.Ir.IndexedProgram.toRust?`, `toWgsl?`): through
  `state: &mut [u32; N]` in Rust and `state: ptr<function, array<u32, N>>` in WGSL, reading
  and writing single cells at the indices `i + 1` and `i + 2` of the loop counter `i` and at
  constant indices.

The theorems below hold for every parameters `P` whose checked lowering succeeds (the
generator refuses the others): they compose the lowering theorems with
`Evidentc.Ir.ArrayProgram.rewrite_eval` and `program_eval` (for `heat_step`, with
`P.n ≤ maxCells`) and `Evidentc.Ir.IndexedProgram.rewrite_run` and `loopProgram_run` (for
`heat_advance`, with `1 ≤ P.n < 2^32`), so each function returns, or leaves in the array, the cells of `next P u`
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

/-- The rewritten programs are checked whenever the programs are, so the checked lowerings of
`heat_step` and `heat_advance` succeed for the default parameters, with held and with
reflecting ends. -/
theorem default_rewrites_checked :
    (program defaultParams).rewrite.1.checked = true ∧
      (program { defaultParams with boundary := .reflecting }).rewrite.1.checked = true ∧
      ((loopProgram defaultParams).rewrite stateName).1.stateChecked stateName = true ∧
      ((loopProgram { defaultParams with boundary := .reflecting }).rewrite stateName).1.stateChecked
        stateName = true :=
  ⟨Ir.ArrayProgram.rewrite_checked _ default_lowerings.1,
    Ir.ArrayProgram.rewrite_checked _ default_lowerings.2.2.1,
    Ir.IndexedProgram.rewrite_stateChecked _ _ default_lowerings.2.1,
    Ir.IndexedProgram.rewrite_stateChecked _ _ default_lowerings.2.2.2⟩

/-- The Rust function `heat_step`, lowered from the rewritten program, returns the next state
on every state of `n` cells. -/
theorem stepRust_eval (P : Params) (hn : P.n ≤ maxCells) (f : Rust.ArrayFnDef)
    (hf : (program P).rewrite.1.toRust? stepFnName = .ok f) (u : List (BitVec 32))
    (hu : u.length = P.n) : f.eval u = some (next P u) := by
  rw [Ir.ArrayProgram.rewrite_toRust?_eval stepFnName (program P) f hf, program_eval P hn u hu]

/-- The WGSL function `heat_step`, lowered from the rewritten program, returns the next state
on every state of `n` cells. -/
theorem stepWgsl_eval (P : Params) (hn : P.n ≤ maxCells) (f : Wgsl.ArrayFnDef)
    (hf : (program P).rewrite.1.toWgsl? stepFnName = .ok f) (u : List (BitVec 32))
    (hu : u.length = P.n) : f.eval u = some (next P u) := by
  rw [Ir.ArrayProgram.rewrite_toWgsl?_eval stepFnName (program P) f hf, program_eval P hn u hu]

/-- The Rust function `heat_advance`, called on an array that holds a state of `n` cells,
leaves the next state in that array. Rust panics on an index out of range, which its
semantics gives no value, so no index is out of range. -/
theorem advanceRust_run (P : Params) (h1 : 1 ≤ P.n) (hn : P.n < 2 ^ 32) (f : Rust.IndexedFnDef)
    (hf : ((loopProgram P).rewrite stateName).1.toRust? advanceFnName stateName = .ok f)
    (u : List (BitVec 32)) (hu : u.length = P.n) : f.run u = some (next P u) := by
  rw [Ir.IndexedProgram.rewrite_toRust?_run advanceFnName stateName (loopProgram P) f hf,
    loopProgram_run P u h1 hn hu]

/-- The WGSL function `heat_advance`, called on a pointer to an array that holds a state of
`n` cells, leaves the next state in that array, for every outcome `o` of an out-of-bounds
access that the semantics is given: no access is out of range. -/
theorem advanceWgsl_run (P : Params) (h1 : 1 ≤ P.n) (hn : P.n < 2 ^ 32) (f : Wgsl.IndexedFnDef)
    (hf : ((loopProgram P).rewrite stateName).1.toWgsl? advanceFnName stateName = .ok f) (o : Oob)
    (u : List (BitVec 32)) (hu : u.length = P.n) : f.run o u = some (next P u) := by
  rw [Ir.IndexedProgram.rewrite_toWgsl?_run advanceFnName stateName (loopProgram P) f hf o,
    loopProgram_run P u h1 hn hu]

end HeatGrid
