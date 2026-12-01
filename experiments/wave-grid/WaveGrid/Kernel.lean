import WaveGrid.Model
import WaveGrid.Loop
import Evidentc.Ir.F32IndexedLower

/-!
# The wave step in Rust and WGSL

`wave_step` is `program P` lowered by the checked lowerings of `f32` indexed programs
(`Evidentc.Ir.F32IndexedProgram.toRust?`, `toWgsl?`):

```
pub fn wave_step(cur: &[f32; N], prev: &mut [f32; N])
fn wave_step(cur: ptr<function, array<f32, N>>, prev: ptr<function, array<f32, N>>)
```

with `N = n²`. The lowering theorems hold for every binary32 interface; the theorems below
state them for this program and compose them with `program_runWith` (`WaveGrid.Loop`), so
that the Rust and WGSL ASTs of `wave_step` leave `cur` unchanged and the next field
`next ops P cur prev` in `prev`, over every binary32 interface `ops`, for every valid `P`
whose lowering succeeds and all arrays of `n²` values (`stepRust_next`, `stepWgsl_next`).
`default_checked` shows by `decide` that the program of the shipped parameters passes the
check, so that both lowerings succeed for it.
-/

namespace WaveGrid

open Evidentc

def fnName : String := "wave_step"

theorem defaultParams_valid : defaultParams.valid = true := by decide

theorem defaultParams_courant : defaultParams.courant = true := by decide

theorem default_checked : (program defaultParams).checked = true := by decide

/-- Whenever the checked lowering succeeds, the Rust function leaves the arrays that the
program leaves, over every binary32 interface `ops`, on all arrays; with `OobOf.trap`, an
index out of range has no value, as Rust panics. -/
theorem stepRust_runWith {F : Type} (ops : Binary32Ops F) (P : Params) (f : Rust.FIndexedFnDef)
    (hf : (program P).toRust? fnName = .ok f) (arrs : List (List F)) :
    f.run ops arrs = (program P).runWith ops OobOf.trap arrs :=
  (program P).toRust?_runWith ops fnName f hf arrs

/-- Whenever the checked lowering succeeds, the WGSL function leaves the arrays that the
program leaves, over every binary32 interface `ops`, for every outcome `o` of an out-of-bounds
access, on all arrays. -/
theorem stepWgsl_runWith {F : Type} (ops : Binary32Ops F) (P : Params) (f : Wgsl.FIndexedFnDef)
    (hf : (program P).toWgsl? fnName = .ok f) (o : OobOf F) (arrs : List (List F)) :
    f.run ops o arrs = (program P).runWith ops OobOf.trap arrs :=
  (program P).toWgsl?_runWith ops fnName f hf o arrs

/-- The Rust function `wave_step` leaves `cur` unchanged and replaces `prev` by the next
field, over every binary32 interface, on all arrays of `n²` values; no index panics. -/
theorem stepRust_next {F : Type} (ops : Binary32Ops F) (P : Params) (hP : P.valid = true)
    (f : Rust.FIndexedFnDef) (hf : (program P).toRust? fnName = .ok f) (cur prev : List F)
    (hc : cur.length = P.n * P.n) (hp : prev.length = P.n * P.n) :
    f.run ops [cur, prev] = some [cur, next ops P cur prev] := by
  rw [stepRust_runWith ops P f hf, program_runWith ops P hP cur prev hc hp]

/-- The WGSL function `wave_step` leaves `cur` unchanged and replaces `prev` by the next
field, over every binary32 interface and for every outcome of an out-of-bounds access, on all
arrays of `n²` values. -/
theorem stepWgsl_next {F : Type} (ops : Binary32Ops F) (P : Params) (hP : P.valid = true)
    (f : Wgsl.FIndexedFnDef) (hf : (program P).toWgsl? fnName = .ok f) (o : OobOf F) (cur prev : List F)
    (hc : cur.length = P.n * P.n) (hp : prev.length = P.n * P.n) :
    f.run ops o [cur, prev] = some [cur, next ops P cur prev] := by
  rw [stepWgsl_runWith ops P f hf o, program_runWith ops P hP cur prev hc hp]

end WaveGrid
