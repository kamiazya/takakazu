import BoundedU32.Model
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# One try of a uniform integer below a bound, in Rust and WGSL

`bounded_u32_try` takes a candidate and a bound and returns two words, the value and whether
the candidate is accepted: `[u32; 2]` in Rust and `array<u32, 2>` in WGSL. Both are lowered
from `tryProgram` by the checked lowerings of the evidentc library
(`Evidentc.Ir.ArrayProgram.toRust?`, `toWgsl?`). The comparison becomes `if r < t { 0 } else
{ 1 }` in Rust and `select(1u, 0u, r < t)` in WGSL, and the guard of the divisor
`if bound == 0 { 1 } else { bound }` and `select(bound, 1u, bound == 0u)`.

The theorems compose the lowering theorems with `tryProgram_eval`: each function returns the
two words of `tryWords` on every candidate and bound (`tryRust_eval`, `tryWgsl_eval`). None
of them trusts `Lean.ofReduceBool`.
-/

namespace BoundedU32

open Evidentc

def tryFnName : String := "bounded_u32_try"

/-- The Rust AST of the function. -/
def tryRust : Rust.ArrayFnDef := tryProgram.toRust tryFnName

/-- The WGSL AST of the function. -/
def tryWgsl : Wgsl.ArrayFnDef := tryProgram.toWgsl tryFnName

theorem tryProgram_toRust? : tryProgram.toRust? tryFnName = .ok tryRust := by
  unfold Ir.ArrayProgram.toRust?
  rw [if_pos tryProgram_checked]
  rfl

theorem tryProgram_toWgsl? : tryProgram.toWgsl? tryFnName = .ok tryWgsl := by
  unfold Ir.ArrayProgram.toWgsl?
  rw [if_pos tryProgram_checked]
  rfl

/-- The Rust function `bounded_u32_try` returns the two words of `tryWords` on every
candidate and bound. -/
theorem tryRust_eval (r bound : BitVec 32) : tryRust.eval [r, bound] = some (tryWords r bound) := by
  rw [tryProgram.toRust?_eval tryFnName tryRust tryProgram_toRust?, tryProgram_eval]

/-- The WGSL function `bounded_u32_try` returns the two words of `tryWords` on every
candidate and bound. -/
theorem tryWgsl_eval (r bound : BitVec 32) : tryWgsl.eval [r, bound] = some (tryWords r bound) := by
  rw [tryProgram.toWgsl?_eval tryFnName tryWgsl tryProgram_toWgsl?, tryProgram_eval]

/-- No `+` or `*` of the WGSL function is a const-expression. -/
theorem tryWgsl_noConstArith : tryWgsl.noConstArith = true :=
  tryProgram.toWgsl?_noConstArith tryFnName tryWgsl tryProgram_toWgsl?

end BoundedU32
