import Xoshiro128State.Model
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The xoshiro128 state update in Rust and WGSL

Two functions per target, both lowered from `nextProgram` by the checked lowerings of the
evidentc library:

* `xoshiro128_next`, which takes the four words of a state and returns the four words of the
  next state as an array (`Evidentc.Ir.ArrayProgram.toRust?`, `toWgsl?`):
  `[u32; 4]` in Rust, `array<u32, 4>` in WGSL;
* `xoshiro128_advance`, which updates a state in place
  (`Evidentc.Ir.ArrayProgram.toRustInPlace?`, `toWgslInPlace?`): through
  `state: &mut [u32; 4]` in Rust and `state: ptr<function, array<u32, 4>>` in WGSL.

The theorems below compose the lowering theorems with `nextProgram_eval`: each array
function returns the words of the next state on every state (`nextRust_eval`,
`nextWgsl_eval`), and each in-place function leaves the words of the next state in the
state array, for every state (`advanceRust_run`, `advanceWgsl_run`). None of them trusts
`Lean.ofReduceBool`.
-/

namespace Xoshiro128State

open Evidentc

def nextFnName : String := "xoshiro128_next"

def advanceFnName : String := "xoshiro128_advance"

/-- The Rust AST of the function that returns the next state. -/
def nextRust : Rust.ArrayFnDef := nextProgram.toRust nextFnName

/-- The WGSL AST of the function that returns the next state. -/
def nextWgsl : Wgsl.ArrayFnDef := nextProgram.toWgsl nextFnName

/-- The Rust AST of the function that updates the state in place. -/
def advanceRust : Rust.InPlaceFnDef := nextProgram.toRustInPlace advanceFnName stateName

/-- The WGSL AST of the function that updates the state in place. -/
def advanceWgsl : Wgsl.InPlaceFnDef := nextProgram.toWgslInPlace advanceFnName stateName

theorem nextProgram_toRust? : nextProgram.toRust? nextFnName = .ok nextRust := by
  unfold Ir.ArrayProgram.toRust?
  rw [if_pos nextProgram_checked]
  rfl

theorem nextProgram_toWgsl? : nextProgram.toWgsl? nextFnName = .ok nextWgsl := by
  unfold Ir.ArrayProgram.toWgsl?
  rw [if_pos nextProgram_checked]
  rfl

theorem nextProgram_toRustInPlace? :
    nextProgram.toRustInPlace? advanceFnName stateName = .ok advanceRust := by
  unfold Ir.ArrayProgram.toRustInPlace?
  rw [if_pos nextProgram_inPlaceChecked]
  rfl

theorem nextProgram_toWgslInPlace? :
    nextProgram.toWgslInPlace? advanceFnName stateName = .ok advanceWgsl := by
  unfold Ir.ArrayProgram.toWgslInPlace?
  rw [if_pos nextProgram_inPlaceChecked]
  rfl

/-- The Rust function `xoshiro128_next` returns the words of the next state on the words of
every state. -/
theorem nextRust_eval (s : State) : nextRust.eval s.words = some (next s).words := by
  rw [nextProgram.toRust?_eval nextFnName nextRust nextProgram_toRust?, nextProgram_eval]

/-- The WGSL function `xoshiro128_next` returns the words of the next state on the words of
every state. -/
theorem nextWgsl_eval (s : State) : nextWgsl.eval s.words = some (next s).words := by
  rw [nextProgram.toWgsl?_eval nextFnName nextWgsl nextProgram_toWgsl?, nextProgram_eval]

/-- The Rust function `xoshiro128_advance`, called on an array that holds a state, leaves
the next state in that array. -/
theorem advanceRust_run (s : State) : advanceRust.run s.words = some (next s).words := by
  rw [nextProgram.toRustInPlace?_run advanceFnName stateName advanceRust
    nextProgram_toRustInPlace?, nextProgram_eval]

/-- The WGSL function `xoshiro128_advance`, called on a pointer to an array that holds a
state, leaves the next state in that array. -/
theorem advanceWgsl_run (s : State) : advanceWgsl.run s.words = some (next s).words := by
  rw [nextProgram.toWgslInPlace?_run advanceFnName stateName advanceWgsl
    nextProgram_toWgslInPlace?, nextProgram_eval]

/-- No `+` or `*` of the WGSL functions is a const-expression (there is none: the update
uses `^`, `<<` and a rotation only). -/
theorem nextWgsl_noConstArith : nextWgsl.noConstArith = true :=
  nextProgram.toWgsl?_noConstArith nextFnName nextWgsl nextProgram_toWgsl?

theorem advanceWgsl_noConstArith : advanceWgsl.noConstArith = true :=
  nextProgram.toWgslInPlace?_noConstArith advanceFnName stateName advanceWgsl
    nextProgram_toWgslInPlace?

end Xoshiro128State
