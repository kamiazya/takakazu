import F32Transcendentals.Log
import F32Transcendentals.SinCos

/-!
# A shading kernel: `sin(ln x)` as one `f32` program of the IR

`Rings.program` computes `rings_f32(x) = sin(ln x)`, a periodic pattern in the logarithm of its
input: bands equally spaced in `ln x`, which keep their look under a change of scale of `x`
(the inverse of an exponential falloff fed to a periodic function). It is one `F32Program`,
built from the two programs of this experiment without a new operation:

* the declarations of `Log.program`, unchanged, then `lnx`, the result of `Log.program`;
* the declarations of `SinCos.sinProgram` with each name prefixed by `s_` (so that `k` and `s`
  do not clash with those of `log`) and `x` read as `lnx`, then the result of `sinProgram`
  with the same renaming.

Its value over every binary32 interface is `SinCos.sinValue ops (Log.value ops x)`
(`program_evalWith`), and its Rust and WGSL ASTs, from the checked lowerings, return that value
(`ringsRust_evalF32`, `ringsWgsl_evalF32`). The error bound, for `1/16 ≤ x ≤ 16`, is composed
from those of the parts with mathlib in `experiments/exp-f32` (`ExpF32.RingsBound`).

This module depends on Lean core and evidentc only.
-/

namespace F32Transcendentals.Rings

open Evidentc Evidentc.Ir

/-- The names of `sinProgram` in the kernel: `x` is the logarithm, the others are prefixed. -/
def sinName (n : String) : String := if n = "x" then "lnx" else "s_" ++ n

/-- An expression of `sinProgram` with its names renamed by `sinName`. It covers the
constructors that `sinProgram` uses (variables, literals, `+`, `-`, `*`, `trunc`, `selectLt`) and
negation; it leaves any other unchanged. -/
def renameSin : FExpr → FExpr
  | .var n => .var (sinName n)
  | .add a b => .add (renameSin a) (renameSin b)
  | .sub a b => .sub (renameSin a) (renameSin b)
  | .mul a b => .mul (renameSin a) (renameSin b)
  | .neg a => .neg (renameSin a)
  | .trunc a => .trunc (renameSin a)
  | .selectLt a b t f => .selectLt (renameSin a) (renameSin b) (renameSin t) (renameSin f)
  | e => e

/-- The kernel: `sin(ln x)`. -/
def program : F32Program where
  params := [("x", .f32)]
  body := []
  decls := Log.program.decls ++ [("lnx", Log.program.result)] ++
    SinCos.decls.map fun d => (sinName d.1, renameSin d.2)
  result := renameSin SinCos.sinProgram.result

theorem program_checked : program.checked = true := by decide

/-- The kernel's value over every binary32 interface is `sin_f32` of `log_f32`, on every
argument. -/
theorem program_evalWith {F : Type} (ops : Binary32Ops F) (x : F) :
    program.evalWith ops [.inr x] = some (SinCos.sinValue ops (Log.value ops x)) :=
  rfl

/-- The IR's value of the kernel, on every bit pattern `x`. -/
theorem program_eval (x : BitVec 32) :
    program.eval [.inr x] = some (SinCos.sinValue Binary32.rne (Log.value Binary32.rne x)) :=
  program_evalWith Binary32.rne x

/-! ## Rust and WGSL -/

/-- The name of the emitted function. -/
def name : String := "rings_f32"

def ringsRust : Rust.F32FnDef := program.toRust name
def ringsWgsl : Wgsl.F32FnDef := program.toWgsl name

theorem program_toRust? : program.toRust? name = .ok ringsRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos program_checked]; rfl
theorem program_toWgsl? : program.toWgsl? name = .ok ringsWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos program_checked]; rfl

/-- The Rust AST of `rings_f32` returns `sin_f32(log_f32(x))` over every binary32 interface. -/
theorem ringsRust_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    ringsRust.evalF32 ops [.inr x] = some (SinCos.sinValue ops (Log.value ops x)) := by
  rw [Ir.F32Program.toRust?_eval ops name program ringsRust program_toRust?, program_evalWith]

/-- The WGSL AST of `rings_f32` returns `sin_f32(log_f32(x))` over every binary32 interface. -/
theorem ringsWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    ringsWgsl.evalF32 ops [.inr x] = some (SinCos.sinValue ops (Log.value ops x)) := by
  rw [Ir.F32Program.toWgsl?_eval ops name program ringsWgsl program_toWgsl?, program_evalWith]

/-- No `+`, `-`, `*` or `trunc` of the WGSL AST is a const-expression. -/
theorem ringsWgsl_noConstArith : ringsWgsl.noConstArith = true :=
  program.toWgsl?_noConstArith name ringsWgsl program_toWgsl?

-- `sin(ln 1) = 0`, exactly.
#guard SinCos.sinValue Binary32.rne (Log.value Binary32.rne 0x3F800000) = 0x00000000

end F32Transcendentals.Rings
