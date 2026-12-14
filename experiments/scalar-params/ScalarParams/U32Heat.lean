import Evidentc.Ir.Params.U32Lower

/-!
# A fixed-point heat step with run-time weights and shift

The form of `heat_advance` of `experiments/heat-grid` (an explicit step of the 1-D heat
equation in fixed point, in place, with a loop over the interior cells that carries the old left
neighbour in a variable, the end cells held), on 16 `u32` cells, with the weights `p`, `q` and
the shift `s` as `u32` parameters:

```
u'[i] = ((p * u[i-1] + q * u[i]) + p * u[i+1]) >> (s & 31)      for 0 < i < 15
```

with `+` and `*` modulo `2^32` and a logical shift. For the heat equation with the ratio
`p / 2^s` the caller passes `q = 2^s - 2p`. The shift amount is `s & 31`: the check of the IR
requires a shift by an expression to be below 32 (`Evidentc.Ir.Expr.below32`), and the mask makes
it so for every value of `s`.

What is proven here is about the lowerings (`heatRust_runWith`, `heatWgsl_runWith`); what the
program computes is tested against a Python implementation of the formula (`check_u32_heat.py`).
-/

namespace ScalarParams.U32Heat

open Evidentc Evidentc.Ir

/-- The number of cells. -/
def len : Nat := 16

/-- `(i + k)`, an index of the loop. -/
def at' (k : Nat) : Ir.Expr := .add (.var "i") (.lit (BitVec.ofNat 32 k))

/-- The heat step with the parameters `p`, `q` and `s`. -/
def program : U32ParamProgram where
  params := ["p", "q", "s"]
  core := {
    len := len
    body := [
      .load "first" (.lit 0),
      .stmt (.decl "prev" (.var "first")),
      .loop "i" (len - 2) [
        .load "c" (at' 1),
        .load "r" (at' 2),
        .store (at' 1) (.shrBy
          (.add (.add (.mul (.var "prev") (.var "p")) (.mul (.var "c") (.var "q"))) (.mul (.var "r") (.var "p")))
          (.and (.var "s") (.lit 31))),
        .stmt (.assign "prev" (.var "c"))]] }

def fnName : String := "heat_advance"

def stateName : String := "state"

theorem program_checked : program.stateChecked stateName = true := by decide

/-- The Rust AST of the function. -/
def heatRust : Rust.U32PFnDef := program.toRust fnName stateName

/-- The WGSL AST of the function. -/
def heatWgsl : Wgsl.U32PFnDef := program.toWgsl fnName stateName

theorem program_toRust? : program.toRust? fnName stateName = .ok heatRust := by
  unfold U32ParamProgram.toRust?
  rw [if_pos program_checked]
  rfl

theorem program_toWgsl? : program.toWgsl? fnName stateName = .ok heatWgsl := by
  unfold U32ParamProgram.toWgsl?
  rw [if_pos program_checked]
  rfl

/-- The Rust function, called with `p`, `q` and `s`, leaves the words that the program leaves
with those parameter values, on every array. -/
theorem heatRust_runWith (p q s : BitVec 32) (u : List (BitVec 32)) :
    heatRust.run [p, q, s] u = program.run [p, q, s] u :=
  program.toRust?_runWith fnName stateName heatRust program_toRust? _ u

/-- The WGSL function, the same for every outcome of an out-of-bounds access. -/
theorem heatWgsl_runWith (o : Oob) (p q s : BitVec 32) (u : List (BitVec 32)) :
    heatWgsl.run o [p, q, s] u = program.run [p, q, s] u :=
  program.toWgsl?_runWith fnName stateName heatWgsl program_toWgsl? o _ u

/-- No `+` or `*` of the WGSL function is a const-expression. -/
theorem heatWgsl_noConstArith : heatWgsl.noConstArith = true :=
  program.toWgsl?_noConstArith fnName stateName heatWgsl program_toWgsl?

-- heat-grid's default step size (`p = 64`, `s = 8`, `q = 256 - 128`) on a ramp: the interior of
-- a linear profile is unchanged, and the end cells are held.
#guard program.run [64, 128, 8] ((List.range len).map fun k => BitVec.ofNat 32 (1000 * k)) =
  some ((List.range len).map fun k => BitVec.ofNat 32 (1000 * k))
-- A shift of 40 is a shift of 40 & 31 = 8.
#guard program.run [64, 128, 40] ((List.range len).map fun k => BitVec.ofNat 32 (1000 * k)) =
  program.run [64, 128, 8] ((List.range len).map fun k => BitVec.ofNat 32 (1000 * k))

-- Without the mask, the shift by `s` is refused: `s` has no bound below 32.
#guard (U32ParamProgram.mk program.params { program.core with
  body := [.load "first" (.lit 0), .stmt (.decl "prev" (.var "first")),
    .loop "i" (len - 2) [.load "c" (at' 1), .load "r" (at' 2),
      .store (at' 1) (.shrBy (.add (.add (.mul (.var "prev") (.var "p")) (.mul (.var "c") (.var "q")))
        (.mul (.var "r") (.var "p"))) (.var "s")),
      .stmt (.assign "prev" (.var "c"))]] }).checked = false

end ScalarParams.U32Heat
