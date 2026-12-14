import Evidentc.Ir.Params.Lower

/-!
# A damped wave step whose coefficients are parameters

The explicit step of the damped 2-D wave equation on an `8 × 8` grid of `f32` cells, as in
`experiments/wave-grid`, solved for the next field:

```
u⁺ = A (u[W] + u[E] + u[N] + u[S]) + B u - D u⁻
```

with `A = C² / (1 + β)`, `B = (2 - 4C²) / (1 + β)` and `D = (1 - β) / (1 + β)` for the Courant
number squared `C²` and the damping `β`. Here `A`, `B` and `D` are not literals: they are the
`f32` parameters `a`, `b` and `d` of the program, which the caller computes, so one generated
function serves every time step and damping. The cell is computed as written,
`((a * ((w + e) + (n + s))) + (b * c)) - (d * p)`, each operation rounded once.

`program` reads the current field `cur` and replaces the interior cells of `prev` by the next
field (the border cells are left unchanged); every iteration reads `prev` only at its own cell,
before writing it. The neighbours `k - 1` and `k - 8` are the wrapping sums `k + (2^32 - 1)` and
`k + (2^32 - 8)`, which the check of the IR proves in range.

What is proven here is about the lowerings: `waveRust_runWith` and `waveWgsl_runWith`, from
`ParamProgram.toRust_runWith` and `ParamProgram.toWgsl_runWith`. That `program` computes the
formula above at every interior cell is not proven here (for literal coefficients,
`experiments/wave-grid` proves it of its program); it is tested against an independent Python
implementation of the formula (`check_vectors.py`).
-/

namespace ScalarParams.Wave

open Evidentc Evidentc.Ir

/-- The side of the grid. -/
def side : Nat := 8

/-- `a + k` as a `u32` expression. -/
def plus (a : Ir.Expr) (k : Nat) : Ir.Expr := .add a (.lit (BitVec.ofNat 32 k))

/-- The interior cell `k = (j + 1) * 8 + (i + 1)`. -/
def cellIndex : Ir.Expr :=
  .add (.mul (plus (.var "j") 1) (.lit (BitVec.ofNat 32 side))) (plus (.var "i") 1)

/-- `((a * ((w + e) + (n + s))) + (b * c)) - (d * p)`. -/
def cellExpr : Ir.FExpr :=
  .sub (.add (.mul (.var "a") (.add (.add (.var "west") (.var "east")) (.add (.var "north") (.var "south"))))
      (.mul (.var "b") (.var "centre")))
    (.mul (.var "d") (.var "old"))

/-- The body of the inner loop: one interior cell. -/
def cellBody : List Ir.FIStmt :=
  [.load "centre" 0 cellIndex,
   .load "west" 0 (plus cellIndex (2 ^ 32 - 1)),
   .load "east" 0 (plus cellIndex 1),
   .load "north" 0 (plus cellIndex (2 ^ 32 - side)),
   .load "south" 0 (plus cellIndex side),
   .load "old" 1 cellIndex,
   .store 1 cellIndex cellExpr]

/-- The step, with the coefficients `a`, `b`, `d` as `f32` parameters. -/
def program : ParamProgram where
  params := [("a", .f32), ("b", .f32), ("d", .f32)]
  core := {
    len := side * side
    arrays := [("cur", false), ("prev", true)]
    body := [.loop "j" (side - 2) [.loop "i" (side - 2) cellBody]] }

theorem program_checked : program.checked = true := by decide

def fnName : String := "wave_step"

/-- The Rust AST of the function. -/
def waveRust : Rust.PFnDef := program.toRust fnName

/-- The WGSL AST of the function. -/
def waveWgsl : Wgsl.PFnDef := program.toWgsl fnName

theorem program_toRust? : program.toRust? fnName = .ok waveRust := by
  unfold ParamProgram.toRust?
  rw [if_pos program_checked]
  rfl

theorem program_toWgsl? : program.toWgsl? fnName = .ok waveWgsl := by
  unfold ParamProgram.toWgsl?
  rw [if_pos program_checked]
  rfl

/-- The Rust function, called with the coefficients `a`, `b`, `d`, leaves the arrays that the
program leaves with those parameter values, over every binary32 interface, on all arrays. -/
theorem waveRust_runWith {F : Type} (ops : Binary32Ops F) (a b d : F) (arrs : List (List F)) :
    waveRust.run ops [.inr a, .inr b, .inr d] arrs =
      program.runWith ops OobOf.trap [.inr a, .inr b, .inr d] arrs :=
  program.toRust?_runWith ops fnName waveRust program_toRust? _ arrs

/-- The WGSL function, called with the coefficients `a`, `b`, `d`, leaves the arrays that the
program leaves with those parameter values, over every binary32 interface, for every outcome of
an out-of-bounds access, on all arrays. -/
theorem waveWgsl_runWith {F : Type} (ops : Binary32Ops F) (o : OobOf F) (a b d : F)
    (arrs : List (List F)) :
    waveWgsl.run ops o [.inr a, .inr b, .inr d] arrs =
      program.runWith ops OobOf.trap [.inr a, .inr b, .inr d] arrs :=
  program.toWgsl?_runWith ops fnName waveWgsl program_toWgsl? o _ arrs

/-- No `+`, `-`, `*` or `/` of the WGSL function is a const-expression. -/
theorem waveWgsl_noConstArith : waveWgsl.noConstArith = true :=
  program.toWgsl?_noConstArith fnName waveWgsl program_toWgsl?

end ScalarParams.Wave
