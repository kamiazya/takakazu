import Evidentc.Ir.Params.Lower

/-!
# A window read at a clamped `u32` offset

A program whose `u32` parameter `k` is used both as an index and as a value:
```
o = min(k, 7)
dst[i] = (src[o + i] * s) + f32(k)      for i in 0 .. 8
```
on a source of 16 cells, with an `f32` parameter `s`. The parameter `k` has no interval, so the
check of the IR accepts it as an index only through the clamp `select .lt k 8 k 7`, which
`Evidentc.Ir.Expr.bound` knows is in `[0, 8)`; `o + i` is then in `[0, 15)`. Its value `f32(k)`
is rounded to binary32 (`Evidentc.Ir.FExpr.ofU32`), so a large `k` exercises the conversion.

What is proven here is about the lowerings (`gatherRust_runWith`, `gatherWgsl_runWith`); what the
program computes is tested against a Python implementation (`check_gather.py`).
-/

namespace ScalarParams.Gather

open Evidentc Evidentc.Ir

/-- The source length; the destination uses the first 8 cells of its 16. -/
def len : Nat := 16

/-- `min(k, 7)`, the clamp that bounds the offset. -/
def offset : Ir.Expr := .select .lt (.var "k") (.lit 8) (.var "k") (.lit 7)

/-- The window read, with the `f32` parameter `s` and the `u32` parameter `k`. -/
def program : ParamProgram where
  params := [("s", .f32), ("k", .u32)]
  core := {
    len := len
    arrays := [("src", false), ("dst", true)]
    body := [.loop "i" 8
      [.load "x" 0 (.add offset (.var "i")),
       .store 1 (.var "i") (.add (.mul (.var "x") (.var "s")) (.ofU32 (.var "k")))]] }

theorem program_checked : program.checked = true := by decide

def fnName : String := "gather"

/-- The Rust AST of the function. -/
def gatherRust : Rust.PFnDef := program.toRust fnName

/-- The WGSL AST of the function. -/
def gatherWgsl : Wgsl.PFnDef := program.toWgsl fnName

theorem program_toRust? : program.toRust? fnName = .ok gatherRust := by
  unfold ParamProgram.toRust?
  rw [if_pos program_checked]
  rfl

theorem program_toWgsl? : program.toWgsl? fnName = .ok gatherWgsl := by
  unfold ParamProgram.toWgsl?
  rw [if_pos program_checked]
  rfl

/-- The Rust function, called with `s` and `k`, leaves the arrays that the program leaves with
those parameter values, over every binary32 interface, on all arrays. -/
theorem gatherRust_runWith {F : Type} (ops : Binary32Ops F) (s : F) (k : BitVec 32)
    (arrs : List (List F)) :
    gatherRust.run ops [.inr s, .inl k] arrs = program.runWith ops OobOf.trap [.inr s, .inl k] arrs :=
  program.toRust?_runWith ops fnName gatherRust program_toRust? _ arrs

/-- The WGSL function, the same for every outcome of an out-of-bounds access. -/
theorem gatherWgsl_runWith {F : Type} (ops : Binary32Ops F) (o : OobOf F) (s : F) (k : BitVec 32)
    (arrs : List (List F)) :
    gatherWgsl.run ops o [.inr s, .inl k] arrs = program.runWith ops OobOf.trap [.inr s, .inl k] arrs :=
  program.toWgsl?_runWith ops fnName gatherWgsl program_toWgsl? o _ arrs

/-- No `+`, `-`, `*` or `/` of the WGSL function is a const-expression. -/
theorem gatherWgsl_noConstArith : gatherWgsl.noConstArith = true :=
  program.toWgsl?_noConstArith fnName gatherWgsl program_toWgsl?

-- Without the clamp, the same program is refused: `k` has no interval.
#guard (ParamProgram.mk program.params { program.core with
  body := [.loop "i" 8 [.load "x" 0 (.add (.var "k") (.var "i")),
    .store 1 (.var "i") (.add (.mul (.var "x") (.var "s")) (.ofU32 (.var "k")))]] }).checked = false

end ScalarParams.Gather
