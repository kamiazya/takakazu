import Evidentc.Ir.Storage.UniformTheorem
import StorageLowering.Wave

/-!
# Two programs with parameters, per cell, with the parameters in a uniform binding

* `uWave P`: the wave step of `StorageLowering.Stencil` with the three coefficients as the
  `f32` parameters `a`, `b`, `d`, the formula of `experiments/scalar-params`:
  `prev[k] = ((a * ((w + e) + (n + s))) + (b * c)) - (d * prev[k])` at every interior cell.
* `gather`: the gather of `experiments/scalar-params`, `dst[i] = (src[min(k, 7) + i] * s) + f32(k)`
  for `i < 8` on 16 cells, with `s: f32` and `k: u32`; one invocation per `i`. The parameter `k`
  is read in an index of `src`, which is not stored, and in a value.

Both pass the check (`decide`), and `toUKernel?_dispatch` applies to their kernels. The negative
controls: two programs that the check refuses (an own cell that reads a parameter, a parameter
named like the uniform variable), and three mutated kernels: the struct with `a` and `b`
exchanged (`swapFields`), the `let` of `b` reading the member `a` (`sameFieldText`, a text
mutant, whose meaning in the model is the kernel run with the value of `a` for `b`,
`sameFieldArgs`), and the gather's `k` declared `f32` (`u32AsF32`). A fourth, added after the
pre-registration: `a` read as the element of `cur` at the stored index (`asElement`).

What the two programs compute is tested against a Python implementation of the formulas
(`uniform_reference.py`), not proven.
-/

namespace StorageLowering.Wave

open Evidentc Evidentc.Ir.Storage

/-! ## The wave step with its coefficients as parameters -/

/-- `((a * ((w + e) + (n + s))) + (b * c)) - (d * p)`. -/
def uCellExpr : Ir.FExpr :=
  .sub (.add (.mul (.var "a") (.add (.add (.var "west") (.var "east")) (.add (.var "north") (.var "south"))))
      (.mul (.var "b") (.var "centre")))
    (.mul (.var "d") (.var "old"))

/-- The body of the inner loop, with the coefficients read from the parameters. -/
def uCellBody (P : Params) : List Ir.FIStmt :=
  let k := cellIndex P
  [.load "centre" curArray k,
   .load "west" curArray (plus k (2 ^ 32 - 1)),
   .load "east" curArray (plus k 1),
   .load "north" curArray (plus k (2 ^ 32 - P.n)),
   .load "south" curArray (plus k P.n),
   .load "old" prevArray k,
   .store prevArray k uCellExpr]

/-- The wave step with the `f32` parameters `a`, `b`, `d`. -/
def uWave (P : Params) : UProgram where
  params := [("a", .f32), ("b", .f32), ("d", .f32)]
  core := withInner P (uCellBody P)

/-- Its kernel. -/
def uWaveKernel (P : Params) : UKernel := toUKernel entryName (uWave P)

theorem default_uWave_lowers : toUKernel? entryName (uWave defaultParams) = .ok (uWaveKernel defaultParams) := by
  have h : (uPerCellChecked (uWave defaultParams) && uEntryNameOk entryName (uWave defaultParams)) = true := by
    decide
  rw [toUKernel?, if_pos h]
  rfl

/-- For every `P` whose lowering succeeds, every binary32 interface, every behavior out of
range, all values of `a`, `b`, `d`, all fields of `n²` values and every list of ids that holds
each id of the grid once, the kernel with `a`, `b`, `d` in the uniform binding leaves the
arrays that the program leaves with those values. -/
theorem uWave_runWith {F : Type} (ops : Binary32Ops F) (o : OobOf F) (P : Params) (k : UKernel)
    (hk : toUKernel? entryName (uWave P) = .ok k) (a b d : F) (cur prev : List F)
    (hc : cur.length = P.n * P.n) (hp : prev.length = P.n * P.n) (ids : List Gid)
    (hids : (ids.filter k.kernel.inGrid).Perm (gridIds k.kernel.counters)) :
    k.dispatch ops o [.inr a, .inr b, .inr d] [cur, prev] ids =
      (uWave P).runWith ops OobOf.trap [.inr a, .inr b, .inr d] [cur, prev] :=
  toUKernel?_dispatch ops o entryName (uWave P) k hk _ [cur, prev] rfl
    (fun x hx => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hc
      · exact hp) ids hids

theorem default_uWave_dispatchIds :
    ((dispatchIds defaultParams).filter (uWaveKernel defaultParams).kernel.inGrid).Perm
      (gridIds (uWaveKernel defaultParams).kernel.counters) :=
  List.isPerm_iff.mp (by decide)

theorem default_uWave_runWith {F : Type} (ops : Binary32Ops F) (o : OobOf F) (a b d : F) (cur prev : List F)
    (hc : cur.length = 64) (hp : prev.length = 64) :
    (uWaveKernel defaultParams).dispatch ops o [.inr a, .inr b, .inr d] [cur, prev] (dispatchIds defaultParams) =
      (uWave defaultParams).runWith ops OobOf.trap [.inr a, .inr b, .inr d] [cur, prev] :=
  uWave_runWith ops o defaultParams _ default_uWave_lowers a b d cur prev hc hp _ default_uWave_dispatchIds

/-! ## The gather, with a `u32` parameter -/

namespace Gather

def len : Nat := 16

/-- `min(k, 7)`. -/
def offset : Ir.Expr := .select .lt (.var "k") (.lit 8) (.var "k") (.lit 7)

def program : UProgram where
  params := [("s", .f32), ("k", .u32)]
  core := {
    len := len
    arrays := [("src", false), ("dst", true)]
    body := [.loop "i" 8
      [.load "x" 0 (.add offset (.var "i")),
       .store 1 (.var "i") (.add (.mul (.var "x") (.var "s")) (.ofU32 (.var "k")))]] }

def entryName : String := "gather"

def kernel : UKernel := toUKernel entryName program

theorem lowers : toUKernel? entryName program = .ok kernel := by
  have h : (uPerCellChecked program && uEntryNameOk entryName program) = true := by decide
  rw [toUKernel?, if_pos h]
  rfl

/-- One workgroup of 64: 8 ids in the grid, 56 past it. -/
def dispatchIds : List Gid := boxIds 64 1 1

theorem dispatchIds_perm : (dispatchIds.filter kernel.kernel.inGrid).Perm (gridIds kernel.kernel.counters) :=
  List.isPerm_iff.mp (by decide)

/-- For every binary32 interface, every behavior out of range, all values of `s` and `k` and all
arrays of 16 values, the kernel with `s` and `k` in the uniform binding leaves the arrays that
the program leaves with those values. -/
theorem kernel_runWith {F : Type} (ops : Binary32Ops F) (o : OobOf F) (s : F) (k : BitVec 32)
    (src dst : List F) (hs : src.length = 16) (hd : dst.length = 16) :
    kernel.dispatch ops o [.inr s, .inl k] [src, dst] dispatchIds =
      program.runWith ops OobOf.trap [.inr s, .inl k] [src, dst] :=
  toUKernel?_dispatch ops o entryName program kernel lowers _ [src, dst] rfl
    (fun x hx => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hs
      · exact hd) dispatchIds dispatchIds_perm

end Gather

/-! ## Negative controls -/

/-- The gather with its own cell at `i + min(k, 7)`: in range, but it reads the parameter `k`. -/
def ownReadsParam : UProgram :=
  { Gather.program with core := { Gather.program.core with
    body := [.loop "i" 8
      [.load "x" 0 (.add Gather.offset (.var "i")),
       .store 1 (.add (.var "i") Gather.offset) (.add (.mul (.var "x") (.var "s")) (.ofU32 (.var "k")))]] } }

/-- Refused by the distinct-cells rule only: the program is checked and its own index stays at
its own cell, but the cells of the grid cannot be computed without the value of `k`. -/
theorem ownReadsParam_refused :
    ownReadsParam.checked = true ∧ uPerCellChecked ownReadsParam = false ∧
      (match ownIndex (PerCell.inner ownReadsParam.core) with
        | some e₀ => ownCellOnly (irStored (PerCell.inner ownReadsParam.core)) e₀ (PerCell.inner ownReadsParam.core) &&
            !cellsOk (PerCell.counters ownReadsParam.core) e₀ ownReadsParam.core.len
        | none => false) = true := by
  decide

/-- The wave step with its parameter `a` named `params`, the name of the uniform variable. -/
def paramNamedUniform : UProgram :=
  { params := [("params", .f32), ("b", .f32), ("d", .f32)]
    core := withInner defaultParams ((uCellBody defaultParams).map fun
      | .store a e _ => .store a e (.sub (.add (.mul (.var "params") (.add (.add (.var "west") (.var "east"))
          (.add (.var "north") (.var "south")))) (.mul (.var "b") (.var "centre"))) (.mul (.var "d") (.var "old")))
      | s => s) }

/-- Refused, while the same program with any other name for that parameter is checked. -/
theorem paramNamedUniform_refused :
    paramNamedUniform.checked = true ∧ uPerCellChecked paramNamedUniform = false ∧
      uPerCellChecked (uWave defaultParams) = true := by
  decide

/-- The wave kernel whose struct lists `b` before `a`; the host still writes `a`, `b`, `d`. -/
def swapFields (P : Params) : UKernel :=
  { uWaveKernel P with params := [("b", .f32), ("a", .f32), ("d", .f32)] }

/-- The text of the wave kernel with `let b = params.a;`. -/
def sameFieldText (P : Params) : String :=
  (uWaveKernel P).printWith fun n => if n == "b" then "a" else n

/-- The meaning of `sameFieldText` in the model: the arguments with the value of `a` for `b`. -/
def sameFieldArgs {F : Type} : List (BitVec 32 ⊕ F) → List (BitVec 32 ⊕ F)
  | [a, _, d] => [a, a, d]
  | args => args

/-- The wave step with the parameter `a` read as an array element (a control added after the
pre-registration): the member is named `_a`, and the store is preceded by
`let a = cur[<the stored index>];`, so `a` is the centre cell instead of the argument; the
mutant `as_element` of `experiments/scalar-params`, for the uniform binding. -/
def asElement (P : Params) : UProgram where
  params := [("_a", .f32), ("b", .f32), ("d", .f32)]
  core := withInner P ((uCellBody P).flatMap fun
    | .store arr e v => [.load "a" curArray e, .store arr e v]
    | s => [s])

/-- Its kernel, from the unchecked lowering; the host still writes `a`, `b`, `d`. -/
def asElementKernel (P : Params) : UKernel := toUKernel entryName (asElement P)

-- The check accepts it: only a comparison of values catches it.
#guard uPerCellChecked (asElement defaultParams) && uEntryNameOk entryName (asElement defaultParams)

/-- The gather kernel whose struct declares `k: f32`. -/
def u32AsF32 : UKernel := { Gather.kernel with params := [("s", .f32), ("k", .f32)] }

/-- In the model it has no value for any arguments of the program's types. -/
theorem u32AsF32_none {F : Type} (ops : Binary32Ops F) (o : OobOf F) (s : F) (k : BitVec 32)
    (arrs : List (List F)) (ids : List Gid) :
    u32AsF32.dispatch ops o [.inr s, .inl k] arrs ids = none := by
  unfold UKernel.dispatch
  split
  · rfl
  · rfl

end StorageLowering.Wave
