import Evidentc.Ir.Storage.Theorem
import StorageLowering.Stencil

/-!
# The wave step, per cell

`program P` (`StorageLowering.Stencil`, the loop program of the wave step of
`experiments/wave-grid`, copied), passes the per-cell check: its innermost body stores `prev`
only at the cell `k = (j + 1) * n + (i + 1)`, reads `prev` only there, and reads `cur`, which
it never stores, at `k` and its four neighbours. So the lowering gives a kernel with one
invocation per interior cell, and `kernel_runWith` instantiates `toKernel?_dispatch`:
running the kernel once for every id leaves the arrays that the loop program leaves.

The negative controls are programs that pass `F32IndexedProgram.checked` (so the loop form
is lowered) but not the per-cell check: a body that also writes the neighbouring cell
`k + 1`, one that reads `prev` at the shifted cell `k + n`, and one whose own cell
`n + 1 + i` does not depend on `j` (two invocations write the same cell). And a kernel
without the bounds check (`noBounds`) leaves other arrays than the loop program when the
dispatch has ids past the grid, as a dispatch of whole workgroups of `8 × 8` has whenever
`n - 2` is not a multiple of `8`.
-/

namespace StorageLowering.Wave

open Evidentc Evidentc.Ir.Storage

def entryName : String := "wave_step"

/-- The kernel of the wave step. -/
def kernel (P : Params) : Kernel := toKernel entryName (program P)

/-- The ids of the dispatch of whole workgroups of `8 × 8` that covers the interior. -/
def dispatchIds (P : Params) : List Gid :=
  let w := (P.n - 2 + 7) / 8 * 8
  boxIds w w 1

theorem default_perCell : perCellChecked (program defaultParams) = true := by decide

theorem default_entryNameOk : entryNameOk entryName (program defaultParams) = true := by decide

theorem default_lowers : toKernel? entryName (program defaultParams) = .ok (kernel defaultParams) := by
  rw [toKernel?, default_perCell, default_entryNameOk]
  rfl

/-- For every `P` whose lowering succeeds, every binary32 interface, every behavior out of
range, all fields of `n²` values and every list of ids that holds each id of the grid once,
running the kernel leaves the arrays that the loop program leaves. -/
theorem kernel_runWith {F : Type} (ops : Binary32Ops F) (o : OobOf F) (P : Params)
    (k : Kernel) (hk : toKernel? entryName (program P) = .ok k) (cur prev : List F)
    (hc : cur.length = P.n * P.n) (hp : prev.length = P.n * P.n) (ids : List Gid)
    (hids : (ids.filter k.inGrid).Perm (gridIds k.counters)) :
    k.dispatch ops o [cur, prev] ids = (program P).runWith ops OobOf.trap [cur, prev] :=
  toKernel?_dispatch ops o entryName (program P) k hk [cur, prev] rfl
    (fun a ha => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hc
      · exact hp) ids hids

/-- The dispatch of one workgroup of `8 × 8` for the shipped `8 × 8` grid (`6 × 6` interior
cells) holds each id of the grid once, and `28` ids past it. -/
theorem default_dispatchIds :
    ((dispatchIds defaultParams).filter (kernel defaultParams).inGrid).Perm
      (gridIds (kernel defaultParams).counters) :=
  List.isPerm_iff.mp (by decide)

theorem default_kernel_runWith {F : Type} (ops : Binary32Ops F) (o : OobOf F) (cur prev : List F)
    (hc : cur.length = 64) (hp : prev.length = 64) :
    (kernel defaultParams).dispatch ops o [cur, prev] (dispatchIds defaultParams) =
      (program defaultParams).runWith ops OobOf.trap [cur, prev] :=
  kernel_runWith ops o defaultParams _ default_lowers cur prev hc hp _ default_dispatchIds

/-! ## Negative controls -/

/-- The loop program of `P` with the innermost body `inner`. -/
def withInner (P : Params) (inner : List Ir.FIStmt) : Ir.F32IndexedProgram :=
  { program P with body := [.loop "j" (P.n - 2) [.loop "i" (P.n - 2) inner]] }

/-- Also writes the east neighbour `k + 1` of the cell (with the centre value). -/
def writesNeighbour (P : Params) : Ir.F32IndexedProgram :=
  withInner P (cellBody P ++ [.store prevArray (plus (cellIndex P) 1) (.var "centre")])

/-- Reads `prev` at the cell `k + n` below its own, which another invocation writes. -/
def readsShifted (P : Params) : Ir.F32IndexedProgram :=
  withInner P ((cellBody P).map fun
    | .load "old" a e => .load "old" a (plus e P.n)
    | s => s)

/-- Reads and writes `prev` at `n + 1 + i`, the same cell for every `j`. -/
def sharedCell (P : Params) : Ir.F32IndexedProgram :=
  withInner P ((cellBody P).map fun
    | .load n 1 _ => .load n 1 (plus (.var "i") (P.n + 1))
    | .store 1 _ v => .store 1 (plus (.var "i") (P.n + 1)) v
    | s => s)

/-- The program fails the per-cell check by its own-cell rule only: with its own index, the
rule that writes and reads of stored arrays stay at the own cell fails, while the own cells
are distinct and in range. -/
def failsOwnCellOnly (p : Ir.F32IndexedProgram) : Bool :=
  match ownIndex (PerCell.inner p) with
  | some e₀ => !ownCellOnly (irStored (PerCell.inner p)) e₀ (PerCell.inner p) &&
      cellsOk (PerCell.counters p) e₀ p.len
  | none => false

/-- The program fails the per-cell check by its distinct-cells rule only: the own-cell rule
holds, while the own cells are not strictly increasing over the grid (or not in range). -/
def failsCellsOnly (p : Ir.F32IndexedProgram) : Bool :=
  match ownIndex (PerCell.inner p) with
  | some e₀ => ownCellOnly (irStored (PerCell.inner p)) e₀ (PerCell.inner p) &&
      !cellsOk (PerCell.counters p) e₀ p.len
  | none => false

theorem writesNeighbour_refused :
    (writesNeighbour defaultParams).checked = true ∧ perCellChecked (writesNeighbour defaultParams) = false ∧
      failsOwnCellOnly (writesNeighbour defaultParams) = true := by
  decide

theorem readsShifted_refused :
    (readsShifted defaultParams).checked = true ∧ perCellChecked (readsShifted defaultParams) = false ∧
      failsOwnCellOnly (readsShifted defaultParams) = true := by
  decide

theorem sharedCell_refused :
    (sharedCell defaultParams).checked = true ∧ perCellChecked (sharedCell defaultParams) = false ∧
      failsCellsOnly (sharedCell defaultParams) = true := by
  decide

/-- The kernel without the bounds check. -/
def noBounds (P : Params) : Kernel := { kernel P with boundsCheck := false }

/-- The ids of the grid after the id `(7, 7, 0)`, past it: each id of the grid once, so the
theorem applies to this order. -/
def pastFirst : List Gid := (7, 7, 0) :: gridIds (kernel defaultParams).counters

theorem pastFirst_perm :
    (pastFirst.filter (kernel defaultParams).inGrid).Perm (gridIds (kernel defaultParams).counters) :=
  List.isPerm_iff.mp (by decide)

theorem body_eq : (kernel defaultParams).body = (cellBody defaultParams).map Ir.FIStmt.toWgsl := rfl

/-- The kernel without the bounds check is caught: on the order `pastFirst` it leaves no
arrays at all for every input, over every binary32 interface, when an access out of range
has no value (`OobOf.trap`): the id `(7, 7, 0)` reads `cur[72]`. The kernel with the check
leaves the arrays of the loop program on the same order. That the loop program leaves arrays
(is not `none`) is not proven here; `generate compare` observes it on the vectors. -/
theorem noBounds_caught {F : Type} (ops : Binary32Ops F) (cur prev : List F) (hc : cur.length = 64)
    (hp : prev.length = 64) :
    (kernel defaultParams).dispatch ops OobOf.trap [cur, prev] pastFirst =
        (program defaultParams).runWith ops OobOf.trap [cur, prev] ∧
      (noBounds defaultParams).dispatch ops OobOf.trap [cur, prev] pastFirst = none := by
  refine ⟨kernel_runWith ops _ defaultParams _ default_lowers cur prev hc hp _ pastFirst_perm, ?_⟩
  have hv : (noBounds defaultParams).valid = true := by decide
  rw [Kernel.dispatch, if_pos ⟨rfl, by simp [hc, hp, noBounds, kernel, toKernel, program, defaultParams], hv⟩,
    pastFirst, List.foldlM_cons]
  have hbody : (noBounds defaultParams).body = Wgsl.FIStmt.load "centre" curArray (cellIndex defaultParams).toWgsl ::
      ((cellBody defaultParams).tail.map Ir.FIStmt.toWgsl) := rfl
  have hidx : ((cellIndex defaultParams).toWgsl).eval (bindCounters (noBounds defaultParams).counters
      ((noBounds defaultParams).counterValues (7, 7, 0)) []) = some 72 := by decide
  have hcheck : ((noBounds defaultParams).boundsCheck && !(noBounds defaultParams).inGrid (7, 7, 0)) = false := rfl
  have hload : (OobOf.trap : OobOf F).load cur 72 = none := by
    simp only [OobOf.load, hc, OobOf.trap]; rfl
  simp only [Kernel.invoke, hcheck, hbody, Wgsl.execFIStmts, Wgsl.FIStmt.exec, hidx, Option.bind_eq_bind,
    Option.bind_some, curArray, List.getElem?_cons_zero, hload, Option.bind_none, Option.map_none, if_false]
  rfl

/-- An access out of range reads `0` and drops a write (one of the outcomes that WGSL allows,
§ 6.5.7). -/
def zeroSkip : OobOf (BitVec 32) := ⟨fun _ _ => some 0, fun a _ _ => some a⟩

/-- A field of the shipped grid: cell `k` holds `k / 64` (exact in `f32`). -/
def rampField : List (BitVec 32) :=
  (List.range 64).map fun k => Binary32.ofRat false (k * 2 ^ 126) (2 ^ 6)

-- Evaluated (not proven): on the dispatch of one workgroup of 8 × 8, the kernel leaves the loop
-- program's arrays on this field, and the kernel without the bounds check, with out-of-range
-- reads giving 0 and writes dropped, writes border cells that the loop program leaves.
#guard (kernel defaultParams).dispatch Binary32.rne zeroSkip [rampField, rampField] (dispatchIds defaultParams) ==
  (program defaultParams).run [rampField, rampField]
#guard (noBounds defaultParams).dispatch Binary32.rne zeroSkip [rampField, rampField] (dispatchIds defaultParams) !=
  (program defaultParams).run [rampField, rampField]

end StorageLowering.Wave
