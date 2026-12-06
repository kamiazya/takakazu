import GraphRepresentations.Dense
import GraphRepresentations.Kernel

/-!
# Negative controls decided by the kernel (PREREGISTRATION.md, section 9)

`Csr.checks c` lists the six conditions of `Csr.Valid true c` in order: the number of offsets,
the first offset, monotonicity, the last offset, the range of the columns, the number of
weights. Controls 1–4 fail exactly the condition they are about, so the control shows that this
condition, and not another one, rejects them. Control 5 fails the number of offsets and, because
`Csr.ptr` reads past the end as `0`, monotonicity and the last offset too. Every statement is decided by `decide`
(the kernel evaluates it); nothing trusts compiled code.
-/

namespace GraphRepresentations

def Csr.checks (c : Csr) : List Bool :=
  [c.rowPtr.length == c.n + 1, c.ptr 0 == 0,
   (List.range c.n).all (fun i => decide (c.ptr i ≤ c.ptr (i + 1))),
   c.ptr c.n == c.col.length, c.col.all (fun x => decide (x < c.n)),
   c.val.length == c.col.length]

theorem Csr.validB_true_eq_checks (c : Csr) : c.validB true = c.checks.all id := by
  simp [Csr.validB, Csr.checks, Bool.and_assoc]

/-- Control 1: non-monotone offsets. -/
def ctlNonMonotone : Csr := ⟨2, [0, 2, 1], [0], [7]⟩
theorem ctl_nonMonotone : ctlNonMonotone.checks = [true, true, false, true, true, true] ∧
    ctlNonMonotone.validB true = false ∧ ctlNonMonotone.toEdgeList? = none := by decide

/-- Control 2: the last offset is not `m`; the reader without the check drops the edge at
position 1. -/
def ctlLastOffset : Csr := ⟨2, [0, 1, 1], [0, 1], [5, 6]⟩
theorem ctl_lastOffset : ctlLastOffset.checks = [true, true, true, false, true, true] ∧
    ctlLastOffset.toEdgeList? = none ∧ ctlLastOffset.edgesUnchecked = [(0, 0, 5)] := by decide

/-- Control 3: a column out of range. -/
def ctlColumn : Csr := ⟨2, [0, 1, 1], [2], [5]⟩
theorem ctl_column : ctlColumn.checks = [true, true, true, true, false, true] ∧
    ctlColumn.toEdgeList? = none := by decide

/-- Control 4: the first offset is not `0`. -/
def ctlFirstOffset : Csr := ⟨2, [1, 1, 2], [0, 1], [5, 6]⟩
theorem ctl_firstOffset : ctlFirstOffset.checks = [true, false, true, true, true, true] ∧
    ctlFirstOffset.toEdgeList? = none := by decide

/-- Control 5: offsets of the wrong length. -/
def ctlOffsetsLength : Csr := ⟨2, [0, 1], [0], [5]⟩
theorem ctl_offsetsLength : ctlOffsetsLength.checks = [false, true, false, false, true, true] ∧
    ctlOffsetsLength.toEdgeList? = none := by decide

/-- Control 6: under combine-with-min, edge list → dense → edge list loses a repeated pair. -/
def ctlDuplicates : EdgeList := ⟨2, [(0, 1, 5), (0, 1, 3)]⟩
theorem ctl_duplicates : (Dense.ofEdgeList ctlDuplicates).toEdgeList.edges = [(0, 1, 3)] ∧
    noDupPairsB ctlDuplicates.edges = false ∧ ctlDuplicates.validB = true := by decide
theorem ctl_duplicates_not_perm : ¬ (Dense.ofEdgeList ctlDuplicates).toEdgeList.edges.Perm ctlDuplicates.edges :=
  fun h => by have := h.length_eq; rw [ctl_duplicates.1] at this; simp [ctlDuplicates] at this

/-- Control 7: a dense matrix of the wrong size. -/
theorem ctl_denseSize : Dense.validB ⟨2, [none, none, none]⟩ = false ∧
    Dense.validB ⟨2, [none, none, none, some 1]⟩ = true := by decide

/-- Control 8: an edge out of range. -/
def ctlEdgeRange : EdgeList := ⟨2, [(0, 2, 1)]⟩
theorem ctl_edgeRange : ctlEdgeRange.validB = false ∧ Csr.ofEdgeList? ctlEdgeRange = none := by decide

/-- Control 9: a valid CSR whose row is not sorted is not restored by CSR → dense → CSR. -/
def ctlUnsortedRow : Csr := ⟨2, [0, 2, 2], [1, 0], [4, 5]⟩
theorem ctl_unsortedRow : ctlUnsortedRow.validB true = true ∧ ctlUnsortedRow.canonicalB = false ∧
    ctlUnsortedRow.toDense.toCsr = ⟨2, [0, 2, 2], [0, 1], [5, 4]⟩ := by decide

/-- Control 10: an edge list that is not sorted by source is not restored by edge list → CSR →
edge list, only permuted. -/
def ctlUnsortedEdges : EdgeList := ⟨2, [(1, 0, 0), (0, 1, 0)]⟩
theorem ctl_unsortedEdges : (Csr.ofEdgeList ctlUnsortedEdges).toEdgeList.edges = [(0, 1, 0), (1, 0, 0)] ∧
    (Csr.ofEdgeList ctlUnsortedEdges).toEdgeList ≠ ctlUnsortedEdges := by decide

/-- Control 13: the IR validator with the column test `x < n + 1` (that is `x ≤ n`) accepts the
CSR with column `n` = 2, which the validator rejects: the result word is `1` instead of `0`. The
runs are not evaluated by the kernel (that exceeds 4 GiB); they follow from
`validProgram_exec`, proven for every column bound, and the Booleans are decided. -/
theorem ctl_irColumn :
    (validProgramGen 2 1 2).run [0, 1, 1, 2, 0] = some [0, 1, 1, 2, 0] ∧
    (validProgramGen 2 1 3).run [0, 1, 1, 2, 0] = some [0, 1, 1, 2, 1] := by
  rw [validProgram_exec 2 1 2 _ rfl (by decide) (by decide), validProgram_exec 2 1 3 _ rfl (by decide) (by decide)]
  decide

end GraphRepresentations
