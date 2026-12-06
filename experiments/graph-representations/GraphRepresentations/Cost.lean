import GraphRepresentations.Dense

/-!
# Static costs (H12)

Memory: the words of each storage (one word per vertex id, offset, weight or matrix entry; the
header of each adjacency list counts one word). Time: the reads and writes of storage words of
the conversions written in `graph_repr.rs` (initialization included, the arithmetic on indices
and the loop counters not), as sums over the data that mirror the loops of that code; that the
Rust code makes exactly these accesses is tested on the vectors (its access counter against
these closed forms), not proven. Neighbour queries: the entries inspected.

`m` is the number of edges, `n` of vertices, `k` the number of entries of a dense matrix that are
not `none` (`Dense.kSome`, the number of edges of its edge list, `Dense.length_toEdgeList`).
-/

namespace GraphRepresentations

theorem sum_const {α : Type} (l : List α) (k : Nat) : (l.map fun _ => k).sum = k * l.length := by
  induction l with
  | nil => simp
  | cons _ t ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ]; omega

theorem sum_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons _ t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_mul {α : Type} (l : List α) (b : Nat) (f : α → Nat) :
    (l.map fun x => b * f x).sum = b * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons _ t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_ite {α : Type} (l : List α) (p : α → Bool) (b c : Nat) :
    (l.map fun x => if p x then b + c else b).sum = b * l.length + c * (l.filter p).length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, List.filter_cons]
    cases p x <;> simp [Nat.mul_succ] <;> omega

/-! ## Memory -/

def EdgeList.words (g : EdgeList) : Nat := 3 * g.edges.length
def AdjList.words (a : AdjList) : Nat := a.rows.length + 2 * (a.rows.map List.length).sum
def Csr.words (c : Csr) : Nat := c.rowPtr.length + c.col.length + c.val.length
def Dense.words (d : Dense) : Nat := d.cells.length
/-- A Boolean dense matrix packed 32 entries to a word. -/
def bitWords (n : Nat) : Nat := (n * n + 31) / 32

theorem length_grouped {g : EdgeList} (hg : g.Valid) : (grouped g.n g.edges).length = g.edges.length :=
  (grouped_perm hg).length_eq

theorem csr_words {g : EdgeList} (hg : g.Valid) :
    (Csr.ofEdgeList g).words = g.n + 1 + 2 * g.edges.length := by
  simp [Csr.words, Csr.ofEdgeList, length_grouped hg]; omega

theorem csr_unweighted_words {g : EdgeList} (hg : g.Valid) :
    (Csr.ofEdgeList g).dropWeights.words = g.n + 1 + g.edges.length := by
  simp [Csr.words, Csr.dropWeights, Csr.ofEdgeList, length_grouped hg]

theorem adj_words {g : EdgeList} (hg : g.Valid) : (AdjList.ofEdgeList g).words = g.n + 2 * g.edges.length := by
  have : ((AdjList.ofEdgeList g).rows.map List.length).sum = (grouped g.n g.edges).length := by
    simp [AdjList.ofEdgeList, grouped, blocks, List.length_flatMap, nbrs, Function.comp_def]
  simp only [AdjList.words, this, length_grouped hg]
  simp [AdjList.ofEdgeList]

theorem dense_words (g : EdgeList) : (Dense.ofEdgeList g).words = g.n * g.n := by
  simp [Dense.words, Dense.ofEdgeList]

theorem edgeList_words (g : EdgeList) : g.words = 3 * g.edges.length := rfl

/-- Break-even of the weighted storages: the dense matrix takes fewer words than the CSR exactly
when `n² < n + 1 + 2m`. -/
theorem dense_lt_csr_iff {g : EdgeList} (hg : g.Valid) :
    (Dense.ofEdgeList g).words < (Csr.ofEdgeList g).words ↔ g.n * g.n < g.n + 1 + 2 * g.edges.length := by
  rw [dense_words, csr_words hg]

/-- Break-even of the unweighted storages: the bit-packed matrix against the unweighted CSR. -/
theorem bits_lt_csr_iff {g : EdgeList} (hg : g.Valid) :
    bitWords g.n < (Csr.ofEdgeList g).dropWeights.words ↔ (g.n * g.n + 31) / 32 < g.n + 1 + g.edges.length := by
  rw [csr_unweighted_words hg, bitWords]

/-! ## Accesses of the conversions -/

/-- The sum over the rows of `a + b * (length of the row)` is `a * n + b * m` on a valid CSR. -/
theorem sum_rows {w : Bool} {c : Csr} (h : c.Valid w) (a b : Nat) :
    ((List.range c.n).map fun u => a + b * (c.slice u).length).sum = a * c.n + b * c.col.length := by
  rw [sum_add, sum_const, sum_mul, List.length_range, ← List.length_flatMap, Csr.positions_eq h,
    List.length_range]

/-- Counting sort (`csr_of_edges`): `n + 1` writes of the offsets, `3` accesses per edge to count,
`3` per vertex for the prefix sums, `2n` to copy the fill positions, `2m` writes to initialize
the columns and weights, and `7` per edge to place it. -/
def countSortCost (g : EdgeList) : Nat :=
  (g.n + 1) + (g.edges.map fun _ => 3).sum + ((List.range g.n).map fun _ => 3).sum + 2 * g.n +
    2 * g.edges.length + (g.edges.map fun _ => 7).sum

theorem countSortCost_eq (g : EdgeList) : countSortCost g = 12 * g.edges.length + 6 * g.n + 1 := by
  simp only [countSortCost, sum_const, List.length_range]; omega

/-- CSR → edge list (`edges_of_csr`): the first offset, then per row the next offset and per
entry `2` reads and `3` writes. -/
def csrToEdgesCost (c : Csr) : Nat := 1 + ((List.range c.n).map fun u => 1 + 5 * (c.slice u).length).sum

theorem csrToEdgesCost_eq {c : Csr} (h : c.Valid true) : csrToEdgesCost c = 5 * c.col.length + c.n + 1 := by
  rw [csrToEdgesCost, sum_rows h]; omega

/-- Edge list → dense (`dense_of_edges`): `n²` writes to initialize, `5` accesses per edge. -/
def edgesToDenseCost (g : EdgeList) : Nat := g.n * g.n + (g.edges.map fun _ => 5).sum

theorem edgesToDenseCost_eq (g : EdgeList) : edgesToDenseCost g = g.n * g.n + 5 * g.edges.length := by
  simp [edgesToDenseCost, sum_const]

/-- CSR → dense (`dense_of_csr`): `n²` writes, the first offset, per row the next offset and per
entry `4` accesses. -/
def csrToDenseCost (c : Csr) : Nat :=
  c.n * c.n + 1 + ((List.range c.n).map fun u => 1 + 4 * (c.slice u).length).sum

theorem csrToDenseCost_eq {c : Csr} (h : c.Valid true) :
    csrToDenseCost c = c.n * c.n + 4 * c.col.length + c.n + 1 := by
  rw [csrToDenseCost, sum_rows h]; omega

/-- The number of entries of the matrix that are not `none`, row by row. -/
def Dense.kSome (d : Dense) : Nat :=
  ((List.range d.n).map fun u => ((List.range d.n).filter fun v => (d.get u v).isSome).length).sum

theorem length_filterMap_map {β : Type} (l : List Nat) (f : Nat → Option Nat) (g : Nat → Nat → β) :
    (l.filterMap fun v => (f v).map (g v)).length = (l.filter fun v => (f v).isSome).length := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases f x <;> simp [ih]

/-- `k` is the number of edges of the edge list of the matrix. -/
theorem Dense.length_toEdgeList (d : Dense) : d.toEdgeList.edges.length = d.kSome := by
  simp only [Dense.toEdgeList, blocks, List.length_flatMap, Dense.kSome, Dense.rowEdges]
  congr 1
  exact List.map_congr_left fun u _ => length_filterMap_map _ _ _

/-- Dense → edge list (`edges_of_dense`): one read per entry and `3` writes per edge. -/
def denseToEdgesCost (d : Dense) : Nat :=
  ((List.range d.n).map fun u => ((List.range d.n).map fun v =>
    if (d.get u v).isSome then 1 + 3 else 1).sum).sum

theorem denseToEdgesCost_eq (d : Dense) : denseToEdgesCost d = d.n * d.n + 3 * d.kSome := by
  simp only [denseToEdgesCost, sum_ite, List.length_range, Dense.kSome]
  rw [sum_add, sum_const, sum_mul, List.length_range]; simp only [Nat.one_mul]

/-- Dense → CSR (`csr_of_dense`): the first offset, then per row one read per entry, `2` writes
per edge and the next offset. -/
def denseToCsrCost (d : Dense) : Nat :=
  1 + ((List.range d.n).map fun u => 1 + ((List.range d.n).map fun v =>
    if (d.get u v).isSome then 1 + 2 else 1).sum).sum

theorem denseToCsrCost_eq (d : Dense) : denseToCsrCost d = d.n * d.n + 2 * d.kSome + d.n + 1 := by
  simp only [denseToCsrCost, sum_ite, List.length_range, Dense.kSome]
  rw [sum_add, sum_const, sum_add, sum_const, sum_mul, List.length_range]
  rw [Nat.mul_comm 1, Nat.mul_one]
  simp only [List.length_range, Nat.one_mul]
  omega

/-- The CSR validator (`csr_valid`): the first and last offsets, two offsets per row, one read
per column. -/
def validatorCost (c : Csr) : Nat := 2 + ((List.range c.n).map fun _ => 2).sum + (c.col.map fun _ => 1).sum

theorem validatorCost_eq (c : Csr) : validatorCost c = 2 * c.n + c.col.length + 2 := by
  simp [validatorCost, sum_const]; omega

/-! ## Neighbour queries: the entries inspected -/

def Csr.queryCost (c : Csr) (u : Nat) : Nat := 2 + (c.ptr (u + 1) - c.ptr u)
def AdjList.queryCost (a : AdjList) (u : Nat) : Nat := (a.rows.getD u []).length
def Dense.queryCost (d : Dense) : Nat := d.n
def EdgeList.queryCost (g : EdgeList) : Nat := g.edges.length

/-- The out-degree of `u`. -/
def degree (g : EdgeList) (u : Nat) : Nat := (rowOf g.edges u).length

theorem csr_queryCost {g : EdgeList} {u : Nat} (hu : u < g.n) :
    (Csr.ofEdgeList g).queryCost u = 2 + degree g u := by
  rw [Csr.queryCost, Csr.ptr_ofEdgeList (by omega), Csr.ptr_ofEdgeList (by omega), length_grouped_succ,
    degree]
  omega

theorem adj_queryCost {g : EdgeList} {u : Nat} (hu : u < g.n) :
    (AdjList.ofEdgeList g).queryCost u = degree g u := by
  rw [AdjList.queryCost, AdjList.rows_ofEdgeList hu, nbrs, List.length_map, degree]

end GraphRepresentations
