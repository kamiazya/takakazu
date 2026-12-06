import GraphRepresentations.Basic

/-!
# Adjacency lists and compressed sparse rows (CSR)

Adjacency lists: `n` and a list of `n` rows, row `u` the pairs `(v, w)` of the edges of source
`u` in stored order. CSR: `n`, the offsets `rowPtr` (`n + 1` of them), the columns `col` and the
weights `val`, which are `col.length` weights (a weighted CSR) or none (an unweighted CSR). Row
`u` is the positions `rowPtr[u] … rowPtr[u + 1] - 1` (`Csr.slice`). Sequences are Lean lists
(arrays in the Rust and Python code); reading past the end of a list gives `0` (`getD`), which
only `Csr.edgesUnchecked`, the reader without the check, ever does on invalid input.

* H1: `AdjList.validB_iff`, `Csr.validB_iff`.
* H2: `Csr.ptr_le_length`, `Csr.slices_flatten`, `Csr.positions_eq`, `Csr.slice_lt`: on a valid
  CSR every offset is at most `m`, the slices partition `0 … m - 1`, and every position read is
  in range; `Csr.toEdgeList?` reads only valid input.
* H3: `AdjList.ofEdgeList_valid`, `AdjList.toEdgeList_valid`, `Csr.ofEdgeList_valid`,
  `Csr.toEdgeList_valid`, `Csr.toEdgeList?_eq_none`, `Csr.toEdgeList?_eq_some`.
* H6.1 and H6.2: `AdjList.ofEdgeList_toEdgeList`, `AdjList.toEdgeList_ofEdgeList`,
  `Csr.ofEdgeList_toEdgeList`, `Csr.toEdgeList_ofEdgeList`, `Csr.toAdj_toCsr`, `AdjList.toCsr_toAdj`
  and the permutations and order theorems after them.
-/

namespace GraphRepresentations

/-! ## Adjacency lists -/

structure AdjList where
  n : Nat
  rows : List (List (Nat × Nat))
  deriving Repr, DecidableEq, Inhabited

namespace AdjList

def Valid (a : AdjList) : Prop := a.rows.length = a.n ∧ ∀ r ∈ a.rows, ∀ p ∈ r, p.1 < a.n

def validB (a : AdjList) : Bool :=
  a.rows.length == a.n && a.rows.all fun r => r.all fun p => decide (p.1 < a.n)

theorem validB_iff (a : AdjList) : a.validB = true ↔ a.Valid := by
  simp [validB, Valid]

def ofEdgeList (g : EdgeList) : AdjList := ⟨g.n, (List.range g.n).map (nbrs g.edges)⟩

def toEdgeList (a : AdjList) : EdgeList :=
  ⟨a.n, blocks a.n fun u => (a.rows.getD u []).map (attach u)⟩

theorem rows_ofEdgeList {g : EdgeList} {u : Nat} (hu : u < g.n) :
    (ofEdgeList g).rows.getD u [] = nbrs g.edges u := by
  simp [ofEdgeList, List.getD_eq_getElem?_getD, hu]

theorem attach_src (a : AdjList) : ∀ u, ∀ e ∈ (a.rows.getD u []).map (attach u), e.1 = u := by
  intro u e he
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
  rfl

theorem ofEdgeList_valid {g : EdgeList} (hg : g.Valid) : (ofEdgeList g).Valid := by
  refine ⟨by simp [ofEdgeList], fun r hr p hp => ?_⟩
  simp only [ofEdgeList, List.mem_map, List.mem_range] at hr
  obtain ⟨u, _, rfl⟩ := hr
  simp only [nbrs, List.mem_map] at hp
  obtain ⟨e, he, rfl⟩ := hp
  exact (hg e (mem_rowOf.mp he).1).2

theorem toEdgeList_valid {a : AdjList} (ha : a.Valid) : a.toEdgeList.Valid := by
  intro e he
  obtain ⟨u, hu, he⟩ := mem_blocks.mp he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  refine ⟨hu, ha.2 _ ?_ p hp⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ha.1]; exact hu)]
  exact List.getElem_mem _

/-- H6.1: adjacency lists → edge list → adjacency lists is the identity on valid lists. -/
theorem ofEdgeList_toEdgeList {a : AdjList} (ha : a.Valid) : ofEdgeList a.toEdgeList = a := by
  obtain ⟨n, rows⟩ := a
  simp only [ofEdgeList, toEdgeList, mk.injEq, true_and]
  conv => rhs; rw [← map_range_getD rows [] ha.1]
  refine List.map_congr_left fun u hu => ?_
  rw [nbrs, rowOf_blocks (attach_src ⟨n, rows⟩) (List.mem_range.mp hu), List.map_map]
  conv => rhs; rw [← List.map_id (rows.getD u [])]
  rfl

/-- H6.2: edge list → adjacency lists → edge list groups the edges by row. -/
theorem toEdgeList_ofEdgeList (g : EdgeList) : (ofEdgeList g).toEdgeList = ⟨g.n, grouped g.n g.edges⟩ := by
  show (⟨g.n, blocks g.n fun u => ((ofEdgeList g).rows.getD u []).map (attach u)⟩ : EdgeList) = _
  rw [blocks_congr (C := rowOf g.edges) fun u hu => by rw [rows_ofEdgeList hu, map_attach_nbrs]]
  rfl

/-- The adjacency lists see only the rows below `n`, so grouping does not change them. -/
theorem ofEdgeList_grouped (g : EdgeList) : ofEdgeList ⟨g.n, grouped g.n g.edges⟩ = ofEdgeList g := by
  simp only [ofEdgeList, mk.injEq, true_and]
  exact List.map_congr_left fun u hu => by rw [nbrs, nbrs, rowOf_grouped _ (List.mem_range.mp hu)]

end AdjList

/-! ## CSR -/

structure Csr where
  n : Nat
  rowPtr : List Nat
  col : List Nat
  val : List Nat
  deriving Repr, DecidableEq, Inhabited

namespace Csr

/-- Offset `i`, `0` past the end. -/
def ptr (c : Csr) (i : Nat) : Nat := c.rowPtr.getD i 0

/-- `CsrValid weighted n c` of PREREGISTRATION.md, section 4. -/
def Valid (w : Bool) (c : Csr) : Prop :=
  c.rowPtr.length = c.n + 1 ∧ c.ptr 0 = 0 ∧ (∀ i, i < c.n → c.ptr i ≤ c.ptr (i + 1)) ∧
    c.ptr c.n = c.col.length ∧ (∀ x ∈ c.col, x < c.n) ∧
    c.val.length = (if w then c.col.length else 0)

def validB (w : Bool) (c : Csr) : Bool :=
  c.rowPtr.length == c.n + 1 && c.ptr 0 == 0 &&
    (List.range c.n).all (fun i => decide (c.ptr i ≤ c.ptr (i + 1))) &&
    c.ptr c.n == c.col.length && c.col.all (fun x => decide (x < c.n)) &&
    c.val.length == (if w then c.col.length else 0)

theorem validB_iff (w : Bool) (c : Csr) : c.validB w = true ↔ c.Valid w := by
  simp only [validB, Valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc]

/-- The positions of row `u`. -/
def slice (c : Csr) (u : Nat) : List Nat := List.range' (c.ptr u) (c.ptr (u + 1) - c.ptr u)

/-- Block `u` of the edges: the positions of row `u` read as edges of source `u`. -/
def block (c : Csr) (u : Nat) : List Edge := (c.slice u).map fun p => (u, c.col.getD p 0, c.val.getD p 0)

/-- The reader without the check: rows in order, positions in order, `0` for a position past
the end of `col` or `val`. -/
def edgesUnchecked (c : Csr) : List Edge := blocks c.n c.block

/-- The edge list of a CSR, for a valid weighted CSR. -/
def toEdgeList (c : Csr) : EdgeList := ⟨c.n, c.edgesUnchecked⟩

/-- The checked reader: `none` exactly on a CSR that is not valid. -/
def toEdgeList? (c : Csr) : Option EdgeList := if c.validB true then some c.toEdgeList else none

/-- The CSR of an edge list (stable grouping by row, weighted). -/
def ofEdgeList (g : EdgeList) : Csr :=
  ⟨g.n, (List.range (g.n + 1)).map fun u => (grouped u g.edges).length,
    (grouped g.n g.edges).map (·.2.1), (grouped g.n g.edges).map (·.2.2)⟩

/-- The checked conversion from an edge list: `none` exactly on an invalid edge list. -/
def ofEdgeList? (g : EdgeList) : Option Csr := if g.validB then some (ofEdgeList g) else none

theorem ofEdgeList?_eq_none (g : EdgeList) : ofEdgeList? g = none ↔ ¬ g.Valid := by
  rw [← EdgeList.validB_iff, ofEdgeList?]; split <;> simp_all

/-- The CSR without its weights. -/
def dropWeights (c : Csr) : Csr := { c with val := [] }

theorem block_src (c : Csr) : ∀ u, ∀ e ∈ c.block u, e.1 = u := by
  intro u e he
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
  rfl

theorem toEdgeList?_eq_none (c : Csr) : c.toEdgeList? = none ↔ ¬ c.Valid true := by
  rw [← validB_iff, toEdgeList?]; split <;> simp_all

theorem toEdgeList?_eq_some {c : Csr} (h : c.Valid true) : c.toEdgeList? = some c.toEdgeList := by
  rw [toEdgeList?, if_pos ((validB_iff _ _).mpr h)]

theorem dropWeights_valid {c : Csr} (h : c.Valid true) : c.dropWeights.Valid false := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := h
  exact ⟨h1, h2, h3, h4, h5, rfl⟩

/-! ### H2: offsets and positions -/

section Bounds

variable {w : Bool} {c : Csr}

theorem ptr_mono (h : c.Valid w) {i : Nat} : ∀ j, i ≤ j → j ≤ c.n → c.ptr i ≤ c.ptr j
  | 0, hij, _ => by rw [show i = 0 by omega]; exact Nat.le_refl _
  | j + 1, hij, hj => by
    by_cases e : i = j + 1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (ptr_mono h j (by omega) (by omega)) (h.2.2.1 j (by omega))

/-- Every offset up to `n` is at most `m`. -/
theorem ptr_le_length (h : c.Valid w) {i : Nat} (hi : i ≤ c.n) : c.ptr i ≤ c.col.length := by
  rw [← h.2.2.2.1]; exact ptr_mono h c.n hi (Nat.le_refl _)

/-- The slices of rows `0 … k - 1` are the positions `0 … ptr k - 1`, in order. -/
theorem slices_flatten (h : c.Valid w) : ∀ k, k ≤ c.n → (List.range k).flatMap c.slice = List.range' 0 (c.ptr k)
  | 0, _ => by simp [h.2.1]
  | k + 1, hk => by
    rw [List.range_succ, List.flatMap_append, slices_flatten h k (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, slice]
    have hm := h.2.2.1 k (by omega)
    have := @List.range'_append 0 (c.ptr k) (c.ptr (k + 1) - c.ptr k) 1
    simp only [Nat.one_mul, Nat.zero_add] at this
    rw [this, Nat.add_sub_cancel' hm]

/-- H2: on a valid CSR, the slices of the rows partition the positions `0 … m - 1`, so every
position is read exactly once. -/
theorem positions_eq (h : c.Valid w) : (List.range c.n).flatMap c.slice = List.range c.col.length := by
  rw [slices_flatten h c.n (Nat.le_refl _), h.2.2.2.1, List.range_eq_range']

/-- H2: every position of a row of a valid CSR is below `m`. -/
theorem slice_lt (h : c.Valid w) {u p : Nat} (hu : u < c.n) (hp : p ∈ c.slice u) : p < c.col.length := by
  simp only [slice, List.mem_range'] at hp
  have := ptr_le_length h (i := u + 1) (by omega)
  omega

/-- The columns read from a valid CSR, in order, are `col`. -/
theorem cols_edgesUnchecked (h : c.Valid w) : c.edgesUnchecked.map (·.2.1) = c.col := by
  rw [edgesUnchecked, blocks, List.map_flatMap]
  have : (fun u => (c.block u).map (·.2.1)) = fun u => (c.slice u).map (c.col.getD · 0) := by
    funext u; simp [block, List.map_map, Function.comp_def]
  rw [this, ← List.map_flatMap, positions_eq h]
  exact map_range_getD c.col 0 rfl

/-- The weights read from a valid weighted CSR, in order, are `val`. -/
theorem vals_edgesUnchecked (h : c.Valid true) : c.edgesUnchecked.map (·.2.2) = c.val := by
  rw [edgesUnchecked, blocks, List.map_flatMap]
  have : (fun u => (c.block u).map (·.2.2)) = fun u => (c.slice u).map (c.val.getD · 0) := by
    funext u; simp [block, List.map_map, Function.comp_def]
  have hv : c.val.length = c.col.length := by simpa using h.2.2.2.2.2
  rw [this, ← List.map_flatMap, positions_eq h, ← hv]
  exact map_range_getD c.val 0 rfl

theorem length_blocks (h : c.Valid w) : ∀ k, k ≤ c.n → (blocks k c.block).length = c.ptr k
  | 0, _ => by simp [blocks_zero, h.2.1]
  | k + 1, hk => by
    rw [length_blocks_succ, length_blocks h k (by omega)]
    simp only [block, slice, List.length_map, List.length_range']
    have := h.2.2.1 k (by omega)
    omega

end Bounds

/-! ### H3: conversions keep validity -/

theorem ptr_ofEdgeList {g : EdgeList} {u : Nat} (hu : u ≤ g.n) :
    (ofEdgeList g).ptr u = (grouped u g.edges).length := by
  simp [ptr, ofEdgeList, List.getD_eq_getElem?_getD, show u < g.n + 1 by omega]

theorem ofEdgeList_valid {g : EdgeList} (hg : g.Valid) : (ofEdgeList g).Valid true := by
  refine ⟨by simp [ofEdgeList], ?_, ?_, ?_, ?_, ?_⟩
  · rw [ptr_ofEdgeList (Nat.zero_le _)]; rfl
  · intro i hi
    change i < g.n at hi
    rw [ptr_ofEdgeList (by omega), ptr_ofEdgeList (by omega), length_grouped_succ]
    exact Nat.le_add_right _ _
  · show (ofEdgeList g).ptr g.n = _
    rw [ptr_ofEdgeList (Nat.le_refl _)]; simp [ofEdgeList]
  · intro x hx
    simp only [ofEdgeList, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    exact (hg e (mem_grouped.mp he).1).2
  · simp [ofEdgeList]

theorem toEdgeList_valid {c : Csr} (h : c.Valid true) : c.toEdgeList.Valid := by
  intro e he
  obtain ⟨u, hu, he⟩ := mem_blocks.mp he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  refine ⟨hu, h.2.2.2.2.1 _ ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (slice_lt h hu hp)]
  exact List.getElem_mem _

/-! ### H6.1 and H6.2: round trips -/

/-- Reading the positions `P.length … P.length + F.length - 1` of the columns and weights of
`P ++ F ++ R` gives back the edges of `F`, with source `u`. -/
theorem read_middle (P F R : List Edge) (u : Nat) :
    (List.range' P.length F.length).map (fun p => (u, ((P ++ F ++ R).map (·.2.1)).getD p 0,
      ((P ++ F ++ R).map (·.2.2)).getD p 0)) = F.map fun e => (u, e.2.1, e.2.2) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range'] at h1
  have hlt : P.length + j < (P ++ F ++ R).length := by simp; omega
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some', Option.getD_some]
  have key : (P ++ F ++ R)[P.length + j]'hlt = F[j]'h1 := by
    simp only [List.append_assoc, List.getElem_append, Nat.add_sub_cancel_left]
    simp [h1]
    intro h; exact absurd h (by omega)
  rw [key]

/-- H6.2: edge list → CSR → edge list groups the edges by row (for every edge list; the edges
with a source at or above `n` are dropped). -/
theorem edgesUnchecked_ofEdgeList (g : EdgeList) : (ofEdgeList g).edgesUnchecked = grouped g.n g.edges := by
  apply blocks_congr
  intro u hu
  change u < g.n at hu
  obtain ⟨R, hR⟩ := grouped_prefix g.edges g.n (k := u + 1) (by omega)
  have hG : grouped g.n g.edges = grouped u g.edges ++ rowOf g.edges u ++ R := by
    rw [hR, grouped, blocks_succ]; rfl
  have hs : (ofEdgeList g).slice u = List.range' (grouped u g.edges).length (rowOf g.edges u).length := by
    rw [slice, ptr_ofEdgeList (by omega), ptr_ofEdgeList (by omega), length_grouped_succ,
      Nat.add_sub_cancel_left]
  rw [block, hs]
  have := read_middle (grouped u g.edges) (rowOf g.edges u) R u
  rw [← hG] at this
  simp only [ofEdgeList] at this ⊢
  rw [this]
  conv => rhs; rw [← List.map_id (rowOf g.edges u)]
  exact List.map_congr_left fun e he => by rw [← rowOf_src e he]; rfl

theorem toEdgeList_ofEdgeList (g : EdgeList) : (ofEdgeList g).toEdgeList = ⟨g.n, grouped g.n g.edges⟩ := by
  rw [toEdgeList, edgesUnchecked_ofEdgeList]; rfl

/-- H6.1: CSR → edge list → CSR is the identity on every valid weighted CSR. -/
theorem ofEdgeList_toEdgeList {c : Csr} (h : c.Valid true) : ofEdgeList c.toEdgeList = c := by
  have hg : ∀ k, k ≤ c.n → grouped k c.edgesUnchecked = blocks k c.block :=
    fun k hk => grouped_blocks (block_src c) hk
  obtain ⟨n, rowPtr, col, val⟩ := c
  simp only [ofEdgeList, toEdgeList, mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · conv => rhs; rw [← map_range_getD rowPtr 0 h.1]
    exact List.map_congr_left fun u hu => by
      rw [hg u (by simp at hu ⊢; omega), length_blocks h u (by simp at hu ⊢; omega)]; rfl
  · rw [hg n (Nat.le_refl _)]; exact cols_edgesUnchecked h
  · rw [hg n (Nat.le_refl _)]; exact vals_edgesUnchecked h

theorem grouped_edgesUnchecked (c : Csr) : grouped c.n c.edgesUnchecked = c.edgesUnchecked :=
  grouped_blocks (block_src c) (Nat.le_refl _)

/-- The CSR of an edge list depends only on its rows below `n`. -/
theorem ofEdgeList_congr {n : Nat} {es es' : List Edge} (h : ∀ u, u < n → rowOf es u = rowOf es' u) :
    ofEdgeList ⟨n, es⟩ = ofEdgeList ⟨n, es'⟩ := by
  have hg : ∀ k, k ≤ n → grouped k es = grouped k es' := fun k hk => blocks_congr fun u hu => h u (by omega)
  simp only [ofEdgeList, mk.injEq, true_and]
  refine ⟨List.map_congr_left fun u hu => by rw [hg u (by simp at hu; omega)], ?_, ?_⟩ <;>
    rw [hg n (Nat.le_refl _)]

theorem ofEdgeList_grouped (g : EdgeList) : ofEdgeList ⟨g.n, grouped g.n g.edges⟩ = ofEdgeList g :=
  ofEdgeList_congr fun _ hu => rowOf_grouped _ hu

/-- H6.2: on a valid edge list, edge list → CSR → edge list is a permutation of the edges. -/
theorem toEdgeList_ofEdgeList_perm {g : EdgeList} (hg : g.Valid) : (ofEdgeList g).toEdgeList.edges.Perm g.edges := by
  rw [toEdgeList_ofEdgeList]; exact grouped_perm hg

/-- H6.2: and it is the edge list itself exactly when the list is sorted by source. -/
theorem toEdgeList_ofEdgeList_eq_iff {g : EdgeList} (hg : g.Valid) :
    (ofEdgeList g).toEdgeList = g ↔ RowSorted g.edges := by
  rw [toEdgeList_ofEdgeList, ← grouped_eq_iff hg]
  obtain ⟨n, es⟩ := g
  simp

/-- CSR to adjacency lists. -/
def toAdj (c : Csr) : AdjList := AdjList.ofEdgeList c.toEdgeList

end Csr

/-- Adjacency lists to CSR. -/
def AdjList.toCsr (a : AdjList) : Csr := Csr.ofEdgeList a.toEdgeList

/-- H6.1: adjacency lists → CSR → adjacency lists is the identity on valid adjacency lists. -/
theorem AdjList.toCsr_toAdj {a : AdjList} (ha : a.Valid) : a.toCsr.toAdj = a := by
  rw [Csr.toAdj, AdjList.toCsr, Csr.toEdgeList_ofEdgeList]
  have := AdjList.ofEdgeList_grouped a.toEdgeList
  simp only [AdjList.toEdgeList] at this ⊢
  rw [this]
  exact AdjList.ofEdgeList_toEdgeList ha

/-- H6.1: CSR → adjacency lists → CSR is the identity on valid weighted CSRs. -/
theorem Csr.toAdj_toCsr {c : Csr} (h : c.Valid true) : c.toAdj.toCsr = c := by
  rw [Csr.toAdj, AdjList.toCsr, AdjList.toEdgeList_ofEdgeList]
  simp only [Csr.toEdgeList]
  rw [Csr.grouped_edgesUnchecked]
  exact Csr.ofEdgeList_toEdgeList h

/-- H6.1: adjacency lists → edge list → adjacency lists (`AdjList.ofEdgeList_toEdgeList`), and
CSR → edge list → CSR (`Csr.ofEdgeList_toEdgeList`), are the identity; on the edge-list side,
`AdjList.toEdgeList_ofEdgeList` and `Csr.toEdgeList_ofEdgeList` group by row. -/
theorem AdjList.toEdgeList_ofEdgeList_perm {g : EdgeList} (hg : g.Valid) :
    (AdjList.ofEdgeList g).toEdgeList.edges.Perm g.edges := by
  rw [AdjList.toEdgeList_ofEdgeList]; exact grouped_perm hg

end GraphRepresentations
