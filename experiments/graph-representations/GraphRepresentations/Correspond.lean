import GraphRepresentations.Dense
import CertifyingBfs.Graph

/-!
# Abstraction and adjacency correspondence (H4, H5)

* H4: `csr_perm`, `adj_perm` (the CSR and the adjacency lists of a valid edge list have its
  multigraph abstraction: their edge lists are permutations of it), `dense_get` (the dense
  matrix is `minAbs`), `dense_support` (its support is the Boolean adjacency of `forget`).
* H5: `adj_nbrs`, `csr_block`, `csr_nbrs` (the neighbour list of `u`, `(v, w)` in order, is the
  same list in the edge list, the adjacency lists and the CSR), `dense_nbr_iff` and `dense_get`
  (in the dense matrix, `v` is a neighbour of `u` exactly when some edge `(u, v, ·)` exists, with
  the least weight), and the reachability corollaries `csr_path`, `adj_path`, `dense_path` and
  `csr_reachable`, `adj_reachable`, `dense_reachable`, stated with `CertifyingBfs.Path` and
  `CertifyingBfs.Reachable` over `forget`.
-/

namespace GraphRepresentations

open CertifyingBfs (Path Reachable)

/-- `minAbs` of PREREGISTRATION.md: the simple weighted graph of the policy combine-with-min. -/
def minAbs (g : EdgeList) (u v : Nat) : Option Nat := minW g.edges u v

/-- The unweighted graph: weights dropped, order kept. -/
def forget (g : EdgeList) : CertifyingBfs.Graph := ⟨g.n, pairs g.edges⟩

theorem csr_perm {g : EdgeList} (hg : g.Valid) : (Csr.ofEdgeList g).toEdgeList.edges.Perm g.edges :=
  Csr.toEdgeList_ofEdgeList_perm hg

theorem adj_perm {g : EdgeList} (hg : g.Valid) : (AdjList.ofEdgeList g).toEdgeList.edges.Perm g.edges :=
  AdjList.toEdgeList_ofEdgeList_perm hg

theorem dense_get {g : EdgeList} {u v : Nat} (hu : u < g.n) (hv : v < g.n) :
    (Dense.ofEdgeList g).get u v = minAbs g u v :=
  Dense.get_ofEdgeList hu hv

theorem dense_nbr_iff {g : EdgeList} {u v : Nat} (hu : u < g.n) (hv : v < g.n) :
    ((Dense.ofEdgeList g).get u v).isSome ↔ ∃ w, (u, v, w) ∈ g.edges := by
  rw [Dense.get_ofEdgeList hu hv]; exact minW_isSome_iff

theorem dense_support {g : EdgeList} {u v : Nat} (hu : u < g.n) (hv : v < g.n) :
    ((Dense.ofEdgeList g).get u v).isSome ↔ (u, v) ∈ (forget g).edges := by
  rw [dense_nbr_iff hu hv]
  simp [forget, pairs]

theorem adj_nbrs {g : EdgeList} {u : Nat} (hu : u < g.n) :
    (AdjList.ofEdgeList g).rows.getD u [] = nbrs g.edges u :=
  AdjList.rows_ofEdgeList hu

/-- Row `u` of the CSR of an edge list is the row `u` of the list, in order. -/
theorem csr_block {g : EdgeList} {u : Nat} (hu : u < g.n) : (Csr.ofEdgeList g).block u = rowOf g.edges u := by
  have h := rowOf_blocks (Csr.block_src (Csr.ofEdgeList g)) (n := g.n) hu
  rw [← h]
  change rowOf (Csr.ofEdgeList g).edgesUnchecked u = _
  rw [Csr.edgesUnchecked_ofEdgeList, rowOf_grouped _ hu]

/-- H5: the neighbours of `u` read from the slice of the CSR are those of the edge list. -/
theorem csr_nbrs {g : EdgeList} {u : Nat} (hu : u < g.n) :
    ((Csr.ofEdgeList g).slice u).map (fun p => ((Csr.ofEdgeList g).col.getD p 0, (Csr.ofEdgeList g).val.getD p 0)) =
      nbrs g.edges u := by
  rw [nbrs, ← csr_block hu, Csr.block, List.map_map]
  rfl

/-! ## Reachability -/

theorem path_of_mem {G G' : CertifyingBfs.Graph} (h : ∀ x, x ∈ G.edges → x ∈ G'.edges) {s v d : Nat}
    (hp : Path G s v d) : Path G' s v d := by
  induction hp with
  | nil => exact Path.nil
  | step _ he ih => exact Path.step ih (h _ he)

theorem path_congr {G G' : CertifyingBfs.Graph} (h : ∀ x, x ∈ G.edges ↔ x ∈ G'.edges) (s v d : Nat) :
    Path G s v d ↔ Path G' s v d :=
  ⟨path_of_mem fun x => (h x).mp, path_of_mem fun x => (h x).mpr⟩

theorem forget_perm {es es' : List Edge} (n : Nat) (h : es.Perm es') (x : Nat × Nat) :
    x ∈ (forget ⟨n, es⟩).edges ↔ x ∈ (forget ⟨n, es'⟩).edges :=
  (h.map _).mem_iff

theorem csr_path {g : EdgeList} (hg : g.Valid) (s v d : Nat) :
    Path (forget (Csr.ofEdgeList g).toEdgeList) s v d ↔ Path (forget g) s v d :=
  path_congr (forget_perm g.n (csr_perm hg)) s v d

theorem adj_path {g : EdgeList} (hg : g.Valid) (s v d : Nat) :
    Path (forget (AdjList.ofEdgeList g).toEdgeList) s v d ↔ Path (forget g) s v d :=
  path_congr (forget_perm g.n (adj_perm hg)) s v d

theorem dense_path {g : EdgeList} (hg : g.Valid) (s v d : Nat) :
    Path (forget (Dense.ofEdgeList g).toEdgeList) s v d ↔ Path (forget g) s v d := by
  refine path_congr (fun ⟨a, b⟩ => ?_) s v d
  simp only [forget, pairs, List.mem_map, Dense.mem_toEdgeList]
  constructor
  · rintro ⟨e, ⟨h1, h2, h3⟩, he⟩
    cases he
    rw [Dense.get_ofEdgeList h1 h2] at h3
    exact ⟨_, (minW_eq_some_iff.mp h3).1, rfl⟩
  · rintro ⟨e, he, hx⟩
    cases hx
    have hb := hg e he
    obtain ⟨w, hw⟩ := minW_isSome_iff.mpr ⟨e.2.2, he⟩ |> Option.isSome_iff_exists.mp
    exact ⟨(e.1, e.2.1, w), ⟨hb.1, hb.2, by rw [Dense.get_ofEdgeList hb.1 hb.2]; exact hw⟩, rfl⟩

theorem csr_reachable {g : EdgeList} (hg : g.Valid) (s v : Nat) :
    Reachable (forget (Csr.ofEdgeList g).toEdgeList) s v ↔ Reachable (forget g) s v :=
  exists_congr fun d => csr_path hg s v d

theorem adj_reachable {g : EdgeList} (hg : g.Valid) (s v : Nat) :
    Reachable (forget (AdjList.ofEdgeList g).toEdgeList) s v ↔ Reachable (forget g) s v :=
  exists_congr fun d => adj_path hg s v d

theorem dense_reachable {g : EdgeList} (hg : g.Valid) (s v : Nat) :
    Reachable (forget (Dense.ofEdgeList g).toEdgeList) s v ↔ Reachable (forget g) s v :=
  exists_congr fun d => dense_path hg s v d

end GraphRepresentations
