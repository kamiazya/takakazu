import SemiringGraph.Sparse
import CertifyingBfs.Soundness

/-!
# Direct traversals

* `bfJacobi g s k`: `k` Bellman-Ford rounds, each reading only the labels of the previous round:
  `d' v = d v ⊕ ⊕_{(u, v, w)} d u ⊗ fin w`, written as the entries pushed into a copy of `d`
  (`pushAll minPlus d d`). `bfJacobi_eq`: it is the at-most-`k` min-plus row of `s`.
* `bfInPlace g s k`: the usual loop, which updates the labels in place in edge-list order, so that a
  round may read a label of the same round. Defined for the controls and the tests only; nothing is
  proven about it (`Controls.inPlace_not_edge_bound`).
* `bfs_atMost`: for a breadth-first-search certificate accepted by the checker of certifying-bfs,
  the at-most-`k` Boolean entry of `v` is `true` exactly when the certificate labels `v` with a
  distance at most `k`. The search that produced it (`CertifyingBfs.bfs`) stays unproven.
-/

namespace SemiringGraph

open CertifyingBfs (Graph Path Cert check distAt)

/-- `k` Bellman-Ford rounds from `s`, each reading the labels of the previous round only. -/
def bfJacobi (g : WGraph) (s : Nat) : Nat → Vec MinPlus
  | 0 => unit minPlus s
  | k + 1 => let d := bfJacobi g s k; pushAll minPlus d d g.entries

/-- One round updating the labels in place, in edge-list order. -/
def bfInPlaceRound (es : List (Nat × Nat × MinPlus)) (d : Vec MinPlus) : Vec MinPlus :=
  es.foldl (fun d e => push minPlus d d e) d

/-- `k` in-place rounds from `s`. -/
def bfInPlace (g : WGraph) (s : Nat) : Nat → Vec MinPlus
  | 0 => unit minPlus s
  | k + 1 => bfInPlaceRound g.entries (bfInPlace g s k)

theorem entries_lt {g : WGraph} (hE : g.EdgesIn) : ∀ e ∈ g.entries, e.1 < g.n := by
  intro e he
  simp only [WGraph.entries, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact (hE e' he').1

/-- One Jacobi round is the vector-matrix product with `ident ⊕ wAdj g`, below `n`. -/
theorem jacobi_round {g : WGraph} (hE : g.EdgesIn) (d : Vec MinPlus) {v : Nat} (hv : v < g.n) :
    pushAll minPlus d d g.entries v = vmul minPlus g.n d (madd minPlus (ident minPlus) (wAdj g)) v := by
  have h := minPlus_lawful
  rw [pushAll_eq h, cooSum_eq_vmul h d _ (entries_lt hE)]
  simp only [vmul, madd, h.left_distrib, sumR_add h]
  rw [mul_ident h hv]; rfl

/-- H6: `k` Jacobi Bellman-Ford rounds give the at-most-`k` min-plus row of `s`. -/
theorem bfJacobi_eq {g : WGraph} (hE : g.EdgesIn) (s k : Nat) {v : Nat} (hv : v < g.n) :
    bfJacobi g s k v = atMost minPlus g.n (wAdj g) k s v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [bfJacobi]
    rw [jacobi_round hE _ hv]
    show _ = mmul minPlus g.n (atMost minPlus g.n (wAdj g) k) _ s v
    exact sumR_congr fun l hl => by rw [ih hl]

/-- H6 and H4: the Jacobi labels are the least weights of the walks of at most `k` edges. -/
theorem bfJacobi_least {g : WGraph} (hE : g.EdgesIn) (s k : Nat) {v : Nat} (hv : v < g.n) :
    Least (fun w => ∃ d, d ≤ k ∧ WWalk g s v d w) (bfJacobi g s k v) := by
  rw [bfJacobi_eq hE s k hv]; exact minPlus_atMost hE k hv

/-- H6: for a certificate accepted by `CertifyingBfs.check`, the at-most-`k` Boolean entry of `v`
is `true` exactly when `v` is labelled with a distance at most `k`. -/
theorem bfs_atMost {g : Graph} {s : Nat} {c : Cert} (hc : check g s c = true) (k : Nat) {v : Nat}
    (hv : v < g.n) :
    atMost boolSR g.n (boolAdj g) k s v = true ↔ ∃ d, d ≤ k ∧ distAt c v = some d := by
  have hE : EdgesIn g := fun e he => (CertifyingBfs.check_shape hc).2.2.2 e.1 e.2 he
  rw [bool_atMost hE k hv]
  constructor
  · rintro ⟨d, hd, hp⟩
    obtain ⟨d', hd'⟩ := (CertifyingBfs.check_reachable_iff hc v).mp ⟨d, hp⟩
    exact ⟨d', Nat.le_trans (CertifyingBfs.check_shortest hc hd' hp) hd, hd'⟩
  · rintro ⟨d, hd, hl⟩
    exact ⟨d, hd, CertifyingBfs.check_path hc hl⟩

end SemiringGraph
