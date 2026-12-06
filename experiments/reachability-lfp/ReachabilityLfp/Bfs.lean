import ReachabilityLfp.Model

/-!
# A level-synchronous frontier BFS

The BFS keeps a visited set and a frontier. It starts with both equal to the sources below `n`,
and each round expands only the frontier: the new frontier is the set of successors of the
frontier that were not visited, and the visited set grows by it. This is the scoped realization
of the exploration that the issue asks for; a queue-based worklist, which visits the vertices of
a level one at a time, is not modelled here (the Python oracle of the vectors is one).

`bfs_eq` proves that after `k` rounds the visited set is the iterate `iter (k + 1)` and the
frontier is `iter (k + 1) \ iter k` (the vertices at depth exactly `k`); `bfs_visited_lfp` that
from round `n - 1` on the visited set is the least fixed point. A round count below that gives a
bounded-depth result only (`iter_iff`).

This module depends on Lean core only.
-/

namespace ReachabilityLfp

/-- The state of the frontier BFS. -/
structure BfsState where
  visited : VSet
  frontier : VSet

/-- One round: the unvisited successors of the frontier become the frontier and are visited. -/
def bfsRound (g : Graph) (st : BfsState) : BfsState :=
  let next : VSet := fun v => decide (v < g.n) && post g st.frontier v && !st.visited v
  ⟨fun v => st.visited v || next v, next⟩

/-- The state after `k` rounds, from the sources below `n`. -/
def bfs (g : Graph) (S : VSet) : Nat → BfsState
  | 0 => ⟨F g S (fun _ => false), F g S (fun _ => false)⟩
  | k + 1 => bfsRound g (bfs g S k)

theorem post_mono (g : Graph) {A B : VSet} (h : Subset A B) (v : Nat) (hv : post g A v = true) :
    post g B v = true := by
  rw [post_iff] at hv ⊢
  obtain ⟨u, hu, hA, hE⟩ := hv
  exact ⟨u, hu, h u hA, hE⟩

/-- After `k` rounds, the visited set is `iter (k + 1)` and the frontier `iter (k + 1) \ iter k`. -/
theorem bfs_eq (g : Graph) (S : VSet) :
    ∀ k, (bfs g S k).visited = iter g S (k + 1) ∧
      (bfs g S k).frontier = fun v => iter g S (k + 1) v && !iter g S k v
  | 0 => ⟨rfl, by funext v; simp [bfs, iter]⟩
  | k + 1 => by
    obtain ⟨hV, hF⟩ := bfs_eq g S k
    -- The two facts about one vertex that both equalities need.
    have hnext : ∀ v, (decide (v < g.n) && post g (bfs g S k).frontier v &&
        !(bfs g S k).visited v) = (iter g S (k + 2) v && !iter g S (k + 1) v) := by
      intro v
      rw [hV, hF]
      cases h1 : iter g S (k + 1) v
      · simp only [Bool.not_false, Bool.and_true]
        cases h2 : iter g S (k + 2) v
        · -- not in `iter (k + 2)`: no successor of the frontier
          cases hp : post g (fun v => iter g S (k + 1) v && !iter g S k v) v
          · simp
          · have hp' := post_mono g (B := iter g S (k + 1)) (fun u hu => by
              simp only [Bool.and_eq_true] at hu; exact hu.1) v hp
            cases hn : decide (v < g.n)
            · rfl
            · have : iter g S (k + 2) v = true := by
                show F g S (iter g S (k + 1)) v = true
                simp only [F, hn, hp', Bool.or_true, Bool.and_self]
              rw [h2] at this; cases this
        · -- in `iter (k + 2)` but not in `iter (k + 1)`: a predecessor in the frontier
          have h2' : F g S (iter g S (k + 1)) v = true := h2
          rw [F_iff] at h2'
          obtain ⟨hn, hS | ⟨u, hu, hR, hE⟩⟩ := h2'
          · have : iter g S (k + 1) v = true := by
              show F g S (iter g S k) v = true
              exact (F_iff g S _ v).2 ⟨hn, Or.inl hS⟩
            rw [h1] at this; cases this
          · cases hk : iter g S k u
            · have : post g (fun v => iter g S (k + 1) v && !iter g S k v) v = true :=
                (post_iff g _ v).2 ⟨u, hu, by simp [hR, hk], hE⟩
              simp [hn, this]
            · have : iter g S (k + 1) v = true := by
                show F g S (iter g S k) v = true
                exact (F_iff g S _ v).2 ⟨hn, Or.inr ⟨u, hu, hk, hE⟩⟩
              rw [h1] at this; cases this
      · simp
    refine ⟨?_, ?_⟩
    · funext v
      show ((bfs g S k).visited v || (decide (v < g.n) && post g (bfs g S k).frontier v &&
        !(bfs g S k).visited v)) = iter g S (k + 2) v
      rw [hnext v, hV]
      cases h1 : iter g S (k + 1) v
      · simp
      · simp [iter_mono g S (Nat.le_succ (k + 1)) v h1]
    · funext v
      exact hnext v

/-- From round `n - 1` on, the visited set is the least fixed point. -/
theorem bfs_visited_lfp (g : Graph) (S : VSet) {k : Nat} (h : g.n ≤ k + 1) :
    (bfs g S k).visited = lfp g S := by
  rw [(bfs_eq g S k).1, iter_of_le g S h]

end ReachabilityLfp
