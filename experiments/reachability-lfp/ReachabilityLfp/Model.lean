/-!
# Reachability as the least fixed point of a monotone operator

A graph has `n` vertices, `0, 1, …, n - 1`, and a Boolean edge relation `E u v`; only vertices
below `n` count, so an edge with an endpoint at or above `n` is ignored. A set of vertices is a
Boolean predicate on `Nat` (`VSet`), and `A ⊆ B` is `Subset A B`.

The operator of one step of exploration from a source set `S` is

    F(R) = {v < n | v ∈ S ∨ ∃ u < n, u ∈ R ∧ E u v}

and the Kleene iteration is `iter 0 = ∅`, `iter (k + 1) = F (iter k)`. The theorems:

* `F_mono`: `F` is monotone.
* `iter_iff`: the `k`-th iterate is exactly the set of vertices reached by a walk of fewer than
  `k` edges (bounded depth: `k` iterations explore depth `k - 1`, and say nothing beyond it).
* `iter_succ_n`, `iter_of_le`: `n` iterations reach the fixed point, `iter n = iter (n + 1)`, and
  every later iterate is the same (complete finite exploration). `pathGraph_iter_pred_ne` shows
  that `n` is exact: on the path of `n` vertices, `n - 1` iterations miss the last vertex.
* `lfp_fixed`, `lfp_le_of_pre`, `lfp_le_of_fixed`: `lfp = iter n` is a fixed point and below
  every pre-fixed point, hence the least fixed point.
* `lfp_iff_reachable`: it is the set of vertices reachable in the path semantics (`Path`,
  `Reachable`), and `reachable_short` gives a walk of fewer than `n` edges to each of them.
* `G_not_mono`, `G_no_fixed`: the operator with the complement of `R` in place of `R` is not
  monotone, and on one vertex with a self-loop it has no fixed point at all.

`Path` and `Reachable` have the meaning of the walk and reachability of the certifying-bfs
experiment of this repository (a walk of `d` edges from a source; there a single source and an
edge list) for a single source `s` with `s < n` and a graph whose edges are below `n`: there
`Path.nil` has no condition on the source, while here a source at or above `n` is ignored. They
are defined here, not imported, so that this package depends on Lean core only.

Searched before defining (Lean v4.19.0 core): no graph, walk, reachability, fixed-point or
Kleene-iteration notion. mathlib has `OrderHom.lfp` (Knaster–Tarski on a complete lattice),
`fixedPoints.lfp_eq_sSup_iterate` (Kleene for ω-continuous maps), `SimpleGraph.Reachable` and
`Relation.ReflTransGen`; this package does not use mathlib, and needs the exact number of
iterations, which those do not state. The convergence proof counts the vertices of a strictly
ascending chain (`count`), so no pigeonhole on walks is needed.

This module depends on Lean core only.
-/

namespace ReachabilityLfp

/-- A finite directed graph: the vertices `0, …, n - 1` and a Boolean edge relation. -/
structure Graph where
  n : Nat
  E : Nat → Nat → Bool

/-- A set of vertices, as its characteristic function. -/
abbrev VSet := Nat → Bool

/-- `A ⊆ B`. -/
def Subset (A B : VSet) : Prop := ∀ v, A v = true → B v = true

/-- `∃ u < n, u ∈ R ∧ E u v`, the successors of `R`. -/
def post (g : Graph) (R : VSet) (v : Nat) : Bool :=
  (List.range g.n).any fun u => R u && g.E u v

/-- One step of exploration from the source set `S`. -/
def F (g : Graph) (S : VSet) (R : VSet) : VSet :=
  fun v => decide (v < g.n) && (S v || post g R v)

/-- The Kleene iteration of `F` from the empty set. -/
def iter (g : Graph) (S : VSet) : Nat → VSet
  | 0 => fun _ => false
  | k + 1 => F g S (iter g S k)

/-- The least fixed point: `n` iterations from the empty set (`lfp_fixed`, `lfp_le_of_pre`). -/
def lfp (g : Graph) (S : VSet) : VSet := iter g S g.n

/-- `Path g S v d`: a walk of `d` edges of `g` from a vertex of `S` to `v`, through vertices below
`n`. -/
inductive Path (g : Graph) (S : VSet) : Nat → Nat → Prop
  /-- The empty walk at a source. -/
  | nil {v : Nat} : v < g.n → S v = true → Path g S v 0
  /-- A walk to `u` followed by the edge `(u, v)`. -/
  | step {u v d : Nat} : Path g S u d → g.E u v = true → v < g.n → Path g S v (d + 1)

/-- `v` is reachable from `S`: some walk leads to it. -/
def Reachable (g : Graph) (S : VSet) (v : Nat) : Prop := ∃ d, Path g S v d

theorem post_iff (g : Graph) (R : VSet) (v : Nat) :
    post g R v = true ↔ ∃ u, u < g.n ∧ R u = true ∧ g.E u v = true := by
  simp [post, List.any_eq_true, List.mem_range]

theorem F_iff (g : Graph) (S R : VSet) (v : Nat) :
    F g S R v = true ↔ v < g.n ∧ (S v = true ∨ ∃ u, u < g.n ∧ R u = true ∧ g.E u v = true) := by
  simp only [F, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, post_iff]

/-- `F` is monotone. -/
theorem F_mono (g : Graph) (S : VSet) {R R' : VSet} (h : Subset R R') :
    Subset (F g S R) (F g S R') := by
  intro v hv
  rw [F_iff] at hv ⊢
  obtain ⟨hn, hv | ⟨u, hu, hR, hE⟩⟩ := hv
  · exact ⟨hn, Or.inl hv⟩
  · exact ⟨hn, Or.inr ⟨u, hu, h u hR, hE⟩⟩

theorem Path.lt {g : Graph} {S : VSet} {v d : Nat} (h : Path g S v d) : v < g.n := by
  cases h with
  | nil hn _ => exact hn
  | step _ _ hn => exact hn

/-- Bounded depth: the `k`-th iterate is exactly the set of vertices reached by a walk of fewer
than `k` edges. -/
theorem iter_iff (g : Graph) (S : VSet) :
    ∀ (k v : Nat), iter g S k v = true ↔ ∃ d, d < k ∧ Path g S v d
  | 0, v => by simp [iter]
  | k + 1, v => by
    rw [iter, F_iff]
    constructor
    · rintro ⟨hn, hS | ⟨u, _, hu, hE⟩⟩
      · exact ⟨0, Nat.succ_pos k, .nil hn hS⟩
      · obtain ⟨d, hd, hp⟩ := (iter_iff g S k u).1 hu
        exact ⟨d + 1, Nat.succ_lt_succ hd, .step hp hE hn⟩
    · rintro ⟨d, hd, hp⟩
      cases hp with
      | nil hn hS => exact ⟨hn, Or.inl hS⟩
      | @step u _ d' hp' hE hn =>
        exact ⟨hn, Or.inr ⟨u, hp'.lt, (iter_iff g S k u).2 ⟨d', Nat.lt_of_succ_lt_succ hd, hp'⟩, hE⟩⟩

/-- Every iterate contains only vertices below `n`. -/
theorem iter_lt (g : Graph) (S : VSet) (k v : Nat) (h : iter g S k v = true) : v < g.n := by
  obtain ⟨d, _, hp⟩ := (iter_iff g S k v).1 h
  exact hp.lt

/-- The iterates form an ascending chain. -/
theorem iter_mono (g : Graph) (S : VSet) {j k : Nat} (h : j ≤ k) :
    Subset (iter g S j) (iter g S k) := by
  intro v hv
  obtain ⟨d, hd, hp⟩ := (iter_iff g S j v).1 hv
  exact (iter_iff g S k v).2 ⟨d, Nat.lt_of_lt_of_le hd h, hp⟩

/-- Once two consecutive iterates are equal, every later one is the same. -/
theorem iter_stable (g : Graph) (S : VSet) (k : Nat) (h : iter g S (k + 1) = iter g S k) :
    ∀ j, iter g S (k + j) = iter g S k
  | 0 => rfl
  | j + 1 => by
    show F g S (iter g S (k + j)) = iter g S k
    rw [iter_stable g S k h j]
    exact h

/-- The number of vertices of `R` below `m`. -/
def count (R : VSet) : Nat → Nat
  | 0 => 0
  | m + 1 => count R m + if R m then 1 else 0

theorem count_le (R : VSet) : ∀ m, count R m ≤ m
  | 0 => Nat.le_refl 0
  | m + 1 => by
    have := count_le R m
    simp only [count]
    split <;> omega

theorem count_mono {A B : VSet} (h : Subset A B) : ∀ m, count A m ≤ count B m
  | 0 => Nat.le_refl 0
  | m + 1 => by
    have := count_mono h m
    simp only [count]
    cases hA : A m <;> cases hB : B m
    · simp; omega
    · simp; omega
    · exact absurd (h m hA) (by simp [hB])
    · simp; omega

theorem count_lt {A B : VSet} (h : Subset A B) {w : Nat} (hB : B w = true) (hA : A w = false) :
    ∀ m, w < m → count A m < count B m
  | 0, hw => absurd hw (Nat.not_lt_zero w)
  | m + 1, hw => by
    simp only [count]
    by_cases hwm : w = m
    · subst hwm
      have := count_mono h w
      rw [hA, hB]; simp; omega
    · have := count_lt h hB hA m (by omega)
      cases hAm : A m <;> cases hBm : B m
      · simp; omega
      · simp; omega
      · exact absurd (h m hAm) (by simp [hBm])
      · simp; omega

/-- Either some iterate below `k` equals its successor, or the `k`-th iterate has at least `k`
vertices. -/
theorem stable_or_count (g : Graph) (S : VSet) :
    ∀ k, (∃ j, j < k ∧ iter g S (j + 1) = iter g S j) ∨ k ≤ count (iter g S k) g.n
  | 0 => Or.inr (Nat.zero_le _)
  | k + 1 => by
    rcases stable_or_count g S k with ⟨j, hj, he⟩ | hc
    · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, he⟩
    · by_cases he : iter g S (k + 1) = iter g S k
      · exact Or.inl ⟨k, Nat.lt_succ_self k, he⟩
      · right
        have : ∃ w, iter g S (k + 1) w = true ∧ iter g S k w = false := by
          apply Classical.byContradiction
          intro hno
          apply he
          funext w
          cases h1 : iter g S (k + 1) w <;> cases h2 : iter g S k w
          · rfl
          · exact absurd (iter_mono g S (Nat.le_succ k) w h2) (by simp [h1])
          · exact absurd ⟨w, h1, h2⟩ hno
          · rfl
        obtain ⟨w, h1, h2⟩ := this
        have := count_lt (iter_mono g S (Nat.le_succ k)) h1 h2 g.n (iter_lt g S _ w h1)
        exact Nat.le_trans (Nat.succ_le_succ hc) this

/-- Convergence: `n` iterations from the empty set reach a fixed point. -/
theorem iter_succ_n (g : Graph) (S : VSet) : iter g S (g.n + 1) = iter g S g.n := by
  rcases stable_or_count g S (g.n + 1) with ⟨j, hj, he⟩ | hc
  · have h1 := iter_stable g S j he (g.n + 1 - j)
    have h2 := iter_stable g S j he (g.n - j)
    rw [Nat.add_sub_cancel' (Nat.le_of_lt hj)] at h1
    rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ hj)] at h2
    rw [h1, h2]
  · exact absurd (Nat.le_trans hc (count_le _ _)) (Nat.not_succ_le_self _)

/-- Every iterate from the `n`-th on is the least fixed point. -/
theorem iter_of_le (g : Graph) (S : VSet) {m : Nat} (h : g.n ≤ m) : iter g S m = lfp g S := by
  have := iter_stable g S g.n (iter_succ_n g S) (m - g.n)
  rwa [Nat.add_sub_cancel' h] at this

/-- `lfp` is a fixed point of `F`. -/
theorem lfp_fixed (g : Graph) (S : VSet) : F g S (lfp g S) = lfp g S :=
  iter_succ_n g S

/-- Every iterate is below every pre-fixed point. -/
theorem iter_le_of_pre (g : Graph) (S : VSet) {P : VSet} (hP : Subset (F g S P) P) :
    ∀ k, Subset (iter g S k) P
  | 0 => fun _ h => by simp [iter] at h
  | k + 1 => fun v h => hP v (F_mono g S (iter_le_of_pre g S hP k) v h)

/-- `lfp` is below every pre-fixed point. -/
theorem lfp_le_of_pre (g : Graph) (S : VSet) {P : VSet} (hP : Subset (F g S P) P) :
    Subset (lfp g S) P :=
  iter_le_of_pre g S hP g.n

/-- `lfp` is the least fixed point. -/
theorem lfp_le_of_fixed (g : Graph) (S : VSet) {P : VSet} (hP : F g S P = P) :
    Subset (lfp g S) P :=
  lfp_le_of_pre g S (fun _ h => hP ▸ h)

/-- Path semantics: `lfp` is the set of reachable vertices. -/
theorem lfp_iff_reachable (g : Graph) (S : VSet) (v : Nat) :
    lfp g S v = true ↔ Reachable g S v := by
  constructor
  · intro h
    obtain ⟨d, _, hp⟩ := (iter_iff g S g.n v).1 h
    exact ⟨d, hp⟩
  · rintro ⟨d, hp⟩
    have h1 : iter g S (d + 1 + g.n) v = true :=
      iter_mono g S (Nat.le_add_right _ _) v ((iter_iff g S (d + 1) v).2 ⟨d, Nat.lt_succ_self d, hp⟩)
    rwa [iter_of_le g S (Nat.le_add_left _ _)] at h1

/-- Every reachable vertex is reachable by a walk of fewer than `n` edges. -/
theorem reachable_short (g : Graph) (S : VSet) (v : Nat) (h : Reachable g S v) :
    ∃ d, d < g.n ∧ Path g S v d :=
  (iter_iff g S g.n v).1 ((lfp_iff_reachable g S v).2 h)

/-! ## The bound is exact -/

/-- The path `0 → 1 → … → n - 1`. -/
def pathGraph (n : Nat) : Graph := ⟨n, fun u v => v == u + 1⟩

/-- The source set `{0}`. -/
def single (s : Nat) : VSet := fun v => v == s

theorem pathGraph_path_eq {n v d : Nat} (h : Path (pathGraph n) (single 0) v d) : v = d := by
  induction h with
  | nil _ hS => simpa [single] using hS
  | step _ hE _ ih => simp [pathGraph] at hE; omega

theorem pathGraph_path_self (n : Nat) : ∀ v, v < n → Path (pathGraph n) (single 0) v v
  | 0, h => .nil h (by simp [single])
  | v + 1, h => .step (pathGraph_path_self n v (by omega)) (by simp [pathGraph]) h

/-- On the path of `n ≥ 1` vertices, `n - 1` iterations do not reach the last vertex, which the
least fixed point contains: `n` iterations are needed. -/
theorem pathGraph_iter_pred_ne (n : Nat) (hn : 1 ≤ n) :
    iter (pathGraph n) (single 0) (n - 1) (n - 1) = false ∧
      lfp (pathGraph n) (single 0) (n - 1) = true := by
  constructor
  · cases h : iter (pathGraph n) (single 0) (n - 1) (n - 1)
    · rfl
    · obtain ⟨d, hd, hp⟩ := (iter_iff _ _ _ _).1 h
      have := pathGraph_path_eq hp
      omega
  · exact (lfp_iff_reachable _ _ _).2 ⟨n - 1, pathGraph_path_self n (n - 1) (by omega)⟩

/-! ## Negative control: a non-monotone operator -/

/-- The operator with the complement of `R` in place of `R`. -/
def G (g : Graph) (S : VSet) (R : VSet) : VSet :=
  fun v => decide (v < g.n) && (S v || (List.range g.n).any fun u => !R u && g.E u v)

/-- One vertex with a self-loop. -/
def loop1 : Graph := ⟨1, fun _ _ => true⟩

/-- `G` is not monotone: `∅ ⊆ {0}`, but `G ∅ = {0}` and `G {0} = ∅`. -/
theorem G_not_mono :
    ¬ ∀ R R' : VSet, Subset R R' → Subset (G loop1 (fun _ => false) R) (G loop1 (fun _ => false) R') := by
  intro h
  have := h (fun _ => false) (single 0) (fun _ h => by simp at h) 0 (by decide)
  revert this
  decide

/-- On one vertex with a self-loop and no source, `G` has no fixed point. -/
theorem G_no_fixed (R : VSet) : G loop1 (fun _ => false) R ≠ R := by
  intro h
  have h0 := congrFun h 0
  cases hR : R 0 <;> simp [G, loop1, hR] at h0

end ReachabilityLfp
