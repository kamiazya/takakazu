import SemiringLfp.Paths

/-!
# P-LFP: the at-most-`k` Boolean entry is the `(k + 1)`-th iterate

For a graph `g` of certifying-bfs with `EdgesIn g` and a source `s < g.n`:

* H2 `atMost_eq_iter_lt`: for `v < g.n`, the at-most-`k` entry `(s, v)` of semiring-graph equals
  the `(k + 1)`-th Kleene iterate of reachability-lfp from `single s` at `v` (`bool_atMost`,
  `path_iff`, `iter_iff`; at most `k` edges is fewer than `k + 1`);
* H3b `atMost_eq_iter_ge`: for `v ≥ g.n` both are `false` (`iter_lt`, and `atMost_ge`: the last
  factor of the product has no entry in column `v`);
* `atMost_eq_iter` (P-LFP): both together, for every `v`;
* H4 `atMost_eq_lfp`, `atMost_eq_lfp_of_le`: the at-most-`(g.n - 1)` entry, and every
  at-most-`k` entry with `k ≥ g.n - 1`, is the least fixed point (`lfp = iter n`, `iter_of_le`).
-/

namespace SemiringLfp

open CertifyingBfs (Graph)
open SemiringGraph (boolSR atMost boolAdj EdgesIn mpow mmul madd ident sumR bool_atMost bool_sumR)
open ReachabilityLfp (single iter lfp iter_iff iter_lt iter_of_le)

/-- H2: P-LFP below `n`. -/
theorem atMost_eq_iter_lt {g : Graph} (hE : EdgesIn g) {s : Nat} (hs : s < g.n) (k : Nat)
    {v : Nat} (hv : v < g.n) :
    atMost boolSR g.n (boolAdj g) k s v = iter (lfpGraph g) (single s) (k + 1) v := by
  rw [Bool.eq_iff_iff, bool_atMost hE k hv, iter_iff]
  constructor
  · rintro ⟨d, hd, h⟩; exact ⟨d, by omega, (path_iff hE hs v d).mp h⟩
  · rintro ⟨d, hd, h⟩; exact ⟨d, by omega, (path_iff hE hs v d).mpr h⟩

/-- The at-most-`k` Boolean entry `(s, v)` with `s < n ≤ v` is `false` (a new lemma: `bool_atMost`
needs `v < n`). -/
theorem atMost_ge {g : Graph} (hE : EdgesIn g) {s v : Nat} (hs : s < g.n) (hv : g.n ≤ v) :
    ∀ k, atMost boolSR g.n (boolAdj g) k s v = false
  | 0 => by
    simp only [atMost, mpow, ident, boolSR]
    split
    · omega
    · rfl
  | k + 1 => by
    simp only [atMost, mpow, mmul]
    cases h : sumR boolSR g.n _ with
    | false => rfl
    | true =>
      obtain ⟨l, hl, h⟩ := bool_sumR.mp h
      simp only [boolSR, madd, ident, Bool.and_eq_true, Bool.or_eq_true, boolAdj,
        decide_eq_true_eq] at h
      rcases h.2 with h | h
      · split at h
        · omega
        · cases h
      · have := (hE _ h).2; omega

/-- H3b: P-LFP at or above `n`, where both sides are `false`. -/
theorem atMost_eq_iter_ge {g : Graph} (hE : EdgesIn g) {s : Nat} (hs : s < g.n) (k : Nat)
    {v : Nat} (hv : g.n ≤ v) :
    atMost boolSR g.n (boolAdj g) k s v = iter (lfpGraph g) (single s) (k + 1) v := by
  rw [atMost_ge hE hs hv k]
  cases h : iter (lfpGraph g) (single s) (k + 1) v with
  | false => rfl
  | true => have := iter_lt _ _ _ _ h; exact absurd this (by simp only [lfpGraph]; omega)

/-- P-LFP: for every `k` and every `v`, the at-most-`k` entry is the `(k + 1)`-th iterate. -/
theorem atMost_eq_iter {g : Graph} (hE : EdgesIn g) {s : Nat} (hs : s < g.n) (k v : Nat) :
    atMost boolSR g.n (boolAdj g) k s v = iter (lfpGraph g) (single s) (k + 1) v := by
  by_cases hv : v < g.n
  · exact atMost_eq_iter_lt hE hs k hv
  · exact atMost_eq_iter_ge hE hs k (by omega)

/-- H4: the at-most-`(n - 1)` entry is the least fixed point. -/
theorem atMost_eq_lfp {g : Graph} (hE : EdgesIn g) {s : Nat} (hs : s < g.n) (v : Nat) :
    atMost boolSR g.n (boolAdj g) (g.n - 1) s v = lfp (lfpGraph g) (single s) v := by
  rw [atMost_eq_iter hE hs, Nat.sub_add_cancel (by omega : 1 ≤ g.n)]; rfl

/-- H4: every at-most-`k` entry with `k ≥ n - 1` is the least fixed point. -/
theorem atMost_eq_lfp_of_le {g : Graph} (hE : EdgesIn g) {s k : Nat} (hs : s < g.n)
    (hk : g.n - 1 ≤ k) (v : Nat) :
    atMost boolSR g.n (boolAdj g) k s v = lfp (lfpGraph g) (single s) v := by
  rw [atMost_eq_iter hE hs, iter_of_le _ _ (by simp only [lfpGraph]; omega)]

end SemiringLfp
