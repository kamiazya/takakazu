import FiniteGraphs.Spec

/-!
# The path law and the decision of reachability (H3)

`reachWithin g a k` is the set of vertices reached from `a` in at most `k` rounds of exploration
(`reachWithin_iff`: exactly those with a walk of at most `k` edges). The rounds grow, and once a
round adds nothing nothing is ever added (`reachWithin_stable`); a round that adds something adds
a vertex (`countP_lt`), and there are `n` vertices, so `n - 1` rounds reach everything that any
walk reaches.

* H3: `path_law` (a walk from `a` to `b` can be replaced by one of fewer than `n` edges, and of none
  when `a = b`) and `reachB_iff` (`reachB`, `n` rounds, decides reachability by walks of any
  length).

The argument is the pigeonhole principle on the number of reached vertices, proven here without
mathlib. Depends on Lean core only.
-/

namespace FiniteGraphs

variable {n : Nat}

theorem reachWithin_iff (g : DGraph n) (a : Fin n) (k : Nat) (v : Fin n) :
    reachWithin g a k v = true ↔ ∃ d, d ≤ k ∧ DReach g a v d := by
  induction k generalizing v with
  | zero =>
    simp only [reachWithin, beq_iff_eq]
    constructor
    · rintro rfl; exact ⟨0, Nat.le_refl 0, .nil⟩
    · rintro ⟨d, hd, h⟩
      have : d = 0 := by omega
      subst this
      cases h; rfl
  | succ k ih =>
    simp only [reachWithin, stepR, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq]
    constructor
    · rintro (h | ⟨⟨u, v', w⟩, he, hu, rfl⟩)
      · obtain ⟨d, hd, h⟩ := (ih v).mp h
        exact ⟨d, by omega, h⟩
      · obtain ⟨d, hd, h⟩ := (ih u).mp hu
        exact ⟨d + 1, by omega, .step h he⟩
    · rintro ⟨d, hd, h⟩
      by_cases hk : d ≤ k
      · exact Or.inl ((ih v).mpr ⟨d, hk, h⟩)
      · have : d = k + 1 := by omega
        subst this
        cases h with
        | @step u _ _ w h' he => exact Or.inr ⟨(u, v, w), he, (ih u).mpr ⟨k, Nat.le_refl k, h'⟩, rfl⟩

theorem reachWithin_mono (g : DGraph n) (a : Fin n) {j k : Nat} (hjk : j ≤ k) (v : Fin n)
    (h : reachWithin g a j v = true) : reachWithin g a k v = true := by
  obtain ⟨d, hd, h⟩ := (reachWithin_iff g a j v).mp h
  exact (reachWithin_iff g a k v).mpr ⟨d, by omega, h⟩

theorem reachWithin_stable (g : DGraph n) (a : Fin n) {j : Nat}
    (h : reachWithin g a (j + 1) = reachWithin g a j) :
    ∀ m, j ≤ m → reachWithin g a m = reachWithin g a j := by
  intro m hm
  induction m with
  | zero => have : j = 0 := by omega
            subst this; rfl
  | succ m ih =>
    by_cases hjm : j ≤ m
    · show stepR g (reachWithin g a m) = _
      rw [ih hjm]; exact h
    · have : j = m + 1 := by omega
      subst this; rfl

theorem countP_lt {α : Type} {p q : α → Bool} {l : List α} (hpq : ∀ y ∈ l, p y = true → q y = true)
    {x : α} (hx : x ∈ l) (hp : p x = false) (hq : q x = true) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.countP_cons, List.countP_cons]
    have hmono : l.countP p ≤ l.countP q :=
      List.countP_mono_left fun z hz => hpq z (List.mem_cons_of_mem _ hz)
    have hy := hpq y (List.mem_cons_self ..)
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hp, hq]; omega
    · have := ih (fun z hz => hpq z (List.mem_cons_of_mem _ hz)) hx
      cases hpy : p y <;> cases hqy : q y <;> simp_all <;> omega

/-- The number of vertices reached in at most `k` rounds. -/
def reachedCount (g : DGraph n) (a : Fin n) (k : Nat) : Nat :=
  (List.finRange n).countP (reachWithin g a k)

theorem grows_or_stable (g : DGraph n) (a : Fin n) (k : Nat) :
    (∃ j, j < k ∧ reachWithin g a (j + 1) = reachWithin g a j) ∨ k + 1 ≤ reachedCount g a k := by
  induction k with
  | zero =>
    right
    simp only [reachedCount, Nat.zero_add]
    exact List.countP_pos_iff.mpr ⟨a, mem_finRange a, by simp [reachWithin]⟩
  | succ k ih =>
    rcases ih with ⟨j, hj, hs⟩ | hc
    · exact Or.inl ⟨j, by omega, hs⟩
    · by_cases hs : reachWithin g a (k + 1) = reachWithin g a k
      · exact Or.inl ⟨k, by omega, hs⟩
      · right
        have : ∃ v, reachWithin g a k v = false ∧ reachWithin g a (k + 1) v = true := by
          apply Classical.byContradiction
          intro hn
          apply hs
          funext v
          have hm := reachWithin_mono g a (Nat.le_succ k) v
          cases h1 : reachWithin g a k v <;> cases h2 : reachWithin g a (k + 1) v <;> simp_all
        obtain ⟨v, hv1, hv2⟩ := this
        have := countP_lt (l := List.finRange n)
          (fun y _ => reachWithin_mono g a (Nat.le_add_right k 1) y) (mem_finRange v) hv1 hv2
        simp only [reachedCount] at hc
        show k + 1 + 1 ≤ (List.finRange n).countP (reachWithin g a (k + 1))
        omega

/-- The path law: a walk can be replaced by one of fewer than `n` edges (none when `a = b`). -/
theorem path_law {g : DGraph n} {a b : Fin n} {d : Nat} (h : DReach g a b d) :
    ∃ d', DReach g a b d' ∧ (a = b → d' = 0) ∧ (a ≠ b → d' < n) := by
  by_cases hab : a = b
  · subst hab; exact ⟨0, .nil, fun _ => rfl, fun h => absurd rfl h⟩
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    have hb : reachWithin g a (n - 1) b = true := by
      have hd : reachWithin g a d b = true := (reachWithin_iff g a d b).mpr ⟨d, Nat.le_refl d, h⟩
      rcases grows_or_stable g a (n - 1) with ⟨j, hj, hs⟩ | hc
      · by_cases hdn : d ≤ n - 1
        · exact reachWithin_mono g a hdn b hd
        · rw [reachWithin_stable g a hs d (by omega)] at hd
          exact reachWithin_mono g a (by omega) b hd
      · have hle : reachedCount g a (n - 1) ≤ n := by
          have := List.countP_le_length (p := reachWithin g a (n - 1)) (l := List.finRange n)
          simpa [reachedCount] using this
        have hall : reachedCount g a (n - 1) = (List.finRange n).length := by
          simp only [List.length_finRange]; omega
        exact List.countP_eq_length.mp hall b (mem_finRange b)
    obtain ⟨d', hd', h'⟩ := (reachWithin_iff g a (n - 1) b).mp hb
    exact ⟨d', h', fun e => absurd e hab, fun _ => by omega⟩

/-- `reachB` (`n` rounds) decides reachability by walks of any length. -/
theorem reachB_iff (g : DGraph n) (a b : Fin n) : reachB g a b = true ↔ ∃ d, DReach g a b d := by
  constructor
  · intro h
    obtain ⟨d, _, h⟩ := (reachWithin_iff g a n b).mp h
    exact ⟨d, h⟩
  · rintro ⟨d, h⟩
    obtain ⟨d', h', h0, hlt⟩ := path_law h
    apply (reachWithin_iff g a n b).mpr
    refine ⟨d', ?_, h'⟩
    by_cases hab : a = b
    · rw [h0 hab]; exact Nat.zero_le _
    · exact Nat.le_of_lt (hlt hab)

end FiniteGraphs
