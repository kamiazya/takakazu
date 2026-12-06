import FiniteGraphs.Basic

/-!
# The decisions are their specifications (H7, first part)

* `adj_iff`: `adj g a b` is true exactly when some edge `(a, b, w)` is in the list;
* `minAdj_eq_none`, `minAdj_eq_some`: `minAdj g a b` is `none` exactly when no edge `(a, b, some w)`
  exists, and `some w` exactly when `(a, b, some w)` is an edge and no such edge weighs less;
* `mem_allIdx`: the lists that `walkCount` ranges over are exactly the lists of `d` positions
  below `m` (so `walkCount g a b d` counts the lists of `d` edge positions that form a walk from
  `a` to `b`; that each list is listed once is not proven here);
* `edgeCount_pos_iff`: some edge goes from `a` to `b` exactly when their count is positive.

`reachB` is H3 (`PathLaw`), `uadj` is in `Relate`. Depends on Lean core only.
-/

namespace FiniteGraphs

variable {n : Nat}

theorem adj_iff (g : DGraph n) (a b : Fin n) : adj g a b = true ↔ ∃ w, (a, b, w) ∈ g.edges := by
  simp only [adj, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨u, v, w⟩, h, rfl, rfl⟩
    exact ⟨w, h⟩
  · rintro ⟨w, h⟩
    exact ⟨(a, b, w), h, rfl, rfl⟩

theorem edgeCount_pos_iff (g : DGraph n) (a b : Fin n) :
    0 < edgeCount g a b ↔ adj g a b = true := by
  simp only [edgeCount, adj, List.countP_pos_iff, List.any_eq_true]

/-- The two parts of the specification of the fold of `minAdj`, on any list. -/
theorem minAdj_fold (a b : Fin n) (l : List (Edge n)) :
    let m := l.foldr (fun e acc => if e.1 = a ∧ e.2.1 = b then omin e.2.2 acc else acc) none
    (m = none ↔ ∀ w, (a, b, some w) ∉ l) ∧
      (∀ w, m = some w → (a, b, some w) ∈ l ∧ ∀ w', (a, b, some w') ∈ l → w ≤ w') := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨u, v, x⟩ := e
    obtain ⟨ihn, ihs⟩ := ih
    simp only [List.foldr_cons, List.mem_cons, Prod.mk.injEq]
    generalize hm : l.foldr (fun e acc => if e.1 = a ∧ e.2.1 = b then omin e.2.2 acc else acc) none
      = m at ihn ihs
    by_cases hab : u = a ∧ v = b
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [and_self, if_true, true_and]
      cases x with
      | none =>
        simp only [omin, reduceCtorEq, false_or]
        exact ⟨ihn, ihs⟩
      | some x =>
        cases m with
        | none =>
          have hl := ihn.mp rfl
          refine ⟨⟨fun h => by simp [omin] at h, fun h => absurd (by simp) (h x)⟩, ?_⟩
          intro w hw
          simp only [omin, Option.some.injEq] at hw
          subst hw
          refine ⟨Or.inl rfl, ?_⟩
          rintro w' (h | h)
          · simp only [Option.some.injEq] at h; omega
          · exact absurd h (hl w')
        | some y =>
          obtain ⟨hy, hmin⟩ := ihs y rfl
          refine ⟨⟨fun h => by simp [omin] at h, fun h => absurd (by simp) (h x)⟩, ?_⟩
          intro w hw
          simp only [omin, Option.some.injEq] at hw
          subst hw
          refine ⟨?_, ?_⟩
          · by_cases hxy : x ≤ y
            · left; simp [Nat.min_eq_left hxy]
            · right; rw [Nat.min_eq_right (by omega)]; exact hy
          · rintro w' (h | h)
            · simp only [Option.some.injEq] at h; omega
            · have := hmin w' h; omega
    · have hne : ∀ w, ¬ (a = u ∧ b = v ∧ some w = x) := by
        rintro w ⟨rfl, rfl, _⟩; exact hab ⟨rfl, rfl⟩
      simp only [hab, if_false]
      refine ⟨?_, ?_⟩
      · rw [ihn]
        exact ⟨fun h w hw => hw.elim (hne w) (h w), fun h w hw => h w (Or.inr hw)⟩
      · intro w hw
        obtain ⟨h1, h2⟩ := ihs w hw
        refine ⟨Or.inr h1, ?_⟩
        rintro w' (h | h)
        · exact absurd h (hne w')
        · exact h2 w' h

theorem minAdj_eq_none (g : DGraph n) (a b : Fin n) :
    minAdj g a b = none ↔ ∀ w, (a, b, some w) ∉ g.edges :=
  (minAdj_fold a b g.edges).1

theorem minAdj_eq_some (g : DGraph n) (a b : Fin n) (w : Nat) :
    minAdj g a b = some w ↔ (a, b, some w) ∈ g.edges ∧ ∀ w', (a, b, some w') ∈ g.edges → w ≤ w' := by
  constructor
  · exact (minAdj_fold a b g.edges).2 w
  · rintro ⟨hw, hmin⟩
    cases h : minAdj g a b with
    | none => exact absurd hw ((minAdj_eq_none g a b).mp h w)
    | some v =>
      obtain ⟨hv, hvmin⟩ := (minAdj_fold a b g.edges).2 v h
      have := hmin v hv
      have := hvmin w hw
      congr 1; omega

theorem mem_allIdx (m : Nat) (d : Nat) (is : List Nat) :
    is ∈ allIdx m d ↔ is.length = d ∧ ∀ i ∈ is, i < m := by
  induction d generalizing is with
  | zero =>
    simp only [allIdx, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | succ d ih =>
    simp only [allIdx, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨js, hjs, i, hi, rfl⟩
      obtain ⟨hl, hb⟩ := (ih js).mp hjs
      refine ⟨by simp [hl], ?_⟩
      intro k hk
      simp only [List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | rfl
      · exact hb k hk
      · exact hi
    · rintro ⟨hl, hb⟩
      have hne : is ≠ [] := by intro h; subst h; simp at hl
      refine ⟨is.dropLast, (ih _).mpr ⟨by simp [hl], fun k hk => hb k (List.dropLast_subset _ hk)⟩,
        is.getLast hne, hb _ (List.getLast_mem hne), List.dropLast_concat_getLast hne⟩

end FiniteGraphs
