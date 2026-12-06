import FiniteGraphs.Simple

/-!
# Laws of the directed multigraph (H4)

Walks are lists of edge positions (`walkEnd`, `walkWeight`), so two repeated edges give two
walks; `DReach` (the inductive predicate) is the existence of such a walk (`dreach_iff_walk`).

* H4: `adj_iff_dreach_one` (an edge is a walk of one edge), `walk_append` and `DReach.trans_len`
  (walks of `d₁` and `d₂` edges concatenate to `d₁ + d₂`, and their weights add when both are
  `some`), `walkCount_zero`, `walkCount_succ` (the number of walks of `d + 1` edges is the sum over
  the vertices `c` of the walks of `d` edges to `c` times the edges from `c`), `walkCount_one`
  (repeated edges counted separately), `loop_walks` (a self-loop gives walks of every length at
  its vertex).

Depends on Lean core only.
-/

namespace FiniteGraphs

variable {n : Nat}

theorem adj_iff_dreach_one (g : DGraph n) (a b : Fin n) : adj g a b = true ↔ DReach g a b 1 := by
  rw [adj_iff]
  constructor
  · rintro ⟨w, hw⟩; exact .step .nil hw
  · intro h
    cases h with
    | step h0 he => cases h0; exact ⟨_, he⟩

/-! ## Walks as lists of positions -/

theorem walkEnd_append (g : DGraph n) (a : Fin n) (is js : List Nat) :
    walkEnd g a (is ++ js) = (walkEnd g a is).bind fun c => walkEnd g c js := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append, walkEnd]
    cases g.edges[i]? with
    | none => rfl
    | some e => by_cases h : e.1 = a <;> simp [h, ih]

theorem walkWeight_append (g : DGraph n) (is js : List Nat) :
    walkWeight g (is ++ js) = (walkWeight g is).bind fun x => (walkWeight g js).map (x + ·) := by
  induction is with
  | nil => simp [walkWeight]
  | cons i is ih =>
    simp only [List.cons_append, walkWeight]
    cases g.edges[i]? with
    | none => rfl
    | some e =>
      obtain ⟨_, _, w⟩ := e
      cases w with
      | none => rfl
      | some w =>
        simp only [ih]
        cases walkWeight g is <;> cases walkWeight g js <;> simp [Nat.add_assoc]

theorem walkEnd_cons_some {g : DGraph n} {a b : Fin n} {i : Nat} {is : List Nat}
    (h : walkEnd g a (i :: is) = some b) :
    ∃ c w, (a, c, w) ∈ g.edges ∧ walkEnd g c is = some b := by
  simp only [walkEnd] at h
  cases he : g.edges[i]? with
  | none => simp [he] at h
  | some e =>
    obtain ⟨u, v, w⟩ := e
    simp only [he] at h
    by_cases hu : u = a
    · subst hu
      simp only [if_true] at h
      exact ⟨v, w, List.mem_of_getElem? he, h⟩
    · simp [hu] at h

/-- `DReach` is the existence of a walk as a list of edge positions. -/
theorem dreach_iff_walk (g : DGraph n) (a b : Fin n) (d : Nat) :
    DReach g a b d ↔ ∃ is : List Nat, is.length = d ∧ walkEnd g a is = some b := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], rfl, rfl⟩
    | @step u v d w _ he ih =>
      obtain ⟨is, hl, hend⟩ := ih
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
      refine ⟨is ++ [i], by simp [hl], ?_⟩
      rw [walkEnd_append, hend]
      simp [walkEnd, hi]
  · rintro ⟨is, rfl, h⟩
    induction is generalizing a with
    | nil => simp only [walkEnd, Option.some.injEq] at h; subst h; exact .nil
    | cons i is ih =>
      obtain ⟨c, w, he, hc⟩ := walkEnd_cons_some h
      exact DReach.cons he (ih c hc)

/-- Walks concatenate: the ends compose, the lengths add, and the weights add when both exist. -/
theorem walk_append (g : DGraph n) {a b c : Fin n} {is js : List Nat}
    (h₁ : walkEnd g a is = some b) (h₂ : walkEnd g b js = some c) :
    walkEnd g a (is ++ js) = some c ∧ (is ++ js).length = is.length + js.length ∧
      ∀ w₁ w₂, walkWeight g is = some w₁ → walkWeight g js = some w₂ →
        walkWeight g (is ++ js) = some (w₁ + w₂) := by
  refine ⟨by rw [walkEnd_append, h₁]; exact h₂, List.length_append .., ?_⟩
  intro w₁ w₂ hw₁ hw₂
  rw [walkWeight_append, hw₁, hw₂]; rfl

theorem DReach.trans_len {g : DGraph n} {a b c : Fin n} {d₁ d₂ : Nat}
    (h₁ : DReach g a b d₁) (h₂ : DReach g b c d₂) : DReach g a c (d₁ + d₂) :=
  DReach.append h₁ h₂

theorem loop_walks {g : DGraph n} {a : Fin n} {w : Option Nat} (h : (a, a, w) ∈ g.edges) :
    ∀ d, DReach g a a d
  | 0 => .nil
  | d + 1 => .step (loop_walks h d) h

/-! ## Counting walks -/

theorem countP_range_getElem? {α : Type} (l : List α) (p : α → Bool) :
    (List.range l.length).countP (fun i => match l[i]? with | some e => p e | none => false) =
      l.countP p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map, List.countP_cons]
    simp only [List.getElem?_cons_zero]
    rw [← ih]
    congr 1

/-- An optional vertex, counted by `k`. -/
def optCount (k : Fin n → Nat) : Option (Fin n) → Nat
  | none => 0
  | some c => k c

theorem sum_map_zero {α : Type} (l : List α) : (l.map fun _ => (0 : Nat)).sum = 0 := by
  induction l <;> simp_all

theorem sum_map_add {α : Type} (l : List α) (f h : α → Nat) :
    (l.map fun c => f c + h c).sum = (l.map f).sum + (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_indicator (c₀ : Fin n) (k : Fin n → Nat) :
    ((List.finRange n).map fun c => (if c₀ = c then 1 else 0) * k c).sum = k c₀ := by
  have hgen : ∀ l : List (Fin n),
      (l.map fun c => (if c₀ = c then 1 else 0) * k c).sum = l.count c₀ * k c₀ := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
      by_cases hx : c₀ = x
      · subst hx; simp [Nat.add_mul]; omega
      · have : (x == c₀) = false := by simp [Ne.symm hx]
        simp [hx, this]
  have hnd : (List.finRange n).Nodup := (pairwise_lt_finRange n).imp Fin.ne_of_lt
  rw [hgen, count_of_nodup hnd]
  simp [mem_finRange]

theorem sum_regroup {α : Type} (L : List α) (h : α → Option (Fin n)) (k : Fin n → Nat) :
    (L.map fun x => optCount k (h x)).sum =
      ((List.finRange n).map fun c => L.countP (fun x => h x == some c) * k c).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, List.countP_nil, Nat.zero_mul]; exact (sum_map_zero _).symm
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, Nat.add_mul]
    rw [sum_map_add, ← ih, Nat.add_comm]
    congr 1
    cases hx : h x with
    | none =>
      rw [show (fun c : Fin n => (if (none == some c) = true then 1 else 0) * k c) = fun _ => 0
        from funext fun c => by simp]
      exact (sum_map_zero _).symm
    | some c₀ =>
      rw [show (fun c : Fin n => (if (some c₀ == some c) = true then 1 else 0) * k c) =
        fun c => (if c₀ = c then 1 else 0) * k c from funext fun c => by simp]
      exact (sum_indicator c₀ k).symm

theorem countP_walkEnd_one (g : DGraph n) (c b : Fin n) :
    (List.range g.edges.length).countP (fun i => walkEnd g c [i] == some b) = edgeCount g c b := by
  rw [edgeCount, ← countP_range_getElem? g.edges]
  refine congrArg (fun p => (List.range g.edges.length).countP p) (funext fun i => ?_)
  simp only [walkEnd]
  cases g.edges[i]? with
  | none => rfl
  | some e =>
    obtain ⟨u, v, w⟩ := e
    by_cases hu : u = c <;> by_cases hv : v = b <;> simp [hu, hv]

theorem walkCount_zero (g : DGraph n) (a b : Fin n) :
    walkCount g a b 0 = if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [walkCount, allIdx, walkEnd, h]

/-- The recurrence of the walk counts, by the last edge. -/
theorem walkCount_succ (g : DGraph n) (a b : Fin n) (d : Nat) :
    walkCount g a b (d + 1) =
      ((List.finRange n).map fun c => walkCount g a c d * edgeCount g c b).sum := by
  simp only [walkCount, allIdx, List.countP_flatMap]
  rw [← sum_regroup]
  refine congrArg List.sum (List.map_congr_left fun js _ => ?_)
  simp only [Function.comp_apply, List.countP_map]
  cases hj : walkEnd g a js with
  | none =>
    simp only [optCount]
    rw [List.countP_eq_zero]
    intro i _
    simp [Function.comp_apply, walkEnd_append, hj]
  | some c =>
    simp only [optCount]
    rw [← countP_walkEnd_one]
    refine congrArg (fun p => (List.range g.edges.length).countP p) (funext fun i => ?_)
    simp [Function.comp_apply, walkEnd_append, hj]

/-- Walks of one edge are the edges, repeated edges counted separately. -/
theorem walkCount_one (g : DGraph n) (a b : Fin n) : walkCount g a b 1 = edgeCount g a b := by
  rw [walkCount_succ]
  simp only [walkCount_zero]
  exact sum_indicator a (edgeCount g · b)

end FiniteGraphs
