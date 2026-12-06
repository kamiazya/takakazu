import FiniteGraphs.Simple

/-!
# Undirected graphs as symmetric directed ones (H5)

`orient g` is symmetric as a multiset, so `uadj` is symmetric for every undirected multigraph (not
only the simple ones of H2). Conversely, a directed graph read as undirected is accepted by
`ofSymmetric?` only when it is symmetric as a multiset (`symmetricB`); then each edge `(a, b, w)`
with `a < b` gives the undirected edge `{a, b}` (its reverse is dropped), and each loop is read
once. `orient` of the result is the directed graph again, up to the order of the edges.

* H5: `orient_symmetric`, `symmetricB_orient`, `uadj_comm`, `ofSymmetric?_isSome`,
  `ofSymmetric?_orient`.

Depends on Lean core only.
-/

namespace FiniteGraphs

variable {n : Nat}

theorem count_toEdges_rev (e : UPair n × Option Nat) (x : Edge n) :
    (toEdges e).count x = (toEdges e).count x.rev := by
  obtain ⟨p, w⟩ := e
  obtain ⟨a, b, y⟩ := x
  unfold toEdges Edge.rev
  by_cases hl : p.val.1 = p.val.2
  · obtain ⟨⟨c, c'⟩, hp⟩ := p
    simp only at hl
    subst hl
    simp only [if_true, List.count_singleton, beq_iff_eq, Prod.mk.injEq]
    have : (c = a ∧ c = b ∧ w = y) ↔ (c = b ∧ c = a ∧ w = y) :=
      ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
    simp only [this]
  · simp only [hl, if_false, List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq]
    by_cases h1 : p.val.1 = a <;> by_cases h2 : p.val.2 = b <;> by_cases h3 : p.val.1 = b <;>
      by_cases h4 : p.val.2 = a <;> by_cases h5 : w = y <;> simp_all <;> omega

theorem orient_symmetric (g : UGraph n) : g.orient.Symmetric := by
  intro x
  simp only [UGraph.orient, List.count_flatMap]
  exact congrArg List.sum (List.map_congr_left fun e _ => count_toEdges_rev e x)

theorem symmetricB_orient (g : UGraph n) : g.orient.symmetricB = true :=
  (DGraph.symmetricB_iff _).mpr (orient_symmetric g)

theorem uadj_comm (g : UGraph n) (a b : Fin n) : uadj g a b = uadj g b a := by
  have key : ∀ x y, uadj g x y = true → uadj g y x = true := by
    intro x y h
    obtain ⟨w, hw⟩ := (adj_iff _ x y).mp h
    exact (adj_iff _ y x).mpr ⟨w, orient_rev hw⟩
  cases h : uadj g a b <;> cases h' : uadj g b a <;> simp_all [key]

/-! ## Reading a symmetric directed graph as undirected -/

/-- The undirected edge of a directed edge `(a, b, w)` with `a ≤ b`; nothing for `a > b`. -/
def halfEdge (e : Edge n) : Option (UPair n × Option Nat) :=
  if e.1 ≤ e.2.1 then some (UPair.mk e.1 e.2.1, e.2.2) else none

def fromDirected (h : DGraph n) : UGraph n := ⟨h.edges.filterMap halfEdge⟩

/-- A directed graph read as undirected, when it is symmetric as a multiset. -/
def ofSymmetric? (h : DGraph n) : Option (UGraph n) :=
  if h.symmetricB then some (fromDirected h) else none

/-- The directed edges that one directed edge contributes to `orient (fromDirected h)`. -/
def halfBlock (e : Edge n) : List (Edge n) :=
  match halfEdge e with
  | some u => toEdges u
  | none => []

theorem orient_fromDirected (h : DGraph n) :
    (fromDirected h).orient.edges = h.edges.flatMap halfBlock := by
  simp only [fromDirected, UGraph.orient]
  induction h.edges with
  | nil => rfl
  | cons e l ih =>
    simp only [List.filterMap_cons, List.flatMap_cons, halfBlock]
    cases halfEdge e <;> simp [ih]

theorem halfBlock_of_le {u v : Fin n} (y : Option Nat) (huv : u ≤ v) :
    halfBlock (u, v, y) = if u = v then [(u, v, y)] else [(u, v, y), (v, u, y)] := by
  simp only [halfBlock, halfEdge, if_pos huv, UPair.mk_of_le huv, toEdges]

theorem halfBlock_of_not_le {u v : Fin n} (y : Option Nat) (huv : ¬ u ≤ v) : halfBlock (u, v, y) = [] := by
  simp only [halfBlock, halfEdge, if_neg huv]

/-- For `a ≤ b`, the edge `(a, b, w)` comes from the directed edge `(a, b, w)` only. -/
theorem count_halfBlock_le {a b : Fin n} (w : Option Nat) (hab : a ≤ b) (e : Edge n) :
    (halfBlock e).count (a, b, w) = if e = (a, b, w) then 1 else 0 := by
  obtain ⟨u, v, y⟩ := e
  by_cases huv : u ≤ v
  · rw [halfBlock_of_le y huv]
    by_cases hl : u = v
    · subst hl; simp [List.count_singleton]
    · have h2 : (v, u, y) ≠ (a, b, w) := by
        intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact hl (Fin.le_antisymm huv hab)
      simp only [hl, if_false, List.count_cons, List.count_nil, beq_iff_eq, h2]
      by_cases h1 : (u, v, y) = (a, b, w) <;> simp [h1]
  · have h1 : (u, v, y) ≠ (a, b, w) := by
      intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact huv hab
    rw [halfBlock_of_not_le y huv]; simp [h1]

/-- For `b < a`, the edge `(a, b, w)` comes from the directed edge `(b, a, w)` only. -/
theorem count_halfBlock_gt {a b : Fin n} (w : Option Nat) (hab : b < a) (e : Edge n) :
    (halfBlock e).count (a, b, w) = if e = (b, a, w) then 1 else 0 := by
  obtain ⟨u, v, y⟩ := e
  have hne : ∀ c : Fin n, ¬ (a = c ∧ b = c) := by
    rintro c ⟨rfl, rfl⟩; exact Fin.lt_irrefl _ hab
  by_cases huv : u ≤ v
  · rw [halfBlock_of_le y huv]
    have h1 : (u, v, y) ≠ (a, b, w) := by
      intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact Fin.not_lt.mpr huv hab
    by_cases hl : u = v
    · subst hl
      have h2 : (u, u, y) ≠ (b, a, w) := by
        intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, h', rfl⟩ := h
        exact Fin.lt_irrefl _ (h' ▸ hab)
      simp [List.count_singleton, h1, h2]
    · have h2 : ((v, u, y) = (a, b, w)) ↔ ((u, v, y) = (b, a, w)) := by
        simp only [Prod.mk.injEq]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
      simp only [hl, if_false, List.count_cons, List.count_nil, beq_iff_eq, h1, h2]
      by_cases h3 : (u, v, y) = (b, a, w) <;> simp [h3]
  · have h2 : (u, v, y) ≠ (b, a, w) := by
      intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact huv (Fin.le_of_lt hab)
    rw [halfBlock_of_not_le y huv]; simp [h2]

/-- `List.perm_iff_count` for the `BEq` instance of the type (here that of products), not the one
of `DecidableEq`. -/
theorem perm_iff_count' {α : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List α} :
    l₁.Perm l₂ ↔ ∀ a, l₁.count a = l₂.count a := by
  classical
  have e : ∀ (a : α) (l : List α), @List.count α instBEqOfDecidableEq a l = l.count a := by
    intro a l
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [@List.count_cons _ instBEqOfDecidableEq, List.count_cons, ih]
      by_cases h : b = a
      · subst h; simp
      · have h1 : (b == a) = false := beq_false_of_ne h
        have h2 : @BEq.beq α instBEqOfDecidableEq b a = false := by simp [h]
        rw [h1, h2]
  rw [List.perm_iff_count]
  simp only [e]

theorem count_eq_sum {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (l : List α) (x : α) :
    l.count x = (l.map fun e => if e = x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.count_cons, ih, List.map_cons, List.sum_cons]
    by_cases h : e = x <;> simp [h]; omega

theorem ofSymmetric?_isSome (h : DGraph n) : (ofSymmetric? h).isSome = h.symmetricB := by
  unfold ofSymmetric?
  cases h.symmetricB <;> rfl

theorem ofSymmetric?_orient {h : DGraph n} {u : UGraph n} (hu : ofSymmetric? h = some u) :
    u.orient.Equiv h := by
  unfold ofSymmetric? at hu
  by_cases hs : h.symmetricB = true
  · simp only [hs, if_true, Option.some.injEq] at hu
    subst hu
    have hsym := (DGraph.symmetricB_iff h).mp hs
    unfold DGraph.Equiv
    rw [orient_fromDirected, perm_iff_count']
    rintro ⟨a, b, w⟩
    rw [List.count_flatMap, Function.comp_def]
    by_cases hab : a ≤ b
    · rw [List.map_congr_left fun e _ => count_halfBlock_le w hab e, ← count_eq_sum]
    · have hba : b < a := by rw [Fin.le_def] at hab; rw [Fin.lt_def]; omega
      rw [List.map_congr_left fun e _ => count_halfBlock_gt w hba e, ← count_eq_sum]
      exact (hsym (a, b, w)).symm
  · simp [hs] at hu

end FiniteGraphs
