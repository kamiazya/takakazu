import FiniteGraphs.Undirected
import FiniteGraphs.PathLaw
import FiniteGraphs.Walk
import SemiringGraph.Graph

/-!
# Undirected adjacency, and the relations to certifying-bfs and semiring-graph (H7 to H9)

* H7 (second part; the first is `Spec`, `reachB_iff` is H3): `uadj_iff` (`uadj g a b` is true
  exactly when the unordered pair `{a, b}` is an edge, with some weight).
* H8: `forget` drops the weights and writes the endpoints as natural numbers, giving a
  `CertifyingBfs.Graph`. `forget_edgesIn` (its edges are within `n`: `SemiringGraph.EdgesIn`),
  `dreach_iff_path` (a walk of `d` edges here is a `CertifyingBfs.Path` there, and conversely),
  `reach_iff_reachable`.
* H9: `toW?` gives a `SemiringGraph.WGraph` when every edge has a weight. `toW?_edgesIn`,
  `wwalk_iff` (a `SemiringGraph.WWalk` of `k` edges and weight `c` is a walk here of `k` edges with
  weight `some c`), `boolAdj_forget` (the Boolean adjacency of semiring-graph is `adj`).

The graphs, walks and adjacencies of certifying-bfs and semiring-graph are used as they are
(Lake path dependencies), not restated. Depends on Lean core, certifying-bfs and semiring-graph.
-/

namespace FiniteGraphs

variable {n : Nat}

/-! ## H7: undirected adjacency -/

theorem eq_mk_iff (p : UPair n) (a b : Fin n) :
    ((p.val.1 = a ∧ p.val.2 = b) ∨ (p.val.1 = b ∧ p.val.2 = a)) ↔ p = UPair.mk a b := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hab : a ≤ b := h1 ▸ h2 ▸ p.2
      rw [UPair.mk_of_le hab]; exact Subtype.ext (Prod.ext h1 h2)
    · have hba : b ≤ a := h1 ▸ h2 ▸ p.2
      rw [UPair.mk_comm, UPair.mk_of_le hba]; exact Subtype.ext (Prod.ext h1 h2)
  · rintro rfl
    unfold UPair.mk
    by_cases h : a ≤ b <;> simp [h]

theorem uadj_iff (g : UGraph n) (a b : Fin n) :
    uadj g a b = true ↔ ∃ w, (UPair.mk a b, w) ∈ g.edges := by
  unfold uadj
  rw [adj_iff]
  refine exists_congr fun w => ?_
  rw [mem_orient]
  constructor
  · rintro ⟨p, hp, h⟩; rw [(eq_mk_iff p a b).mp h] at hp; exact hp
  · intro h; exact ⟨_, h, (eq_mk_iff _ a b).mpr rfl⟩

/-! ## H8: certifying-bfs -/

/-- The unweighted graph of certifying-bfs: endpoints as natural numbers, weights dropped. -/
def forget (G : DGraph n) : CertifyingBfs.Graph := ⟨n, G.edges.map fun e => (e.1.val, e.2.1.val)⟩

theorem forget_edgesIn (G : DGraph n) : SemiringGraph.EdgesIn (forget G) := by
  intro e he
  simp only [forget, List.mem_map] at he
  obtain ⟨e', _, rfl⟩ := he
  exact ⟨e'.1.isLt, e'.2.1.isLt⟩

theorem mem_forget (G : DGraph n) (u v : Nat) :
    (u, v) ∈ (forget G).edges ↔ ∃ e ∈ G.edges, e.1.val = u ∧ e.2.1.val = v := by
  simp only [forget, List.mem_map, Prod.mk.injEq]

theorem dreach_iff_path (G : DGraph n) (a b : Fin n) (d : Nat) :
    DReach G a b d ↔ CertifyingBfs.Path (forget G) a.val b.val d := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | step _ he ih => exact .step ih ((mem_forget G _ _).mpr ⟨_, he, rfl, rfl⟩)
  · intro h
    have key : ∀ v d, CertifyingBfs.Path (forget G) a.val v d → ∀ hv : v < n, DReach G a ⟨v, hv⟩ d := by
      intro v d h
      induction h with
      | nil => intro _; exact .nil
      | step _ he ih =>
        intro hv
        obtain ⟨⟨u', v', w⟩, he', hu, hv'⟩ := (mem_forget G _ _).mp he
        subst hu; subst hv'
        exact .step (ih u'.isLt) he'
    exact key b.val d h b.isLt

theorem reach_iff_reachable (G : DGraph n) (a b : Fin n) :
    (∃ d, DReach G a b d) ↔ CertifyingBfs.Reachable (forget G) a.val b.val :=
  exists_congr fun d => dreach_iff_path G a b d

/-! ## H9: semiring-graph -/

/-- The weighted edges, `none` if an edge has no weight. -/
def wEdges : List (Edge n) → Option (List (Nat × Nat × Nat))
  | [] => some []
  | (a, b, some w) :: es => (wEdges es).map ((a.val, b.val, w) :: ·)
  | (_, _, none) :: _ => none

/-- The weighted graph of semiring-graph, when every edge has a weight. -/
def toW? (G : DGraph n) : Option SemiringGraph.WGraph := (wEdges G.edges).map fun es => ⟨n, es⟩

theorem mem_wEdges {l : List (Edge n)} {es : List (Nat × Nat × Nat)} (h : wEdges l = some es)
    (x : Nat × Nat × Nat) : x ∈ es ↔ ∃ a b w, (a, b, some w) ∈ l ∧ x = (a.val, b.val, w) := by
  induction l generalizing es with
  | nil => simp only [wEdges, Option.some.injEq] at h; subst h; simp
  | cons e l ih =>
    obtain ⟨a, b, w⟩ := e
    cases w with
    | none => simp [wEdges] at h
    | some w =>
      simp only [wEdges] at h
      cases hl : wEdges l with
      | none => simp [hl] at h
      | some es' =>
        simp only [hl, Option.map, Option.some.injEq] at h
        subst h
        rw [List.mem_cons, ih hl]
        constructor
        · rintro (rfl | ⟨a', b', w', hm, rfl⟩)
          · exact ⟨a, b, w, List.mem_cons_self .., rfl⟩
          · exact ⟨a', b', w', List.mem_cons_of_mem _ hm, rfl⟩
        · rintro ⟨a', b', w', hm, rfl⟩
          rcases List.mem_cons.mp hm with h | h
          · simp only [Prod.mk.injEq, Option.some.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inl rfl
          · exact Or.inr ⟨a', b', w', h, rfl⟩

theorem toW?_edgesIn {G : DGraph n} {W : SemiringGraph.WGraph} (h : toW? G = some W) :
    W.EdgesIn := by
  unfold toW? at h
  cases hw : wEdges G.edges with
  | none => simp [hw] at h
  | some es =>
    simp only [hw, Option.map, Option.some.injEq] at h
    subst h
    intro x hx
    obtain ⟨a, b, w, _, rfl⟩ := (mem_wEdges hw x).mp hx
    exact ⟨a.isLt, b.isLt⟩

theorem WWalk.cons {W : SemiringGraph.WGraph} {s u v k w c : Nat} (he : (s, u, c) ∈ W.edges)
    (h : SemiringGraph.WWalk W u v k w) : SemiringGraph.WWalk W s v (k + 1) (c + w) := by
  induction h with
  | nil => simpa using SemiringGraph.WWalk.step SemiringGraph.WWalk.nil he
  | step _ he' ih => rw [← Nat.add_assoc]; exact .step ih he'

theorem walk_cons_weight {G : DGraph n} {a b : Fin n} {i : Nat} {is : List Nat} {c : Nat}
    (h₁ : walkEnd G a (i :: is) = some b) (h₂ : walkWeight G (i :: is) = some c) :
    ∃ v w c', G.edges[i]? = some (a, v, some w) ∧ walkEnd G v is = some b ∧
      walkWeight G is = some c' ∧ c = w + c' := by
  simp only [walkEnd, walkWeight] at h₁ h₂
  cases he : G.edges[i]? with
  | none => simp [he] at h₁
  | some e =>
    obtain ⟨u, v, w⟩ := e
    simp only [he] at h₁ h₂
    by_cases hu : u = a
    · subst hu
      simp only [if_true] at h₁
      cases w with
      | none => simp at h₂
      | some w =>
        simp only at h₂
        cases hw : walkWeight G is with
        | none => simp [hw] at h₂
        | some c' =>
          simp only [hw, Option.map, Option.some.injEq] at h₂
          exact ⟨v, w, c', rfl, h₁, rfl, h₂.symm⟩
    · simp [hu] at h₁

theorem wwalk_iff {G : DGraph n} {W : SemiringGraph.WGraph} (hW : toW? G = some W)
    (a b : Fin n) (k c : Nat) :
    SemiringGraph.WWalk W a.val b.val k c ↔
      ∃ is : List Nat, is.length = k ∧ walkEnd G a is = some b ∧ walkWeight G is = some c := by
  unfold toW? at hW
  cases hw : wEdges G.edges with
  | none => simp [hw] at hW
  | some es =>
  simp only [hw, Option.map, Option.some.injEq] at hW
  subst hW
  constructor
  · intro h
    have key : ∀ v k c, SemiringGraph.WWalk ⟨n, es⟩ a.val v k c → ∃ hv : v < n, ∃ is : List Nat,
        is.length = k ∧ walkEnd G a is = some ⟨v, hv⟩ ∧ walkWeight G is = some c := by
      intro v k c h
      induction h with
      | nil => exact ⟨a.isLt, [], rfl, rfl, rfl⟩
      | @step u v k w c' _ he ih =>
        obtain ⟨hu, is, hl, hend, hwt⟩ := ih
        obtain ⟨a', b', w', hm, hx⟩ := (mem_wEdges hw _).mp he
        simp only [Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
        refine ⟨b'.isLt, is ++ [i], by simp [hl], ?_, ?_⟩
        · rw [walkEnd_append, hend]
          have : (⟨a'.val, hu⟩ : Fin n) = a' := rfl
          simp [walkEnd, hi, this]
        · rw [walkWeight_append, hwt]
          simp [walkWeight, hi]
    obtain ⟨_, is, hl, hend, hwt⟩ := key _ _ _ h
    exact ⟨is, hl, hend, hwt⟩
  · rintro ⟨is, rfl, hend, hwt⟩
    induction is generalizing a c with
    | nil =>
      simp only [walkEnd, Option.some.injEq] at hend
      simp only [walkWeight, Option.some.injEq] at hwt
      subst hend; subst hwt; exact .nil
    | cons i is ih =>
      obtain ⟨v, w, c', hi, hend', hwt', rfl⟩ := walk_cons_weight hend hwt
      have hm : (a.val, v.val, w) ∈ es :=
        (mem_wEdges hw _).mpr ⟨a, v, w, List.mem_of_getElem? hi, rfl⟩
      rw [List.length_cons]
      exact WWalk.cons hm (ih v c' hend' hwt')

theorem boolAdj_forget (G : DGraph n) (a b : Fin n) :
    SemiringGraph.boolAdj (forget G) a.val b.val = adj G a b := by
  apply Bool.eq_iff_iff.mpr
  rw [SemiringGraph.boolAdj, decide_eq_true_iff, mem_forget, adj_iff]
  constructor
  · rintro ⟨⟨u, v, w⟩, he, hu, hv⟩
    have hu' : u = a := Fin.ext hu
    have hv' : v = b := Fin.ext hv
    subst hu'; subst hv'; exact ⟨w, he⟩
  · rintro ⟨w, he⟩
    exact ⟨_, he, rfl, rfl⟩

end FiniteGraphs
