import FiniteGraphs.Spec

/-!
# Undirected graphs and the simple-graph fragment (H2)

An unordered pair (`UPair n`) is a pair `(a, b)` of `Fin n` with `a ≤ b`; `UPair.mk a b` builds it
from either order (`UPair.mk_comm`). An undirected multigraph (`UGraph n`) has a list of unordered
pairs with optional weights; a pair `(a, a)` is a loop. `UGraph.orient g` is the directed
multigraph with both directions of each non-loop edge and one directed loop per loop edge;
`uadj` and `UReach` (undirected walks) are those of `orient g`.

`UGraph.IsSimple g`: no loop, no repeated pair, no weight (decided by `isSimpleB`). `SGraph n` is a
simple undirected graph. `ofTable t h` builds one from an adjacency table that `tableOkB` accepts
(symmetric and irreflexive).

* H2: `SGraph.uadj_symm`, `SGraph.uadj_irrefl`, `uadj_ofTable`, `ofTable_uadj` (the table and the
  graph round-trip, the graph up to `Equiv`), `UReach.append`, `UReach.reverse`, `UReach.refl`,
  `UReach.symm`, `UReach.trans`, `UReach.one_iff`;
* H1 (for these predicates): `isSimpleB_iff`, `tableOkB_iff`.

Helpers on directed walks used later: `DReach.cons`, `DReach.append`. Depends on Lean core only.
-/

namespace FiniteGraphs

variable {n : Nat}

/-! ## Directed walks: prepending and concatenation -/

theorem DReach.cons {g : DGraph n} {a u b : Fin n} {d : Nat} {w : Option Nat}
    (he : (a, u, w) ∈ g.edges) (h : DReach g u b d) : DReach g a b (d + 1) := by
  induction h with
  | nil => exact .step .nil he
  | step _ h' ih => exact .step ih h'

theorem DReach.append {g : DGraph n} {a b c : Fin n} {d₁ d₂ : Nat}
    (h₁ : DReach g a b d₁) (h₂ : DReach g b c d₂) : DReach g a c (d₁ + d₂) := by
  induction h₂ with
  | nil => exact h₁
  | step _ h' ih => exact .step ih h'

/-! ## Lists without repetition -/

theorem count_of_nodup {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) (x : α) :
    l.count x = if x ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.count_cons, ih h.2]
    by_cases hx : x = a
    · subst hx; simp [h.1]
    · have : (a == x) = false := by simp [Ne.symm hx]
      simp [hx, this]

theorem perm_of_nodup {α : Type} [DecidableEq α] {l₁ l₂ : List α} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.Perm l₂ := by
  rw [List.perm_iff_count]
  intro x
  rw [count_of_nodup h₁, count_of_nodup h₂]
  by_cases hx : x ∈ l₁
  · simp [hx, (h x).mp hx]
  · simp [hx, mt (h x).mpr hx]

theorem nodup_of_map {α β : Type} (f : α → β) {l : List α} (h : (l.map f).Nodup) : l.Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map] at h
  exact h.imp fun hne heq => hne (congrArg f heq)

theorem pairwise_lt_finRange (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  induction n with
  | zero => simp [List.finRange]
  | succ n ih =>
    rw [List.finRange_succ, List.pairwise_cons, List.pairwise_map]
    refine ⟨fun x hx => ?_, ih.imp fun h => Fin.succ_lt_succ_iff.mpr h⟩
    simp only [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact Fin.succ_pos y

/-! ## Unordered pairs -/

/-- An unordered pair of vertices, stored with its smaller end first. -/
abbrev UPair (n : Nat) := {p : Fin n × Fin n // p.1 ≤ p.2}

/-- The unordered pair of `a` and `b`, in either order. -/
def UPair.mk (a b : Fin n) : UPair n :=
  if h : a ≤ b then ⟨(a, b), h⟩ else ⟨(b, a), show b ≤ a by rw [Fin.le_def] at h ⊢; omega⟩

/-- A loop: both ends equal. -/
def UPair.IsLoop (p : UPair n) : Prop := p.val.1 = p.val.2

theorem UPair.mk_comm (a b : Fin n) : UPair.mk a b = UPair.mk b a := by
  unfold UPair.mk
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;> simp only [h1, h2, dite_true, dite_false]
  · have := Fin.le_antisymm h1 h2; subst this; rfl
  · rw [Fin.le_def] at h1 h2; omega

theorem UPair.mk_of_le {a b : Fin n} (h : a ≤ b) : UPair.mk a b = ⟨(a, b), h⟩ := by
  simp [UPair.mk, h]

theorem UPair.mk_val (p : UPair n) : UPair.mk p.val.1 p.val.2 = p := UPair.mk_of_le p.2

/-- Every unordered pair, once. -/
def allPairs (n : Nat) : List (UPair n) :=
  (List.finRange n).flatMap fun a =>
    (List.finRange n).filterMap fun b => if h : a ≤ b then some ⟨(a, b), h⟩ else none

theorem mem_allPairs (p : UPair n) : p ∈ allPairs n := by
  simp only [allPairs, List.mem_flatMap, List.mem_filterMap]
  exact ⟨p.val.1, mem_finRange _, p.val.2, mem_finRange _, by simp [p.2]⟩

theorem nodup_allPairs (n : Nat) : (allPairs n).Nodup := by
  unfold List.Nodup allPairs
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [List.pairwise_filterMap]
    refine (pairwise_lt_finRange n).imp fun {b b'} hb => ?_
    intro x hx y hy hxy
    split at hx <;> split at hy <;> simp at hx hy
    subst hx; subst hy
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at hxy
    exact Fin.ne_of_lt hb hxy.2
  · refine (pairwise_lt_finRange n).imp fun {a a'} ha => ?_
    intro x hx y hy hxy
    simp only [List.mem_filterMap] at hx hy
    obtain ⟨b, _, hb⟩ := hx
    obtain ⟨b', _, hb'⟩ := hy
    split at hb <;> split at hb' <;> simp at hb hb'
    subst hb; subst hb'
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at hxy
    exact Fin.ne_of_lt ha hxy.1

/-! ## Undirected multigraphs -/

/-- An undirected multigraph: unordered pairs with optional weights. -/
structure UGraph (n : Nat) where
  edges : List (UPair n × Option Nat)
  deriving DecidableEq

/-- Two undirected graphs are equivalent when their edge lists are permutations of each other. -/
def UGraph.Equiv (g h : UGraph n) : Prop := g.edges.Perm h.edges

/-- The directed edges of one undirected edge: one for a loop, both directions otherwise. -/
def toEdges (e : UPair n × Option Nat) : List (Edge n) :=
  if e.1.val.1 = e.1.val.2 then [(e.1.val.1, e.1.val.2, e.2)]
  else [(e.1.val.1, e.1.val.2, e.2), (e.1.val.2, e.1.val.1, e.2)]

def UGraph.orient (g : UGraph n) : DGraph n := ⟨g.edges.flatMap toEdges⟩

def uadj (g : UGraph n) (a b : Fin n) : Bool := adj g.orient a b

/-- An undirected walk of `d` edges from `a` to `b`. -/
def UReach (g : UGraph n) (a b : Fin n) (d : Nat) : Prop := DReach g.orient a b d

theorem mem_toEdges (p : UPair n) (w : Option Nat) (a b : Fin n) (x : Option Nat) :
    (a, b, x) ∈ toEdges (p, w) ↔ x = w ∧ ((p.val.1 = a ∧ p.val.2 = b) ∨ (p.val.1 = b ∧ p.val.2 = a)) := by
  unfold toEdges
  by_cases hl : p.val.1 = p.val.2
  · simp only [hl, if_true, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; simp
    · rintro ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> simp
  · simp only [hl, if_false, List.mem_cons, Prod.mk.injEq, List.mem_singleton, List.not_mem_nil,
      or_false]
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp
    · rintro ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> simp

theorem mem_orient (g : UGraph n) (a b : Fin n) (w : Option Nat) :
    (a, b, w) ∈ g.orient.edges ↔
      ∃ p, (p, w) ∈ g.edges ∧ ((p.val.1 = a ∧ p.val.2 = b) ∨ (p.val.1 = b ∧ p.val.2 = a)) := by
  simp only [UGraph.orient, List.mem_flatMap]
  constructor
  · rintro ⟨⟨p, x⟩, hp, he⟩
    obtain ⟨rfl, h⟩ := (mem_toEdges p x a b w).mp he
    exact ⟨p, hp, h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨(p, w), hp, (mem_toEdges p w a b w).mpr ⟨rfl, h⟩⟩

theorem orient_rev {g : UGraph n} {a b : Fin n} {w : Option Nat}
    (h : (a, b, w) ∈ g.orient.edges) : (b, a, w) ∈ g.orient.edges := by
  obtain ⟨p, hp, hab⟩ := (mem_orient g a b w).mp h
  exact (mem_orient g b a w).mpr ⟨p, hp, hab.symm⟩

/-! ## Simple graphs -/

/-- No loop, no repeated pair, no weight. -/
def UGraph.IsSimple (g : UGraph n) : Prop :=
  (∀ e ∈ g.edges, e.1.val.1 ≠ e.1.val.2) ∧ (g.edges.map (·.1)).Nodup ∧ ∀ e ∈ g.edges, e.2 = none

def UGraph.isSimpleB (g : UGraph n) : Bool :=
  (g.edges.all fun e => e.1.val.1 != e.1.val.2 && e.2.isNone) && decide (g.edges.map (·.1)).Nodup

theorem UGraph.isSimpleB_iff (g : UGraph n) : g.isSimpleB = true ↔ g.IsSimple := by
  simp only [isSimpleB, IsSimple, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hn⟩; exact ⟨fun e he => (h e he).1, hn, fun e he => (h e he).2⟩
  · rintro ⟨h1, hn, h2⟩; exact ⟨fun e he => ⟨h1 e he, h2 e he⟩, hn⟩

instance (g : UGraph n) : Decidable g.IsSimple := decidable_of_iff _ g.isSimpleB_iff

/-- A simple undirected graph. -/
abbrev SGraph (n : Nat) := {g : UGraph n // g.IsSimple}

/-- The table of a simple graph: symmetric and irreflexive. -/
def TableOk (t : Fin n → Fin n → Bool) : Prop := (∀ a b, t a b = t b a) ∧ ∀ a, t a a = false

def tableOkB (t : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun a => !(t a a) && (List.finRange n).all fun b => t a b == t b a

theorem tableOkB_iff (t : Fin n → Fin n → Bool) : tableOkB t = true ↔ TableOk t := by
  simp only [tableOkB, TableOk, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq]
  constructor
  · intro h
    exact ⟨fun a b => (h a (mem_finRange a)).2 b (mem_finRange b),
      fun a => (h a (mem_finRange a)).1⟩
  · rintro ⟨hs, hi⟩ a _
    exact ⟨hi a, fun b _ => hs a b⟩

/-- The edges of a table: each pair `a < b` with `t a b`, without weight. -/
def tableEdges (t : Fin n → Fin n → Bool) : List (UPair n × Option Nat) :=
  ((allPairs n).filter fun p => decide (p.val.1 < p.val.2) && t p.val.1 p.val.2).map (·, none)

theorem mem_tableEdges (t : Fin n → Fin n → Bool) (p : UPair n) (w : Option Nat) :
    (p, w) ∈ tableEdges t ↔ w = none ∧ p.val.1 < p.val.2 ∧ t p.val.1 p.val.2 = true := by
  simp only [tableEdges, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨q, ⟨_, h1, h2⟩, rfl, rfl⟩; exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨p, ⟨mem_allPairs p, h1, h2⟩, rfl, rfl⟩

theorem tableEdges_simple (t : Fin n → Fin n → Bool) : (UGraph.mk (tableEdges t)).IsSimple := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, w⟩ he
    exact Fin.ne_of_lt ((mem_tableEdges t p w).mp he).2.1
  · simp only [tableEdges, List.map_map]
    have : ((·.1) ∘ fun p : UPair n => (p, (none : Option Nat))) = id := rfl
    rw [this, List.map_id]
    exact (nodup_allPairs n).sublist List.filter_sublist
  · rintro ⟨p, w⟩ he
    exact ((mem_tableEdges t p w).mp he).1

/-- The simple graph of a table (`tableOkB` makes it the graph of exactly that table). -/
def ofTable (t : Fin n → Fin n → Bool) (_h : tableOkB t = true) : SGraph n :=
  ⟨⟨tableEdges t⟩, tableEdges_simple t⟩

/-- The table of a graph that `tableOkB` accepts, or `none`. -/
def ofTable? (t : Fin n → Fin n → Bool) : Option (SGraph n) :=
  if h : tableOkB t = true then some (ofTable t h) else none

/-! ## H2: laws of the simple fragment -/

theorem SGraph.uadj_symm (s : SGraph n) (a b : Fin n) : uadj s.1 a b = uadj s.1 b a := by
  have key : ∀ x y, uadj s.1 x y = true → uadj s.1 y x = true := by
    intro x y h
    obtain ⟨w, hw⟩ := (adj_iff _ x y).mp h
    exact (adj_iff _ y x).mpr ⟨w, orient_rev hw⟩
  cases h : uadj s.1 a b <;> cases h' : uadj s.1 b a <;> simp_all [key]

theorem SGraph.uadj_irrefl (s : SGraph n) (a : Fin n) : uadj s.1 a a = false := by
  cases h : uadj s.1 a a
  · rfl
  · obtain ⟨w, hw⟩ := (adj_iff _ a a).mp h
    obtain ⟨p, hp, hab⟩ := (mem_orient s.1 a a w).mp hw
    have := s.2.1 _ hp
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2.symm) this

theorem uadj_tableEdges (t : Fin n → Fin n → Bool) (ht : TableOk t) (a b : Fin n) :
    uadj ⟨tableEdges t⟩ a b = t a b := by
  cases h : t a b
  · cases hu : uadj ⟨tableEdges t⟩ a b
    · rfl
    · obtain ⟨w, hw⟩ := (adj_iff _ a b).mp hu
      obtain ⟨p, hp, hab⟩ := (mem_orient _ a b w).mp hw
      obtain ⟨-, -, htp⟩ := (mem_tableEdges t p w).mp hp
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, h] at htp; exact absurd htp (by simp)
      · rw [h1, h2, ht.1, h] at htp; exact absurd htp (by simp)
  · apply (adj_iff _ a b).mpr
    refine ⟨none, (mem_orient _ a b none).mpr ?_⟩
    have hne : a ≠ b := by intro hab; subst hab; rw [ht.2] at h; exact absurd h (by simp)
    by_cases hlt : a < b
    · exact ⟨UPair.mk a b, (mem_tableEdges t _ none).mpr ⟨rfl, by simp [UPair.mk_of_le
        (Fin.le_of_lt hlt), hlt, h]⟩, Or.inl (by simp [UPair.mk_of_le (Fin.le_of_lt hlt)])⟩
    · have hba : b < a := by rw [Fin.lt_def] at hlt ⊢; have := Fin.val_ne_of_ne hne; omega
      refine ⟨UPair.mk b a, (mem_tableEdges t _ none).mpr ⟨rfl, ?_⟩, Or.inr ?_⟩
      · simp [UPair.mk_of_le (Fin.le_of_lt hba), hba, ht.1 b a, h]
      · simp [UPair.mk_of_le (Fin.le_of_lt hba)]

/-- The table round-trips through the graph. -/
theorem uadj_ofTable (t : Fin n → Fin n → Bool) (h : tableOkB t = true) (a b : Fin n) :
    uadj (ofTable t h).1 a b = t a b :=
  uadj_tableEdges t ((tableOkB_iff t).mp h) a b

theorem SGraph.tableOk (s : SGraph n) : tableOkB (uadj s.1) = true :=
  (tableOkB_iff _).mpr ⟨s.uadj_symm, s.uadj_irrefl⟩

/-- The graph round-trips through its table, up to the order of the edges. -/
theorem ofTable_uadj (s : SGraph n) : (ofTable (uadj s.1) s.tableOk).1.Equiv s.1 := by
  apply perm_of_nodup
  · exact nodup_of_map _ (ofTable (uadj s.1) s.tableOk).2.2.1
  · exact nodup_of_map _ s.2.2.1
  rintro ⟨p, w⟩
  show (p, w) ∈ tableEdges (uadj s.1) ↔ (p, w) ∈ s.1.edges
  rw [mem_tableEdges]
  constructor
  · rintro ⟨rfl, hlt, hu⟩
    obtain ⟨w', hw'⟩ := (adj_iff _ _ _).mp hu
    obtain ⟨q, hq, hpq⟩ := (mem_orient s.1 _ _ w').mp hw'
    have hqw : w' = none := s.2.2.2 _ hq
    subst hqw
    have : q = p := by
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext h1 h2)
      · have := q.2; rw [h1, h2] at this
        exact absurd hlt (Fin.not_lt.mpr this)
    subst this; exact hq
  · intro hp
    have hw : w = none := s.2.2.2 _ hp
    subst hw
    have hne : p.val.1 ≠ p.val.2 := s.2.1 _ hp
    have hlt : p.val.1 < p.val.2 := by
      have := p.2; have := Fin.val_ne_of_ne hne; rw [Fin.le_def] at *; rw [Fin.lt_def]; omega
    refine ⟨rfl, hlt, (adj_iff _ _ _).mpr ⟨none, ?_⟩⟩
    exact (mem_orient s.1 _ _ none).mpr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩

theorem UReach.append {g : UGraph n} {a b c : Fin n} {d₁ d₂ : Nat}
    (h₁ : UReach g a b d₁) (h₂ : UReach g b c d₂) : UReach g a c (d₁ + d₂) :=
  DReach.append h₁ h₂

theorem UReach.reverse {g : UGraph n} {a b : Fin n} {d : Nat} (h : UReach g a b d) :
    UReach g b a d := by
  unfold UReach at *
  induction h with
  | nil => exact .nil
  | step _ he ih => exact DReach.cons (orient_rev he) ih

theorem UReach.refl (g : UGraph n) (a : Fin n) : ∃ d, UReach g a a d := ⟨0, .nil⟩

theorem UReach.symm {g : UGraph n} {a b : Fin n} : (∃ d, UReach g a b d) → ∃ d, UReach g b a d
  | ⟨d, h⟩ => ⟨d, h.reverse⟩

theorem UReach.trans {g : UGraph n} {a b c : Fin n} :
    (∃ d, UReach g a b d) → (∃ d, UReach g b c d) → ∃ d, UReach g a c d
  | ⟨d₁, h₁⟩, ⟨d₂, h₂⟩ => ⟨d₁ + d₂, h₁.append h₂⟩

theorem UReach.one_iff (g : UGraph n) (a b : Fin n) : UReach g a b 1 ↔ uadj g a b = true := by
  unfold UReach uadj
  rw [adj_iff]
  constructor
  · intro h
    cases h with
    | step h0 he => cases h0; exact ⟨_, he⟩
  · rintro ⟨w, hw⟩
    exact .step .nil hw

end FiniteGraphs
