import GraphGenerators.Pigeon

/-!
# Decision procedures

Weak connectivity is decided by the vertices that reach `0` by an undirected walk of at most
`k` edges, for `k = n`; acyclicity by the vertices that start a directed walk of exactly `n`
edges, which exist exactly when the graph has a cycle (the pigeonhole argument of
`GraphGenerators.Pigeon`). Each round is an array of `n` Booleans (`tab`), computed from the
array of the round before, so a decision makes `n` rounds of `O(n · m)` steps.
-/

namespace GraphGenerators

/-- The values of `f` below `n`, as an array. -/
def tab (n : Nat) (f : Nat → Bool) : Array Bool := Array.ofFn (n := n) fun i => f i.val

/-- The entry `v` of the array, and `false` past its end. -/
def look (a : Array Bool) (v : Nat) : Bool := a.getD v false

theorem look_tab (n : Nat) (f : Nat → Bool) (v : Nat) :
    look (tab n f) v = (decide (v < n) && f v) := by
  unfold look tab
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases h : v < n <;> simp [h]

namespace Graph

/-- Every endpoint is a vertex (the second half of `WellFormed`). -/
def EdgesIn (g : Graph) : Prop := ∀ e ∈ g.edges, e.1 < g.n ∧ e.2 < g.n

/-- One round: `S` and the vertices with an edge, in either direction, to a vertex of `S`. -/
def toZeroStep (g : Graph) (S : Array Bool) : Array Bool :=
  tab g.n fun v => look S v ||
    g.edges.any fun e => (e.1 == v && look S e.2) || (e.2 == v && look S e.1)

def toZeroArr (g : Graph) : Nat → Array Bool
  | 0 => tab g.n fun v => v == 0
  | k + 1 => g.toZeroStep (g.toZeroArr k)

/-- The vertices that reach `0` by an undirected walk of at most `k` edges. -/
def toZero (g : Graph) (k v : Nat) : Bool := look (g.toZeroArr k) v

theorem toZero_iff (g : Graph) (hE : g.EdgesIn) :
    ∀ k v, g.toZero k v = true ↔ v < g.n ∧ ∃ vs, Walk g.UAdj v vs ∧ last v vs = 0 ∧ vs.length ≤ k
  | 0, v => by
    simp only [toZero, toZeroArr, look_tab, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨hv, rfl⟩; exact ⟨hv, [], trivial, rfl, Nat.le_refl 0⟩
    · rintro ⟨hv, vs, _, hl, hlen⟩
      cases vs with
      | nil => exact ⟨hv, hl⟩
      | cons => simp at hlen
  | k + 1, v => by
    have ih := toZero_iff g hE k
    simp only [toZero] at ih
    simp only [toZero, toZeroArr, toZeroStep, look_tab, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hv, h | ⟨e, he, ⟨rfl, hs⟩ | ⟨h2, hs⟩⟩⟩
      · obtain ⟨_, vs, hw, hl, hlen⟩ := (ih v).mp h
        exact ⟨hv, vs, hw, hl, by omega⟩
      · obtain ⟨_, vs, hw, hl, hlen⟩ := (ih e.2).mp hs
        exact ⟨hv, e.2 :: vs, ⟨Or.inl he, hw⟩, hl, by simp; omega⟩
      · obtain ⟨_, vs, hw, hl, hlen⟩ := (ih e.1).mp hs
        refine ⟨hv, e.1 :: vs, ⟨Or.inr ?_, hw⟩, hl, by simp; omega⟩
        rw [← h2]; exact he
    · rintro ⟨hv, vs, hw, hl, hlen⟩
      refine ⟨hv, ?_⟩
      cases vs with
      | nil => exact Or.inl ((ih v).mpr ⟨hv, [], trivial, hl, Nat.zero_le _⟩)
      | cons w ws =>
        obtain ⟨hvw, hw⟩ := hw
        have hs : look (g.toZeroArr k) w = true := by
          refine (ih w).mpr ⟨?_, ws, hw, hl, by simp at hlen; omega⟩
          rcases hvw with h | h
          · exact (hE _ h).2
          · exact (hE _ h).1
        right
        rcases hvw with h | h
        · exact ⟨(v, w), h, Or.inl ⟨rfl, hs⟩⟩
        · exact ⟨(w, v), h, Or.inr ⟨rfl, hs⟩⟩

/-- One round: the vertices with an edge to a vertex of `S`. -/
def walkFromStep (g : Graph) (S : Array Bool) : Array Bool :=
  tab g.n fun v => g.edges.any fun e => e.1 == v && look S e.2

def walkFromArr (g : Graph) : Nat → Array Bool
  | 0 => tab g.n fun _ => true
  | k + 1 => g.walkFromStep (g.walkFromArr k)

/-- The vertices that start a directed walk of exactly `k` edges. -/
def walkFrom (g : Graph) (k v : Nat) : Bool := look (g.walkFromArr k) v

theorem walkFrom_iff (g : Graph) (hE : g.EdgesIn) :
    ∀ k v, g.walkFrom k v = true ↔ v < g.n ∧ ∃ vs, Walk g.Adj v vs ∧ vs.length = k
  | 0, v => by
    simp only [walkFrom, walkFromArr, look_tab, Bool.and_true, decide_eq_true_eq]
    exact ⟨fun hv => ⟨hv, [], trivial, rfl⟩, fun h => h.1⟩
  | k + 1, v => by
    have ih := walkFrom_iff g hE k
    simp only [walkFrom] at ih
    simp only [walkFrom, walkFromArr, walkFromStep, look_tab, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hv, e, he, rfl, hs⟩
      obtain ⟨_, vs, hw, hlen⟩ := (ih e.2).mp hs
      exact ⟨hv, e.2 :: vs, ⟨he, hw⟩, by simp [hlen]⟩
    · rintro ⟨hv, vs, hw, hlen⟩
      cases vs with
      | nil => simp at hlen
      | cons w ws =>
        obtain ⟨hvw, hw⟩ := hw
        exact ⟨hv, (v, w), hvw, rfl, (ih w).mpr ⟨(hE _ hvw).2, ws, hw, by simpa using hlen⟩⟩

/-- Decides `Connected` (`connectedB_iff`). -/
def connectedB (g : Graph) : Bool :=
  let A := g.toZeroArr g.n
  (List.range g.n).all (look A)

/-- Decides `Acyclic` (`acyclicB_iff`): no vertex starts a walk of `n` edges. -/
def acyclicB (g : Graph) : Bool :=
  let A := g.walkFromArr g.n
  !((List.range g.n).any (look A))

def wellFormedB (g : Graph) : Bool := 0 < g.n && g.edges.all fun e => e.1 < g.n && e.2 < g.n

def selfLoopB (g : Graph) : Bool := g.edges.any fun e => e.1 == e.2

def repeatedB (g : Graph) : Bool := !(decide g.edges.Nodup)

def isolatedB (g : Graph) : Bool := g.edges.all fun e => e.1 != 0 && e.2 != 0

theorem uadj_lt {g : Graph} (hE : g.EdgesIn) : ∀ a b, g.UAdj a b → b < g.n := by
  rintro a b (h | h)
  · exact (hE _ h).2
  · exact (hE _ h).1

theorem adj_lt {g : Graph} (hE : g.EdgesIn) : ∀ a b, g.Adj a b → b < g.n :=
  fun _ _ h => (hE _ h).2

theorem connectedB_iff (g : Graph) (hE : g.EdgesIn) : g.connectedB = true ↔ g.Connected := by
  simp only [connectedB, List.all_eq_true, List.mem_range]
  constructor
  · intro h v hv
    obtain ⟨_, vs, hw, hl, _⟩ := (g.toZero_iff hE g.n v).mp (h v hv)
    exact ⟨vs, hw, hl⟩
  · intro h v hv
    obtain ⟨vs, hw, hl⟩ := h v hv
    obtain ⟨ws, hw', hl', hlen⟩ := walk_short (uadj_lt hE) vs.length v vs (Nat.le_refl _) hv hw
    exact (g.toZero_iff hE g.n v).mpr ⟨hv, ws, hw', hl'.trans hl, by omega⟩

/-- `b` repeated `k` times. -/
def rep (b : List Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => b ++ rep b k

theorem walk_rep {R : Nat → Nat → Prop} {x : Nat} {b : List Nat} (hw : Walk R x b)
    (hl : last x b = x) : ∀ k, Walk R x (rep b k)
  | 0 => trivial
  | k + 1 => (walk_append x b (rep b k)).mpr ⟨hw, by rw [hl]; exact walk_rep hw hl k⟩

theorem length_rep (b : List Nat) (hb : b ≠ []) : ∀ k, k ≤ (rep b k).length
  | 0 => Nat.zero_le _
  | k + 1 => by
    have := length_rep b hb k
    have : 0 < b.length := List.length_pos_iff.mpr hb
    simp only [rep, List.length_append]
    omega

theorem acyclicB_iff (g : Graph) (hE : g.EdgesIn) : g.acyclicB = true ↔ g.Acyclic := by
  simp only [acyclicB, Bool.not_eq_true', List.any_eq_false, List.mem_range]
  constructor
  · intro h x b hw hb hl
    -- Going around the closed walk gives a walk of `n` edges from `x`.
    have hx : x < g.n := by
      cases b with
      | nil => exact absurd rfl hb
      | cons y _ => exact (hE _ hw.1).1
    have hrep := walk_rep hw hl g.n
    have hsplit := List.take_append_drop g.n (rep b g.n)
    rw [← hsplit] at hrep
    have hlen := length_rep b hb g.n
    exact h x hx ((g.walkFrom_iff hE g.n x).mpr
      ⟨hx, _, ((walk_append x _ _).mp hrep).1, by simp; omega⟩)
  · intro h v hv hs
    obtain ⟨_, vs, hw, hlen⟩ := (g.walkFrom_iff hE g.n v).mp hs
    obtain ⟨x, b, hw', hb, hl⟩ :=
      walk_cycle v vs hw (walk_lt (adj_lt hE) v vs hv hw) (by omega)
    exact h x b hw' hb hl

theorem wellFormedB_iff (g : Graph) : g.wellFormedB = true ↔ g.WellFormed := by
  simp [wellFormedB, WellFormed]

theorem selfLoopB_iff (g : Graph) : g.selfLoopB = true ↔ g.HasSelfLoop := by
  simp only [selfLoopB, List.any_eq_true, beq_iff_eq, HasSelfLoop]
  constructor
  · rintro ⟨⟨a, b⟩, he, hab⟩
    simp only at hab
    subst hab; exact ⟨a, he⟩
  · rintro ⟨v, he⟩; exact ⟨(v, v), he, rfl⟩

theorem repeatedB_iff (g : Graph) : g.repeatedB = true ↔ g.HasRepeated := by
  simp [repeatedB, HasRepeated]

theorem isolatedB_iff (g : Graph) : g.isolatedB = true ↔ g.SourceIsolated := by
  simp [isolatedB, SourceIsolated]

end Graph

/-- Decides `Constraint c P` from a decision `b` of `P`. -/
def constraintB (c : Option Bool) (b : Bool) : Bool :=
  match c with
  | none => true
  | some x => b == x

theorem constraintB_iff (c : Option Bool) {b : Bool} {P : Prop} (h : b = true ↔ P) :
    constraintB c b = true ↔ Constraint c P := by
  cases c with
  | none => simp [constraintB, Constraint]
  | some x =>
    cases x <;> cases b <;> simp_all [constraintB, Constraint]

open Graph in
/-- Decides `Satisfies s g` (`satisfiesB_iff`): the cheap conditions first, connectivity and
acyclicity last (`&&` stops at the first `false`). -/
def satisfiesB (s : Spec) (g : Graph) : Bool :=
  g.wellFormedB && decide (s.minN ≤ g.n) && decide (g.n ≤ s.maxN) &&
    decide (g.edges.length ≤ s.maxM) &&
    constraintB s.selfLoop g.selfLoopB && constraintB s.repeated g.repeatedB &&
    constraintB s.isolated g.isolatedB &&
    constraintB s.connected g.connectedB && constraintB s.acyclic g.acyclicB

theorem satisfiesB_iff (s : Spec) (g : Graph) : satisfiesB s g = true ↔ Satisfies s g := by
  by_cases hw : g.WellFormed
  · have hE : g.EdgesIn := hw.2
    simp only [satisfiesB, Bool.and_eq_true, decide_eq_true_eq, Satisfies,
      (g.wellFormedB_iff).trans (iff_of_true hw hw),
      constraintB_iff s.connected (g.connectedB_iff hE),
      constraintB_iff s.acyclic (g.acyclicB_iff hE),
      constraintB_iff s.selfLoop g.selfLoopB_iff, constraintB_iff s.repeated g.repeatedB_iff,
      constraintB_iff s.isolated g.isolatedB_iff]
    simp only [hw, true_and, and_assoc]
  · have : g.wellFormedB = false := by
      rw [Bool.eq_false_iff]; exact fun h => hw ((g.wellFormedB_iff).mp h)
    simp only [satisfiesB, this, Bool.false_and, Bool.false_eq_true, false_iff]
    exact fun h => hw h.1

instance (s : Spec) : DecidablePred (Satisfies s) :=
  fun g => decidable_of_iff _ (satisfiesB_iff s g)

end GraphGenerators
