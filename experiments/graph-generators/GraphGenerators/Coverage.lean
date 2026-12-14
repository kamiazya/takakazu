import GraphGenerators.Decide

/-!
# Structural coverage

A structural class is a size bucket of `n` (`1`, `2–4`, `5–16`, `≥ 17`) and the five properties
(weakly connected, acyclic, self-loop, repeated edge, isolated source): 4 · 2^5 = 128 classes,
of well-formed graphs only. `feasible` keeps 57 of them (`feasibleClasses_length`), and every
well-formed graph falls in a feasible class (`classOf_feasible`): an acyclic graph has no
self-loop, a weakly connected graph with two vertices or more has no isolated source, and a
graph with one vertex is weakly connected and has either no edge or only self-loops. That each
of the 57 has a graph is witnessed by generated graphs (tested, in `Main.lean`), not proven.
-/

namespace GraphGenerators

open Graph

structure Class where
  bucket : Nat
  connected : Bool
  acyclic : Bool
  selfLoop : Bool
  repeated : Bool
  isolated : Bool
  deriving DecidableEq, Repr

/-- `0` for `n ≤ 1`, `1` for `2–4`, `2` for `5–16`, `3` from `17`. -/
def bucketOf (n : Nat) : Nat :=
  if n ≤ 1 then 0 else if n ≤ 4 then 1 else if n ≤ 16 then 2 else 3

def classOf (g : Graph) : Class :=
  ⟨bucketOf g.n, g.connectedB, g.acyclicB, g.selfLoopB, g.repeatedB, g.isolatedB⟩

/-- The classes that a well-formed graph can fall in (`classOf_feasible`). -/
def feasible (c : Class) : Bool :=
  c.bucket < 4 && !(c.acyclic && c.selfLoop) &&
    (if c.bucket == 0 then c.connected && (if c.isolated then c.acyclic && !c.repeated else c.selfLoop)
     else !(c.connected && c.isolated))

def bools : List Bool := [false, true]

/-- All 128 classes. -/
def allClasses : List Class :=
  (List.range 4).flatMap fun b => bools.flatMap fun c => bools.flatMap fun a =>
    bools.flatMap fun s => bools.flatMap fun r => bools.map fun i => ⟨b, c, a, s, r, i⟩

def feasibleClasses : List Class := allClasses.filter feasible

set_option maxRecDepth 100000 in
theorem allClasses_length : allClasses.length = 128 := by decide

set_option maxRecDepth 100000 in
theorem feasibleClasses_length : feasibleClasses.length = 57 := by decide

theorem walk_to_zero_edge {g : Graph} :
    ∀ v vs, Walk g.UAdj v vs → last v vs = 0 → v ≠ 0 → ∃ e ∈ g.edges, e.1 = 0 ∨ e.2 = 0
  | v, [], _, hl, hv => absurd hl hv
  | v, w :: ws, ⟨he, hw⟩, hl, hv => by
    by_cases hw0 : w = 0
    · subst hw0
      rcases he with he | he
      · exact ⟨_, he, Or.inr rfl⟩
      · exact ⟨_, he, Or.inl rfl⟩
    · exact walk_to_zero_edge w ws hw hl hw0

theorem not_isolated_of_connected {g : Graph} (hc : g.Connected) (h2 : 2 ≤ g.n) :
    ¬ g.SourceIsolated := by
  intro hi
  obtain ⟨vs, hw, hl⟩ := hc 1 (by omega)
  obtain ⟨e, he, h0⟩ := walk_to_zero_edge 1 vs hw hl (by decide)
  have := hi e he
  omega

theorem connected_of_n_one {g : Graph} (h : g.n = 1) : g.Connected := by
  intro v hv
  have : v = 0 := by omega
  subst this
  exact ⟨[], trivial, rfl⟩

theorem edges_nil_of_isolated {g : Graph} (hE : g.EdgesIn) (h : g.n = 1) (hi : g.SourceIsolated) :
    g.edges = [] := by
  cases hes : g.edges with
  | nil => rfl
  | cons e _ =>
    have h1 := hE e (by rw [hes]; exact List.mem_cons_self ..)
    have h2 := hi e (by rw [hes]; exact List.mem_cons_self ..)
    omega

theorem acyclic_of_edges_nil {g : Graph} (h : g.edges = []) : g.Acyclic := by
  intro x vs hw hne _
  cases vs with
  | nil => exact hne rfl
  | cons v _ =>
    have := hw.1
    simp [Adj, h] at this

theorem selfLoop_of_not_isolated {g : Graph} (hE : g.EdgesIn) (h : g.n = 1)
    (hi : ¬ g.SourceIsolated) : g.HasSelfLoop := by
  have : ∃ e ∈ g.edges, e.1 = 0 ∨ e.2 = 0 := by
    apply Classical.byContradiction
    intro hno
    exact hi fun e he => ⟨fun h => hno ⟨e, he, Or.inl h⟩, fun h => hno ⟨e, he, Or.inr h⟩⟩
  obtain ⟨e, he, h0⟩ := this
  have := hE e he
  have h1 : e.1 = 0 := by omega
  have h2 : e.2 = 0 := by omega
  refine ⟨0, ?_⟩
  have : e = (0, 0) := by
    obtain ⟨a, b⟩ := e
    simp only at h1 h2
    rw [h1, h2]
  rw [← this]; exact he

/-- Every well-formed graph falls in a feasible class. -/
theorem classOf_feasible (g : Graph) (hw : g.WellFormed) : feasible (classOf g) = true := by
  have hE : g.EdgesIn := hw.2
  have hn := hw.1
  have hc := g.connectedB_iff hE
  have ha := g.acyclicB_iff hE
  have hs := g.selfLoopB_iff
  have hr := g.repeatedB_iff
  have hi := g.isolatedB_iff
  -- the facts, about the Booleans
  have f1 : g.acyclicB = true → g.selfLoopB = false := fun h => by
    rw [Bool.eq_false_iff]; exact fun h' => no_selfLoop_of_acyclic' (ha.mp h) (hs.mp h')
  have f2 : 2 ≤ g.n → g.connectedB = true → g.isolatedB = false := fun h2 h => by
    rw [Bool.eq_false_iff]; exact fun h' => not_isolated_of_connected (hc.mp h) h2 (hi.mp h')
  have f3 : g.n = 1 → g.connectedB = true := fun h => hc.mpr (connected_of_n_one h)
  have f4 : g.n = 1 → g.isolatedB = true → g.acyclicB = true ∧ g.repeatedB = false :=
    fun h h' => by
      have hnil := edges_nil_of_isolated hE h (hi.mp h')
      refine ⟨ha.mpr (acyclic_of_edges_nil hnil), ?_⟩
      rw [Bool.eq_false_iff]; intro hr'
      have := hr.mp hr'
      simp [HasRepeated, hnil] at this
  have f5 : g.n = 1 → g.isolatedB = false → g.selfLoopB = true := fun h h' => by
    refine hs.mpr (selfLoop_of_not_isolated hE h ?_)
    intro hi'; rw [hi.mpr hi'] at h'; exact Bool.noConfusion h'
  simp only [feasible, classOf]
  unfold bucketOf
  clear hc ha hs hr hi
  by_cases h1 : g.n ≤ 1
  · have h1' : g.n = 1 := by omega
    have g3 := f3 h1'; have g4 := f4 h1'; have g5 := f5 h1'
    simp only [h1, if_true]
    clear f2 f3 f4 f5
    revert f1 g3 g4 g5
    generalize g.connectedB = c; generalize g.acyclicB = a; generalize g.selfLoopB = sl
    generalize g.repeatedB = r
    rcases Bool.eq_false_or_eq_true g.isolatedB with hi | hi <;> simp only [hi] <;>
      cases c <;> cases a <;> cases sl <;> cases r <;> decide
  · have h2 : 2 ≤ g.n := by omega
    have g2 := f2 h2
    simp only [h1, if_false]
    clear f2 f3 f4 f5
    have hb : ∀ b : Nat, b = (if g.n ≤ 4 then 1 else if g.n ≤ 16 then 2 else 3) → b < 4 ∧ b ≠ 0 := by
      intro b hb; subst hb; split <;> (try split) <;> decide
    obtain ⟨hb1, hb2⟩ := hb _ rfl
    revert f1 g2 hb1 hb2
    generalize (if g.n ≤ 4 then 1 else if g.n ≤ 16 then 2 else 3) = b
    generalize g.connectedB = c; generalize g.acyclicB = a; generalize g.selfLoopB = sl
    generalize g.repeatedB = r
    intro f1 g2 hb1 hb2
    have : (b == 0) = false := by simp [hb2]
    simp only [this, hb1, decide_true, Bool.true_and, Bool.false_eq_true, if_false]
    revert f1 g2
    rcases Bool.eq_false_or_eq_true g.isolatedB with hi | hi <;> simp only [hi] <;>
      cases c <;> cases a <;> cases sl <;> cases r <;> decide
where
  no_selfLoop_of_acyclic' {g : Graph} (h : g.Acyclic) : ¬ g.HasSelfLoop := by
    rintro ⟨v, hv⟩
    exact h v [v] ⟨hv, trivial⟩ (by simp) rfl

/-- How many graphs of the list fall in each feasible class; malformed graphs are not counted. -/
def coverage (gs : List Graph) : List (Class × Nat) :=
  let cls := (gs.filter Graph.wellFormedB).map classOf
  feasibleClasses.map fun c => (c, cls.count c)

/-- The number of distinct classes of the well-formed graphs of the list, with the classes
given by `key`. -/
def distinctClasses {α : Type} [BEq α] (key : Graph → α) (gs : List Graph) : Nat :=
  ((gs.filter Graph.wellFormedB).map key).eraseDups.length

/-- The negative control of the coverage counter: the class without the dimension "repeated
edge". -/
def classOfNoRepeated (g : Graph) : Class := { classOf g with repeated := false }

end GraphGenerators
