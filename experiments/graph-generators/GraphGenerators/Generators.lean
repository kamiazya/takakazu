import GraphGenerators.Decide

/-!
# Generators driven by choice sequences

A generator reads a list of natural numbers, the choice sequence; `draw b` takes the next number
modulo `b` (and `0` when the list is used up). The same sequence always gives the same graph. A
seed is expanded into a choice sequence by SplitMix64 (`choices`), which only spreads the
inputs: no theorem depends on it, and no distribution is claimed.

Each constructive generator (`*Core`) builds a graph within the bounds of a specification and
ignores its constraints; the public generator refuses (returns `none`) every specification
outside the set it supports, and is proven sound for the rest. `filterAt` runs any base
generator on a list of choice sequences and keeps the first graph that satisfies the
specification: sound for every specification.
-/

namespace GraphGenerators

/-- The next choice below `b` (any number when `b = 0`), and the rest of the sequence. -/
def draw (b : Nat) : List Nat → Nat × List Nat
  | [] => (0, [])
  | c :: cs => (c % b, cs)

theorem draw_lt {b : Nat} (hb : 0 < b) (cs : List Nat) : (draw b cs).1 < b := by
  cases cs with
  | nil => exact hb
  | cons c cs => exact Nat.mod_lt c hb

theorem draw_cons {b x : Nat} (hx : x < b) (cs : List Nat) : draw b (x :: cs) = (x, cs) := by
  simp [draw, Nat.mod_eq_of_lt hx]

/-- A generator: from a choice sequence, a graph or nothing, and the rest of the sequence. -/
abbrev Gen := List Nat → Option Graph × List Nat

/-- `g` is well-formed and within the bounds of `s`. -/
def WithinBounds (s : Spec) (g : Graph) : Prop :=
  g.WellFormed ∧ s.minN ≤ g.n ∧ g.n ≤ s.maxN ∧ g.edges.length ≤ s.maxM

/-- `k` edges with both ends drawn below `n`. -/
def drawEdges (n : Nat) : Nat → List Nat → List (Nat × Nat) × List Nat
  | 0, cs => ([], cs)
  | k + 1, cs =>
    let a := draw n cs
    let b := draw n a.2
    let r := drawEdges n k b.2
    ((a.1, b.1) :: r.1, r.2)

theorem drawEdges_length (n : Nat) : ∀ k cs, (drawEdges n k cs).1.length = k
  | 0, _ => rfl
  | k + 1, cs => by simp [drawEdges, drawEdges_length n k]

theorem drawEdges_lt {n : Nat} (hn : 0 < n) :
    ∀ k cs, ∀ e ∈ (drawEdges n k cs).1, e.1 < n ∧ e.2 < n
  | 0, _, e, he => by simp [drawEdges] at he
  | k + 1, cs, e, he => by
    simp only [drawEdges, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨draw_lt hn _, draw_lt hn _⟩
    · exact drawEdges_lt hn k _ e he

/-! ## Unconstrained -/

/-- `n` in the bounds, `m ≤ maxM`, and every endpoint drawn below `n`. -/
def anyCore (s : Spec) (cs : List Nat) : Option Graph × List Nat :=
  let lo := max s.minN 1
  if s.maxN < lo then (none, cs) else
  let d := draw (s.maxN - lo + 1) cs
  let n := lo + d.1
  let m := draw (s.maxM + 1) d.2
  let es := drawEdges n m.1 m.2
  (some ⟨n, es.1⟩, es.2)

theorem anyCore_bounds (s : Spec) (cs : List Nat) (g : Graph) (h : (anyCore s cs).1 = some g) :
    WithinBounds s g := by
  unfold anyCore at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hlo
    simp only [Option.some.injEq] at h
    subst h
    have hd := draw_lt (b := s.maxN - max s.minN 1 + 1) (by omega) cs
    have hm := draw_lt (b := s.maxM + 1) (by omega)
      (draw (s.maxN - max s.minN 1 + 1) cs).2
    refine ⟨⟨by dsimp only; omega, drawEdges_lt (by omega) _ _⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
    simp only [drawEdges_length]
    omega

/-- The unconstrained generator: refuses every specification with a constraint. -/
def genAny (s : Spec) : Gen := fun cs => if s.boundsOnly then anyCore s cs else (none, cs)

theorem satisfies_of_boundsOnly {s : Spec} {g : Graph} (hs : s.boundsOnly = true)
    (h : WithinBounds s g) : Satisfies s g := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := s
  simp only [Spec.boundsOnly, Bool.and_eq_true, Option.isNone_iff_eq_none] at hs
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hs
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, trivial, trivial, trivial, trivial, trivial⟩

theorem genAny_sound (s : Spec) (cs : List Nat) (g : Graph) (h : (genAny s cs).1 = some g) :
    Satisfies s g := by
  unfold genAny at h
  split at h
  · rename_i hs; exact satisfies_of_boundsOnly hs (anyCore_bounds s cs g h)
  · simp at h

/-! ## Weakly connected: a random spanning tree, then extra edges -/

/-- For each vertex `w = v, …, v + k - 1`, an edge between `w` and a drawn parent `p < w`, in a
drawn direction. -/
def drawTree : Nat → Nat → List Nat → List (Nat × Nat) × List Nat
  | _, 0, cs => ([], cs)
  | v, k + 1, cs =>
    let p := draw v cs
    let d := draw 2 p.2
    let r := drawTree (v + 1) k d.2
    ((if d.1 == 0 then (p.1, v) else (v, p.1)) :: r.1, r.2)

theorem drawTree_length : ∀ v k cs, (drawTree v k cs).1.length = k
  | _, 0, _ => rfl
  | v, k + 1, cs => by simp [drawTree, drawTree_length (v + 1) k]

theorem drawTree_lt : ∀ v k cs, 0 < v → ∀ e ∈ (drawTree v k cs).1, e.1 < v + k ∧ e.2 < v + k
  | _, 0, _, _, e, he => by simp [drawTree] at he
  | v, k + 1, cs, hv, e, he => by
    simp only [drawTree, List.mem_cons] at he
    rcases he with rfl | he
    · have := draw_lt hv cs
      split <;> simp <;> omega
    · have := drawTree_lt (v + 1) k _ (by omega) e he
      omega

/-- Every vertex `w` with `v ≤ w < v + k` has a tree edge to a parent below it. -/
theorem drawTree_parent : ∀ v k cs, 0 < v → ∀ w, v ≤ w → w < v + k →
    ∃ p, p < w ∧ ((p, w) ∈ (drawTree v k cs).1 ∨ (w, p) ∈ (drawTree v k cs).1)
  | _, 0, _, _, w, h1, h2 => by omega
  | v, k + 1, cs, hv, w, h1, h2 => by
    simp only [drawTree, List.mem_cons]
    by_cases hw : w = v
    · subst hw
      refine ⟨(draw w cs).1, draw_lt hv cs, ?_⟩
      split
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨p, hp, h⟩ := drawTree_parent (v + 1) k _ (by omega) w (by omega) (by omega)
      exact ⟨p, hp, h.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h))⟩

/-- `drop` is the negative control: the tree edge of the last vertex is left out. -/
def connectedCore (drop : Bool) (s : Spec) (cs : List Nat) : Option Graph × List Nat :=
  let lo := max s.minN 1
  let hi := min s.maxN (s.maxM + 1)
  if hi < lo then (none, cs) else
  let d := draw (hi - lo + 1) cs
  let n := lo + d.1
  let t := drawTree 1 (if drop then n - 2 else n - 1) d.2
  let k := draw (s.maxM - (n - 1) + 1) t.2
  let es := drawEdges n k.1 k.2
  (some ⟨n, t.1 ++ es.1⟩, es.2)

/-- Every vertex is joined to `0` when every `w` with `0 < w < n` has an edge to some `p < w`. -/
theorem connected_of_parents (g : Graph)
    (h : ∀ w, 0 < w → w < g.n → ∃ p, p < w ∧ ((p, w) ∈ g.edges ∨ (w, p) ∈ g.edges)) :
    ∀ v, v < g.n → ∃ vs, Walk g.UAdj v vs ∧ last v vs = 0
  | 0, _ => ⟨[], trivial, rfl⟩
  | v + 1, hv => by
    obtain ⟨p, hp, he⟩ := h (v + 1) (by omega) hv
    obtain ⟨vs, hw, hl⟩ := connected_of_parents g h p (by omega)
    exact ⟨p :: vs, ⟨he.elim Or.inr Or.inl, hw⟩, hl⟩

theorem connectedCore_sound (s : Spec) (cs : List Nat) (g : Graph)
    (h : (connectedCore false s cs).1 = some g) : WithinBounds s g ∧ g.Connected := by
  unfold connectedCore at h
  dsimp only at h
  simp only [Bool.false_eq_true, if_false] at h
  split at h
  · simp at h
  · rename_i hlo
    simp only [Option.some.injEq] at h
    subst h
    have hd := draw_lt (b := min s.maxN (s.maxM + 1) - max s.minN 1 + 1) (by omega) cs
    generalize (draw (min s.maxN (s.maxM + 1) - max s.minN 1 + 1) cs) = d at hd ⊢
    generalize hn : max s.minN 1 + d.1 = n
    have hn1 : 0 < n := by omega
    have htl := drawTree_lt 1 (n - 1) d.2 (by omega)
    have htp := drawTree_parent 1 (n - 1) d.2 (by omega)
    have htlen := drawTree_length 1 (n - 1) d.2
    generalize drawTree 1 (n - 1) d.2 = t at htl htp htlen
    have hk := draw_lt (b := s.maxM - (n - 1) + 1) (by omega) t.2
    generalize draw (s.maxM - (n - 1) + 1) t.2 = k at hk
    have hel := drawEdges_lt hn1 k.1 k.2
    have helen := drawEdges_length n k.1 k.2
    generalize drawEdges n k.1 k.2 = es at hel helen
    refine ⟨⟨⟨hn1, ?_⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · have := htl e he; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · exact hel e he
    · simp only [List.length_append, htlen, helen]; omega
    · apply connected_of_parents
      intro w hw0 hwn
      obtain ⟨p, hp, he⟩ := htp w hw0 (by simp only at hwn; omega)
      exact ⟨p, hp, he.elim (fun h => Or.inl (List.mem_append_left _ h))
        (fun h => Or.inr (List.mem_append_left _ h))⟩

/-- The specifications that `genConnected` supports: weakly connected required, nothing else. -/
def Spec.onlyConnected (s : Spec) : Bool :=
  s.connected == some true && s.acyclic.isNone && s.selfLoop.isNone && s.repeated.isNone &&
    s.isolated.isNone

def genConnected (s : Spec) : Gen := fun cs =>
  if s.onlyConnected then connectedCore false s cs else (none, cs)

theorem genConnected_sound (s : Spec) (cs : List Nat) (g : Graph)
    (h : (genConnected s cs).1 = some g) : Satisfies s g := by
  unfold genConnected at h
  split at h
  · rename_i hs
    obtain ⟨hb, hc⟩ := connectedCore_sound s cs g h
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := s
    simp only [Spec.onlyConnected, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hs
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hs
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, trivial, trivial, trivial, hc, trivial⟩
  · simp at h

/-! ## Acyclic: a drawn rank for each vertex; edges go from the lower rank to the higher -/

/-- `k` numbers drawn below `b`. -/
def drawList (b : Nat) : Nat → List Nat → List Nat × List Nat
  | 0, cs => ([], cs)
  | k + 1, cs =>
    let x := draw b cs
    let r := drawList b k x.2
    (x.1 :: r.1, r.2)

/-- The edge of a drawn pair: from the lower rank to the higher, none for equal ranks. The
negative control (`respect = false`) keeps the pair in the drawn order whenever the ranks
differ. -/
def dagEdge (respect : Bool) (r : Nat → Nat) (a b : Nat) : Option (Nat × Nat) :=
  if r a < r b then some (a, b)
  else if r b < r a then (if respect then some (b, a) else some (a, b))
  else none

/-- `k` drawn pairs, each turned into an edge by `dagEdge` or dropped. -/
def drawDagEdges (respect : Bool) (n : Nat) (r : Nat → Nat) :
    Nat → List Nat → List (Nat × Nat) × List Nat
  | 0, cs => ([], cs)
  | k + 1, cs =>
    let a := draw n cs
    let b := draw n a.2
    let rest := drawDagEdges respect n r k b.2
    match dagEdge respect r a.1 b.1 with
    | some e => (e :: rest.1, rest.2)
    | none => rest

theorem drawDagEdges_spec {n : Nat} (hn : 0 < n) (r : Nat → Nat) :
    ∀ k cs, (drawDagEdges true n r k cs).1.length ≤ k ∧
      ∀ e ∈ (drawDagEdges true n r k cs).1, e.1 < n ∧ e.2 < n ∧ r e.1 < r e.2
  | 0, _ => by simp [drawDagEdges]
  | k + 1, cs => by
    have ih := drawDagEdges_spec hn r k
    have ha := draw_lt hn cs
    have hb := draw_lt hn (draw n cs).2
    simp only [drawDagEdges]
    generalize draw n cs = a at ha hb ⊢
    generalize draw n a.2 = b at hb ⊢
    obtain ⟨ih1, ih2⟩ := ih b.2
    generalize drawDagEdges true n r k b.2 = rest at ih1 ih2 ⊢
    unfold dagEdge
    split
    · rename_i he
      split at he
      · simp only [Option.some.injEq] at he; subst he
        refine ⟨by simp; omega, ?_⟩
        intro e he; simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨ha, hb, by assumption⟩
        · exact ih2 e he
      · split at he
        · simp only [if_true, Option.some.injEq] at he; subst he
          refine ⟨by simp; omega, ?_⟩
          intro e he; simp only [List.mem_cons] at he
          rcases he with rfl | he
          · exact ⟨hb, ha, by assumption⟩
          · exact ih2 e he
        · simp at he
    · exact ⟨by omega, ih2⟩

/-- A walk of at least one edge along edges that increase `r` increases `r`. -/
theorem rank_lt_last {g : Graph} {r : Nat → Nat} (h : ∀ e ∈ g.edges, r e.1 < r e.2) :
    ∀ x vs, Walk g.Adj x vs → vs ≠ [] → r x < r (last x vs)
  | _, [], _, hne => absurd rfl hne
  | x, [v], ⟨he, _⟩, _ => h (x, v) he
  | x, v :: w :: vs, ⟨he, hw⟩, _ => by
    have := rank_lt_last h v (w :: vs) hw (by simp)
    have := h (x, v) he
    simp only [last] at *
    omega

theorem acyclic_of_rank (g : Graph) (r : Nat → Nat) (h : ∀ e ∈ g.edges, r e.1 < r e.2) :
    g.Acyclic := by
  intro x vs hw hne hl
  have := rank_lt_last h x vs hw hne
  rw [hl] at this
  exact Nat.lt_irrefl _ this

/-- `respect = false` is the negative control of `dagEdge`. -/
def dagCore (respect : Bool) (s : Spec) (cs : List Nat) : Option Graph × List Nat :=
  let lo := max s.minN 1
  if s.maxN < lo then (none, cs) else
  let d := draw (s.maxN - lo + 1) cs
  let n := lo + d.1
  let rs := drawList n n d.2
  let m := draw (s.maxM + 1) rs.2
  let es := drawDagEdges respect n (fun v => rs.1.getD v 0) m.1 m.2
  (some ⟨n, es.1⟩, es.2)

theorem dagCore_sound (s : Spec) (cs : List Nat) (g : Graph)
    (h : (dagCore true s cs).1 = some g) : WithinBounds s g ∧ g.Acyclic := by
  unfold dagCore at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hlo
    simp only [Option.some.injEq] at h
    subst h
    have hd := draw_lt (b := s.maxN - max s.minN 1 + 1) (by omega) cs
    generalize draw (s.maxN - max s.minN 1 + 1) cs = d at hd ⊢
    generalize hn : max s.minN 1 + d.1 = n
    have hn1 : 0 < n := by omega
    generalize drawList n n d.2 = rs
    have hm := draw_lt (b := s.maxM + 1) (by omega) rs.2
    generalize draw (s.maxM + 1) rs.2 = m at hm ⊢
    have ⟨hlen, hes⟩ := drawDagEdges_spec hn1 (fun v => rs.1.getD v 0) m.1 m.2
    generalize drawDagEdges true n (fun v => rs.1.getD v 0) m.1 m.2 = es at hlen hes ⊢
    refine ⟨⟨⟨hn1, fun e he => ⟨(hes e he).1, (hes e he).2.1⟩⟩, by dsimp only; omega, by dsimp only; omega,
      by simp only; omega⟩, ?_⟩
    exact acyclic_of_rank _ (fun v => rs.1.getD v 0) fun e he => (hes e he).2.2

/-- The specifications that `genDag` supports: acyclic required, self-loops forbidden or
unconstrained (an acyclic graph has none), nothing else. -/
def Spec.onlyAcyclic (s : Spec) : Bool :=
  s.acyclic == some true && s.connected.isNone && (s.selfLoop.isNone || s.selfLoop == some false) &&
    s.repeated.isNone && s.isolated.isNone

theorem Graph.no_selfLoop_of_acyclic {g : Graph} (h : g.Acyclic) : ¬ g.HasSelfLoop := by
  rintro ⟨v, hv⟩
  exact h v [v] ⟨hv, trivial⟩ (by simp) rfl

def genDag (s : Spec) : Gen := fun cs =>
  if s.onlyAcyclic then dagCore true s cs else (none, cs)

theorem genDag_sound (s : Spec) (cs : List Nat) (g : Graph) (h : (genDag s cs).1 = some g) :
    Satisfies s g := by
  unfold genDag at h
  split at h
  · rename_i hs
    obtain ⟨hb, ha⟩ := dagCore_sound s cs g h
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := s
    simp only [Spec.onlyAcyclic, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq,
      Bool.or_eq_true] at hs
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hsl⟩, rfl⟩, rfl⟩ := hs
    refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ?_, trivial, trivial, trivial, ha⟩
    rcases hsl with rfl | rfl
    · trivial
    · exact Graph.no_selfLoop_of_acyclic ha
  · simp at h

/-! ## Not weakly connected: two parts `[0, k)` and `[k, n)`, edges inside each -/

/-- `j` edges, each inside `[0, k)` or inside `[k, n)` (a drawn part). -/
def drawSplitEdges (n k : Nat) : Nat → List Nat → List (Nat × Nat) × List Nat
  | 0, cs => ([], cs)
  | j + 1, cs =>
    let p := draw 2 cs
    let e : (Nat × Nat) × List Nat :=
      if p.1 == 0 then
        let a := draw k p.2; let b := draw k a.2; ((a.1, b.1), b.2)
      else
        let a := draw (n - k) p.2; let b := draw (n - k) a.2; ((k + a.1, k + b.1), b.2)
    let r := drawSplitEdges n k j e.2
    (e.1 :: r.1, r.2)

theorem drawSplitEdges_spec {n k : Nat} (hk : 0 < k) (hkn : k < n) :
    ∀ j cs, (drawSplitEdges n k j cs).1.length = j ∧
      ∀ e ∈ (drawSplitEdges n k j cs).1, (e.1 < k ∧ e.2 < k) ∨ (k ≤ e.1 ∧ k ≤ e.2 ∧ e.1 < n ∧ e.2 < n)
  | 0, _ => by simp [drawSplitEdges]
  | j + 1, cs => by
    simp only [drawSplitEdges]
    split
    · have ha := draw_lt hk (draw 2 cs).2
      have hb := draw_lt hk (draw k (draw 2 cs).2).2
      have ih := drawSplitEdges_spec hk hkn j (draw k (draw k (draw 2 cs).2).2).2
      refine ⟨by simp [ih.1], ?_⟩
      intro e he; simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl ⟨ha, hb⟩
      · exact ih.2 e he
    · have ha := draw_lt (b := n - k) (by omega) (draw 2 cs).2
      have hb := draw_lt (b := n - k) (by omega) (draw (n - k) (draw 2 cs).2).2
      have ih := drawSplitEdges_spec hk hkn j (draw (n - k) (draw (n - k) (draw 2 cs).2).2).2
      refine ⟨by simp [ih.1], ?_⟩
      intro e he; simp only [List.mem_cons] at he
      rcases he with rfl | he
      · right; simp only; omega
      · exact ih.2 e he

def disconnectedCore (s : Spec) (cs : List Nat) : Option Graph × List Nat :=
  let lo := max s.minN 2
  if s.maxN < lo then (none, cs) else
  let d := draw (s.maxN - lo + 1) cs
  let n := lo + d.1
  let k := draw (n - 1) d.2
  let m := draw (s.maxM + 1) k.2
  let es := drawSplitEdges n (k.1 + 1) m.1 m.2
  (some ⟨n, es.1⟩, es.2)

/-- No undirected walk leaves `[k, n)` when no edge crosses `k`. -/
theorem walk_stays {g : Graph} {k : Nat}
    (h : ∀ e ∈ g.edges, (e.1 < k ∧ e.2 < k) ∨ (k ≤ e.1 ∧ k ≤ e.2)) :
    ∀ w vs, k ≤ w → Walk g.UAdj w vs → k ≤ last w vs
  | _, [], hw, _ => hw
  | w, v :: vs, hw, ⟨he, hwalk⟩ => by
    apply walk_stays h v vs _ hwalk
    rcases he with he | he
    · have := h _ he; simp only at this; omega
    · have := h _ he; simp only at this; omega

theorem disconnectedCore_sound (s : Spec) (cs : List Nat) (g : Graph)
    (h : (disconnectedCore s cs).1 = some g) : WithinBounds s g ∧ ¬ g.Connected := by
  unfold disconnectedCore at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hlo
    simp only [Option.some.injEq] at h
    subst h
    have hd := draw_lt (b := s.maxN - max s.minN 2 + 1) (by omega) cs
    generalize draw (s.maxN - max s.minN 2 + 1) cs = d at hd ⊢
    generalize hn : max s.minN 2 + d.1 = n
    have hk := draw_lt (b := n - 1) (by omega) d.2
    generalize draw (n - 1) d.2 = k at hk ⊢
    have hm := draw_lt (b := s.maxM + 1) (by omega) k.2
    generalize draw (s.maxM + 1) k.2 = m at hm ⊢
    have ⟨hlen, hes⟩ := drawSplitEdges_spec (n := n) (k := k.1 + 1) (by omega) (by omega) m.1 m.2
    generalize drawSplitEdges n (k.1 + 1) m.1 m.2 = es at hlen hes ⊢
    refine ⟨⟨⟨by dsimp only; omega, fun e he => ?_⟩, by dsimp only; omega, by dsimp only; omega, by simp only; omega⟩, ?_⟩
    · rcases hes e he with h | h <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · intro hc
      obtain ⟨vs, hw, hl⟩ := hc (k.1 + 1) (by dsimp only; omega)
      have := walk_stays (g := ⟨n, es.1⟩) (k := k.1 + 1)
        (fun e he => (hes e he).elim Or.inl (fun h => Or.inr ⟨h.1, h.2.1⟩)) _ vs
        (Nat.le_refl _) hw
      omega

/-- The specifications that `genDisconnected` supports: weakly connected forbidden, nothing
else. -/
def Spec.onlyDisconnected (s : Spec) : Bool :=
  s.connected == some false && s.acyclic.isNone && s.selfLoop.isNone && s.repeated.isNone &&
    s.isolated.isNone

def genDisconnected (s : Spec) : Gen := fun cs =>
  if s.onlyDisconnected then disconnectedCore s cs else (none, cs)

theorem genDisconnected_sound (s : Spec) (cs : List Nat) (g : Graph)
    (h : (genDisconnected s cs).1 = some g) : Satisfies s g := by
  unfold genDisconnected at h
  split at h
  · rename_i hs
    obtain ⟨hb, hc⟩ := disconnectedCore_sound s cs g h
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := s
    simp only [Spec.onlyDisconnected, Bool.and_eq_true, Option.isNone_iff_eq_none,
      beq_iff_eq] at hs
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hs
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, trivial, trivial, trivial, hc, trivial⟩
  · simp at h

/-! ## Filtering: any base generator, any specification -/

/-- Runs `base` on each choice sequence in turn and returns the index of the first try whose
graph satisfies `s`, with that graph. -/
def filterAt (base : Gen) (s : Spec) : List (List Nat) → Option (Nat × Graph)
  | [] => none
  | cs :: rest =>
    match (base cs).1 with
    | some g => if satisfiesB s g then some (0, g) else (filterAt base s rest).map fun p => (p.1 + 1, p.2)
    | none => (filterAt base s rest).map fun p => (p.1 + 1, p.2)

theorem filterAt_sound (base : Gen) (s : Spec) :
    ∀ tries i g, filterAt base s tries = some (i, g) → Satisfies s g ∧ i < tries.length
  | [], _, _, h => by simp [filterAt] at h
  | cs :: rest, i, g, h => by
    have ih := filterAt_sound base s rest
    have hrest : (filterAt base s rest).map (fun p => (p.1 + 1, p.2)) = some (i, g) →
        Satisfies s g ∧ i < (cs :: rest).length := by
      intro h
      cases hr : filterAt base s rest with
      | none => simp [hr] at h
      | some p =>
        simp only [hr, Option.map_some', Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := ih p.1 p.2 hr
        exact ⟨this.1, by simp; omega⟩
    unfold filterAt at h
    cases hb : (base cs).1 with
    | none => simp only [hb] at h; exact hrest h
    | some g' =>
      simp only [hb] at h
      by_cases hs : satisfiesB s g' = true
      · simp only [hs, if_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨(satisfiesB_iff s _).mp hs, by simp⟩
      · simp only [hs, Bool.false_eq_true, if_false] at h
        exact hrest h

/-- A graph that satisfies `s` and that `base` produces from some choice sequence is the result
of the filter on one try. -/
theorem filterAt_complete (base : Gen) (s : Spec) (g : Graph) (hs : Satisfies s g)
    (h : ∃ cs, (base cs).1 = some g) : ∃ tries, filterAt base s tries = some (0, g) := by
  obtain ⟨cs, hcs⟩ := h
  refine ⟨[cs], ?_⟩
  simp [filterAt, hcs, (satisfiesB_iff s g).mpr hs]

/-- The constraints of `s` dropped: the bounds only. -/
def Spec.bounds (s : Spec) : Spec := ⟨s.minN, s.maxN, s.maxM, none, none, none, none, none⟩

/-- The base generator for a specification: the constructive generator whose constraint the
specification requires, with its other constraints dropped (the filter checks them). -/
def baseFor (s : Spec) : Gen :=
  if s.connected == some true then connectedCore false s
  else if s.acyclic == some true then dagCore true s
  else if s.connected == some false then disconnectedCore s
  else anyCore s

/-- The generator used for the vectors: the filter around `baseFor s`. -/
def generate (s : Spec) (tries : List (List Nat)) : Option (Nat × Graph) :=
  filterAt (baseFor s) s tries

theorem generate_sound (s : Spec) (tries : List (List Nat)) (i : Nat) (g : Graph)
    (h : generate s tries = some (i, g)) : Satisfies s g :=
  (filterAt_sound _ s tries i g h).1

/-! ## Choice sequences from seeds (not part of any theorem) -/

/-- One step of SplitMix64: the next state and the output. -/
def splitmix (x : UInt64) : UInt64 × UInt64 :=
  let x := x + 0x9E3779B97F4A7C15
  let z := x
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (x, z ^^^ (z >>> 31))

/-- `len` outputs of SplitMix64 from `seed`, as natural numbers below `2^64`. -/
def choices (seed : UInt64) (len : Nat) : List Nat :=
  let rec go : Nat → UInt64 → List Nat
    | 0, _ => []
    | k + 1, x => let p := splitmix x; p.2.toNat :: go k p.1
  go len seed

end GraphGenerators
