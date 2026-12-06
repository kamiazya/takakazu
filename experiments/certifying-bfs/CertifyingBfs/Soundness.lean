import CertifyingBfs.Checker

/-!
# Soundness of the checker

Every certificate that `check g s c` accepts is correct, whoever produced it:

* `check_chain`: for `dist[v] = some d`, the parent chain of `v` is a walk of `d` edges from
  `s` to `v` (`IsWalk`), and `check_path`: `Path g s v d`;
* `check_shortest`: no walk from `s` to `v` is shorter than `d`; `check_dist_iff`: `dist[v] =
  some d` exactly when `d` is the length of a shortest walk from `s` to `v`;
* `check_none_iff`: `dist[v] = none` exactly when `v` is not reachable from `s` (for every `v`,
  also out of range, where `distAt` is `none`);
* `check_edge`: every edge `(u, v)` with `u` reachable has `v` reachable and
  `dist[v] ≤ dist[u] + 1`;
* `check_binding`, `check_shape`, `check_empty`: the digest is the binding digest of `(g, s)`,
  the arrays have `n` entries and `s < n`, and a graph without vertices is rejected.

Only conditions 1 to 6 (`checkCore`) are used for the first four; the digest plays no part in
them, so they hold also for a forged certificate whose digest was recomputed.
-/

namespace CertifyingBfs

variable {g : Graph} {s : Nat} {c : Cert}

/-! ## What an accepted certificate satisfies -/

theorem checkCore_facts (h : checkCore g s c = true) :
    s < g.n ∧ c.dist.size = g.n ∧ c.parent.size = g.n ∧
      (∀ e ∈ g.edges, edgeOk g c e = true) ∧
      (∀ v, v < g.n → vertexOk s c (marks g c) v = true) := by
  simp only [checkCore, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hs⟩, hd⟩, hp⟩, he⟩, hv⟩ := h
  exact ⟨hs, hd, hp, he, hv⟩

theorem lt_of_distAt {v d : Nat} (h : distAt c v = some d) : v < c.dist.size := by
  unfold distAt at h
  cases hv : c.dist[v]? with
  | none => rw [hv] at h; cases h
  | some x =>
    obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp hv
    exact hlt

/-- A mark is set only where the parent edge exists. -/
theorem marks_spec (g : Graph) (c : Cert) (v : Nat) (h : marked (marks g c) v = true) :
    ∃ u, parentAt c v = some u ∧ (u, v) ∈ g.edges := by
  have key : ∀ (es : List (Nat × Nat)) (a : Array Bool), (∀ e ∈ es, e ∈ g.edges) →
      (∀ w, marked a w = true → ∃ u, parentAt c w = some u ∧ (u, w) ∈ g.edges) →
      ∀ w, marked (es.foldl (markStep c) a) w = true →
        ∃ u, parentAt c w = some u ∧ (u, w) ∈ g.edges := by
    intro es
    induction es with
    | nil => intro a _ ha; exact ha
    | cons e es ih =>
      intro a hes ha
      apply ih (markStep c a e) (fun x hx => hes x (List.mem_cons_of_mem _ hx))
      intro w hw
      unfold markStep at hw
      split at hw
      · next hpe =>
        unfold marked at hw
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hw
        by_cases hew : e.2 = w
        · subst hew
          exact ⟨e.1, hpe, hes e List.mem_cons_self⟩
        · rw [if_neg hew] at hw
          exact ha w hw
      · exact ha w hw
  apply key g.edges _ (fun e he => he) _ v h
  intro w hw
  simp only [marked, Array.getElem?_replicate] at hw
  split at hw <;> simp at hw

/-- The parent step: a labelled vertex is the source at distance 0, or has a parent along an
edge, labelled one less. -/
theorem parent_step (h : checkCore g s c = true) {v d : Nat} (hv : distAt c v = some d) :
    (v = s ∧ d = 0) ∨
      (v ≠ s ∧ ∃ u du, parentAt c v = some u ∧ (u, v) ∈ g.edges ∧ distAt c u = some du ∧
        d = du + 1) := by
  obtain ⟨_, hd, _, _, hvert⟩ := checkCore_facts h
  have hlt : v < g.n := hd ▸ lt_of_distAt hv
  have hok := hvert v hlt
  unfold vertexOk at hok
  by_cases hvs : v = s
  · rw [if_pos hvs] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rw [hv] at hok
    exact Or.inl ⟨hvs, by injection hok.1⟩
  · rw [if_neg hvs] at hok
    right
    refine ⟨hvs, ?_⟩
    rw [hv] at hok
    cases hp : parentAt c v with
    | none => rw [hp] at hok; simp at hok
    | some u =>
      rw [hp] at hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hm, hdu⟩ := hok
      obtain ⟨u', hu', he⟩ := marks_spec g c v hm
      rw [hp] at hu'
      injection hu' with hu'
      subst hu'
      cases hdist : distAt c u with
      | none => rw [hdist] at hdu; simp at hdu
      | some du =>
        rw [hdist] at hdu
        simp only [beq_iff_eq] at hdu
        exact ⟨u, du, rfl, he, hdist, hdu⟩

theorem distAt_source (h : checkCore g s c = true) : distAt c s = some 0 := by
  obtain ⟨hs, _, _, _, hvert⟩ := checkCore_facts h
  have hok := hvert s hs
  unfold vertexOk at hok
  rw [if_pos rfl] at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  exact hok.1

/-- The edge condition: a labelled tail gives a labelled head, at most one further. -/
theorem edge_step (h : checkCore g s c = true) {u v du : Nat} (he : (u, v) ∈ g.edges)
    (hu : distAt c u = some du) : ∃ dv, distAt c v = some dv ∧ dv ≤ du + 1 := by
  obtain ⟨_, _, _, hedges, _⟩ := checkCore_facts h
  have hok := hedges (u, v) he
  unfold edgeOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨_, hok⟩ := hok
  rw [hu] at hok
  cases hv : distAt c v with
  | none => rw [hv] at hok; simp at hok
  | some dv =>
    rw [hv] at hok
    simp only [decide_eq_true_eq] at hok
    exact ⟨dv, rfl, hok⟩

theorem edge_in_range (h : checkCore g s c = true) {u v : Nat} (he : (u, v) ∈ g.edges) :
    u < g.n ∧ v < g.n := by
  obtain ⟨_, _, _, hedges, _⟩ := checkCore_facts h
  have hok := hedges (u, v) he
  unfold edgeOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.1

/-! ## Path witnesses -/

/-- H1, as data: the parent chain of a vertex labelled `d` is a walk of `d` edges from `s`. -/
theorem checkCore_chain (h : checkCore g s c = true) :
    ∀ (d v : Nat), distAt c v = some d →
      (chain c v d).head? = some s ∧ (chain c v d).getLast? = some v ∧
        (chain c v d).length = d + 1 ∧ IsWalk g (chain c v d)
  | 0, v, hv => by
    rcases parent_step h hv with ⟨hvs, _⟩ | ⟨_, _, du, _, _, _, hd⟩
    · subst hvs; exact ⟨rfl, rfl, rfl, trivial⟩
    · omega
  | d + 1, v, hv => by
    rcases parent_step h hv with ⟨_, hd⟩ | ⟨_, u, du, hp, he, hu, hd⟩
    · omega
    · have hdu : du = d := by omega
      subst hdu
      obtain ⟨hh, hl, hlen, hw⟩ := checkCore_chain h du u hu
      simp only [chain, hp]
      refine ⟨?_, ?_, ?_, IsWalk.append_edge g _ u v hw hl he⟩
      · cases hc : chain c u du with
        | nil => rw [hc] at hlen; simp at hlen
        | cons a l => rw [hc] at hh; simpa using hh
      · simp
      · simp [hlen]

theorem checkCore_path (h : checkCore g s c = true) :
    ∀ (d v : Nat), distAt c v = some d → Path g s v d
  | 0, v, hv => by
    rcases parent_step h hv with ⟨hvs, _⟩ | ⟨_, _, du, _, _, _, hd⟩
    · subst hvs; exact Path.nil
    · omega
  | d + 1, v, hv => by
    rcases parent_step h hv with ⟨_, hd⟩ | ⟨_, u, du, _, he, hu, hd⟩
    · omega
    · have hdu : du = d := by omega
      subst hdu
      exact Path.step (checkCore_path h du u hu) he

/-- Every walk from `s` ends at a labelled vertex, labelled at most its length. -/
theorem checkCore_le_path (h : checkCore g s c = true) {v k : Nat} (hp : Path g s v k) :
    ∃ d, distAt c v = some d ∧ d ≤ k := by
  induction hp with
  | nil => exact ⟨0, distAt_source h, Nat.le_refl 0⟩
  | step _ he ih =>
    obtain ⟨du, hu, hle⟩ := ih
    obtain ⟨dv, hv, hle'⟩ := edge_step h he hu
    exact ⟨dv, hv, by omega⟩

/-! ## The theorems about `check` -/

theorem checkCore_of_check (h : check g s c = true) : checkCore g s c = true := by
  simp only [check, Bool.and_eq_true] at h
  exact h.1

/-- H1: the parent chain of a vertex labelled `d` is a list of `d + 1` vertices from `s` to `v`
in which every two consecutive vertices form an edge. -/
theorem check_chain (h : check g s c = true) {v d : Nat} (hv : distAt c v = some d) :
    (chain c v d).head? = some s ∧ (chain c v d).getLast? = some v ∧
      (chain c v d).length = d + 1 ∧ IsWalk g (chain c v d) :=
  checkCore_chain (checkCore_of_check h) d v hv

/-- H1: a vertex labelled `d` has a walk of `d` edges from `s`. -/
theorem check_path (h : check g s c = true) {v d : Nat} (hv : distAt c v = some d) :
    Path g s v d :=
  checkCore_path (checkCore_of_check h) d v hv

/-- H2: no walk from `s` to a vertex labelled `d` is shorter than `d`. -/
theorem check_shortest (h : check g s c = true) {v d k : Nat} (hv : distAt c v = some d)
    (hp : Path g s v k) : d ≤ k := by
  obtain ⟨d', hd', hle⟩ := checkCore_le_path (checkCore_of_check h) hp
  rw [hv] at hd'
  injection hd' with hd'
  omega

/-- H1 and H2: the label of `v` is `some d` exactly when `d` is the length of a shortest walk
from `s` to `v`. -/
theorem check_dist_iff (h : check g s c = true) (v d : Nat) :
    distAt c v = some d ↔ Path g s v d ∧ ∀ k, Path g s v k → d ≤ k := by
  constructor
  · intro hv
    exact ⟨check_path h hv, fun _ hp => check_shortest h hv hp⟩
  · intro ⟨hp, hmin⟩
    obtain ⟨d', hd', hle⟩ := checkCore_le_path (checkCore_of_check h) hp
    have := hmin d' (check_path h hd')
    have hdd : d' = d := by omega
    rw [← hdd]; exact hd'

/-- H3: a vertex has no label exactly when it is not reachable from `s`. -/
theorem check_none_iff (h : check g s c = true) (v : Nat) :
    distAt c v = none ↔ ¬ Reachable g s v := by
  constructor
  · intro hv ⟨k, hp⟩
    obtain ⟨d, hd, _⟩ := checkCore_le_path (checkCore_of_check h) hp
    rw [hv] at hd; cases hd
  · intro hr
    cases hv : distAt c v with
    | none => rfl
    | some d => exact absurd ⟨d, check_path h hv⟩ hr

/-- H3, the other way round: a vertex is reachable from `s` exactly when it has a label. -/
theorem check_reachable_iff (h : check g s c = true) (v : Nat) :
    Reachable g s v ↔ ∃ d, distAt c v = some d := by
  constructor
  · intro ⟨k, hp⟩
    obtain ⟨d, hd, _⟩ := checkCore_le_path (checkCore_of_check h) hp
    exact ⟨d, hd⟩
  · intro ⟨d, hd⟩
    exact ⟨d, check_path h hd⟩

/-- H4: every edge `(u, v)` with `u` reachable has `v` reachable, with
`dist[v] ≤ dist[u] + 1`. -/
theorem check_edge (h : check g s c = true) {u v : Nat} (he : (u, v) ∈ g.edges)
    (hu : Reachable g s u) :
    Reachable g s v ∧ ∃ du dv, distAt c u = some du ∧ distAt c v = some dv ∧ dv ≤ du + 1 := by
  obtain ⟨du, hdu⟩ := (check_reachable_iff h u).mp hu
  obtain ⟨dv, hdv, hle⟩ := edge_step (checkCore_of_check h) he hdu
  exact ⟨(check_reachable_iff h v).mpr ⟨dv, hdv⟩, du, dv, hdu, hdv, hle⟩

/-- H5: an accepted certificate carries the binding digest of the graph and source it is
checked with. -/
theorem check_binding (h : check g s c = true) : c.digest = bindingDigest g s := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- An accepted certificate has `n` labels and `n` parents, the source is a vertex, every edge
has both ends below `n`, and the labels of the vertices below `n` are those of the array. -/
theorem check_shape (h : check g s c = true) :
    s < g.n ∧ c.dist.size = g.n ∧ c.parent.size = g.n ∧
      (∀ u v, (u, v) ∈ g.edges → u < g.n ∧ v < g.n) := by
  have hc := checkCore_of_check h
  obtain ⟨hs, hd, hp, _, _⟩ := checkCore_facts hc
  exact ⟨hs, hd, hp, fun _ _ he => edge_in_range hc he⟩

theorem distAt_of_lt {v : Nat} (hv : v < c.dist.size) : c.dist[v]? = some (distAt c v) := by
  unfold distAt
  rw [Array.getElem?_eq_getElem hv]

/-- H5: a graph without vertices has no source, and every certificate for it is rejected. -/
theorem check_empty (hn : g.n = 0) : check g s c = false := by
  cases h : check g s c with
  | false => rfl
  | true =>
    have := (check_shape h).1
    omega

end CertifyingBfs
