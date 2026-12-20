import Governance.Canon
import Governance.Model

/-!
# The dependency-closure check

Three criteria of the policy (`core.dependency-closure`, `std.dependency-closure` and
`math.dependency-closure`) ask that everything a result depends on, directly or not, lie
within a stated set of packages. This module checks that against a dependency graph that a
collector supplies, and proves that the check agrees with reachability in that graph.

The graph lists, for every package, the packages it requires directly. A package that is
reachable but has no entry makes the graph incomplete, and an incomplete graph never passes:
what is not known is not assumed to be allowed. Cycles are allowed in the input and do not
change the answer; the closure is a fixpoint, computed with a bound on the number of steps
that is proven to suffice, so the check always terminates and never fails on a supplied graph
(`check_ne_failure`).

Whether the graph is true of the repository is outside the model, as for any collected fact.
-/

namespace Governance.Closure

/-- A dependency graph: for every package, the packages it requires directly. -/
structure Graph where
  entries : List (String × List String)
  deriving Repr

/-- The packages that `u` requires directly, over all its entries. -/
def Graph.succs (g : Graph) (u : String) : List String :=
  (g.entries.filter (·.1 == u)).flatMap (·.2)

/-- Whether the graph has an entry for `v`. -/
def Graph.known (g : Graph) (v : String) : Bool := g.entries.any (·.1 == v)

/-- Every package the graph names, as a requirer or as a requirement. -/
def Graph.names (g : Graph) : List String := g.entries.flatMap fun e => e.1 :: e.2

/-! ## Specification -/

/-- `u` requires `v` directly. -/
def Edge (g : Graph) (u v : String) : Prop := ∃ e ∈ g.entries, e.1 = u ∧ v ∈ e.2

/-- The graph has an entry for `v`. -/
def Known (g : Graph) (v : String) : Prop := ∃ e ∈ g.entries, e.1 = v

/-- `v` is reachable from the roots: a root, or required directly by a reachable package. -/
inductive Reach (g : Graph) (roots : List String) : String → Prop
  | root {v} : v ∈ roots → Reach g roots v
  | edge {u v} : Reach g roots u → Edge g u v → Reach g roots v

/-! ## The computation -/

/-- One step: the packages so far, and those they require directly. -/
def grow (g : Graph) (S : List String) : List String := Canon.canon (S ++ S.flatMap g.succs)

/-- Whether every direct requirement of a package in `S` is in `S`. -/
def closed (g : Graph) (S : List String) : Bool := (S.flatMap g.succs).all (S.contains ·)

/-- Grow `S` until it is closed, in at most `n` steps; `none` when the steps run out. -/
def iterate (g : Graph) : Nat → List String → Option (List String)
  | 0, _ => none
  | n + 1, S => if closed g S then some S else iterate g n (grow g S)

/-- The packages the closure can contain: the roots and the names of the graph. -/
def bound (g : Graph) (roots : List String) : List String := Canon.canon (roots ++ g.names)

/-- The closure of the roots: every package reachable from them. -/
def closure (g : Graph) (roots : List String) : Option (List String) :=
  iterate g ((bound g roots).length + 1) (Canon.canon roots)

/-- The verdict of the check, in order of precedence. -/
inductive Verdict where
  /-- Every reachable package is known and allowed. -/
  | ok
  /-- These reachable packages have no entry in the graph. -/
  | incomplete (unknown : List String)
  /-- The graph is complete, and these reachable packages are not allowed. -/
  | forbidden (packages : List String)
  /-- The closure was not computed (never happens: `check_ne_failure`). -/
  | failure
  deriving DecidableEq, Repr

/-- Check that everything reachable from the roots is known and is a root or allowed. -/
def check (g : Graph) (roots allowed : List String) : Verdict :=
  match closure g roots with
  | none => .failure
  | some T =>
    if !(T.filter (!g.known ·)).isEmpty then .incomplete (T.filter (!g.known ·))
    else if (T.filter fun v => !roots.contains v && !allowed.contains v).isEmpty then .ok
    else .forbidden (T.filter fun v => !roots.contains v && !allowed.contains v)

/-- The packages each closure criterion allows besides the roots (the result's own package),
by destination; `none` for a destination with no closure criterion. Lean core is not a Lake
package and never appears in the graph.

A shared core allows its own package (`evidentc`, `evident`): a result for it is
incubated by any route of the placement policy (an experiment or a branch whose package
requires that package, an external research repository, or a branch at its destination path),
its closure is computed where it is placed, and once admitted it is part of that package.
Allowing a package does not allow what it requires: the check walks through it, so
`evidentc` passes only while it requires nothing beyond `evident` (`Example`).

Shared mathematics also allows `evident`, so that a result built on mathlib can use the
lightweight shared library; it still forbids `evidentc`, the compiler (version 4). -/
def allowedFor : Destination → Option (List String)
  | .evidentcCore => some ["evidentc", "evident"]
  | .evidentStdCore => some ["evident"]
  | .sharedMath =>
    some ["mathlib", "plausible", "LeanSearchClient", "importGraph", "proofwidgets", "aesop",
      "Qq", "batteries", "Cli", "evident"]
  | _ => none

/-! ## Correctness -/

theorem mem_succs {g : Graph} {u v : String} : v ∈ g.succs u ↔ Edge g u v := by
  simp only [Graph.succs, List.mem_flatMap, List.mem_filter, beq_iff_eq, Edge]
  constructor
  · rintro ⟨e, ⟨he, rfl⟩, hv⟩; exact ⟨e, he, rfl, hv⟩
  · rintro ⟨e, he, rfl, hv⟩; exact ⟨e, ⟨he, rfl⟩, hv⟩

theorem known_iff {g : Graph} {v : String} : g.known v = true ↔ Known g v := by
  simp [Graph.known, Known]

theorem mem_grow {g : Graph} {S : List String} {v : String} :
    v ∈ grow g S ↔ v ∈ S ∨ ∃ u ∈ S, Edge g u v := by
  simp only [grow, Canon.mem_canon, List.mem_append, List.mem_flatMap, mem_succs]

theorem closed_iff {g : Graph} {S : List String} :
    closed g S = true ↔ ∀ u ∈ S, ∀ v, Edge g u v → v ∈ S := by
  simp only [closed, List.all_eq_true, List.mem_flatMap, mem_succs, List.contains_iff_mem]
  constructor
  · intro h u hu v he; exact h v ⟨u, hu, he⟩
  · rintro h v ⟨u, hu, he⟩; exact h u hu v he

/-- Whatever `iterate` returns is exactly the set of reachable packages, provided it starts
from reachable packages that include the roots. -/
theorem mem_iterate {g : Graph} {roots : List String} :
    ∀ {n : Nat} {S T : List String}, (∀ v ∈ S, Reach g roots v) → (∀ v ∈ roots, v ∈ S) →
      iterate g n S = some T → ∀ v, v ∈ T ↔ Reach g roots v
  | 0, _, _, _, _, h => by simp [iterate] at h
  | n + 1, S, T, hS, hr, h => by
    unfold iterate at h
    split at h
    · rename_i hc
      cases h
      intro v
      refine ⟨hS v, fun hv => ?_⟩
      induction hv with
      | root hv => exact hr _ hv
      | edge _ he ih => exact closed_iff.mp hc _ ih _ he
    · refine mem_iterate (fun v hv => ?_) (fun v hv => mem_grow.mpr (.inl (hr v hv))) h
      rcases mem_grow.mp hv with hv | ⟨u, hu, he⟩
      · exact hS v hv
      · exact .edge (hS u hu) he

theorem nodup_canon (xs : List String) : (Canon.canon xs).Nodup :=
  (Canon.canon_sorted xs).imp fun {a b} (h : a < b) (e : a = b) => String.lt_irrefl a (e ▸ h)

theorem length_le_of_subset {α} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₁ ⊆ l₂ → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hn, hs => by
    have ⟨hat, hnt⟩ := List.nodup_cons.mp hn
    have ha : a ∈ l₂ := hs (List.mem_cons_self ..)
    have ht : t ⊆ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (h : x = a) => hat (h ▸ hx))).mpr (hs (List.mem_cons_of_mem _ hx))
    have := length_le_of_subset hnt ht
    rw [List.length_erase_of_mem ha] at this
    have : 0 < l₂.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem edge_mem_universe {g : Graph} {roots : List String} {u v : String} (he : Edge g u v) :
    v ∈ bound g roots := by
  obtain ⟨e, he, _, hv⟩ := he
  simp only [bound, Canon.mem_canon, List.mem_append, Graph.names, List.mem_flatMap]
  exact .inr ⟨e, he, List.mem_cons_of_mem _ hv⟩

/-- The bound on the steps suffices: from a set without duplicates inside the universe,
`iterate` reaches a closed set before the steps run out. -/
theorem iterate_isSome {g : Graph} {roots : List String} :
    ∀ {n : Nat} {S : List String}, S.Nodup → S ⊆ bound g roots →
      (bound g roots).length - S.length < n → (iterate g n S).isSome
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, S, hn, hs, hl => by
    unfold iterate
    split
    · rfl
    · rename_i hc
      have hsub : grow g S ⊆ bound g roots := fun v hv => by
        rcases mem_grow.mp hv with hv | ⟨u, _, he⟩
        · exact hs hv
        · exact edge_mem_universe he
      obtain ⟨u, hu, v, he, hv⟩ : ∃ u ∈ S, ∃ v, Edge g u v ∧ v ∉ S := by
        rw [closed_iff] at hc
        exact Classical.byContradiction fun h =>
          hc fun u hu v he => Classical.byContradiction fun hv => h ⟨u, hu, v, he, hv⟩
      have hgrow : S.length + 1 ≤ (grow g S).length := by
        have := length_le_of_subset (l₁ := v :: S) (List.nodup_cons.mpr ⟨hv, hn⟩)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact mem_grow.mpr (.inr ⟨u, hu, he⟩)
            · exact mem_grow.mpr (.inl hx))
        simpa using this
      have hu' : (grow g S).length ≤ (bound g roots).length :=
        length_le_of_subset (nodup_canon _) hsub
      exact iterate_isSome (nodup_canon _) hsub (by omega)

theorem closure_isSome (g : Graph) (roots : List String) : (closure g roots).isSome :=
  iterate_isSome (nodup_canon _)
    (fun v hv => by
      simp only [bound, Canon.mem_canon, List.mem_append]
      exact .inl (Canon.mem_canon.mp hv))
    (by omega)

theorem mem_closure {g : Graph} {roots T : List String} (h : closure g roots = some T) :
    ∀ v, v ∈ T ↔ Reach g roots v :=
  mem_iterate (n := (bound g roots).length + 1)
    (fun _ hv => .root (Canon.mem_canon.mp hv))
    (fun _ hv => Canon.mem_canon.mpr hv) h

/-- The check never fails on a supplied graph. -/
theorem check_ne_failure (g : Graph) (roots allowed : List String) :
    check g roots allowed ≠ .failure := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (closure_isSome g roots)
  unfold check; rw [hT]; simp only
  split
  · exact Verdict.noConfusion
  · split <;> exact Verdict.noConfusion

/-- **The closure check agrees with reachability.** It passes exactly when every package
reachable from the roots has an entry and is a root or allowed. -/
theorem check_ok_iff {g : Graph} {roots allowed : List String} :
    check g roots allowed = .ok ↔
      ∀ v, Reach g roots v → Known g v ∧ (v ∈ roots ∨ v ∈ allowed) := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (closure_isSome g roots)
  have hm := mem_closure hT
  unfold check; rw [hT]; simp only
  have hu : (T.filter (!g.known ·)).isEmpty = true ↔ ∀ v, Reach g roots v → Known g v := by
    simp only [List.isEmpty_iff, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false]
    constructor
    · intro h v hv; exact known_iff.mp (by simpa using h v ((hm v).mpr hv))
    · intro h v hv; simpa using known_iff.mpr (h v ((hm v).mp hv))
  have hf : (T.filter fun v => !roots.contains v && !allowed.contains v).isEmpty = true ↔
      ∀ v, Reach g roots v → v ∈ roots ∨ v ∈ allowed := by
    simp only [List.isEmpty_iff, List.filter_eq_nil_iff, Bool.and_eq_true, Bool.not_eq_true',
      Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_iff_mem, not_and]
    constructor
    · intro h v hv
      by_cases hr : v ∈ roots
      · exact .inl hr
      · exact .inr (Classical.byContradiction fun ha =>
          absurd (h v ((hm v).mpr hv) (by simpa using hr)) (by simpa using ha))
    · intro h v hv hr
      rcases h v ((hm v).mp hv) with h | h
      · exact absurd (List.contains_iff_mem.mpr h) (by rw [hr]; decide)
      · simpa using List.contains_iff_mem.mpr h
  by_cases h1 : (T.filter (!g.known ·)).isEmpty = true
  · have h1' : ¬ (!(T.filter (!g.known ·)).isEmpty) = true := by simp [h1]
    rw [if_neg h1']
    by_cases h2 : (T.filter fun v => !roots.contains v && !allowed.contains v).isEmpty = true
    · rw [if_pos h2]
      exact iff_of_true rfl fun v hv => ⟨hu.mp h1 v hv, hf.mp h2 v hv⟩
    · rw [if_neg h2]
      exact iff_of_false Verdict.noConfusion fun h => h2 (hf.mpr fun v hv => (h v hv).2)
  · have h1' : (!(T.filter (!g.known ·)).isEmpty) = true := by simpa using h1
    rw [if_pos h1']
    exact iff_of_false Verdict.noConfusion fun h => h1 (hu.mpr fun v hv => (h v hv).1)

/-! ## Concrete closures

The rule of each shared core on small graphs. An experiment that requires the destination's
own package, and nothing else, is allowed; one that also requires mathlib or another
experiment is forbidden, as is one that requires the package of the other core; shared
mathematics allows mathlib and `evident` but not `evidentc`; and an
`evidentc` that required mathlib would make the experiment forbidden, because the check walks
through the packages it allows. -/

namespace Example

/-- The shared packages as the repository has them: `evidentc` requires `evident`, which
requires nothing. -/
def shared : List (String × List String) := [("evidentc", ["evident"]), ("evident", [])]

/-- The closure of the experiment package `exp/package`, which requires `reqs`, for `d`. -/
def verdict (d : Destination) (reqs : List String)
    (rest : List (String × List String) := shared) : Verdict :=
  check ⟨("exp/package", reqs) :: rest⟩ ["exp/package"] ((allowedFor d).getD [])

theorem evidentcCore_allows_evidentc : verdict .evidentcCore ["evidentc"] = .ok := by decide

theorem evidentcCore_forbids_mathlib :
    verdict .evidentcCore ["evidentc", "mathlib"] (("mathlib", []) :: shared) =
      .forbidden ["mathlib"] := by decide

theorem evidentcCore_forbids_experiment :
    verdict .evidentcCore ["evidentc", "other/package"] (("other/package", ["evidentc"]) :: shared) =
      .forbidden ["other/package"] := by decide

theorem evidentcCore_forbids_through_evidentc :
    verdict .evidentcCore ["evidentc"]
      [("evidentc", ["evident", "mathlib"]), ("evident", []), ("mathlib", [])] =
      .forbidden ["mathlib"] := by decide

theorem evidentStdCore_allows_evident : verdict .evidentStdCore ["evident"] = .ok := by
  decide

theorem evidentStdCore_forbids_evidentc :
    verdict .evidentStdCore ["evidentc"] = .forbidden ["evidentc"] := by decide

theorem sharedMath_allows_mathlib_and_evident :
    verdict .sharedMath ["mathlib", "evident"] (("mathlib", []) :: shared) = .ok := by decide

theorem sharedMath_forbids_evidentc :
    verdict .sharedMath ["mathlib", "evidentc"] (("mathlib", []) :: shared) =
      .forbidden ["evidentc"] := by decide

theorem sharedMath_forbids_through_evident :
    verdict .sharedMath ["evident"] [("evident", ["evidentc"]), ("evidentc", [])] =
      .forbidden ["evidentc"] := by decide

end Example

end Governance.Closure
