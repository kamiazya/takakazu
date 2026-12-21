import Evident.Verification.Assurance

/-!
# The assumptions adopted, per requirement

One function computes the assumptions that a verdict under allowed assumptions may rest on, for
each requirement: `adoptedBy`. The selection with allowed assumptions (`Candidate.adopted`) and
the check of a plan under a policy (`Plan.checkUnder`, its `Generated.adopted`) read this one
function, so that what a selection records and what generated code carries are computed alike.

It is an over-approximation: for a requirement it lists every allowed name that a claim the
requirement reads carries, whether or not that claim is the one that serves the requirement. It
never lists fewer names than the verdict needs (`mem_adoptedBy`).
-/

namespace Evidentc.Realization

open Evident.Verification

/-- For each requirement of `p`, the assumptions that a claim it reads carries and that it
allows, each once. An over-approximation: it may list a name the verdict does not need, never
fewer than it needs. -/
def adoptedBy (cs : List Assurance.Claim) (p : Assurance.AllowingProfile) :
    List (Assurance.AllowingRequirement × List String) :=
  p.map fun r => (r, ((cs.filter r.toRequirement.reads).flatMap fun k =>
    k.carried.filter (r.allowed.contains ·)).eraseDups)

/-- All adopted names, each once. -/
def adoptedNames (a : List (Assurance.AllowingRequirement × List String)) : List String :=
  (a.flatMap (·.2)).eraseDups

/-- The requirements of `adoptedBy cs p` are those of `p`, in order. -/
theorem adoptedBy_fst (cs : List Assurance.Claim) (p : Assurance.AllowingProfile) :
    (adoptedBy cs p).map (·.1) = p := by
  simp [adoptedBy, List.map_map, Function.comp_def]

/-- A name adopted for a requirement is allowed by it and carried by a claim that it reads. -/
theorem mem_adoptedBy {cs : List Assurance.Claim} {p : Assurance.AllowingProfile}
    {e : Assurance.AllowingRequirement × List String} (he : e ∈ adoptedBy cs p) :
    e.1 ∈ p ∧ ∀ a ∈ e.2, a ∈ e.1.allowed ∧
      ∃ k ∈ cs, e.1.toRequirement.reads k = true ∧ a ∈ k.carried := by
  unfold adoptedBy at he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
  refine ⟨hr, fun a ha => ?_⟩
  simp only [List.mem_eraseDups, List.mem_flatMap, List.mem_filter, List.contains_iff_mem] at ha
  obtain ⟨k, ⟨hk, hrk⟩, hak, har⟩ := ha
  exact ⟨har, k, hk, hrk, hak⟩

/-- A name in `adoptedNames a` is adopted for some requirement of `a`. -/
theorem mem_adoptedNames {a : List (Assurance.AllowingRequirement × List String)} {n : String} :
    n ∈ adoptedNames a ↔ ∃ e ∈ a, n ∈ e.2 := by
  simp [adoptedNames, List.mem_eraseDups, List.mem_flatMap]

end Evidentc.Realization
