import Evidentc.GenerationRequest

/-!
# Single-target requests are judged as before

`ValidOld` is the structure `Valid` of `Evidentc.GenerationRequest` at
`6e531c70cece6e6f861e179bffc7575d46e41d98` (before per-target exports), copied with its
contract-glue conditions over the request-wide `glueNames` and `apiGlueNames`, which the module
keeps. `check_eq_nil_iff_old` shows that for a request whose generated files all have one output
target, `check` accepts exactly the requests that the earlier `Valid` describes: the per-target
rules change nothing for such a request. (The lists of violations may differ in one respect:
`duplicateGlue` now carries the target.)
-/

open Evidentc Evidentc.GenerationRequest

namespace Compat

/-- `Valid` at the base, copied. -/
structure ValidOld (has : Lean.Name → Bool) (tree : List String) (r : GenerationRequest) :
    Prop where
  pathsNodup : r.paths.Nodup
  handNodup : r.handWritten.Nodup
  namesNodup : ∀ f ∈ r.generated, (f.exports.map (·.name)).Nodup
  glueNodup : r.glueNames.Nodup
  declsExportable : ∀ n ∈ r.decls, has n = true
  generatedPresent : ∀ p ∈ r.paths, p ∈ tree
  disjoint : ∀ p ∈ r.paths, p ∉ r.handWritten
  covered : ∀ p ∈ tree, p ∈ r.paths ∨ p ∈ r.handWritten
  handPresent : ∀ p ∈ r.handWritten, p ∈ tree
  enforced : ∀ f ∈ r.generated, ∀ e ∈ f.exports, ∀ g ∈ e.enforcedBy, g ∈ r.glueNames
  apiEnforcedByApi : ∀ f ∈ r.generated, ∀ e ∈ f.exports, ∀ g ∈ e.enforcedBy,
    e.role = .api → g ∈ r.glueNames → g ∈ r.apiGlueNames
  notSelfEnforced : ∀ f ∈ r.generated, ∀ e ∈ f.exports, e.source.isGlue → e.name ∉ e.enforcedBy

variable {r : GenerationRequest} {t : String}

theorem glueIn_of_target (h : ∀ f ∈ r.generated, f.target = t) :
    r.glueIn t = r.exports.filter (·.source.isGlue) := by
  unfold glueIn exports
  rw [List.filter_eq_self.mpr (fun f hf => by simpa using h f hf)]
  induction r.generated with
  | nil => rfl
  | cons f fs ih => simp [List.flatMap_cons, List.filter_append, ih]

theorem boundGlue_of_target (h : ∀ f ∈ r.generated, f.target = t) (g : String) :
    r.boundGlue t g = r.exports.filter fun e => e.source.isGlue ∧ e.name = g := by
  have hs : (r.glueIn t).filter (·.name = g) =
      r.exports.filter fun e => e.source.isGlue ∧ e.name = g := by
    rw [glueIn_of_target h, List.filter_filter]
    congr 1; funext e; simp [Bool.and_comm]
  unfold boundGlue; rw [hs]; simp

theorem glueNamesIn_of_target (h : ∀ f ∈ r.generated, f.target = t) :
    r.glueNamesIn t = r.glueNames := by
  unfold glueNamesIn glueNames; rw [glueIn_of_target h]

theorem valid_iff_old (has : Lean.Name → Bool) (tree : List String)
    (h : ∀ f ∈ r.generated, f.target = t) : Valid has tree r ↔ ValidOld has tree r := by
  have hb := boundGlue_of_target h
  have hn : ∀ f ∈ r.generated, r.glueNamesIn f.target = r.glueNames := fun f hf => by
    rw [h f hf, glueNamesIn_of_target h]
  have hglue : (∀ f ∈ r.generated, (r.glueNamesIn f.target).Nodup) ↔ r.glueNames.Nodup := by
    constructor
    · intro hv
      cases hg : r.generated with
      | nil => simp [glueNames, exports, hg]
      | cons f fs =>
        have hf : f ∈ r.generated := by simp [hg]
        exact hn f hf ▸ hv f hf
    · intro ho f hf; rw [hn f hf]; exact ho
  have hmem : ∀ g, r.boundGlue t g ≠ [] ↔ g ∈ r.glueNames := fun g => by
    rw [hb]; simp [glueNames, List.filter_eq_nil_iff, and_assoc]
  have hapi : ∀ g, (∃ b ∈ r.boundGlue t g, b.role = .api) ↔ g ∈ r.apiGlueNames := fun g => by
    rw [hb]; simp [apiGlueNames]
    constructor
    · rintro ⟨b, ⟨hbe, hg, rfl⟩, hr⟩; exact ⟨b, ⟨hbe, hg, hr⟩, rfl⟩
    · rintro ⟨b, ⟨hbe, hg, hr⟩, rfl⟩; exact ⟨b, ⟨hbe, hg, rfl⟩, hr⟩
  constructor
  · intro v
    refine ⟨v.pathsNodup, v.handNodup, v.namesNodup, hglue.mp v.glueNodup, v.declsExportable,
      v.generatedPresent, v.disjoint, v.covered, v.handPresent, ?_, ?_, v.notSelfEnforced⟩
    · intro f hf e he g hg
      exact (hmem g).mp (h f hf ▸ v.enforced f hf e he g hg)
    · intro f hf e he g hg ha hgl
      have := v.apiEnforcedByApi f hf e he g hg ha
      rw [h f hf] at this
      exact (hapi g).mp (this ((hmem g).mpr hgl))
  · intro v
    refine ⟨v.pathsNodup, v.handNodup, v.namesNodup, hglue.mpr v.glueNodup, v.declsExportable,
      v.generatedPresent, v.disjoint, v.covered, v.handPresent, ?_, ?_, v.notSelfEnforced, ?_, ?_⟩
    · intro f hf e he g hg
      rw [h f hf]; exact (hmem g).mpr (v.enforced f hf e he g hg)
    · intro f hf e he g hg ha hne
      rw [h f hf] at hne ⊢
      exact (hapi g).mpr (v.apiEnforcedByApi f hf e he g hg ha ((hmem g).mp hne))
    · intro f hf _ _ f' hf' _ _ ht
      exact absurd ((h f' hf').trans (h f hf).symm) ht
    · intro _ _ _ _ _ _ _ f₁ h₁ f₂ h₂ _ _
      exact (h f₁ h₁).trans (h f₂ h₂).symm

/-- For a request whose generated files all have one output target, `check` accepts exactly the
requests that `Valid` described before per-target exports. -/
theorem check_eq_nil_iff_old (has : Lean.Name → Bool) (tree : List String)
    (h : ∀ f ∈ r.generated, f.target = t) : check has tree r = [] ↔ ValidOld has tree r :=
  (check_eq_nil_iff has tree r).trans (valid_iff_old has tree h)

end Compat

#print axioms Compat.valid_iff_old
#print axioms Compat.check_eq_nil_iff_old
