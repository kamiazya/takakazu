import ClaimLevels.WaveGrid

/-!
# (e) Evidence that is missing, deleted or corrupted

A manifest is the list of subject claims of `Subject.lean`. `Below cs' cs` says that `cs'` is
a weakening of `cs`: each claim of `cs'` has a claim of `cs` with the same id and subject and a
status at least as strong. Deleting claims (`below_of_subset`) and lowering a status are
weakenings.

* `not_satisfied_of_below`: a weakening never turns an unmet requirement into a met one, through
  every chain of links and every choice of bridge claims. It rests on the monotonicity of
  `combineStatus` in each premise's status (`combineStatus_mono`).

This is a property of the checker, not of the record. A corruption that is not a weakening can
upgrade, and the controls below show three: a raised status, a claim moved to a subject with
more links out of it, and a renamed claim. The existing checkers of evident are not monotone
under deletion either: `Assurance.check` reads the first claim with an id, so deleting a
refuted duplicate upgrades; `SupportRequirement.Satisfied` fails closed on a refuted support,
so deleting the counterexample upgrades. A checker that lets a refuted record block cannot be
monotone under deletion; only the integrity of the record (that nothing was deleted, raised or
moved) can make that block hold.
-/

namespace ClaimLevels.Integrity

open ClaimLevels
open Evident.Verification.Assurance (Status Claim choices derive combineStatus meetAll)

/-- `cs'` is a weakening of `cs`. -/
def Below (cs' cs : List SubjectClaim) : Prop :=
  ∀ c' ∈ cs', ∃ c ∈ cs, c.id = c'.id ∧ c.subject = c'.subject ∧ c'.status ≤ c.status

theorem below_of_subset {cs' cs : List SubjectClaim} (h : cs' ⊆ cs) : Below cs' cs :=
  fun c' hc' => ⟨c', h hc', rfl, rfl, Status.le_refl _⟩

/-- Each claim of `xs` is dominated by one of `ys`. -/
def Dominated (xs ys : List StdClaim) : Prop := ∀ x ∈ xs, ∃ y ∈ ys, x.status ≤ y.status

/-- Two lists of claims of the same length, pointwise weaker. -/
inductive Pointwise : List StdClaim → List StdClaim → Prop
  | nil : Pointwise [] []
  | cons {a b : StdClaim} {as bs : List StdClaim} :
      a.status ≤ b.status → Pointwise as bs → Pointwise (a :: as) (b :: bs)

theorem meet_mono {a a' b b' : Status} (ha : a ≤ a') (hb : b ≤ b') :
    a.meet b ≤ a'.meet b' :=
  Status.le_meet (Status.le_trans (Status.meet_le_left _ _) ha)
    (Status.le_trans (Status.meet_le_right _ _) hb)

theorem meetAll_mono {as bs : List StdClaim} (h : Pointwise as bs) : meetAll as ≤ meetAll bs := by
  induction h with
  | nil => exact Status.le_refl _
  | cons hab _ ih =>
    simp only [meetAll, List.foldr_cons] at *
    exact meet_mono hab ih

/-- `combineStatus` is monotone in each premise's status. -/
theorem combineStatus_mono {as bs : List StdClaim} (h : Pointwise as bs) :
    combineStatus as ≤ combineStatus bs := by
  cases h with
  | nil => exact Status.le_refl _
  | cons hab hrest =>
    simp only [combineStatus, List.isEmpty_cons, Bool.false_eq_true, ite_false]
    exact meetAll_mono (.cons hab hrest)

theorem named_below {cs' cs : List SubjectClaim} (h : Below cs' cs) (p : String) :
    Dominated (named cs' p) (named cs p) := by
  intro x hx
  simp only [named, List.mem_map, List.mem_filter, beq_iff_eq] at hx
  obtain ⟨c', ⟨hc', hid⟩, rfl⟩ := hx
  obtain ⟨c, hc, hi, _, hle⟩ := h c' hc'
  refine ⟨c.toStd, ?_, hle⟩
  simp only [named, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨c, ⟨hc, hi.trans hid⟩, rfl⟩

theorem leaves_below {cs' cs : List SubjectClaim} (h : Below cs' cs) (i : String)
    (σ : Subject) : Dominated (leaves cs' i σ) (leaves cs i σ) := by
  intro x hx
  obtain ⟨c', hc', hi, hs, rfl⟩ := mem_leaves.1 hx
  obtain ⟨c, hc, hid, hsub, hle⟩ := h c' hc'
  exact ⟨c.toStd, mem_leaves.2 ⟨c, hc, hid.trans hi, hsub.trans hs, rfl⟩, hle⟩

theorem choices_below {f g : String → List StdClaim} (h : ∀ p, Dominated (f p) (g p)) :
    ∀ (ps : List String), ∀ xs ∈ choices (ps.map f), ∃ ys ∈ choices (ps.map g), Pointwise xs ys
  | [], xs, hx => by
    simp only [List.map_nil, choices, List.mem_singleton] at hx
    subst hx
    exact ⟨[], by simp [choices], .nil⟩
  | p :: ps, xs, hx => by
    simp only [List.map_cons, choices, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨a, ha, rest, hrest, rfl⟩ := hx
    obtain ⟨b, hb, hab⟩ := h p a ha
    obtain ⟨ys, hys, hpw⟩ := choices_below h ps rest hrest
    refine ⟨b :: ys, ?_, .cons hab hpw⟩
    simp only [List.map_cons, choices, List.mem_flatMap, List.mem_map]
    exact ⟨b, hb, ys, hys, rfl⟩

theorem carry_below {cs' cs : List SubjectClaim} (h : Below cs' cs) (l : Link)
    {c' c : StdClaim} (hle : c'.status ≤ c.status) :
    Dominated (carry cs' l c') (carry cs l c) := by
  intro x hx
  simp only [carry, List.mem_map] at hx
  obtain ⟨ps', hps', rfl⟩ := hx
  obtain ⟨ps, hps, hpw⟩ := choices_below (named_below h) l.premises ps' hps'
  refine ⟨_, List.mem_map.2 ⟨ps, hps, rfl⟩, ?_⟩
  exact combineStatus_mono (.cons hle hpw)

theorem derivations_below {ls : List Link} {cs' cs : List SubjectClaim} (h : Below cs' cs)
    (i : String) (n : Nat) (σ : Subject) :
    Dominated (derivations ls cs' i n σ) (derivations ls cs i n σ) := by
  induction n generalizing σ with
  | zero => exact leaves_below h i σ
  | succ n ih =>
    intro x hx
    simp only [derivations, List.mem_append, List.mem_flatMap] at hx
    rcases hx with hx | ⟨l, hl, hx⟩
    · obtain ⟨y, hy, hle⟩ := leaves_below h i σ x hx
      exact ⟨y, by simp only [derivations, List.mem_append]; exact .inl hy, hle⟩
    · by_cases hσ : l.dst = σ
      · simp only [hσ, ite_true, List.mem_flatMap] at hx
        obtain ⟨c', hc', hx⟩ := hx
        obtain ⟨c, hc, hcle⟩ := ih l.src c' hc'
        obtain ⟨y, hy, hle⟩ := carry_below h l hcle x hx
        refine ⟨y, ?_, hle⟩
        simp only [derivations, List.mem_append, List.mem_flatMap]
        exact .inr ⟨l, hl, by simp only [hσ, ite_true, List.mem_flatMap]; exact ⟨c, hc, hy⟩⟩
      · simp [hσ] at hx

/-- A weakening of the claims (deleting claims, lowering statuses) never turns an unmet
requirement into a met one. -/
theorem not_satisfied_of_below {ls : List Link} {cs' cs : List SubjectClaim} {r : Requirement}
    (h : Below cs' cs) (hu : ¬ r.Satisfied ls cs) : ¬ r.Satisfied ls cs' :=
  fun ⟨d, hd, hle⟩ =>
    let ⟨e, he, hde⟩ := derivations_below h r.claim ls.length r.subject d hd
    hu ⟨e, he, Status.le_trans hle hde⟩

/-! ## Controls on wave-grid's claims -/

/-- `cs` with the status of the claim `i` replaced by `s` (any value). -/
def setStatus (i : String) (s : Status) (cs : List SubjectClaim) : List SubjectClaim :=
  cs.map fun c => if c.id = i then { c with status := s } else c

/-- `cs` with the subject of the claim `i` replaced by `σ`. -/
def setSubject (i : String) (σ : Subject) (cs : List SubjectClaim) : List SubjectClaim :=
  cs.map fun c => if c.id = i then { c with subject := σ } else c

def evalWith (cs : List SubjectClaim) (spec : String) : Except String Bool :=
  (Requirement.parse spec).map (·.holds links cs)

-- Negative control: lowering the semantics claim from assumed to unknown (a weakening) makes
-- the carried claim unmet.
#guard evalWith WaveGrid.claims "program_matches_stencil@env:rust=assumed" matches .ok true
#guard evalWith (setStatus "rust_semantics_faithful" .unknown WaveGrid.claims)
    "program_matches_stencil@env:rust=assumed" matches .ok false
-- Deleting the printer claim, likewise.
#guard evalWith (WaveGrid.claims.filter (·.id != "rust_printer_faithful"))
    "program_matches_stencil@env:rust=assumed" matches .ok false

-- Corruptions that are not weakenings, and upgrade.
-- A raised status: the semantics and printer claims recorded as proven.
#guard evalWith WaveGrid.claims "program_matches_stencil@env:rust=proven" matches .ok false
#guard evalWith (setStatus "rust_printer_faithful" .proven
    (setStatus "rust_semantics_faithful" .proven WaveGrid.claims))
    "program_matches_stencil@env:rust=proven" matches .ok true
-- A moved subject: `stability`, about the exact model, recorded at `finite:any`.
#guard evalWith WaveGrid.claims "stability@env:wgsl=assumed" matches .ok false
#guard evalWith (setSubject "stability" (.finite .any) WaveGrid.claims)
    "stability@env:wgsl=assumed" matches .ok true
-- A renamed claim: the tested `cpu_matches_reference` recorded as `gpu_values_other_platforms`.
#guard evalWith WaveGrid.claims "gpu_values_other_platforms@env:wgsl=tested" matches .ok false
#guard evalWith (WaveGrid.claims.map fun c =>
      if c.id = "cpu_matches_reference" then
        { c with id := "gpu_values_other_platforms", subject := .env .wgsl } else c)
    "gpu_values_other_platforms@env:wgsl=tested" matches .ok true

/-! ## Deletion in evident's own checkers -/

open Evident.Verification.Assurance (Conclusion SupportRequirement)

private def std (id : String) (status : Status) : Claim :=
  { id, status, evidence := "", scope := "", premises := [], assumptions := [] }

/-- `Assurance.check` reads the first claim with an id: deleting a refuted duplicate turns
unmet into met. Its guarantee rests on ids being unique, a property of the record. -/
theorem assurance_deletion_upgrades :
    (({ claim := "x", required := .proven } : Evident.Verification.Assurance.Requirement).holds
        [std "x" .refuted, std "x" .proven]) = false ∧
      (({ claim := "x", required := .proven } : Evident.Verification.Assurance.Requirement).holds
        [std "x" .proven]) = true := by
  decide

/-- `SupportRequirement.Satisfied` fails closed on a refuted support: deleting the
counterexample turns unmet into met. -/
theorem supports_deletion_upgrades :
    (({ conclusion := "x", required := .proven, allowed := [] } : SupportRequirement).holds
        [(Conclusion.ofClaim (std "x" .proven)).addSupports [(std "x" .refuted).support]])
        = false ∧
      (({ conclusion := "x", required := .proven, allowed := [] } : SupportRequirement).holds
        [Conclusion.ofClaim (std "x" .proven)]) = true := by
  decide

end ClaimLevels.Integrity
