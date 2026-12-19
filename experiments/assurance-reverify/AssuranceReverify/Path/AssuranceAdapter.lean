import Evident.Verification.Assurance

/-!
# An adapter from the selection path to the assurance model

Copied from `Evidentc/Realization/AssuranceAdapter.lean` at `d2e097d` (research branch of the
assured selection) and connected to the assurance model of `main` at `e4d2205`. The changes from
the copy: the namespace; `Satisfied.witness` re-proved through `Requirement.Serves`;
`Satisfied.supporting` (every supporting claim reaches the level) removed, since it is false on
`main`, and `Satisfied.serving` (the witness and every claim over its range) and
`Satisfied.wellRanged` added. No rule of the model is restated here.

The selection path asks one question of the evidence: do the claims at hand meet these
requirements? This module puts the question in the types of
`Evident.Verification.Assurance` and returns the model's answer. It converts data and calls
the model. It defines no rule of its own: whether a claim supports a requirement, whether a
range covers another, whether an assumption is allowed, whether a refutation applies and
whether the claims are complete are decided by `Assurance.checkAllowing` and
`Assurance.checkAllowingComplete`, and the reasons reported are the values of
`Assurance.Requirement.refusals`.

* `Evidence` is the claims at hand, an inventory of them when the issuer supplied one, and
  whether the request requires one. An inventory of the model is a total function, so the
  model's type cannot say "no inventory": the `Option` here is what carries that state.
* `unmet evidence profile` is the list of what is not met. With an inventory it is the
  model's complete check. Without one it is `missingInventory` when an inventory is required,
  and the model's check without an inventory otherwise. A required and absent inventory never
  gives the result of the check without one (`unmet_of_missing`).
* `subject` and `requirement` build the requirement on the claim of a generated artifact: the
  subject is the site with the text of the generated code, so that a claim about other code is
  not read.
* `Asked` is the level that a request may ask: `proven`, `tested` or `assumed`. The model's
  `Status` also has `unknown` and `refuted`, which are results. `Asked.status` is the
  injection, and a requirement built here never asks for those two: neither the requirement on
  the claim of a generated artifact nor a further requirement of a request (`Further`).

The theorems restate, for `unmet`, what the model proves of its checks: `unmet_eq_nil_iff`
gives the meaning of "nothing unmet", and the others read off a satisfied requirement what it
says of the claims (`Satisfied.witness`, `Satisfied.serving`, `Satisfied.wellRanged`,
`Satisfied.no_refutation`).
-/

namespace AssuranceReverify.Path.AssuranceAdapter

open Evident.Verification
open Evident.Verification.Assurance
  (Claim Requirement AllowingRequirement AllowingProfile ClaimInventory Domain Status)

/-- The evidence of a request. -/
structure Evidence where
  /-- The claims at hand. -/
  claims : List Claim
  /-- The issuer's inventory of the claims, when one was supplied. -/
  inventory : Option ClaimInventory := none
  /-- Whether the request requires an inventory. -/
  inventoryRequired : Bool := false

/-- What is not met. -/
inductive Unmet where
  /-- The request requires an inventory and none was supplied. No check was made. -/
  | missingInventory
  /-- The model reports the requirement `r`. `reasons` is the model's
  `Requirement.refusals` for it. With an inventory, `counts` is the number of claims at hand
  that the requirement reads and the number that the inventory states. -/
  | requirement (r : AllowingRequirement) (reasons : List Assurance.Refusal)
      (counts : Option (Nat × Nat))
  deriving DecidableEq, Repr

/-- What the claims of `e` do not meet of the profile `p`, by the model. -/
def unmet (e : Evidence) (p : AllowingProfile) : List Unmet :=
  match e.inventory with
  | some inv =>
    (Assurance.checkAllowingComplete inv e.claims p).map fun r =>
      .requirement r (r.toRequirement.refusals r.allowed e.claims)
        (some (e.claims.countP r.toRequirement.reads, inv r.claim r.subject))
  | none =>
    if e.inventoryRequired then [.missingInventory]
    else
      (Assurance.checkAllowing e.claims p).map fun r =>
        .requirement r (r.toRequirement.refusals r.allowed e.claims) none

/-- The subject of generated code: the site and the text of the code. The subject is the
generated artifact itself, so a change of the printer's output changes the subject, and
evidence about the earlier text is no longer read. -/
def subject (site code : String) : String := site ++ ": " ++ code

/-- The level that a request may ask of the evidence. `unknown` and `refuted` are statuses of
a claim only: a request cannot ask for them. -/
inductive Asked where
  | proven
  | tested
  | assumed
  deriving DecidableEq, Repr

/-- The level asked, as a status of the model. -/
def Asked.status : Asked → Status
  | .proven => .proven
  | .tested => .tested
  | .assumed => .assumed

/-- No level that can be asked is `refuted`. -/
theorem Asked.status_ne_refuted (a : Asked) : a.status ≠ .refuted := by
  cases a <;> decide

/-- No level that can be asked is met by an `unknown` claim. -/
theorem Asked.not_le_unknown (a : Asked) : ¬ a.status ≤ .unknown := by
  cases a <;> decide

/-- No level that can be asked is met by a `refuted` claim. -/
theorem Asked.not_le_refuted (a : Asked) : ¬ a.status ≤ .refuted := by
  cases a <;> decide

/-- The requirement on the claim `claim` about the subject `subject`: the level, over the
range, with the allowed assumptions. -/
def requirement (claim : String) (level : Asked) (subject : String) (range : Domain)
    (allowed : List String) : AllowingRequirement where
  claim := claim
  required := level.status
  subject := some subject
  domain := some range
  allowed := allowed

/-- A further requirement of a request: a claim id and the level asked of it, with a subject
and a range when it has them. The level is one that can be asked (`Asked`), so a further
requirement cannot ask for `unknown` or `refuted` either. -/
structure Further where
  claim : String
  required : Asked
  subject : Option String := none
  domain : Option Domain := none
  deriving DecidableEq, Repr

/-- A further requirement as a requirement of the model. -/
def Further.toRequirement (f : Further) : Requirement where
  claim := f.claim
  required := f.required.status
  subject := f.subject
  domain := f.domain

/-- A profile: the requirement `own`, then the requirements `further`, each with nothing
allowed. -/
def profile (own : AllowingRequirement) (further : List Further) : AllowingProfile :=
  own :: further.map fun f => { toRequirement := f.toRequirement }

variable {e : Evidence} {p : AllowingProfile}

/-- **Nothing unmet.** Either an inventory was supplied and every requirement is satisfied
against it, by the model's complete check; or none was supplied, none is required, and every
requirement is satisfied, by the model's check. -/
theorem unmet_eq_nil_iff : unmet e p = [] ↔
    (∃ inv, e.inventory = some inv ∧
      ∀ r ∈ p, r.toRequirement.SatisfiedAllowingComplete inv r.allowed e.claims) ∨
    (e.inventory = none ∧ e.inventoryRequired = false ∧
      ∀ r ∈ p, r.toRequirement.SatisfiedAllowing r.allowed e.claims) := by
  unfold unmet
  cases hi : e.inventory with
  | some inv =>
    simp only [List.map_eq_nil_iff, Assurance.checkAllowingComplete_eq_nil_iff, Option.some.injEq,
      exists_eq_left', reduceCtorEq, false_and, or_false]
  | none =>
    cases hr : e.inventoryRequired <;>
      simp [Assurance.checkAllowing_eq_nil_iff]

/-- Nothing unmet: every requirement of the profile is satisfied under its own allowed
assumptions, in the model's sense. -/
theorem satisfied_of_unmet_nil (h : unmet e p = []) {r : AllowingRequirement} (hr : r ∈ p) :
    r.toRequirement.SatisfiedAllowing r.allowed e.claims := by
  rcases unmet_eq_nil_iff.1 h with ⟨_, _, hall⟩ | ⟨_, _, hall⟩
  · exact (hall r hr).2
  · exact hall r hr

/-- **A required inventory was used.** Nothing unmet with an inventory required: an inventory
was supplied, and for every requirement the number of claims at hand that it reads is the
number the inventory states. -/
theorem complete_of_unmet_nil (h : unmet e p = []) (hreq : e.inventoryRequired = true) :
    ∃ inv, e.inventory = some inv ∧
      ∀ r ∈ p, e.claims.countP r.toRequirement.reads = inv r.claim r.subject := by
  rcases unmet_eq_nil_iff.1 h with ⟨inv, hi, hall⟩ | ⟨_, hno, _⟩
  · exact ⟨inv, hi, fun r hr => (hall r hr).1⟩
  · rw [hreq] at hno
    cases hno

/-- **A required and absent inventory is a refusal**, whatever the claims and the profile:
the check without an inventory is not consulted. -/
theorem unmet_of_missing (hi : e.inventory = none) (hreq : e.inventoryRequired = true) :
    unmet e p = [.missingInventory] := by
  simp [unmet, hi, hreq]

/-- **An incomplete set of claims is reported.** With an inventory, a requirement of the
profile for which the number of claims at hand differs from the number stated is among what is
unmet, with both numbers. -/
theorem incomplete_mem_unmet {inv : ClaimInventory} {r : AllowingRequirement}
    (hi : e.inventory = some inv) (hr : r ∈ p)
    (hne : e.claims.countP r.toRequirement.reads ≠ inv r.claim r.subject) :
    .requirement r (r.toRequirement.refusals r.allowed e.claims)
      (some (e.claims.countP r.toRequirement.reads, inv r.claim r.subject)) ∈ unmet e p := by
  simp only [unmet, hi]
  refine List.mem_map.2 ⟨r, ?_, rfl⟩
  simp only [Assurance.checkAllowingComplete, List.mem_filter, hr, true_and, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  exact .inl hne

/-- **The reasons are the model's.** A requirement that is reported is one of the profile,
and its reasons are the value of the model's `Requirement.refusals`. -/
theorem mem_unmet {r : AllowingRequirement} {reasons : List Assurance.Refusal}
    {counts : Option (Nat × Nat)} (h : .requirement r reasons counts ∈ unmet e p) :
    r ∈ p ∧ reasons = r.toRequirement.refusals r.allowed e.claims := by
  unfold unmet at h
  split at h
  · obtain ⟨r', hr', heq⟩ := List.mem_map.1 h
    cases heq
    exact ⟨(List.mem_filter.1 hr').1, rfl⟩
  · split at h
    · simp at h
    · obtain ⟨r', hr', heq⟩ := List.mem_map.1 h
      cases heq
      exact ⟨(List.mem_filter.1 hr').1, rfl⟩

/-! ## What a satisfied requirement says of the claims -/

variable {allowed : List String} {cs : List Claim} {r : Requirement}

/-- **Subject and range.** A satisfied requirement about the subject `s` over the range `D`
has a witness: a claim with the id, about `s`, at the level, over a range that contains every
point of `D`. Re-proved on the model of `main`, where the witness is a claim whose range serves
(`Requirement.Serves`). -/
theorem Satisfied.witness {s : String} {D : Domain} (h : r.SatisfiedAllowing allowed cs)
    (hs : r.subject = some s) (hd : r.domain = some D) :
    ∃ c ∈ cs, c.id = r.claim ∧ c.subject = some s ∧ r.required ≤ c.status ∧
      ∃ E, c.domain = some E ∧ ∀ x, D.Holds x → E.Holds x := by
  obtain ⟨⟨c, hc, ⟨hreads, hcov⟩, ⟨hlevel, _⟩, _⟩, _, _⟩ := h
  cases hE : c.domain with
  | none => simp [Requirement.covers, hd, hE] at hcov
  | some E =>
    have hsub : D.sub E = true := by simpa [Requirement.covers, hd, hE] using hcov
    exact ⟨c, hc, hreads.1, hreads.2.trans hs, hlevel, E, hE, Domain.sub_sound hsub⟩

/-- **Levels and assumptions, over the witness's range.** Under a satisfied requirement there
is a supporting claim such that it, and every claim that the requirement reads over the same
range (`Claim.sameRange`), reaches the level and carries only allowed assumptions. This
replaces `Satisfied.supporting` of the snapshot ("every supporting claim"), which is false on
`main`: a claim over another covering range is not compared (`Cases.formA_differs`). -/
theorem Satisfied.serving (h : r.SatisfiedAllowing allowed cs) :
    ∃ c ∈ cs, r.Supports c ∧ (r.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed) ∧
      ∀ d ∈ cs, r.Reads d → d.sameRange c = true →
        r.required ≤ d.status ∧ ∀ a ∈ d.carried, a ∈ allowed :=
  h.1

/-- **Well-formed ranges.** A satisfied requirement is well-ranged: its own range and the range
of every claim it reads are well-formed (new on `main`). -/
theorem Satisfied.wellRanged (h : r.SatisfiedAllowing allowed cs) : r.WellRanged cs :=
  h.2.2

/-- **Refutations.** A requirement for a level other than `refuted` is not satisfied while a
refutation applies to it, whatever is allowed and whatever else supports it. -/
theorem Satisfied.no_refutation (h : r.SatisfiedAllowing allowed cs)
    (hreq : r.required ≠ .refuted) {c : Claim} (hc : c ∈ cs) : ¬ r.Refutes c :=
  fun ⟨hreads, hstatus, hel⟩ =>
    Requirement.not_satisfiedAllowing_of_refuted hc hreads hstatus hel hreq h

end AssuranceReverify.Path.AssuranceAdapter
