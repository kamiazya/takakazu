import Evidentc.Realization.Feasible
import Evidentc.Sha256

/-!
# From a requirement to the generated code, with its record

`Offer.generate input` is the one entry from offers to code:

0. a non-empty profile refuses (`profileUnsupported`, `generate_profile`); otherwise
   `Offer.generateFrom`, which takes the proof that the profile is empty and runs the steps
   below. `Offer.sorted`: the offers in the order of (`CandidateId`, label) (`offerOrder`);
1. `Collected.of` (`Offer.collect`) on the sorted offers. Collisions give the refusal
   `collisions`, which
   names each `CandidateId` (`generate_collision`), sorted by `CandidateId.order` with the
   labels of each in order (`sortCollisions_sorted`);
2. `Offer.selectFeasible` on the input with the sorted offers (`Offer.sortedInput`) and the
   collected ones (`Evidentc.Realization.Feasible`). A refusal of the selection gives the refusal
   `selection`, with the record of the selection and the offers dropped, each reported by
   reference, and the reason of the selection (`Offer.RefusalReason`: a reserved claim id, an
   objective without a value, or no choice);
3. `Plan.check` on the plan of the offer chosen, with its lowering, the bounds of the input range,
   the claims, the sites and the name. Its code is the code returned: the function that
   `Plan.toRust?` or `Plan.toWgsl?` returns by the site (`generate_ok`), never the unchecked
   `Offer.code?`. `Offer.checkedCode` reads it from the result of `Plan.check`; the check passes
   for every offer the selection returns, so its error branch does not occur.

A proof is shared by the offers of one `ImplId`, but the code link is not: each site needs its
own claim about its own text (`generate_shared_proof`).

The result holds the feasible offer chosen, the code and a record (`Offer.GenerationRecord`):
the `CandidateId` chosen, the claim id of its entry, each requirement that was checked of the
claims for it (the code link, the entry's claim and each further requirement of the request) with
the claims at hand that serve it (`supportingClaims`), the offers dropped and the selection, both
by reference, the tie rule applied, the path that produced the code (`Offer.GenerationPath`,
`generate_path`), and the labels of all the offers merged into the one returned
(`generate_merged`). What is proved of the result besides `generate_ok`: the code meets the
request (`generate_meets_request`) and the offer meets the hard constraints of the quality
requirement (`generate_meets_hard`).

**The caller's profile is not applied** (Q-p). `GenerationInput.profile` has no default, and a
non-empty one refuses generation, until the shared policy decides where a profile goes. The
further requirements of the request are not a substitute: a requirement of a profile without a
subject is asked of each candidate's own subject, while a further requirement is read as
written.

**No generated text in a refusal, nor in the reports of others.** The subject of a requirement
about generated code is the site with its printed text. In the record of the selection and in
the reasons of the offers dropped, every such subject is replaced by `sha256:` and the SHA-256 of
the subject (`Offer.subjectRef`, `Offer.report`, `Offer.reportDrop`); so is the message of a
printer that refused (`notLowerable`), which may quote generated text. A refusal holds no value
of type `Code`. Only the support of the result, which is about the code returned, keeps its
subject in clear. `CandidateId`s stay in clear as keys: they hold the lowered model and the site,
which are the caller's input, not generated text; so do the labels of a collision, the name
asked (`invalidName`), the reasons of fit and the claim id of a `reservedClaim` drop or refusal
(a claim id of the caller's input, `reportDrop_reservedClaim`). Nothing about SHA-256 is
assumed beyond its definition: two texts with one digest are not ruled out.

**Every input is used.** No field of `GenerationInput` or of `Request` is accepted and ignored;
each appears in a theorem on the result or on a drop:

* `offers`: they are collected, and their collisions refuse (`generate_ok`, `generate_collision`);
* `request.evidence`: the level of the code link and of the entry's claim, which the support
  lists and the claims meet (`generate_own_support`, `Offer.asks_link`, `generate_shared_proof`);
* `request.further`: each is checked, and one that does not hold refuses (`generate_further`);
* `range`: its bounds are given to `Plan.check` and are the range of the code link
  (`generate_ok`, `Offer.asks_link`);
* `claims`: each claim of the support is a claim at hand that serves its requirement
  (`generate_ok`, `generate_foreign_claim_unused`);
* `available`: an offer at a site that is not available is dropped, and `Plan.check` refuses it
  (`dropReason?_siteUnavailable`);
* `name`: the code is printed under it, and an invalid one drops the offer
  (`generate_ok`, `dropReason?_notGenerated`);
* `quality`: its hard bounds, tie rule and objectives (`generate_within`, `generate_meets_hard`,
  `generate_refuse`, `generate_tie`, `generate_best_first`);
* `profile`: a non-empty one refuses (`generate_profile`, `generate_ok_profile`).

These state that each field is read, not that every change of it changes the result.

**`Plan.check` is strict.** There is no entry here that accepts assumptions: a claim with an
assumption serves no requirement of `Plan.check`. Accepting allowed assumptions is a separate
research entry, outside this module.

**The representative of merged offers.** Offers with one `CandidateId` and one summary are
merged by `Offer.collect` into the first; after sorting, that is the least by (`CandidateId`,
label), whatever the order of the input. Merged offers may differ outside the summary: in the
contract (its domain), the proof, and the labels of the offer and of the implementation
(`GenerateExamples`: `directAt .rust` and `narrowOffer`). Only the representative's contract
and proof are returned; those of the other offers are not kept in the result or the record.
`generate_perm` states that the result, a refusal included, is the same under every permutation
of offers whose (`CandidateId`, label) pairs are distinct (`generate_perm_of_nodup` for distinct
`CandidateId`s). Offers with one `CandidateId` and one label but different contracts still
depend on the order of the input: telling them apart needs a tag of the contract (Q-i3). A
contract carries no comparable form of its domain (a `DomainForm` is a separate value, not part
of an entry), so the summary cannot include the range and differing domains do not collide.
The record lists the labels of every merged offer (`generate_merged`). `generate_order` states
the order theorem from the input through `collect` to the selection.

**The axioms of a proof are not visible here.** `Offer.generate` takes the proof of an entry as
a value and cannot tell which axioms it relies on; those are checked by the axiom check of the
module that states the proof, not by generation.

**Removed relative to the earlier draft.** `generate_meets_profile`: a profile is not applied
(Q-p); a non-empty one refuses instead.

**Kept from the earlier draft**, over `DropReason` of `Evidentc.Realization.Feasible`: the
meaning of each drop reason (`Offer.feasible?_error`, `Offer.dropReason?_*`,
`Offer.feasible?_eq_none_iff`), `Offer.mem_dropped` and `Offer.dropped_names` (now up to the
order of the keys), and every `report_*` theorem (`report_excluded`, `report_decision_eq`,
`reportRequirement_fields`, `reportExclusion_eq`, `reportDecision_eq`, `report_same`,
`report_subjects`). `GenerationRecord.tieRule` is a field instead of a function of the record.
-/

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric TieRule)
open Selection (Exclusion Decision Record)

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-! ## Reports by reference -/

/-- A subject reported by reference: `sha256:` and the SHA-256 of the subject. -/
def Offer.subjectRef (s : String) : String := "sha256:" ++ Sha256.hex s

/-- A requirement as reported: its subject by reference. -/
def Offer.reportRequirement (r : Assurance.Requirement) : Assurance.Requirement :=
  { r with subject := r.subject.map Offer.subjectRef }

/-- A reason of the selection as reported: the failing requirements by reference. -/
def Offer.reportExclusion : Exclusion → Exclusion
  | .unmetAssurance failing => .unmetAssurance (failing.map Offer.reportRequirement)
  | e => e

/-- A decision as reported: repeated subjects by reference. -/
def Offer.reportDecision : Decision CandidateId → Decision CandidateId
  | .duplicateSubjects subjects => .duplicateSubjects (subjects.map Offer.subjectRef)
  | d => d

/-- **The record of a selection, reported by reference.** -/
def Offer.report (r : Record CandidateId) : Record CandidateId :=
  { r with excluded := r.excluded.map fun e => (e.1, e.2.map Offer.reportExclusion),
           decision := Offer.reportDecision r.decision }

/-- A refusal of generation as reported: the requirement, and the message of a printer that
refused (which may quote generated text), by reference. -/
def Offer.reportRefusal : Refusal → Refusal
  | .unmetAssurance r => .unmetAssurance (Offer.reportRequirement r)
  | .notLowerable msg => .notLowerable (Offer.subjectRef msg)
  | r => r

/-- **A reason to drop an offer, reported by reference.** -/
def Offer.reportDrop : DropReason → DropReason
  | .unmetAssurance failing => .unmetAssurance (failing.map Offer.reportRequirement)
  | .notGenerated r => .notGenerated (Offer.reportRefusal r)
  | d => d

/-- A `reservedClaim` drop is reported as it is: its id is a claim id of the input. -/
theorem Offer.reportDrop_reservedClaim (k : String) :
    Offer.reportDrop (.reservedClaim k) = .reservedClaim k := rfl

/-- The offers dropped, reported by reference. -/
def Offer.reportDrops (l : List (CandidateId × DropReason)) : List (CandidateId × DropReason) :=
  l.map fun e => (e.1, Offer.reportDrop e.2)

/-- The excluded candidates of the report are those of the record, each reason through
`Offer.reportExclusion`. -/
theorem Offer.report_excluded (r : Record CandidateId) :
    (Offer.report r).excluded = r.excluded.map fun e => (e.1, e.2.map Offer.reportExclusion) :=
  rfl

/-- The decision of the report is the decision through `Offer.reportDecision`. -/
theorem Offer.report_decision_eq (r : Record CandidateId) :
    (Offer.report r).decision = Offer.reportDecision r.decision := rfl

/-- A reason `unmetAssurance` is reported with each failing requirement through
`Offer.reportRequirement`; every other reason is reported as it is. -/
theorem Offer.reportExclusion_eq (e : Exclusion) :
    (∀ failing, e = .unmetAssurance failing →
      Offer.reportExclusion e = .unmetAssurance (failing.map Offer.reportRequirement)) ∧
    ((∀ failing, e ≠ .unmetAssurance failing) → Offer.reportExclusion e = e) := by
  cases e with
  | unmetAssurance fs => exact ⟨fun _ h => (by cases h; rfl), fun h => absurd rfl (h fs)⟩
  | _ => exact ⟨fun _ h => (by cases h), fun _ => rfl⟩

/-- A decision `duplicateSubjects` is reported with the reference of each subject; every other
decision as it is. -/
theorem Offer.reportDecision_eq (d : Decision CandidateId) :
    (∀ ss, d = .duplicateSubjects ss →
      Offer.reportDecision d = .duplicateSubjects (ss.map Offer.subjectRef)) ∧
    ((∀ ss, d ≠ .duplicateSubjects ss) → Offer.reportDecision d = d) := by
  cases d with
  | duplicateSubjects ss => exact ⟨fun _ h => (by cases h; rfl), fun h => absurd rfl (h ss)⟩
  | _ => exact ⟨fun _ h => (by cases h), fun _ => rfl⟩

/-- **The rest of a record is kept**: the profile, the keys considered and excluded, in their
order, the comparison, and the decision unless it is `duplicateSubjects`. -/
theorem Offer.report_same (r : Record CandidateId) :
    (Offer.report r).profile = r.profile ∧ (Offer.report r).considered = r.considered ∧
      (Offer.report r).excluded.map (·.1) = r.excluded.map (·.1) ∧
      (Offer.report r).comparison = r.comparison ∧
      ((∀ ss, r.decision ≠ .duplicateSubjects ss) → (Offer.report r).decision = r.decision) := by
  refine ⟨rfl, rfl, by simp [Offer.report], rfl, fun h => ?_⟩
  show Offer.reportDecision r.decision = r.decision
  generalize r.decision = d at h ⊢
  cases d <;> first | rfl | exact absurd rfl (h _)

/-- A reported requirement keeps its claim id, level and range; its subject is the reference. -/
theorem Offer.reportRequirement_fields (r : Assurance.Requirement) :
    (Offer.reportRequirement r).claim = r.claim ∧
      (Offer.reportRequirement r).required = r.required ∧
      (Offer.reportRequirement r).domain = r.domain ∧
      (Offer.reportRequirement r).subject = r.subject.map Offer.subjectRef :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The reported drops keep the `CandidateId`s, in their order. -/
theorem Offer.reportDrops_keys (l : List (CandidateId × DropReason)) :
    (Offer.reportDrops l).map (·.1) = l.map (·.1) := by
  simp [Offer.reportDrops]

/-- A subject of a reported requirement is a reference. -/
private theorem reportRequirement_subject {r : Assurance.Requirement} {s : String}
    (h : (Offer.reportRequirement r).subject = some s) : ∃ t, s = Offer.subjectRef t := by
  simp only [Offer.reportRequirement, Option.map_eq_some_iff] at h
  obtain ⟨t, _, rfl⟩ := h
  exact ⟨t, rfl⟩

/-- **No subject in clear in a reported record**: every subject of a failing requirement of an
excluded candidate, and every repeated subject of the decision, is a reference. -/
theorem Offer.report_subjects (r : Record CandidateId) :
    (∀ e ∈ (Offer.report r).excluded, ∀ x ∈ e.2, ∀ failing, x = .unmetAssurance failing →
      ∀ r' ∈ failing, ∀ s, r'.subject = some s → ∃ t, s = Offer.subjectRef t) ∧
    ∀ ss, (Offer.report r).decision = .duplicateSubjects ss →
      ∀ s ∈ ss, ∃ t, s = Offer.subjectRef t := by
  constructor
  · intro e he x hx failing hxf r' hr' s hs
    simp only [Offer.report, List.mem_map] at he
    obtain ⟨e0, _, rfl⟩ := he
    obtain ⟨x0, _, rfl⟩ := List.mem_map.1 hx
    cases x0 with
    | unmetAssurance fs =>
      simp only [Offer.reportExclusion, Exclusion.unmetAssurance.injEq] at hxf
      subst hxf
      obtain ⟨r0, _, rfl⟩ := List.mem_map.1 hr'
      exact reportRequirement_subject hs
    | _ => simp [Offer.reportExclusion] at hxf
  · intro ss hss s hs
    change Offer.reportDecision r.decision = _ at hss
    generalize r.decision = d at hss
    cases d with
    | duplicateSubjects ss0 =>
      simp only [Offer.reportDecision, Decision.duplicateSubjects.injEq] at hss
      subst hss
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hs
      exact ⟨t, rfl⟩
    | _ => simp [Offer.reportDecision] at hss

/-- **No generated text in clear in the reported drops**: every subject of a failing requirement
of a dropped offer, also within a refusal `notGenerated`, and the message of a printer that
refused, is a reference. -/
theorem Offer.reportDrops_subjects (l : List (CandidateId × DropReason)) :
    ∀ e ∈ Offer.reportDrops l, ∀ s,
      (∀ failing, e.2 = .unmetAssurance failing →
        ∀ r ∈ failing, r.subject = some s → ∃ t, s = Offer.subjectRef t) ∧
      (∀ r, e.2 = .notGenerated (.unmetAssurance r) → r.subject = some s →
        ∃ t, s = Offer.subjectRef t) ∧
      (e.2 = .notGenerated (.notLowerable s) → ∃ t, s = Offer.subjectRef t) := by
  intro e he s
  simp only [Offer.reportDrops, List.mem_map] at he
  obtain ⟨⟨k, d⟩, _, rfl⟩ := he
  refine ⟨?_, ?_, ?_⟩
  · intro failing hf r hr hs
    cases d with
    | unmetAssurance fs =>
      simp only [Offer.reportDrop, DropReason.unmetAssurance.injEq] at hf
      subst hf
      obtain ⟨r0, _, rfl⟩ := List.mem_map.1 hr
      exact reportRequirement_subject hs
    | notGenerated rf => cases rf <;> simp [Offer.reportDrop, Offer.reportRefusal] at hf
    | _ => simp [Offer.reportDrop] at hf
  · intro r hr hs
    cases d with
    | notGenerated rf =>
      cases rf with
      | unmetAssurance r0 =>
        simp only [Offer.reportDrop, Offer.reportRefusal, DropReason.notGenerated.injEq,
          Refusal.unmetAssurance.injEq] at hr
        subst hr
        exact reportRequirement_subject hs
      | _ => simp [Offer.reportDrop, Offer.reportRefusal] at hr
    | _ => simp [Offer.reportDrop] at hr
  · intro hr
    cases d with
    | notGenerated rf =>
      cases rf with
      | notLowerable msg =>
        simp only [Offer.reportDrop, Offer.reportRefusal, DropReason.notGenerated.injEq,
          Refusal.notLowerable.injEq] at hr
        exact ⟨msg, hr.symm⟩
      | _ => simp [Offer.reportDrop, Offer.reportRefusal] at hr
    | _ => simp [Offer.reportDrop] at hr

/-! ## The record -/

/-- The claims at hand that serve the requirement `r` as `Requirement.Satisfied` reads it: a
claim that `r` supports, at the level asked and without an assumption, such that every claim
that `r` reads over the same range is so too (`Requirement.Serves`). It filters with the
library's own test `Requirement.serves`, with the condition of `Requirement.holds`, so that it is
the same judgment as the check; `mem_supportingClaims_iff_spec` checks it against the independent
specification `ServesSpec`. -/
def supportingClaims (claims : List Assurance.Claim) (r : Assurance.Requirement) :
    List Assurance.Claim :=
  claims.filter (r.serves (fun c => r.required.ble c.status && c.carried.isEmpty) claims)

/-- The printer of a site, as a stage of the path. -/
def printerStage : Site → String
  | .rust => "Plan.toRust?"
  | .wgsl => "Plan.toWgsl?"

/-- **The path that produced the code**: the stages, the site of the code, and when the site
was chosen (with the offer, before any stage). -/
structure Offer.GenerationPath where
  stages : List String
  site : Site
  siteChosenAt : String
  deriving DecidableEq, Repr

/-- The path of code generated at the site `s`. -/
def Offer.GenerationPath.at (s : Site) : Offer.GenerationPath :=
  ⟨["Offer.sorted", "Offer.collect", "Offer.selectFeasible", "Plan.check", printerStage s], s,
    "offer"⟩

/-- **The record of a generation.** -/
structure Offer.GenerationRecord where
  /-- The `CandidateId` chosen. -/
  chosen : CandidateId
  /-- The claim id of its entry. -/
  claim : String
  /-- Each requirement checked of the claims for it, with the claims at hand that serve it. -/
  support : List (Assurance.Requirement × List Assurance.Claim)
  /-- The offers dropped, by reference. -/
  dropped : List (CandidateId × DropReason)
  /-- The record of the selection, by reference. -/
  selection : Record CandidateId
  /-- The tie rule applied, if any. -/
  tieRule : Option TieRule
  /-- The path that produced the code. -/
  path : Offer.GenerationPath
  /-- The labels of every offer of the input with the `CandidateId` chosen, in the sorted order:
  the offer kept first, then those merged into it. -/
  merged : List String

/-- **Generated code**: the feasible offer chosen, the code that `Plan.check` returned for its
plan, and the record. -/
structure Offer.Generated (m : α → Nat) (need : Need Site α) (conv : Convention need.interface)
    where
  chosen : FeasibleOffer m need conv
  code : Code
  record : Offer.GenerationRecord

/-- **A refusal to generate.** It holds no value of type `Code`, and its requirements name the
generated text only by reference. -/
inductive Offer.GenerationRefusal where
  /-- Offers with one `CandidateId` and different summaries. -/
  | collisions (cs : List Collision)
  /-- The selection chose nothing: its record and the offers dropped. -/
  | selection (r : Record CandidateId) (dropped : List (CandidateId × DropReason))
      (reason : Offer.RefusalReason)
  /-- The caller's profile is not empty: it is not applied until the shared policy decides
  where it goes (Q-p). -/
  | profileUnsupported

/-! ## The order of the offers -/

/-- **The lexicographic order of pairs**: by the first component, then by the second. -/
def lexOrder {A B : Type} [DecidableEq A] (o : Selection.KeyOrder A) (p : Selection.KeyOrder B) :
    Selection.KeyOrder (A × B) where
  le a b := if a.1 = b.1 then p.le a.2 b.2 else o.le a.1 b.1
  trans a b c hab hbc := by
    by_cases h1 : a.1 = b.1 <;> by_cases h2 : b.1 = c.1
    · simp only [h1, ↓reduceIte] at hab
      simp only [h2, ↓reduceIte] at hbc
      simp only [h1.trans h2, ↓reduceIte]
      exact p.trans _ _ _ hab hbc
    · simp only [h2, ↓reduceIte] at hbc
      simp only [h1, h2, ↓reduceIte]
      exact hbc
    · simp only [h1, ↓reduceIte] at hab
      have h3 : a.1 ≠ c.1 := h2 ▸ h1
      simp only [h3, ↓reduceIte]
      rw [← h2]
      exact hab
    · simp only [h1, ↓reduceIte] at hab
      simp only [h2, ↓reduceIte] at hbc
      by_cases h3 : a.1 = c.1
      · exact absurd (o.antisymm _ _ hab (h3 ▸ hbc)) h1
      · simp only [h3, ↓reduceIte]; exact o.trans _ _ _ hab hbc
  total a b := by
    by_cases h : a.1 = b.1
    · simp only [h, ↓reduceIte]; exact p.total _ _
    · simp only [h, Ne.symm h, ↓reduceIte]; exact o.total _ _
  antisymm a b hab hba := by
    by_cases h : a.1 = b.1
    · simp only [h, ↓reduceIte] at hab hba
      exact Prod.ext h (p.antisymm _ _ hab (by simpa [h] using hba))
    · simp only [h, Ne.symm h, ↓reduceIte] at hab hba
      exact absurd (o.antisymm _ _ hab hba) h

/-- The key an offer is sorted by: its `CandidateId`, then its label. -/
def Offer.sortKey (o : Offer m need conv) : CandidateId × String := (o.candidateId, o.label)

/-- The order of offers: `CandidateId.order`, then the order of labels. -/
def offerOrder : Selection.KeyOrder (CandidateId × String) :=
  lexOrder CandidateId.order Selection.KeyOrder.string

/-- **The offers in the order of their keys**, so that the offer `Offer.collect` keeps for a
`CandidateId` is the least by (`CandidateId`, label), whatever the order of the input. -/
def Offer.sorted (offers : List (Offer m need conv)) : List (Offer m need conv) :=
  offers.mergeSort fun a b => offerOrder.le a.sortKey b.sortKey

/-- The sorted offers are the offers. -/
theorem Offer.sorted_perm (offers : List (Offer m need conv)) :
    (Offer.sorted offers).Perm offers :=
  List.mergeSort_perm _ _

/-- **Offers with distinct keys have one sorted order**, whatever order they are given in. -/
theorem Offer.sorted_eq_of_perm {offers offers' : List (Offer m need conv)}
    (hn : (offers.map Offer.sortKey).Nodup) (hp : offers.Perm offers') :
    Offer.sorted offers = Offer.sorted offers' := by
  have hle : ∀ l : List (Offer m need conv),
      (Offer.sorted l).Pairwise fun a b => offerOrder.le a.sortKey b.sortKey = true := fun l =>
    List.pairwise_mergeSort (le := fun a b => offerOrder.le a.sortKey b.sortKey)
      (fun a b c hab hbc => offerOrder.trans a.sortKey b.sortKey c.sortKey hab hbc)
      (fun a b => by rcases offerOrder.total a.sortKey b.sortKey with h | h <;> simp [h]) l
  refine List.Perm.eq_of_pairwise (fun a b ha hb hab hba => ?_) (hle offers) (hle offers')
    ((Offer.sorted_perm offers).trans (hp.trans (Offer.sorted_perm offers').symm))
  have hkey := offerOrder.antisymm _ _ hab hba
  have ha' := (Offer.sorted_perm offers).subset ha
  have hb' := hp.symm.subset ((Offer.sorted_perm offers').subset hb)
  clear ha hb hab hba hle hp
  induction offers with
  | nil => cases ha'
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha' with rfl | hxa <;> rcases List.mem_cons.1 hb' with rfl | hxb
    · rfl
    · exact absurd (hkey ▸ List.mem_map_of_mem hxb) hn.1
    · exact absurd (hkey.symm ▸ List.mem_map_of_mem hxa) hn.1
    · exact ih hn.2 hxa hxb

/-- The input with its offers sorted (`Offer.sorted`). -/
def Offer.sortedInput (input : GenerationInput m need conv) : GenerationInput m need conv :=
  input.withOffers (Offer.sorted input.offers)

/-- The record of the generation from the selection `s`, with the code `code`. -/
def Offer.recordOf (input : GenerationInput m need conv) (s : Offer.Selected m need conv)
    (code : Code) : Offer.GenerationRecord where
  chosen := s.chosen.offer.candidateId
  claim := s.chosen.entry.1.claim
  support := (s.chosen.offer.feasibleProfile s.chosen.member input code).map
    fun r => (r, supportingClaims input.claims r)
  dropped := Offer.reportDrops s.dropped
  selection := Offer.report s.record
  tieRule := s.tieRule
  path := Offer.GenerationPath.at s.chosen.offer.site
  merged := ((Offer.sorted input.offers).filter fun o =>
    o.candidateId == s.chosen.offer.candidateId).map (·.label)

/-- The plan of the offer that the selection on the collected offers chose passes the check
with its code. -/
private theorem check_of_selected {input : GenerationInput m need conv}
    {os : Collected (Offer.sorted input.offers)} {s : Offer.Selected m need conv}
    (hs : Offer.selectFeasible (Offer.sortedInput input) os = .ok s) :
    Plan.check input.request input.claims input.available s.chosen.plan s.chosen.offer.lowering
      input.range.bounds input.name = .ok s.chosen.code :=
  (Offer.selectFeasible_ok hs).2.2.2.2.2.2.1

/-- **The code that `Plan.check` returns** for the plan of the offer chosen. The check passes
(`hc`), so its error branch does not occur. -/
def Offer.checkedCode (input : GenerationInput m need conv) (s : Offer.Selected m need conv)
    (hc : Plan.check input.request input.claims input.available s.chosen.plan
      s.chosen.offer.lowering input.range.bounds input.name = .ok s.chosen.code) : Code :=
  match hp : Plan.check input.request input.claims input.available s.chosen.plan
      s.chosen.offer.lowering input.range.bounds input.name with
  | .ok code => code
  | .error _ => absurd (hp.symm.trans hc) (fun h => nomatch h)

/-- **The collisions, sorted**: by `CandidateId.order`, each with its labels in order. -/
def sortCollisions (cs : List Collision) : List Collision :=
  (cs.map fun c => { c with labels := c.labels.mergeSort Selection.KeyOrder.string.le }).mergeSort
    fun a b => CandidateId.order.le a.id b.id

/-- **From the offers to the code, for an empty profile** (`hp`): sort, collect, select,
check. -/
def Offer.generateFrom (input : GenerationInput m need conv) (_hp : input.profile = []) :
    Except Offer.GenerationRefusal (Offer.Generated m need conv) :=
  match Collected.of (Offer.sorted input.offers) with
  | .error cs => .error (.collisions (sortCollisions cs))
  | .ok os =>
    match hs : Offer.selectFeasible (Offer.sortedInput input) os with
    | .error r =>
      .error (.selection (Offer.report r.record) (Offer.reportDrops r.dropped) r.reason)
    | .ok s => .ok ⟨s.chosen, Offer.checkedCode input s (check_of_selected hs),
        Offer.recordOf input s (Offer.checkedCode input s (check_of_selected hs))⟩

/-- **From the offers to the code.** A non-empty profile refuses; otherwise
`Offer.generateFrom`. -/
def Offer.generate (input : GenerationInput m need conv) :
    Except Offer.GenerationRefusal (Offer.Generated m need conv) :=
  match hp : input.profile with
  | [] => Offer.generateFrom input hp
  | _ :: _ => .error .profileUnsupported

variable {input : GenerationInput m need conv} {claims : List Assurance.Claim}

/-- `Collected.of` refuses exactly as `Offer.collect` does. -/
theorem Collected.of_error_iff {raw : List (Offer m need conv)} {cs : List Collision} :
    Collected.of raw = .error cs ↔ Offer.collect raw = .error cs := by
  unfold Collected.of
  split
  · next os h =>
    refine ⟨(fun h' => by cases h'), fun h' => ?_⟩
    rw [h] at h'
    cases h'
  · next cs' h =>
    refine ⟨(fun h' => by cases h'; exact h), fun h' => ?_⟩
    rw [h] at h'
    cases h'
    rfl

/-- When `Offer.collect` returns `os`, `Collected.of` returns them. -/
theorem Collected.of_ok {raw os : List (Offer m need conv)} (h : Offer.collect raw = .ok os) :
    Collected.of raw = .ok ⟨os, h⟩ := by
  unfold Collected.of
  split
  · next os' h' => rw [h] at h'; cases h'; rfl
  · next cs h' => rw [h] at h'; cases h'

/-- With the empty profile, `Offer.generate` is `Offer.generateFrom`. -/
theorem Offer.generate_of_profile_nil (hp : input.profile = []) :
    Offer.generate input = Offer.generateFrom input hp := by
  unfold Offer.generate
  split
  · rfl
  · next h => rw [hp] at h; cases h

/-- **A non-empty profile refuses**, before any offer is looked at (Q-p). -/
theorem Offer.generate_profile (hp : input.profile ≠ []) :
    Offer.generate input = .error .profileUnsupported := by
  unfold Offer.generate
  split
  · next h => exact absurd h hp
  · rfl

/-- A result other than `profileUnsupported` comes with the empty profile. -/
private theorem profile_nil_of_ne {r : Except Offer.GenerationRefusal (Offer.Generated m need conv)}
    (h : Offer.generate input = r) (hr : r ≠ .error .profileUnsupported) : input.profile = [] :=
  Classical.byContradiction fun hp => hr (h ▸ Offer.generate_profile hp)

/-- **A result comes with the empty profile.** -/
theorem Offer.generate_ok_profile {g : Offer.Generated m need conv}
    (h : Offer.generate input = .ok g) : input.profile = [] :=
  profile_nil_of_ne h (fun h' => by cases h')

/-- A supporting claim is a claim at hand that serves the requirement, as
`Requirement.Satisfied` reads it. -/
theorem mem_supportingClaims {r : Assurance.Requirement} {k : Assurance.Claim} :
    k ∈ supportingClaims claims r ↔
      k ∈ claims ∧ r.Serves (fun c => r.required ≤ c.status ∧ c.carried = []) claims k := by
  unfold supportingClaims
  rw [List.mem_filter, Assurance.Requirement.serves_iff
    (Good := fun c => r.required ≤ c.status ∧ c.carried = []) (fun c => by
    simp only [Bool.and_eq_true, List.isEmpty_iff]
    exact Iff.rfl)]

/-- A satisfied requirement has a supporting claim. -/
theorem supportingClaims_ne_nil {r : Assurance.Requirement} (h : r.Satisfied claims) :
    supportingClaims claims r ≠ [] := by
  obtain ⟨⟨k, hk, hserve⟩, _⟩ := h
  exact List.ne_nil_of_mem (mem_supportingClaims.2 ⟨hk, hserve⟩)

/-! ## The supporting claims against an independent specification

`ServesSpec` states what it is for a claim to serve a requirement, as `Evident.Verification`
documents it, from the fields of the claim and of the requirement and from the meaning of a
range (`Domain.Holds`) only. It calls none of `Requirement.serves`, `Requirement.Serves`,
`Requirement.Supports`, `Requirement.Reads`, `Requirement.covers`, `Claim.sameRange`,
`Domain.sub`, `Domain.same`, `Status.ble` and `Claim.carried`. The two agree on every
requirement whose ranges are well-formed (`mem_supportingClaims_iff_spec`), which every
satisfied requirement is (`Requirement.WellRanged`). On a range that is not well-formed no
agreement is stated: `Domain.sub` is a sufficient test of inclusion only. -/

/-- The status `s` reaches the level `l`, written from the diagram documented on `Status`:
every status reaches `refuted`, every status but `refuted` reaches `unknown`, `tested` and
`proven` reach `tested`, `assumed` and `proven` reach `assumed`, and only `proven` reaches
`proven`. -/
def LevelSpec : Assurance.Status → Assurance.Status → Prop
  | .refuted, _ => True
  | .unknown, s => s ≠ .refuted
  | .tested, s => s = .tested ∨ s = .proven
  | .assumed, s => s = .assumed ∨ s = .proven
  | .proven, s => s = .proven

/-- The range `stated` of a claim covers the range `asked` of a requirement: neither is given,
or both are and every input of `asked` is an input of `stated`. -/
def CoversSpec : Option Assurance.Domain → Option Assurance.Domain → Prop
  | none, none => True
  | some D, some E => ∀ x, D.Holds x → E.Holds x
  | _, _ => False

/-- Two ranges are the same: neither is given, or both are and they have the same inputs. -/
def SameRangeSpec : Option Assurance.Domain → Option Assurance.Domain → Prop
  | none, none => True
  | some D, some E => ∀ x, D.Holds x ↔ E.Holds x
  | _, _ => False

/-- The claim `c` meets what `r` asks of each record: its status reaches the level of `r`, it is
not `assumed`, and it names no assumption. -/
def GoodSpec (r : Assurance.Requirement) (c : Assurance.Claim) : Prop :=
  LevelSpec r.required c.status ∧ c.status ≠ .assumed ∧ c.assumptions = []

/-- **The claim `c` serves the requirement `r` among `claims`**, stated from the fields: `c` has
the claim id and the subject of `r`, its range covers the asked one, it meets what `r` asks, and
so does every claim of `claims` with that id and subject over the same range as `c`. -/
def ServesSpec (claims : List Assurance.Claim) (r : Assurance.Requirement)
    (c : Assurance.Claim) : Prop :=
  c.id = r.claim ∧ c.subject = r.subject ∧ CoversSpec r.domain c.domain ∧ GoodSpec r c ∧
    ∀ d ∈ claims, d.id = r.claim → d.subject = r.subject →
      SameRangeSpec d.domain c.domain → GoodSpec r d

private theorem levelSpec_iff (l s : Assurance.Status) : LevelSpec l s ↔ l ≤ s := by
  cases l <;> cases s <;> simp only [LevelSpec] <;> decide

private theorem goodSpec_iff (r : Assurance.Requirement) (c : Assurance.Claim) :
    GoodSpec r c ↔ r.required ≤ c.status ∧ c.carried = [] := by
  rw [Assurance.Claim.carried_eq_nil_iff, GoodSpec, levelSpec_iff]

private theorem coversSpec_iff {r : Assurance.Requirement} {c : Assurance.Claim}
    (hr : Assurance.Domain.wellFormedOpt r.domain = true) :
    CoversSpec r.domain c.domain ↔ r.covers c = true := by
  unfold Assurance.Requirement.covers
  cases hrd : r.domain <;> cases hcd : c.domain <;> simp only [CoversSpec, hrd] at hr ⊢ <;>
    try decide
  exact ⟨Assurance.Domain.sub_complete hr, fun h x => Assurance.Domain.sub_sound h x⟩

private theorem sameRangeSpec_iff {c d : Assurance.Claim}
    (hc : Assurance.Domain.wellFormedOpt c.domain = true)
    (hd : Assurance.Domain.wellFormedOpt d.domain = true) :
    SameRangeSpec d.domain c.domain ↔ d.sameRange c = true := by
  unfold Assurance.Claim.sameRange
  cases hdd : d.domain <;> cases hcd : c.domain <;>
    simp only [SameRangeSpec, hdd, hcd] at hc hd ⊢ <;> try decide
  exact (Assurance.Domain.same_iff_of_wellFormed hd hc).symm

/-- **The supporting claims are those that the specification names**, on well-formed ranges. -/
theorem mem_supportingClaims_iff_spec {r : Assurance.Requirement} {k : Assurance.Claim}
    (hw : r.WellRanged claims) :
    k ∈ supportingClaims claims r ↔ k ∈ claims ∧ ServesSpec claims r k := by
  rw [mem_supportingClaims]
  refine and_congr_right fun hk => ?_
  obtain ⟨hwr, hwc⟩ := hw
  simp only [Assurance.Requirement.Serves, Assurance.Requirement.Supports,
    Assurance.Requirement.Reads, ServesSpec, ← goodSpec_iff]
  constructor
  · rintro ⟨⟨⟨hid, hsub⟩, hcov⟩, hgood, hall⟩
    have hkw := hwc k hk ⟨hid, hsub⟩
    exact ⟨hid, hsub, (coversSpec_iff hwr).2 hcov, hgood, fun d hd hdi hds hsame =>
      hall d hd ⟨hdi, hds⟩ ((sameRangeSpec_iff hkw (hwc d hd ⟨hdi, hds⟩)).1 hsame)⟩
  · rintro ⟨hid, hsub, hcov, hgood, hall⟩
    have hkw := hwc k hk ⟨hid, hsub⟩
    exact ⟨⟨⟨hid, hsub⟩, (coversSpec_iff hwr).1 hcov⟩, hgood,
      fun d hd ⟨hdi, hds⟩ hsame =>
        hall d hd hdi hds ((sameRangeSpec_iff hkw (hwc d hd ⟨hdi, hds⟩)).2 hsame)⟩

/-! ## Collecting offers with distinct keys -/

private theorem firstKeys_of_nodup : ∀ {l : List CandidateId}, l.Nodup → firstKeys l = l
  | [], _ => rfl
  | k :: ks, h => by
    rw [List.nodup_cons] at h
    simp only [firstKeys, firstKeys_of_nodup h.2, List.cons.injEq, true_and]
    exact List.filter_eq_self.2 fun x hx => by
      simp only [bne_iff_ne, ne_eq]; exact fun hxk => h.1 (hxk ▸ hx)

private theorem eq_singleton_of_all {β γ : Type} {f : β → γ} {o : β} :
    ∀ {l : List β}, (l.map f).Nodup → o ∈ l → (∀ x ∈ l, f x = f o) → l = [o]
  | [], _, h, _ => by cases h
  | a :: t, hn, ho, hall => by
    rw [List.map_cons, List.nodup_cons] at hn
    cases t with
    | nil => rw [List.mem_singleton.1 ho]
    | cons b t' =>
      have hb := hall b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have ha := hall a (List.mem_cons_self ..)
      exact absurd (List.mem_map.2 ⟨b, List.mem_cons_self .., hb.trans ha.symm⟩) hn.1

/-- **Offers with distinct `CandidateId`s are collected as they are.** -/
theorem Offer.collect_of_nodup {offers : List (Offer m need conv)}
    (hn : (offers.map Offer.candidateId).Nodup) : Offer.collect offers = .ok offers := by
  have hcl : ∀ o ∈ offers, Offer.classify offers o.candidateId = .ok o := by
    intro o ho
    have hw : Offer.withId offers o.candidateId = [o] := by
      refine eq_singleton_of_all (f := Offer.candidateId)
        ((List.filter_sublist (l := offers)).map _ |>.nodup hn) (mem_withId.2 ⟨ho, rfl⟩)
        fun x hx => (mem_withId.1 hx).2
    unfold Offer.classify
    rw [hw]
    simp
  have hout : Offer.outcomes offers = offers.map Except.ok := by
    unfold Offer.outcomes
    rw [firstKeys_of_nodup hn, List.map_map]
    exact List.map_congr_left fun o ho => hcl o ho
  unfold Offer.collect
  rw [hout]
  have he : ∀ l : List (Offer m need conv),
      errorsOf (l.map (Except.ok (ε := Collision))) = [] := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp [errorsOf]
  have hv : ∀ l : List (Offer m need conv),
      valuesOf (l.map (Except.ok (ε := Collision))) = l := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simpa [valuesOf] using ih
  rw [he, hv]

/-! ## The offers dropped

What each reason of `Offer.feasible?` means, in the order its steps are taken: the claim ids of
the entries, the site, the fitting entries, the proof, the printed code, and the claims. -/

/-- **The cases of a drop.** -/
theorem Offer.feasible?_error {o : Offer m need conv} {d : DropReason}
    (h : o.feasible? input = .error d) :
    ((∃ e ∈ o.entries, e.claim = codeLinkClaim) ∧ d = .reservedClaim codeLinkClaim) ∨
    (o.site ∉ input.available ∧ d = .siteUnavailable o.site) ∨
    (o.site ∈ input.available ∧ o.fitting = [] ∧ d = o.fitDrop) ∨
    (o.site ∈ input.available ∧ 2 ≤ o.fitting.length ∧ d = .ambiguous o.fitting.length) ∨
    (o.site ∈ input.available ∧ ∃ e, o.fitting = [e] ∧
      ((e.1.proof = none ∧ d = .noProof) ∨
       ∃ pf, e.1.proof = some ⟨pf⟩ ∧
        ((∃ r, o.code? input.name = .error r ∧ d = .notGenerated r) ∨
         ∃ code failing, o.code? input.name = .ok code ∧
          Assurance.check input.claims (o.feasibleProfile ⟨e.1, e.2.1⟩ input code) =
            .unmet failing ∧ d = .unmetAssurance failing))) := by
  unfold Offer.feasible? at h
  split at h
  · next hr =>
    cases h
    obtain ⟨e, he, hc⟩ := List.any_eq_true.1 hr
    exact .inl ⟨⟨e, he, by simpa using hc⟩, rfl⟩
  · split at h
    · next hav =>
      have hav' := List.contains_iff_mem.1 hav
      split at h
      · next h0 => cases h; exact .inr (.inr (.inl ⟨hav', h0, rfl⟩))
      · next e he =>
        refine .inr (.inr (.inr (.inr ⟨hav', e, he, ?_⟩)))
        split at h
        · next hp => cases h; exact .inl ⟨hp, rfl⟩
        · next pf hp =>
          refine .inr ⟨pf, hp, ?_⟩
          split at h
          · next r hr => cases h; exact .inl ⟨r, hr, rfl⟩
          · next code hc =>
            split at h
            · cases h
            · next fl hfl => cases h; exact .inr ⟨code, fl, hc, hfl, rfl⟩
      · next fs h1 h2 =>
        cases h
        refine .inr (.inr (.inr (.inl ⟨hav', ?_, rfl⟩)))
        match hf : o.fitting with
        | [] => exact absurd hf h1
        | [x] => exact absurd hf (h2 x)
        | _ :: _ :: _ => simp
    · next hav =>
      cases h
      exact .inr (.inl ⟨fun hm => hav (List.contains_iff_mem.2 hm), rfl⟩)

/-- The drop of an offer without a fitting entry is `fitUnknown`, `unfit` or `noFit`. -/
private theorem fitDrop_cases (o : Offer m need conv) :
    (∃ why, o.fitDrop = .fitUnknown why ∧ ∃ e ∈ o.entries, e.fit = .unknown why) ∨
    (∃ why, o.fitDrop = .unfit why ∧ ∃ e ∈ o.entries, ∃ hn, e.fit = .unfit why hn) ∨
    (o.fitDrop = .noFit ∧ ∀ e ∈ o.entries, (∀ why, e.fit ≠ .unknown why) ∧
      ∀ why hn, e.fit ≠ .unfit why hn) := by
  unfold Offer.fitDrop
  split
  · next w hw =>
    obtain ⟨e, he, hs⟩ := List.exists_of_findSome?_eq_some hw
    refine .inl ⟨w, rfl, e, he, ?_⟩
    revert hs; split <;> simp_all
  · next hn =>
    split
    · next w hw =>
      obtain ⟨e, he, hs⟩ := List.exists_of_findSome?_eq_some hw
      refine .inr (.inl ⟨w, rfl, e, he, ?_⟩)
      revert hs; split <;> simp_all
    · next hn' =>
      refine .inr (.inr ⟨rfl, fun e he => ⟨fun why hw => ?_, fun why hu hw => ?_⟩⟩)
      · have := List.findSome?_eq_none_iff.1 hn e he
        rw [hw] at this; cases this
      · have := List.findSome?_eq_none_iff.1 hn' e he
        rw [hw] at this; cases this

/-- No entry of an offer without fitting entries fits. -/
private theorem no_fits {o : Offer m need conv} (h0 : o.fitting = []) :
    ∀ e ∈ o.entries, ∀ hf, e.fit ≠ .fits hf := by
  intro e he hf hfe
  obtain ⟨x, hx, -⟩ := Offer.mem_fitting.2 ⟨he, hf, hfe⟩
  rw [h0] at hx; cases hx

/-- **What `reservedClaim k` means**: `k` is the claim id of the code link, and an entry of the
offer has it. It is checked first, before the site. -/
theorem Offer.dropReason?_reservedClaim {o : Offer m need conv} {k : String}
    (h : o.feasible? input = .error (.reservedClaim k)) :
    k = codeLinkClaim ∧ ∃ e ∈ o.entries, e.claim = codeLinkClaim := by
  rcases Offer.feasible?_error h with ⟨he, hd⟩ | ⟨-, hd⟩ | ⟨-, -, hd⟩ | ⟨-, -, hd⟩ |
      ⟨-, e, -, ⟨-, hd⟩ | ⟨pf, -, ⟨r, -, hd⟩ | ⟨c, f, -, -, hd⟩⟩⟩ <;> try cases hd
  · exact ⟨rfl, he⟩
  · rcases fitDrop_cases o with ⟨w, hw, -⟩ | ⟨w, hw, -⟩ | ⟨hw, -⟩ <;> rw [hw] at hd <;>
      cases hd

/-- **What `unfit` means**: the site is available, no entry fits, and an entry was decided not
to fit for that reason, with its proof that it does not fit. -/
theorem Offer.dropReason?_unfit {o : Offer m need conv} {why : FitReason}
    (h : o.feasible? input = .error (.unfit why)) :
    o.site ∈ input.available ∧ (∀ e ∈ o.entries, ∀ hf, e.fit ≠ .fits hf) ∧
      ∃ e ∈ o.entries, ∃ hn, e.fit = .unfit why hn := by
  rcases Offer.feasible?_error h with ⟨-, hd⟩ | ⟨-, hd⟩ | ⟨hav, h0, hd⟩ | ⟨-, -, hd⟩ |
      ⟨-, e, -, ⟨-, hd⟩ | ⟨pf, -, ⟨r, -, hd⟩ | ⟨c, f, -, -, hd⟩⟩⟩ <;> try cases hd
  refine ⟨hav, no_fits h0, ?_⟩
  rcases fitDrop_cases o with ⟨w, hw, -⟩ | ⟨w, hw, he⟩ | ⟨hw, -⟩ <;> rw [hw] at hd <;>
    cases hd
  exact he

/-- **What `noFit` means**: the site is available and the offer has no entry. -/
theorem Offer.dropReason?_noFit {o : Offer m need conv}
    (h : o.feasible? input = .error .noFit) : o.site ∈ input.available ∧ o.entries = [] := by
  rcases Offer.feasible?_error h with ⟨-, hd⟩ | ⟨-, hd⟩ | ⟨hav, h0, hd⟩ | ⟨-, -, hd⟩ |
      ⟨-, e, -, ⟨-, hd⟩ | ⟨pf, -, ⟨r, -, hd⟩ | ⟨c, f, -, -, hd⟩⟩⟩ <;> try cases hd
  refine ⟨hav, ?_⟩
  rcases fitDrop_cases o with ⟨w, hw, -⟩ | ⟨w, hw, -⟩ | ⟨-, hall⟩
  · rw [hw] at hd; cases hd
  · rw [hw] at hd; cases hd
  · cases he : o.entries with
    | nil => rfl
    | cons x _ =>
      have hx : x ∈ o.entries := he ▸ List.mem_cons_self ..
      obtain ⟨hu, hn⟩ := hall x hx
      cases hfx : x.fit with
      | fits hf => exact absurd hfx (no_fits h0 x hx hf)
      | unfit w hw => exact absurd hfx (hn w hw)
      | unknown w => exact absurd hfx (hu w)

/-- **What `ambiguous n` means**: the site is available and `n`, at least two, entries fit. -/
theorem Offer.dropReason?_ambiguous {o : Offer m need conv} {n : Nat}
    (h : o.feasible? input = .error (.ambiguous n)) :
    o.site ∈ input.available ∧ o.fitting.length = n ∧ 2 ≤ n := by
  rcases Offer.feasible?_error h with ⟨-, hd⟩ | ⟨-, hd⟩ | ⟨-, -, hd⟩ | ⟨hav, h2, hd⟩ |
      ⟨-, e, -, ⟨-, hd⟩ | ⟨pf, -, ⟨r, -, hd⟩ | ⟨c, f, -, -, hd⟩⟩⟩ <;> try cases hd
  · rcases fitDrop_cases o with ⟨w, hw, -⟩ | ⟨w, hw, -⟩ | ⟨hw, -⟩ <;> rw [hw] at hd <;>
      cases hd
  · exact ⟨hav, rfl, h2⟩

/-- **What `noProof` means**: the site is available, one entry fits, and it has no proof. -/
theorem Offer.dropReason?_noProof {o : Offer m need conv}
    (h : o.feasible? input = .error .noProof) :
    o.site ∈ input.available ∧ ∃ e, o.fitting = [e] ∧ e.1.proof = none := by
  rcases Offer.feasible?_error h with ⟨-, hd⟩ | ⟨-, hd⟩ | ⟨-, -, hd⟩ | ⟨-, -, hd⟩ |
      ⟨hav, e, he, ⟨hp, -⟩ | ⟨pf, -, ⟨r, -, hd⟩ | ⟨c, f, -, -, hd⟩⟩⟩ <;> try cases hd
  · rcases fitDrop_cases o with ⟨w, hw, -⟩ | ⟨w, hw, -⟩ | ⟨hw, -⟩ <;> rw [hw] at hd <;>
      cases hd
  · exact ⟨hav, e, he, hp⟩

/-- A plan whose code is not printed is refused by `Plan.check` with that refusal. -/
private theorem check_of_code?_error {p : Plan m need} {l : Lowering conv p.chosen.impl.impl}
    {name : String} {r : Refusal} (hc : p.code? l name = .error r) (req : Request)
    (claims : List Assurance.Claim) (available : List Site) (b : Bounds need conv) :
    ∃ rs, Plan.check req claims available p l b name = .error rs ∧ r ∈ rs := by
  unfold Plan.check
  rw [hc]
  exact ⟨_, rfl, List.mem_append_right _ (List.mem_singleton_self _)⟩

/-- A plan at a site that is not available is refused by `Plan.check` with `siteUnavailable`. -/
private theorem check_of_site {p : Plan m need} {l : Lowering conv p.chosen.impl.impl}
    {available : List Site} (hs : p.site ∉ available) (req : Request)
    (claims : List Assurance.Claim) (b : Bounds need conv) (name : String) :
    ∃ rs, Plan.check req claims available p l b name = .error rs ∧
      .siteUnavailable p.site ∈ rs := by
  have hs' : available.contains p.site = false := by
    cases hc : available.contains p.site
    · rfl
    · exact absurd (List.contains_iff_mem.1 hc) hs
  unfold Plan.check
  simp only [hs', Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨_, rfl, List.mem_cons_self ..⟩
  · split
    · next h0 => simp at h0
    · exact ⟨_, rfl, List.mem_cons_self ..⟩

/-- **What `notGenerated r` means**: the site is available, one entry fits and has its proof,
the offer's code is not printed, with `r`, which is `notLowerable` or `invalidName`, and
`Plan.check` refuses the plan of that entry with `r`, for every request, claims and bounds. -/
theorem Offer.dropReason?_notGenerated {o : Offer m need conv} {r : Refusal}
    (h : o.feasible? input = .error (.notGenerated r)) :
    o.site ∈ input.available ∧ o.code? input.name = .error r ∧
      ((∃ msg, r = .notLowerable msg) ∨ r = .invalidName input.name) ∧
      ∃ e, o.fitting = [e] ∧ ∃ pf, e.1.proof = some ⟨pf⟩ ∧
        ∀ req claims b, ∃ rs, Plan.check req claims input.available (o.planOf ⟨e.1, e.2.1⟩ e.fit pf)
          o.lowering b input.name = .error rs ∧ r ∈ rs := by
  rcases Offer.feasible?_error h with ⟨-, hd⟩ | ⟨-, hd⟩ | ⟨-, -, hd⟩ | ⟨-, -, hd⟩ |
      ⟨hav, e, he, ⟨-, hd⟩ | ⟨pf, hp, ⟨r', hr, hd⟩ | ⟨c, f, -, -, hd⟩⟩⟩ <;> try cases hd
  · rcases fitDrop_cases o with ⟨w, hw, -⟩ | ⟨w, hw, -⟩ | ⟨hw, -⟩ <;> rw [hw] at hd <;>
      cases hd
  · refine ⟨hav, hr, ?_, e, he, pf, hp, fun req claims b =>
      check_of_code?_error (by rw [Offer.planOf_code?]; exact hr) req claims _ b⟩
    revert hr
    unfold Offer.code?
    split
    · split
      · split
        · split <;> intro hr <;> cases hr; exact .inl ⟨_, rfl⟩
        · split <;> intro hr <;> cases hr; exact .inl ⟨_, rfl⟩
      · intro hr; cases hr; exact .inl ⟨_, rfl⟩
    · intro hr; cases hr; exact .inr rfl

/-- **What `siteUnavailable s` means**: `s` is the offer's site and is not available, and
`Plan.check` refuses the plan of every fitting entry with `siteUnavailable s`, for every
request, claims and bounds. -/
theorem Offer.dropReason?_siteUnavailable {o : Offer m need conv} {s : Site}
    (h : o.feasible? input = .error (.siteUnavailable s)) :
    s = o.site ∧ s ∉ input.available ∧
      ∀ (e : o.Fitting) pf req claims b, ∃ rs, Plan.check req claims input.available
        (o.planOf ⟨e.1, e.2.1⟩ e.fit pf) o.lowering b input.name = .error rs ∧
        .siteUnavailable s ∈ rs := by
  rcases Offer.feasible?_error h with ⟨-, hd⟩ | ⟨hav, hd⟩ | ⟨-, -, hd⟩ | ⟨-, -, hd⟩ |
      ⟨-, e, -, ⟨-, hd⟩ | ⟨pf, -, ⟨r', -, hd⟩ | ⟨c, f, -, -, hd⟩⟩⟩ <;> try cases hd
  · exact ⟨rfl, hav, fun e pf req claims b => check_of_site hav req claims b input.name⟩
  · rcases fitDrop_cases o with ⟨w, hw, -⟩ | ⟨w, hw, -⟩ | ⟨hw, -⟩ <;> rw [hw] at hd <;>
      cases hd

/-- **What `unmetAssurance failing` means**: the site is available, one entry fits and has its
proof, its code is printed, and the claims leave `failing` unmet among the code link, the
entry's claim and the further requirements. -/
theorem Offer.dropReason?_unmetAssurance {o : Offer m need conv}
    {failing : List Assurance.Requirement}
    (h : o.feasible? input = .error (.unmetAssurance failing)) :
    o.site ∈ input.available ∧ ∃ e, o.fitting = [e] ∧ ∃ pf, e.1.proof = some ⟨pf⟩ ∧
      ∃ code, o.code? input.name = .ok code ∧
        Assurance.check input.claims (o.feasibleProfile ⟨e.1, e.2.1⟩ input code) =
          .unmet failing := by
  rcases Offer.feasible?_error h with ⟨-, hd⟩ | ⟨-, hd⟩ | ⟨-, -, hd⟩ | ⟨-, -, hd⟩ |
      ⟨hav, e, he, ⟨-, hd⟩ | ⟨pf, hp, ⟨r', -, hd⟩ | ⟨c, f, hc, hf, hd⟩⟩⟩ <;> try cases hd
  · rcases fitDrop_cases o with ⟨w, hw, -⟩ | ⟨w, hw, -⟩ | ⟨hw, -⟩ <;> rw [hw] at hd <;>
      cases hd
  · exact ⟨hav, e, he, pf, hp, c, hc, hf⟩

/-- **An offer has no drop reason exactly when it is feasible.** -/
theorem Offer.feasible?_eq_none_iff {o : Offer m need conv} :
    (∀ d, o.feasible? input ≠ .error d) ↔ ∃ f, o.feasible? input = .ok f := by
  cases o.feasible? input with
  | ok f => exact ⟨fun _ => ⟨f, rfl⟩, fun _ d h => nomatch h⟩
  | error d => exact ⟨fun h => absurd rfl (h d), fun ⟨_, h⟩ => nomatch h⟩

/-- **Each drop is an offer of the input, by its `CandidateId`, with its reason.** -/
theorem Offer.mem_dropped {e : CandidateId × DropReason} :
    e ∈ Offer.dropped input ↔
      ∃ o ∈ input.offers, o.candidateId = e.1 ∧ o.feasible? input = .error e.2 := by
  unfold Offer.dropped sortDrops
  rw [(List.mergeSort_perm _ _).mem_iff]
  unfold Offer.droppedRaw
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, hs⟩
    revert hs
    split
    · next r hr => intro hs; cases hs; exact ⟨o, ho, rfl, hr⟩
    · intro hs; cases hs
  · rintro ⟨o, ho, hk, hr⟩
    refine ⟨o, ho, ?_⟩
    rw [hr]
    simp [hk]

/-- **The drops are the infeasible offers**, by `CandidateId`, as many times as they are given,
in the order of their keys (a permutation of the order of the input). -/
theorem Offer.dropped_names :
    ((Offer.dropped input).map (·.1)).Perm
      ((input.offers.filter fun o => (o.feasible? input).toOption.isNone).map
        Offer.candidateId) := by
  unfold Offer.dropped sortDrops
  refine ((List.mergeSort_perm _ _).map _).trans ?_
  unfold Offer.droppedRaw
  generalize input.offers = l
  induction l with
  | nil => exact .nil
  | cons o os ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases o.feasible? input with
    | ok f => simpa [Except.toOption] using ih
    | error r => simpa [Except.toOption] using ih

/-! ## The result -/

/-- The checked code is the code of the offer chosen. -/
theorem Offer.checkedCode_eq {s : Offer.Selected m need conv} (hc) :
    Offer.checkedCode input s hc = s.chosen.code := by
  unfold Offer.checkedCode
  split
  · next code hp => rw [hc] at hp; cases hp; rfl
  · next hp => rw [hc] at hp; cases hp

/-- **The result of a selection**: when the offers collect to `os` and the selection on them
returns `s`, the result is its feasible offer, its code and the record. -/
theorem Offer.generate_eq_ok {os : Collected (Offer.sorted input.offers)}
    {s : Offer.Selected m need conv}
    (hp : input.profile = []) (hos : Collected.of (Offer.sorted input.offers) = .ok os)
    (hs : Offer.selectFeasible (Offer.sortedInput input) os = .ok s) :
    Offer.generate input = .ok ⟨s.chosen, s.chosen.code, Offer.recordOf input s s.chosen.code⟩ := by
  rw [Offer.generate_of_profile_nil hp]
  unfold Offer.generateFrom
  rw [hos]
  simp only
  split
  · next r hr => rw [hs] at hr; cases hr
  · next s' hs' =>
    rw [hs] at hs'
    cases hs'
    rw [Offer.checkedCode_eq]

/-- **The refusal of a selection**: when the offers collect to `os` and the selection on them
refuses with `r`, the refusal is `selection` with its record and drops reported by reference. -/
theorem Offer.generate_eq_error {os : Collected (Offer.sorted input.offers)} {r : Offer.Refused}
    (hp : input.profile = []) (hos : Collected.of (Offer.sorted input.offers) = .ok os)
    (hs : Offer.selectFeasible (Offer.sortedInput input) os = .error r) :
    Offer.generate input =
      .error (.selection (Offer.report r.record) (Offer.reportDrops r.dropped) r.reason) := by
  rw [Offer.generate_of_profile_nil hp]
  unfold Offer.generateFrom
  rw [hos]
  simp only
  split
  · next r' hr => rw [hs] at hr; cases hr; rfl
  · next s' hs' => rw [hs] at hs'; cases hs'

/-- **A result is the selected offer, and its plan passes the check with the code returned.**
The offers were collected, the feasible selection on them returned `s`, the result holds its
feasible offer, and the code is the one `Plan.check` returns for its plan, which is also its
code, and the function that `Plan.toRust?` or `Plan.toWgsl?` returns by the site. The record
holds the selection by reference, the dropped offers by reference, the tie rule, and the
support: each requirement checked of the claims (the code link, the entry's claim and the
further requirements, in that order), with a claim at hand that serves it, and only such claims,
each meeting the independent specification `ServesSpec`. -/
theorem Offer.generate_ok {g : Offer.Generated m need conv} (h : Offer.generate input = .ok g) :
    ∃ os s, Collected.of (Offer.sorted input.offers) = .ok os ∧
      Offer.selectFeasible (Offer.sortedInput input) os = .ok s ∧
      g.chosen = s.chosen ∧ g.code = s.chosen.code ∧ g.record = Offer.recordOf input s g.code ∧
      Plan.check input.request input.claims input.available g.chosen.plan g.chosen.offer.lowering
        input.range.bounds input.name = .ok g.code ∧
      g.record.support.map (·.1) =
        g.chosen.offer.feasibleProfile g.chosen.member input g.code ∧
      (∀ e ∈ g.record.support, e.2 ≠ [] ∧ ∀ k ∈ e.2, k ∈ input.claims ∧
        e.1.Serves (fun c => e.1.required ≤ c.status ∧ c.carried = []) input.claims k ∧
        ServesSpec input.claims e.1 k) ∧
      match g.code with
      | .rust f => Plan.toRust? input.request input.claims input.available g.chosen.plan
          g.chosen.offer.lowering input.range.bounds input.name = .ok f
      | .wgsl f => Plan.toWgsl? input.request input.claims input.available g.chosen.plan
          g.chosen.offer.lowering input.range.bounds input.name = .ok f := by
  rw [Offer.generate_of_profile_nil (Offer.generate_ok_profile h)] at h
  unfold Offer.generateFrom at h
  split at h
  · cases h
  · next os hos =>
    split at h
    · cases h
    · next s hs =>
        cases h
        have hok := Offer.selectFeasible_ok hs
        have hck := check_of_selected hs
        simp only [Offer.checkedCode_eq]
        have hv := (Offer.feasible?_ok (Offer.mem_feasibleOffers.1 hok.1).2).2
        have hmet := Assurance.check_met_iff.1 hv.2.2.2.2
        refine ⟨os, s, hos, hs, rfl, rfl, rfl, hck,
          by simp [Offer.recordOf, List.map_map, Function.comp_def], ?_, ?_⟩
        · intro e he
          simp only [Offer.recordOf, List.mem_map] at he
          obtain ⟨r, hr, rfl⟩ := he
          have hsat : r.Satisfied input.claims := hmet r hr
          exact ⟨supportingClaims_ne_nil hsat, fun k hk =>
            ⟨(mem_supportingClaims.1 hk).1, (mem_supportingClaims.1 hk).2,
              ((mem_supportingClaims_iff_spec hsat.2.2).1 hk).2⟩⟩
        · show match s.chosen.code with
            | .rust f => Plan.toRust? input.request input.claims input.available s.chosen.plan
                s.chosen.offer.lowering input.range.bounds input.name = .ok f
            | .wgsl f => Plan.toWgsl? input.request input.claims input.available s.chosen.plan
                s.chosen.offer.lowering input.range.bounds input.name = .ok f
          revert hck
          cases s.chosen.code <;> intro hck
          · unfold Plan.toRust?; rw [hck]
          · unfold Plan.toWgsl?; rw [hck]

/-- **Every offer that the feasible selection returns gives a result**, with that offer. -/
theorem Offer.generate_of_selectFeasible {os : Collected (Offer.sorted input.offers)}
    {s : Offer.Selected m need conv} (hp : input.profile = [])
    (hos : Collected.of (Offer.sorted input.offers) = .ok os)
    (hs : Offer.selectFeasible (Offer.sortedInput input) os = .ok s) :
    ∃ g, Offer.generate input = .ok g ∧ g.chosen = s.chosen ∧ g.code = s.chosen.code := by
  exact ⟨_, Offer.generate_eq_ok hp hos hs, rfl, rfl⟩

/-- **A result exactly when** the profile is empty, and the offers collect and the feasible
selection on them returns an offer. -/
theorem Offer.generate_ok_iff :
    (∃ g, Offer.generate input = .ok g) ↔
      input.profile = [] ∧ ∃ os s, Collected.of (Offer.sorted input.offers) = .ok os ∧
        Offer.selectFeasible (Offer.sortedInput input) os = .ok s := by
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨os, s, hos, hs, -⟩ := Offer.generate_ok h
    exact ⟨Offer.generate_ok_profile h, os, s, hos, hs⟩
  · rintro ⟨hp, os, s, hos, hs⟩
    obtain ⟨g, hg, -⟩ := Offer.generate_of_selectFeasible hp hos hs
    exact ⟨g, hg⟩

/-- The refusals of `Offer.generateFrom`. -/
private theorem generateFrom_error {e : Offer.GenerationRefusal} {hp : input.profile = []}
    (h : Offer.generateFrom input hp = .error e) :
    (∃ cs, Offer.collect (Offer.sorted input.offers) = .error cs ∧
      e = .collisions (sortCollisions cs)) ∨
      ∃ os r, Collected.of (Offer.sorted input.offers) = .ok os ∧
        Offer.selectFeasible (Offer.sortedInput input) os = .error r ∧
        e = .selection (Offer.report r.record) (Offer.reportDrops r.dropped) r.reason := by
  unfold Offer.generateFrom at h
  split at h
  · next cs hcs => cases h; exact .inl ⟨cs, Collected.of_error_iff.1 hcs, rfl⟩
  · next os hos =>
    split at h
    · next r hr => cases h; exact .inr ⟨os, r, hos, hr, rfl⟩
    · cases h

/-- **A refusal** is a non-empty profile, a collision of `collect`, sorted, or a selection that
chose nothing, reported by reference. -/
theorem Offer.generate_error {e : Offer.GenerationRefusal} (h : Offer.generate input = .error e) :
    (input.profile ≠ [] ∧ e = .profileUnsupported) ∨
    (∃ cs, Offer.collect (Offer.sorted input.offers) = .error cs ∧
      e = .collisions (sortCollisions cs)) ∨
      ∃ os r, Collected.of (Offer.sorted input.offers) = .ok os ∧
        Offer.selectFeasible (Offer.sortedInput input) os = .error r ∧
        e = .selection (Offer.report r.record) (Offer.reportDrops r.dropped) r.reason := by
  by_cases hp : input.profile = []
  · refine .inr ?_
    rw [Offer.generate_of_profile_nil hp] at h
    exact generateFrom_error h
  · rw [Offer.generate_profile hp] at h
    cases h
    exact .inl ⟨hp, rfl⟩

/-- **A collision refuses**, naming each `CandidateId` with offers of different summaries, and
no code is generated. -/
theorem Offer.generate_collision {cs : List Collision} (hp : input.profile = [])
    (h : Offer.collect (Offer.sorted input.offers) = .error cs) :
    Offer.generate input = .error (.collisions (sortCollisions cs)) ∧
      ∀ c ∈ cs, ∃ o ∈ input.offers, ∃ o' ∈ input.offers, o.candidateId = c.id ∧
        o'.candidateId = c.id ∧ o.summary ≠ o'.summary := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [Offer.generate_of_profile_nil hp]
    unfold Offer.generateFrom
    rw [Collected.of_error_iff.2 h]
  · obtain ⟨o, ho, o', ho', hrest⟩ := Offer.collect_error_mem h hc
    exact ⟨o, (Offer.sorted_perm _).subset ho, o', (Offer.sorted_perm _).subset ho', hrest⟩

/-- **The path of the code**: collect, the feasible selection, `Plan.check`, and the printer of
the site of the offer chosen, after the offers are sorted; the site was chosen with the offer. -/
theorem Offer.generate_path {g : Offer.Generated m need conv} (h : Offer.generate input = .ok g) :
    g.record.path = ⟨["Offer.sorted", "Offer.collect", "Offer.selectFeasible", "Plan.check",
      printerStage g.chosen.offer.site], g.chosen.offer.site, "offer"⟩ := by
  obtain ⟨os, s, -, -, hc, -, hr, -⟩ := Offer.generate_ok h
  rw [hr, hc]
  rfl

/-- **A further requirement that does not hold refuses.** -/
theorem Offer.generate_further {r : Further} (hr : r ∈ input.request.further)
    (hn : ¬ r.requirement.Satisfied input.claims) (g : Offer.Generated m need conv) :
    Offer.generate input ≠ .ok g := fun h => by
  obtain ⟨os, s, -, hs, -⟩ := Offer.generate_ok h
  exact Offer.selectFeasible_further (input := Offer.sortedInput input) (c := os) hr hn s hs

/-- **The order of the offers does not matter** for offers with distinct (`CandidateId`,
label) pairs: the result is the same, a refusal included, and so are its code, its
`CandidateId`, the plan returned (contract and proof) and the record. -/
theorem Offer.generate_perm {offers' : List (Offer m need conv)}
    (hn : (input.offers.map Offer.sortKey).Nodup) (hp : input.offers.Perm offers') :
    Offer.generate { input with offers := offers' } = Offer.generate input := by
  have hsort : Offer.sorted offers' = Offer.sorted input.offers :=
    (Offer.sorted_eq_of_perm hn hp).symm
  by_cases hpr0 : input.profile ≠ []
  · rw [Offer.generate_profile hpr0,
      Offer.generate_profile (input := { input with offers := offers' }) hpr0]
  have hpr : input.profile = [] := Classical.not_not.1 hpr0
  have hpr' : ({ input with offers := offers' } : GenerationInput m need conv).profile = [] := hpr
  cases hos : Offer.collect (Offer.sorted input.offers) with
  | error cs =>
    have hos' : Offer.collect (Offer.sorted { input with offers := offers' }.offers) =
        .error cs := by
      show Offer.collect (Offer.sorted offers') = _
      rw [hsort, hos]
    rw [(Offer.generate_collision hpr hos).1, (Offer.generate_collision hpr' hos').1]
  | ok os =>
    have hos' : Offer.collect (Offer.sorted { input with offers := offers' }.offers) =
        .ok os := by
      show Offer.collect (Offer.sorted offers') = _
      rw [hsort, hos]
    have hsel : Offer.selectFeasible (Offer.sortedInput { input with offers := offers' })
          ⟨os, hos'⟩ = Offer.selectFeasible (Offer.sortedInput input) ⟨os, hos⟩ :=
      Offer.selectFeasible_perm (input := Offer.sortedInput input) (c := ⟨os, hos⟩)
        (List.Perm.refl os)
    cases hs : Offer.selectFeasible (Offer.sortedInput input) ⟨os, hos⟩ with
    | ok s =>
      have hrec : Offer.recordOf { input with offers := offers' } s s.chosen.code =
          Offer.recordOf input s s.chosen.code := by
        unfold Offer.recordOf
        dsimp only
        rw [hsort]
        rfl
      rw [Offer.generate_eq_ok hpr (Collected.of_ok hos) hs,
        Offer.generate_eq_ok hpr' (Collected.of_ok hos') (hsel.trans hs), hrec]
    | error r =>
      rw [Offer.generate_eq_error hpr (Collected.of_ok hos) hs,
        Offer.generate_eq_error hpr' (Collected.of_ok hos') (hsel.trans hs)]

/-- In particular for offers with distinct `CandidateId`s. -/
theorem Offer.generate_perm_of_nodup {offers' : List (Offer m need conv)}
    (hn : (input.offers.map Offer.candidateId).Nodup) (hp : input.offers.Perm offers') :
    Offer.generate { input with offers := offers' } = Offer.generate input := by
  refine Offer.generate_perm ?_ hp
  rw [List.Nodup, List.pairwise_map] at hn ⊢
  exact hn.imp fun h he => h (congrArg Prod.fst he)

/-! ## The evidence of the result -/

/-- **The support of the code link and of the entry's claim.** The first two requirements checked
are the code link and the requirement on the entry's claim, both about the subject of the code
returned at the chosen offer's own site; every claim listed for them has their claim id and that
subject. -/
theorem Offer.generate_own_support {g : Offer.Generated m need conv}
    (h : Offer.generate input = .ok g) :
    ∃ rest, g.record.support =
      (g.chosen.offer.linkRequirement input.request input.range.bounds g.code,
          supportingClaims input.claims
            (g.chosen.offer.linkRequirement input.request input.range.bounds g.code)) ::
        (g.chosen.offer.entryRequirement g.chosen.member input.request input.range.bounds g.code,
          supportingClaims input.claims (g.chosen.offer.entryRequirement g.chosen.member
            input.request input.range.bounds g.code)) :: rest ∧
      (∀ k ∈ supportingClaims input.claims
          (g.chosen.offer.linkRequirement input.request input.range.bounds g.code),
        k.id = codeLinkClaim ∧ k.subject = some (subject g.chosen.offer.site g.code.print)) ∧
      ∀ k ∈ supportingClaims input.claims (g.chosen.offer.entryRequirement g.chosen.member
          input.request input.range.bounds g.code),
        k.id = g.record.claim ∧ k.subject = some (subject g.chosen.offer.site g.code.print) := by
  obtain ⟨os, s, -, -, hc, -, hr, -⟩ := Offer.generate_ok h
  obtain ⟨gc, gcode, grec⟩ := g
  simp only at hc hr ⊢
  subst hc hr
  refine ⟨_, rfl, ?_, ?_⟩
  · intro k hk
    have hk' := (mem_supportingClaims.1 hk).2.1.1
    exact ⟨hk'.1, hk'.2⟩
  · intro k hk
    have hk' := (mem_supportingClaims.1 hk).2.1.1
    exact ⟨hk'.1, hk'.2⟩

/-- **A claim about another text does not serve.** When no claim at hand with the claim id of
an entry is about the text `t` at the site of its offer, no result has that claim id and code
whose subject is `t`. -/
theorem Offer.generate_foreign_claim_unused {g : Offer.Generated m need conv}
    (h : Offer.generate input = .ok g)
    (hn : ∀ k ∈ input.claims, k.id = g.record.claim →
      k.subject ≠ some (subject g.chosen.offer.site g.code.print)) : False := by
  obtain ⟨rest, hsup, -, hent⟩ := Offer.generate_own_support h
  obtain ⟨-, -, -, -, -, -, -, -, -, hall, -⟩ := Offer.generate_ok h
  have := hall _ (by rw [hsup]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ this.1
  exact hn k (this.2 k hk).1 (hent k hk).1 (hent k hk).2

/-- **One proof, each site its own link.** A proof of the contract of the entry chosen holds of
the implementation of every offer with the same `ImplId`, whatever its site: the lowered models
are equal, so the implementations agree. The code returned is not adopted on that proof alone:
the code link about its own site and its own text is met. -/
theorem Offer.generate_shared_proof {g : Offer.Generated m need conv}
    (h : Offer.generate input = .ok g) :
    (∀ o' : Offer m need conv, o'.implId = g.chosen.offer.implId →
      g.chosen.entry.1.contract.Holds o'.impl.impl) ∧
      (g.chosen.offer.linkRequirement input.request input.range.bounds g.code).Satisfied
        input.claims := by
  obtain ⟨os, s, -, hs, hc, hcode, -⟩ := Offer.generate_ok h
  refine ⟨fun o' hid => ?_, ?_⟩
  · have heq : o'.impl.impl = g.chosen.offer.impl.impl := funext fun x => by
      rw [← o'.lowering.agrees x, ← g.chosen.offer.lowering.agrees x]
      simp only [Offer.implId, ImplId.mk.injEq] at hid
      rw [hid]
    rw [heq]
    exact g.chosen.proof
  · have hok := Offer.selectFeasible_ok hs
    rw [hc, hcode]
    exact hok.2.2.2.2.2.2.2.1

/-! ## Ties, tolerance and cost -/

/-- **Under the default, a result was chosen without a tie.** -/
theorem Offer.generate_refuse (ht : input.quality.tie = .refuse)
    {g : Offer.Generated m need conv} (h : Offer.generate input = .ok g) :
    g.record.tieRule = none := by
  obtain ⟨os, s, -, hs, -, -, hr, -⟩ := Offer.generate_ok h
  rw [hr]
  exact (Offer.selectFeasible_refuse (input := Offer.sortedInput input) (c := os) ht hs).1

/-- **A tie refuses**: when the selection on the collected feasible offers ends in a tie, the
refusal is `selection`. When the selection was run (`notChosen`), its record has the same tie;
when a check before it refused, no selection was run and the decision is `refused`. -/
theorem Offer.generate_tie {os : Collected (Offer.sorted input.offers)} {ks : List CandidateId}
    (hp : input.profile = []) (hos : Collected.of (Offer.sorted input.offers) = .ok os)
    (ht : (Offer.feasibleRecord ((Offer.sortedInput input).withOffers os.offers)).decision =
      .tie ks) :
    ∃ r dr rs, Offer.generate input = .error (.selection r dr rs) ∧
      (rs = .notChosen → r.decision = .tie ks) ∧ (rs ≠ .notChosen → r.decision = .refused) := by
  cases hs : Offer.selectFeasible (Offer.sortedInput input) os with
  | ok s =>
    have hok := Offer.selectFeasible_ok hs
    rw [← hok.2.2.1] at ht
    rcases hok.2.2.2.2.1 with ⟨_, hd, _⟩ | ⟨_, hd, _⟩ <;> rw [ht] at hd <;> cases hd
  | error r =>
    obtain ⟨-, -, -, hn, hc⟩ := Offer.selectFeasible_error hs
    refine ⟨Offer.report r.record, Offer.reportDrops r.dropped, r.reason,
      Offer.generate_eq_error hp hos hs, fun h' => ?_, fun h' => ?_⟩
    · show Offer.reportDecision r.record.decision = _
      rw [hn h', ht]
      rfl
    · show Offer.reportDecision r.record.decision = _
      rw [(hc h').2]
      rfl

/-- **A tie refuses with that tie, when the checks pass**: with an empty profile, no reserved
further claim id and no missing objective, the refusal is `selection` with the record of the
selection, whose decision is the same tie. -/
theorem Offer.generate_tie_of_checks {os : Collected (Offer.sorted input.offers)}
    {ks : List CandidateId} (hp : input.profile = [])
    (hr : Offer.reservedClaims input = [])
    (hm : Offer.missingObjective ((Offer.sortedInput input).withOffers os.offers) = none)
    (hos : Collected.of (Offer.sorted input.offers) = .ok os)
    (ht : (Offer.feasibleRecord ((Offer.sortedInput input).withOffers os.offers)).decision =
      .tie ks) :
    ∃ r dr, Offer.generate input = .error (.selection r dr .notChosen) ∧ r.decision = .tie ks := by
  cases hs : Offer.selectFeasible (Offer.sortedInput input) os with
  | ok s =>
    have hok := Offer.selectFeasible_ok hs
    rw [← hok.2.2.1] at ht
    rcases hok.2.2.2.2.1 with ⟨_, hd, _⟩ | ⟨_, hd, _⟩ <;> rw [ht] at hd <;> cases hd
  | error r =>
    obtain ⟨hn, hrec⟩ := Offer.selectFeasible_error_notChosen
      (input := Offer.sortedInput input) (c := os) hp hr hm hs
    refine ⟨Offer.report r.record, Offer.reportDrops r.dropped, ?_, ?_⟩
    · rw [← hn]
      exact Offer.generate_eq_error hp hos hs
    · show Offer.reportDecision r.record.decision = _
      rw [hrec, ht]
      rfl

private theorem eq_of_nodup_map' {β γ : Type} {f : β → γ} :
    ∀ {l : List β}, (l.map f).Nodup → ∀ {x y}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: l, hn, x, y, hx, hy, he => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hx with hxa | hxl
    · rcases List.mem_cons.1 hy with hya | hyl
      · rw [hxa, hya]
      · subst hxa; exact absurd (he ▸ List.mem_map_of_mem hyl) hn.1
    · rcases List.mem_cons.1 hy with hya | hyl
      · subst hya; exact absurd (he.symm ▸ List.mem_map_of_mem hxl) hn.1
      · exact eq_of_nodup_map' hn.2 hxl hyl he

/-- When the selection returns an offer, no two feasible candidates have one key. -/
private theorem feasible_keys_nodup {input : GenerationInput m need conv}
    {c : Collected input.offers} {s : Offer.Selected m need conv}
    (hs : Offer.selectFeasible input c = .ok s) :
    ((Offer.feasibleCandidates (input.withOffers c.offers)).map (·.key)).Nodup := by
  have hok := Offer.selectFeasible_ok hs
  have hp : (input.withOffers c.offers).profile = [] := (Offer.selectFeasible_checks hs).1
  apply Classical.byContradiction
  intro hnn
  have hdk := (selectWith_duplicateKeys_iff (o := CandidateId.order) (p := [])
    (q := (input.withOffers c.offers).quality)
    (ks := Offer.feasibleCandidates (input.withOffers c.offers))).2 ⟨hnn, rfl⟩
  rw [← Offer.feasibleRecord_eq hp, ← hok.2.2.1] at hdk
  rcases hok.2.2.2.2.1 with ⟨d, hd, -⟩ | ⟨ks, hd, -⟩ <;> rw [hd] at hdk <;> cases hdk

/-- The feasible candidate with the key of the offer chosen is the candidate of that offer. -/
private theorem selected_candidate_eq {input : GenerationInput m need conv}
    {c : Collected input.offers} {s : Offer.Selected m need conv}
    (hs : Offer.selectFeasible input c = .ok s)
    {k : Selection.Candidate CandidateId}
    (hc : k ∈ Offer.feasibleCandidates (input.withOffers c.offers))
    (hk : k.key = s.chosen.offer.candidateId) : k = s.chosen.candidate input.claims :=
  eq_of_nodup_map' (feasible_keys_nodup hs) hc
    (List.mem_map_of_mem (Offer.selectFeasible_ok hs).1) hk

/-- The offer chosen is a feasible candidate without a reason to exclude it. -/
private theorem selectFeasible_chosen_candidate {input : GenerationInput m need conv}
    {c : Collected input.offers} {s : Offer.Selected m need conv}
    (hs : Offer.selectFeasible input c = .ok s) :
    exclusions input.quality ((s.chosen.candidate input.claims).facts []) = [] := by
  have hok := Offer.selectFeasible_ok hs
  have hp : (input.withOffers c.offers).profile = [] := (Offer.selectFeasible_checks hs).1
  have key : ∀ k ∈ Offer.feasibleCandidates (input.withOffers c.offers),
      k.key = s.chosen.offer.candidateId →
      exclusions input.quality (k.facts []) = [] →
      exclusions input.quality ((s.chosen.candidate input.claims).facts []) = [] :=
    fun k hk hkk he => by rw [← selected_candidate_eq hs hk hkk]; exact he
  rcases hok.2.2.2.2.1 with ⟨d, hd, -⟩ | ⟨ks, hd, -⟩
  · rw [hok.2.2.1, Offer.feasibleRecord_eq hp] at hd
    obtain ⟨k, hk, hck, ha, hh, hm⟩ := selectWith_chosen_meets hd
    refine key k hk hck ?_
    have hx : hardExclusions input.quality (k.facts []) = [] :=
      List.filterMap_eq_nil_iff.2 fun b hb => by
        obtain ⟨v, hv, had⟩ := hh b hb
        simp [hv, had]
    unfold exclusions
    rw [ha]
    simp only
    rw [hx]
    simp only [assuranceExclusions, Selection.Candidate.facts, hm]
  · rw [hok.2.2.1, Offer.feasibleRecord_eq hp] at hd
    obtain ⟨-, hmem', -, hall⟩ := selectWith_tieBroken hd
    obtain ⟨k, hk, hck, he⟩ := hall _ hmem'
    exact key k hk hck he

/-- **Within the tolerance.** Under a hard bound of the error metric at most `t`, the entry
chosen states an error of at most `t`. -/
theorem Offer.generate_within {t : Nat}
    (hb : { metric := errorMetric, limit := t } ∈ input.quality.hard)
    {g : Offer.Generated m need conv} (h : Offer.generate input = .ok g) :
    errorBound g.chosen.entry.1.contract.accuracy ≤ t := by
  obtain ⟨os, s, -, hs, hc, -⟩ := Offer.generate_ok h
  have he := selectFeasible_chosen_candidate hs
  obtain ⟨v, hv, hadm⟩ := (meets_of_exclusions_nil he).2.1 _ hb
  rw [hc]
  simp [Selection.Facts.value?, Selection.Candidate.facts, FeasibleOffer.candidate,
    Offer.values] at hv
  subst hv
  simpa [Quality.Bound.admits, errorMetric] using hadm

/-- **Best on the first objective.** Under the rule `refuse`, no other feasible candidate without
a reason to exclude it is better than the result's on the first objective: each has the same
facts, or the result's is at least as good. -/
theorem Offer.generate_best_first {mt : Metric} {ms : List Metric}
    (ht : input.quality.tie = .refuse) (hq : input.quality.objectives = mt :: ms)
    {g : Offer.Generated m need conv} (h : Offer.generate input = .ok g) :
    ∃ os, Collected.of (Offer.sorted input.offers) = .ok os ∧
      ∀ c' ∈ Offer.feasibleCandidates ((Offer.sortedInput input).withOffers os.offers),
        exclusions input.quality (c'.facts []) = [] →
          c'.facts [] = (g.chosen.candidate input.claims).facts [] ∨
            AtLeastAsGood mt ((g.chosen.candidate input.claims).facts []) (c'.facts []) := by
  obtain ⟨os, s, hos, hs, hc, -⟩ := Offer.generate_ok h
  refine ⟨os, hos, ?_⟩
  obtain ⟨-, d, hd⟩ :=
    Offer.selectFeasible_refuse (input := Offer.sortedInput input) (c := os) ht hs
  rw [(Offer.selectFeasible_ok hs).2.2.1,
    Offer.feasibleRecord_eq (input := (Offer.sortedInput input).withOffers os.offers)
      (Offer.selectFeasible_checks hs).1] at hd
  obtain ⟨c, hcm, hck, -, hbest⟩ := selectWith_chosen_best_first hq hd
  have hce : c = s.chosen.candidate input.claims := selected_candidate_eq hs hcm hck
  rw [hc, ← hce]
  exact hbest

/-- **The only candidate without a reason to exclude it is the result**, without a tie rule. -/
theorem Offer.generate_of_only {os : Collected (Offer.sorted input.offers)}
    {f : FeasibleOffer m need conv}
    (hp : input.profile = []) (hos : Collected.of (Offer.sorted input.offers) = .ok os)
    (hf : f ∈ Offer.feasibleOffers ((Offer.sortedInput input).withOffers os.offers))
    (hn : ((Offer.feasibleCandidates ((Offer.sortedInput input).withOffers os.offers)).map
      (·.key)).Nodup)
    (hsub : ((Offer.feasibleCandidates ((Offer.sortedInput input).withOffers os.offers)).map
      (·.subject)).Nodup)
    (he : exclusions input.quality ((f.candidate input.claims).facts []) = [])
    (hother : ∀ c' ∈ Offer.feasibleCandidates ((Offer.sortedInput input).withOffers os.offers),
      c' ≠ f.candidate input.claims → exclusions input.quality (c'.facts []) ≠ [])
    (hr : Offer.reservedClaims ((Offer.sortedInput input).withOffers os.offers) = [])
    (hm : Offer.missingObjective ((Offer.sortedInput input).withOffers os.offers) = none) :
    ∃ g, Offer.generate input = .ok g ∧ g.chosen = f ∧ g.record.tieRule = none := by
  have hd := selectWith_chosen_of_only (o := CandidateId.order) hn hsub
    (List.mem_map_of_mem hf) he hother
  have hd' : (Offer.feasibleRecord ((Offer.sortedInput input).withOffers os.offers)).decision =
      .chosen (f.candidate input.claims).key none := by
    rw [Offer.feasibleRecord_eq (input := (Offer.sortedInput input).withOffers os.offers) hp]
    exact hd
  obtain ⟨s, hs, hk, hnone⟩ :=
    Offer.selectFeasible_of_chosen (input := Offer.sortedInput input) (c := os) hr hm hd'
  obtain ⟨g, hg, hgc, -⟩ := Offer.generate_of_selectFeasible hp hos hs
  have hn' : ((Offer.feasibleOffers ((Offer.sortedInput input).withOffers os.offers)).map
      (·.offer.candidateId)).Nodup := by
    simpa [Offer.feasibleCandidates, FeasibleOffer.candidate, Function.comp_def] using hn
  have hsf : s.chosen = f := eq_of_nodup_map' hn' (Offer.selectFeasible_ok hs).1 hf hk
  obtain ⟨os', s', hos', hs', -, -, hr, -⟩ := Offer.generate_ok hg
  rw [hos] at hos'
  cases hos'
  rw [hs] at hs'
  cases hs'
  exact ⟨g, hg, hgc.trans hsf, by rw [hr]; exact hnone⟩

/-- **A refusal of the selection names generated text only by reference.** Its record and its
drops are the reports of those of the selection on the collected offers, whose profile is empty:
the record of the feasible candidates when the selection was run (`notChosen`), otherwise that of
a selection not run; every subject they state is a reference (`Offer.report_subjects`,
`Offer.reportDrops_subjects`). -/
theorem Offer.generate_selection_refusal {r : Record CandidateId}
    {dr : List (CandidateId × DropReason)} {rs : Offer.RefusalReason}
    (h : Offer.generate input = .error (.selection r dr rs)) :
    ∃ os rf, Collected.of (Offer.sorted input.offers) = .ok os ∧
      Offer.selectFeasible (Offer.sortedInput input) os = .error rf ∧
      r = Offer.report rf.record ∧ dr = Offer.reportDrops rf.dropped ∧
      (rf.reason = .notChosen →
        rf.record = Offer.feasibleRecord ((Offer.sortedInput input).withOffers os.offers)) ∧
      (rf.reason ≠ .notChosen → rf.record = unrunRecord []) ∧
      r.profile = some [] := by
  rcases Offer.generate_error h with ⟨-, he⟩ | ⟨cs, -, he⟩ | ⟨os, rf, hos, hs, he⟩
  · cases he
  · cases he
  · cases he
    obtain ⟨-, -, -, hn, hc⟩ := Offer.selectFeasible_error hs
    have hp : input.profile = [] := profile_nil_of_ne h (by intro h'; cases h')
    have hsp : (Offer.sortedInput input).profile = [] := hp
    refine ⟨os, rf, hos, hs, rfl, rfl, hn, fun h' => by rw [(hc h').1, hsp], ?_⟩
    show rf.record.profile = some []
    by_cases h' : rf.reason = .notChosen
    · rw [hn h', Offer.feasibleRecord_eq
        (input := (Offer.sortedInput input).withOffers os.offers) hp]
      exact selectWith_profile _ _ _
    · rw [(hc h').1, hsp]
      rfl

/-! ## Sorted collisions, merged offers, the request and the hard constraints -/

/-- **Collision reports are sorted**: by `CandidateId.order`, and the labels of each in the order
of strings. -/
theorem sortCollisions_sorted (cs : List Collision) :
    (sortCollisions cs).Pairwise (fun a b => CandidateId.order.le a.id b.id = true) ∧
      ∀ c ∈ sortCollisions cs, c.labels.Pairwise
        (fun a b => Selection.KeyOrder.string.le a b = true) := by
  refine ⟨List.pairwise_mergeSort (le := fun a b : Collision => CandidateId.order.le a.id b.id)
    (fun a b c hab hbc => CandidateId.order.trans a.id b.id c.id hab hbc)
    (fun a b => by rcases CandidateId.order.total a.id b.id with h | h <;> simp [h]) _,
    fun c hc => ?_⟩
  obtain ⟨c0, -, rfl⟩ := List.mem_map.1 ((List.mergeSort_perm _ _).subset hc)
  exact List.pairwise_mergeSort (le := Selection.KeyOrder.string.le)
    (fun a b c hab hbc => Selection.KeyOrder.string.trans a b c hab hbc)
    (fun a b => by rcases Selection.KeyOrder.string.total a b with h | h <;> simp [h]) _

/-- **The sorted collisions are the collisions**: each with its id and a permutation of its
labels, and every collision is there. -/
theorem mem_sortCollisions {cs : List Collision} {c : Collision} :
    c ∈ sortCollisions cs ↔ ∃ c0 ∈ cs, c.id = c0.id ∧
      c.labels = c0.labels.mergeSort Selection.KeyOrder.string.le := by
  unfold sortCollisions
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map]
  constructor
  · rintro ⟨c0, hc0, rfl⟩
    exact ⟨c0, hc0, rfl, rfl⟩
  · rintro ⟨c0, hc0, hid, hl⟩
    exact ⟨c0, hc0, by cases c; simp only at hid hl; subst hid hl; rfl⟩

/-- **The merged offers.** The record lists the labels of every offer of the input with the
`CandidateId` chosen, in the sorted order; the label of the offer returned is among them. -/
theorem Offer.generate_merged {g : Offer.Generated m need conv}
    (h : Offer.generate input = .ok g) :
    g.record.merged = ((Offer.sorted input.offers).filter fun o =>
        o.candidateId == g.record.chosen).map (·.label) ∧
      g.chosen.offer.label ∈ g.record.merged := by
  obtain ⟨os, s, hos, hs, hc, -, hr, -⟩ := Offer.generate_ok h
  rw [hr, hc]
  refine ⟨rfl, ?_⟩
  have hmem : s.chosen.offer ∈ os.offers := (Offer.selectFeasible_ok hs).2.1
  exact List.mem_map.2 ⟨s.chosen.offer, List.mem_filter.2
    ⟨(Offer.collect_ok_mem os.collected hmem).1, by simp⟩, rfl⟩

/-- **The chosen code meets the request.** Every requirement checked for it holds of the claims:
the code link and the entry's claim, both at the level the request asks and about the code
returned, and every further requirement of the request. -/
theorem Offer.generate_meets_request {g : Offer.Generated m need conv}
    (h : Offer.generate input = .ok g) :
    (∀ r ∈ g.chosen.offer.feasibleProfile g.chosen.member input g.code,
        r.Satisfied input.claims) ∧
      (g.chosen.offer.linkRequirement input.request input.range.bounds g.code).required =
        input.request.evidence.toStatus ∧
      (g.chosen.offer.entryRequirement g.chosen.member input.request input.range.bounds
        g.code).required = input.request.evidence.toStatus ∧
      ∀ r ∈ input.request.further, r.requirement.Satisfied input.claims := by
  obtain ⟨os, s, -, hs, hc, hcode, -⟩ := Offer.generate_ok h
  have hok := Offer.selectFeasible_ok hs
  have hv := (Offer.feasible?_ok (Offer.mem_feasibleOffers.1 hok.1).2).2
  obtain ⟨gc, gcode, grec⟩ := g
  simp only at hc hcode ⊢
  subst hc hcode
  exact ⟨Assurance.check_met_iff.1 hv.2.2.2.2, rfl, rfl, hok.2.2.2.2.2.2.2.2⟩

/-- **The chosen offer meets the hard constraints** of the quality requirement, with values that
are present. -/
theorem Offer.generate_meets_hard {g : Offer.Generated m need conv}
    (h : Offer.generate input = .ok g) :
    ∀ b ∈ input.quality.hard, ((g.chosen.candidate input.claims).facts []).Meets b := by
  obtain ⟨os, s, -, hs, hc, -⟩ := Offer.generate_ok h
  rw [hc]
  exact (meets_of_exclusions_nil (selectFeasible_chosen_candidate hs)).2.1

/-- **The order of the input does not reach the selection**: for offers with distinct
(`CandidateId`, label) pairs, it starts from the sorted input (sort, then collect): every
permutation sorts to the same list, so collects to the same offers, and the result is the same
(`generate_perm`). It is not a statement about `Offer.collect` on the unsorted input. -/
theorem Offer.generate_order {offers' : List (Offer m need conv)}
    (hn : (input.offers.map Offer.sortKey).Nodup) (hp : input.offers.Perm offers') :
    Offer.sorted offers' = Offer.sorted input.offers ∧
      Offer.collect (Offer.sorted offers') = Offer.collect (Offer.sorted input.offers) ∧
      Offer.generate { input with offers := offers' } = Offer.generate input :=
  ⟨(Offer.sorted_eq_of_perm hn hp).symm, by rw [Offer.sorted_eq_of_perm hn hp],
    Offer.generate_perm hn hp⟩

end Evidentc.Realization
