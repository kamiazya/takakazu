import Evidentc.Realization.Feasible
import Evidentc.Sha256

/-!
# From a requirement to the generated code, with its record

`Offer.generate input` is the one entry from offers to code:

0. a non-empty profile refuses (`profileUnsupported`, `generate_profile`); otherwise a
   file-local function of this module, which takes the proof that the profile is empty, runs the
   steps below;
1. `Collected.of` (`Offer.collect`) on the offers, which merges nothing: two or more offers with
   one `CandidateId` give the refusal `collisions`, which names each such `CandidateId` with the
   labels of all its offers (`generate_collision`), sorted by `CandidateId.order` with the labels
   of each in order (`sortCollisions_sorted`);
2. `Offer.selectFeasible` on the input and the collected offers, which are its offers
   (`Evidentc.Realization.Feasible`). A refusal of the selection gives the refusal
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
`generate_path`), and the label of the offer returned, the only one with its `CandidateId`
(`merged`, `generate_merged`). What is proved of the result besides `generate_ok`: the code
meets the request (`generate_meets_request`) and the offer meets the hard constraints of the
quality requirement (`generate_meets_hard`).

**The caller's profile is not applied** (Q-p). `GenerationInput.profile` has no default, and a
non-empty one refuses generation, until the shared policy decides where a profile goes. The
further requirements of the request are not a substitute: a requirement of a profile without a
subject is asked of each candidate's own subject, while a further requirement is read as
written.

**No generated text in a refusal, nor in the reports of others.** The subject of a requirement
about generated code is the site with its printed text. In the record of the selection and in
the reasons of the offers dropped, every such subject is replaced by the site, then `sha256:`
and the SHA-256 of exactly the printed text, without the site (`Offer.subjectRef`,
`subjectRef_subject`, `reportRequirement_subject_eq`, `Offer.report`,
`Internal.Offer.reportDrop`): the digest is that of the printed text of this one function. It
equals the checksum of a file only if the file holds exactly that text: a file with a header
comment or other functions does not match, and a match shows that the text is in the file, not
that a build used it. The message of a printer that refused (`notLowerable`), which may quote
generated text, is replaced by
`sha256:` and the SHA-256 of the message (`Offer.textRef`). A refusal holds no value of type
`Code`. Only the support of the result, which is about the code returned, keeps its
subject in clear. `CandidateId`s stay in clear as keys: they hold the lowered model and the site,
which are the caller's input, not generated text; so do the labels of a collision, the name
asked (`invalidName`), the reasons of fit and the claim id of a `reservedClaim` drop or refusal
(a claim id of the caller's input). Nothing about SHA-256 is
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

**The order of the input is not used.** `Offer.collect` merges nothing: offers with one
`CandidateId` collide, whatever they state, so the contract and the proof of the offer chosen
are those of the only offer with its `CandidateId` (`generate_merged`). A contract carries no
comparable form of its domain (a `DomainForm` is a separate value, not part of an entry), so
offers that differ only in a domain cannot be told apart from exact duplicates; both collide
(`GenerateExamples`: `directAt .rust` and `narrowOffer`). `generate_perm` states that the result,
a refusal included, is the same under every permutation of the offers, with no hypothesis. The
record field `merged` is kept, and holds the one label.

**The axioms of a proof are not visible here.** `Offer.generate` takes the proof of an entry as
a value and cannot tell which axioms it relies on; those are checked by the axiom check of the
module that states the proof, not by generation.

**Removed relative to the earlier draft.** `generate_meets_profile`: a profile is not applied
(Q-p); a non-empty one refuses instead. The sort of the offers before `collect` (`Offer.sorted`,
`Offer.sortKey`, `offerOrder`, `lexOrder`, `Offer.sortedInput`) and the theorems that needed
distinct (`CandidateId`, label) pairs (`generate_perm_of_nodup`, `generate_order`): with nothing
merged, the order of the offers reaches neither the collisions nor the selection, and
`generate_perm` holds for every permutation.

**Kept from the earlier draft**, over `DropReason` of `Evidentc.Realization.Feasible`: the
meaning of each drop reason (`Offer.dropReason?_*`), and `report_same` and `report_subjects`;
the other theorems of the earlier draft on drop reasons, on the offers dropped (now up to the
order of the keys) and on reports are kept as file-local lemmas of this module.
`GenerationRecord.tieRule` is a field instead of a function of the record.
-/

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric TieRule)
open Selection (Exclusion Decision Record)

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-! ## Reports by reference -/

/-- A text by reference: `sha256:` and the SHA-256 of exactly that text. -/
def Offer.textRef (t : String) : String := "sha256:" ++ Sha256.hex t

/-- The site and the code of a subject `subject site code`, read back from the text. -/
private def subjectParts (s : String) : Option (Site × String) :=
  [Backend.Target.rust, Backend.Target.wgsl].findSome? fun st =>
    let p := (siteName st ++ ": ").toList
    if p.isPrefixOf s.toList then some (st, String.ofList (s.toList.drop p.length)) else none

/-- **A subject reported by reference**: for a subject `subject site code`, the site in clear,
then the reference of exactly the code (`Offer.textRef`), so that the digest is that of the
printed text alone (`subjectRef_subject`); any other text by its reference. -/
def Offer.subjectRef (s : String) : String :=
  match subjectParts s with
  | some (st, code) => siteName st ++ ": " ++ Offer.textRef code
  | none => Offer.textRef s

/-- The site and the code are read back from a subject. -/
private theorem subjectParts_subject (st : Site) (code : String) :
    subjectParts (subject st code) = some (st, code) := by
  cases st <;> simp [subjectParts, subject, siteName, List.findSome?, List.isPrefixOf]

/-- **The digest of a subject is the SHA-256 of exactly its code**, with the site beside it, not
hashed. -/
theorem Offer.subjectRef_subject (st : Site) (code : String) :
    Offer.subjectRef (subject st code) = siteName st ++ ": sha256:" ++ Sha256.hex code := by
  simp only [Offer.subjectRef, subjectParts_subject, Offer.textRef, String.append_assoc]
  rfl

/-- A requirement as reported: its subject by reference. -/
def Offer.reportRequirement (r : Assurance.Requirement) : Assurance.Requirement :=
  { r with subject := r.subject.map Offer.subjectRef }

/-- A reason of the selection as reported: the failing requirements by reference. -/
private def Offer.reportExclusion : Exclusion → Exclusion
  | .unmetAssurance failing => .unmetAssurance (failing.map Offer.reportRequirement)
  | e => e

/-- A decision as reported: repeated subjects by reference. -/
private def Offer.reportDecision : Decision CandidateId → Decision CandidateId
  | .duplicateSubjects subjects => .duplicateSubjects (subjects.map Offer.subjectRef)
  | d => d

/-- **The record of a selection, reported by reference.** -/
def Offer.report (r : Record CandidateId) : Record CandidateId :=
  { r with excluded := r.excluded.map fun e => (e.1, e.2.map Offer.reportExclusion),
           decision := Offer.reportDecision r.decision }

/-- A refusal of generation as reported: the requirement, and the message of a printer that
refused (which may quote generated text), by reference. -/
private def Offer.reportRefusal : Refusal → Refusal
  | .unmetAssurance r => .unmetAssurance (Offer.reportRequirement r)
  | .notLowerable msg => .notLowerable (Offer.textRef msg)
  | r => r

/-- **A reason to drop an offer, reported by reference.** -/
def Internal.Offer.reportDrop : DropReason → DropReason
  | .unmetAssurance failing => .unmetAssurance (failing.map Offer.reportRequirement)
  | .notGenerated r => .notGenerated (Offer.reportRefusal r)
  | d => d

/-- A `reservedClaim` drop is reported as it is: its id is a claim id of the input. -/
private theorem Offer.reportDrop_reservedClaim (k : String) :
    Internal.Offer.reportDrop (.reservedClaim k) = .reservedClaim k := rfl

/-- The offers dropped, reported by reference. -/
def Offer.reportDrops (l : List (CandidateId × DropReason)) : List (CandidateId × DropReason) :=
  l.map fun e => (e.1, Internal.Offer.reportDrop e.2)

/-- The excluded candidates of the report are those of the record, each reason through
`Offer.reportExclusion`. -/
private theorem Offer.report_excluded (r : Record CandidateId) :
    (Offer.report r).excluded = r.excluded.map fun e => (e.1, e.2.map Offer.reportExclusion) :=
  rfl

/-- The decision of the report is the decision through `Offer.reportDecision`. -/
private theorem Offer.report_decision_eq (r : Record CandidateId) :
    (Offer.report r).decision = Offer.reportDecision r.decision := rfl

/-- A reason `unmetAssurance` is reported with each failing requirement through
`Offer.reportRequirement`; every other reason is reported as it is. -/
private theorem Offer.reportExclusion_eq (e : Exclusion) :
    (∀ failing, e = .unmetAssurance failing →
      Offer.reportExclusion e = .unmetAssurance (failing.map Offer.reportRequirement)) ∧
    ((∀ failing, e ≠ .unmetAssurance failing) → Offer.reportExclusion e = e) := by
  cases e with
  | unmetAssurance fs => exact ⟨fun _ h => (by cases h; rfl), fun h => absurd rfl (h fs)⟩
  | _ => exact ⟨fun _ h => (by cases h), fun _ => rfl⟩

/-- A decision `duplicateSubjects` is reported with the reference of each subject; every other
decision as it is. -/
private theorem Offer.reportDecision_eq (d : Decision CandidateId) :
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
private theorem Offer.reportRequirement_fields (r : Assurance.Requirement) :
    (Offer.reportRequirement r).claim = r.claim ∧
      (Offer.reportRequirement r).required = r.required ∧
      (Offer.reportRequirement r).domain = r.domain ∧
      (Offer.reportRequirement r).subject = r.subject.map Offer.subjectRef :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **A requirement about generated code is reported with the digest of exactly its code**: the
subject `subject site code` becomes the site, then `sha256:` and the SHA-256 of `code`. -/
theorem Offer.reportRequirement_subject_eq {r : Assurance.Requirement} {st : Site} {code : String}
    (h : r.subject = some (subject st code)) :
    (Offer.reportRequirement r).subject = some (siteName st ++ ": sha256:" ++ Sha256.hex code) := by
  simp only [Offer.reportRequirement, h, Option.map_some, Offer.subjectRef_subject]

/-- The reported drops keep the `CandidateId`s, in their order. -/
private theorem Offer.reportDrops_keys (l : List (CandidateId × DropReason)) :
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
      (e.2 = .notGenerated (.notLowerable s) → ∃ t, s = Offer.textRef t) := by
  intro e he s
  simp only [Offer.reportDrops, List.mem_map] at he
  obtain ⟨⟨k, d⟩, _, rfl⟩ := he
  refine ⟨?_, ?_, ?_⟩
  · intro failing hf r hr hs
    cases d with
    | unmetAssurance fs =>
      simp only [Internal.Offer.reportDrop, DropReason.unmetAssurance.injEq] at hf
      subst hf
      obtain ⟨r0, _, rfl⟩ := List.mem_map.1 hr
      exact reportRequirement_subject hs
    | notGenerated rf => cases rf <;> simp [Internal.Offer.reportDrop, Offer.reportRefusal] at hf
    | _ => simp [Internal.Offer.reportDrop] at hf
  · intro r hr hs
    cases d with
    | notGenerated rf =>
      cases rf with
      | unmetAssurance r0 =>
        simp only [Internal.Offer.reportDrop, Offer.reportRefusal, DropReason.notGenerated.injEq,
          Refusal.unmetAssurance.injEq] at hr
        subst hr
        exact reportRequirement_subject hs
      | _ => simp [Internal.Offer.reportDrop, Offer.reportRefusal] at hr
    | _ => simp [Internal.Offer.reportDrop] at hr
  · intro hr
    cases d with
    | notGenerated rf =>
      cases rf with
      | notLowerable msg =>
        simp only [Internal.Offer.reportDrop, Offer.reportRefusal, DropReason.notGenerated.injEq,
          Refusal.notLowerable.injEq] at hr
        exact ⟨msg, hr.symm⟩
      | _ => simp [Internal.Offer.reportDrop, Offer.reportRefusal] at hr
    | _ => simp [Internal.Offer.reportDrop] at hr

/-! ## The record -/

/-- The claims at hand that serve the requirement `r` as `Requirement.Satisfied` reads it: a
claim that `r` supports, at the level asked and without an assumption, such that every claim
that `r` reads over the same range is so too (`Requirement.Serves`). It filters with the
library's own test `Requirement.serves`, with the condition of `Requirement.holds`, so that it is
the same judgment as the check; `Internal.mem_supportingClaims_iff_spec` checks it against
the independent specification `ServesSpec`. -/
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
def Internal.Offer.GenerationPath.at (s : Site) : Offer.GenerationPath :=
  ⟨["Offer.collect", "Offer.selectFeasible", "Plan.check", printerStage s], s,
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
  /-- The label of the offer chosen, the only offer of the input with its `CandidateId`:
  `Offer.collect` merges nothing (`generate_merged`). -/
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
  /-- Two or more offers with one `CandidateId`. -/
  | collisions (cs : List Collision)
  /-- The selection chose nothing: its record and the offers dropped. -/
  | selection (r : Record CandidateId) (dropped : List (CandidateId × DropReason))
      (reason : Offer.RefusalReason)
  /-- The caller's profile is not empty: it is not applied until the shared policy decides
  where it goes (Q-p). -/
  | profileUnsupported

/-- The record of the generation from the selection `s`, with the code `code`. -/
def Offer.recordOf (input : GenerationInput m need conv) (s : Internal.Offer.Selected m need conv)
    (code : Code) : Offer.GenerationRecord where
  chosen := s.chosen.offer.candidateId
  claim := s.chosen.entry.1.claim
  support := (s.chosen.offer.feasibleProfile s.chosen.member input code).map
    fun r => (r, supportingClaims input.claims r)
  dropped := Offer.reportDrops s.dropped
  selection := Offer.report s.record
  tieRule := s.tieRule
  path := Internal.Offer.GenerationPath.at s.chosen.offer.site
  merged := [s.chosen.offer.label]

/-- The plan of the offer that the selection on the collected offers chose passes the check
with its code. -/
private theorem check_of_selected {input : GenerationInput m need conv}
    {os : Collected input.offers} {s : Internal.Offer.Selected m need conv}
    (hs : Offer.selectFeasible (input) os = .ok s) :
    Plan.check input.request input.claims input.available s.chosen.plan s.chosen.offer.lowering
      input.range.bounds input.name = .ok s.chosen.code :=
  (Internal.Offer.selectFeasible_ok hs).2.2.2.2.2.2.1

/-- **The code that `Plan.check` returns** for the plan of the offer chosen. The check passes
(`hc`), so its error branch does not occur. -/
def Offer.checkedCode (input : GenerationInput m need conv)
    (s : Internal.Offer.Selected m need conv)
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

/-- **From the offers to the code, for an empty profile** (`hp`): collect, select, check. -/
private def Offer.generateFrom (input : GenerationInput m need conv) (_hp : input.profile = []) :
    Except Offer.GenerationRefusal (Offer.Generated m need conv) :=
  match Collected.of input.offers with
  | .error cs => .error (.collisions (sortCollisions cs))
  | .ok os =>
    match hs : Offer.selectFeasible (input) os with
    | .error r =>
      .error (.selection (Offer.report r.record) (Offer.reportDrops r.dropped) r.reason)
    | .ok s => .ok ⟨s.chosen, Offer.checkedCode input s (check_of_selected hs),
        Offer.recordOf input s (Offer.checkedCode input s (check_of_selected hs))⟩

/-- **From the offers to the code.** A non-empty profile refuses; otherwise steps 1 to 3 of the
module documentation run. -/
def Offer.generate (input : GenerationInput m need conv) :
    Except Offer.GenerationRefusal (Offer.Generated m need conv) :=
  match hp : input.profile with
  | [] => Offer.generateFrom input hp
  | _ :: _ => .error .profileUnsupported

variable {input : GenerationInput m need conv} {claims : List Assurance.Claim}

/-- `Collected.of` refuses exactly as `Offer.collect` does. -/
private theorem Collected.of_error_iff {raw : List (Offer m need conv)} {cs : List Collision} :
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
private theorem Collected.of_ok {raw os : List (Offer m need conv)}
    (h : Offer.collect raw = .ok os) :
    Collected.of raw = .ok ⟨os, h⟩ := by
  unfold Collected.of
  split
  · next os' h' => rw [h] at h'; cases h'; rfl
  · next cs h' => rw [h] at h'; cases h'

/-- With the empty profile, `Offer.generate` is `Offer.generateFrom`. -/
private theorem Offer.generate_of_profile_nil (hp : input.profile = []) :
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
private theorem supportingClaims_ne_nil {r : Assurance.Requirement} (h : r.Satisfied claims) :
    supportingClaims claims r ≠ [] := by
  obtain ⟨⟨k, hk, hserve⟩, _⟩ := h
  exact List.ne_nil_of_mem (mem_supportingClaims.2 ⟨hk, hserve⟩)

/-! ## The supporting claims against an independent specification

`ServesSpec` states what it is for a claim to serve a requirement, as `Evident.Verification`
documents it, from the fields of the claim and of the requirement and from the meaning of a
range (`Domain.Holds`) only. It calls none of `Requirement.serves`, `Requirement.Serves`,
`Requirement.Supports`, `Requirement.Reads`, `Requirement.covers`, `Claim.sameRange`,
`Domain.sub`, `Domain.same`, `Status.ble` and `Claim.carried`. The two agree on every
requirement whose ranges are well-formed (`Internal.mem_supportingClaims_iff_spec`), which every
satisfied requirement is (`Requirement.WellRanged`). On a range that is not well-formed no
agreement is stated: `Domain.sub` is a sufficient test of inclusion only. -/

/-- The status `s` reaches the level `l`, written from the diagram documented on `Status`:
every status reaches `refuted`, every status but `refuted` reaches `unknown`, `tested` and
`proven` reach `tested`, `assumed` and `proven` reach `assumed`, and only `proven` reaches
`proven`. -/
def Internal.LevelSpec : Assurance.Status → Assurance.Status → Prop
  | .refuted, _ => True
  | .unknown, s => s ≠ .refuted
  | .tested, s => s = .tested ∨ s = .proven
  | .assumed, s => s = .assumed ∨ s = .proven
  | .proven, s => s = .proven

/-- The range `stated` of a claim covers the range `asked` of a requirement: neither is given,
or both are and every input of `asked` is an input of `stated`. -/
def Internal.CoversSpec : Option Assurance.Domain → Option Assurance.Domain → Prop
  | none, none => True
  | some D, some E => ∀ x, D.Holds x → E.Holds x
  | _, _ => False

/-- Two ranges are the same: neither is given, or both are and they have the same inputs. -/
def Internal.SameRangeSpec : Option Assurance.Domain → Option Assurance.Domain → Prop
  | none, none => True
  | some D, some E => ∀ x, D.Holds x ↔ E.Holds x
  | _, _ => False

/-- The claim `c` meets what `r` asks of each record: its status reaches the level of `r`, it is
not `assumed`, and it names no assumption. -/
def Internal.GoodSpec (r : Assurance.Requirement) (c : Assurance.Claim) : Prop :=
  Internal.LevelSpec r.required c.status ∧ c.status ≠ .assumed ∧ c.assumptions = []

/-- **The claim `c` serves the requirement `r` among `claims`**, stated from the fields: `c` has
the claim id and the subject of `r`, its range covers the asked one, it meets what `r` asks, and
so does every claim of `claims` with that id and subject over the same range as `c`. -/
def ServesSpec (claims : List Assurance.Claim) (r : Assurance.Requirement)
    (c : Assurance.Claim) : Prop :=
  c.id = r.claim ∧ c.subject = r.subject ∧ Internal.CoversSpec r.domain c.domain ∧
    Internal.GoodSpec r c ∧
    ∀ d ∈ claims, d.id = r.claim → d.subject = r.subject →
      Internal.SameRangeSpec d.domain c.domain → Internal.GoodSpec r d

private theorem levelSpec_iff (l s : Assurance.Status) : Internal.LevelSpec l s ↔ l ≤ s := by
  cases l <;> cases s <;> simp only [Internal.LevelSpec] <;> decide

private theorem goodSpec_iff (r : Assurance.Requirement) (c : Assurance.Claim) :
    Internal.GoodSpec r c ↔ r.required ≤ c.status ∧ c.carried = [] := by
  rw [Assurance.Claim.carried_eq_nil_iff, Internal.GoodSpec, levelSpec_iff]

private theorem coversSpec_iff {r : Assurance.Requirement} {c : Assurance.Claim}
    (hr : Assurance.Domain.wellFormedOpt r.domain = true) :
    Internal.CoversSpec r.domain c.domain ↔ r.covers c = true := by
  unfold Assurance.Requirement.covers
  cases hrd : r.domain <;> cases hcd : c.domain <;>
    simp only [Internal.CoversSpec, hrd] at hr ⊢ <;> try decide
  exact ⟨Assurance.Domain.sub_complete hr, fun h x => Assurance.Domain.sub_sound h x⟩

private theorem sameRangeSpec_iff {c d : Assurance.Claim}
    (hc : Assurance.Domain.wellFormedOpt c.domain = true)
    (hd : Assurance.Domain.wellFormedOpt d.domain = true) :
    Internal.SameRangeSpec d.domain c.domain ↔ d.sameRange c = true := by
  unfold Assurance.Claim.sameRange
  cases hdd : d.domain <;> cases hcd : c.domain <;>
    simp only [Internal.SameRangeSpec, hdd, hcd] at hc hd ⊢ <;> try decide
  exact (Assurance.Domain.same_iff_of_wellFormed hd hc).symm

/-- **The supporting claims are those that the specification names**, on well-formed ranges. -/
theorem Internal.mem_supportingClaims_iff_spec {r : Assurance.Requirement} {k : Assurance.Claim}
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

/-! ## Collecting offers in another order -/

/-- **Offers with distinct `CandidateId`s are collected as they are.** -/
private theorem Offer.collect_of_nodup {offers : List (Offer m need conv)}
    (hn : (offers.map Offer.candidateId).Nodup) : Offer.collect offers = .ok offers :=
  Offer.collect_ok_iff.2 ⟨rfl, hn⟩

/-- A refusal of `collect` is the list of the errors of its outcomes. -/
private theorem collect_error_eq {offers : List (Offer m need conv)} {cs : List Collision}
    (h : Offer.collect offers = .error cs) :
    cs = Internal.errorsOf (Internal.Offer.outcomes offers) := by
  unfold Offer.collect at h
  split at h
  · cases h
  · cases h; rfl

/-- Labels that are a permutation of each other sort to one list. -/
private theorem sortLabels_perm {l l' : List String} (hp : l.Perm l') :
    Internal.sortLabels l = Internal.sortLabels l' := by
  have hle : ∀ l : List String,
      (Internal.sortLabels l).Pairwise fun a b => Selection.KeyOrder.string.le a b = true :=
    fun l =>
    List.pairwise_mergeSort (le := fun a b => Selection.KeyOrder.string.le a b)
      (fun a b c hab hbc => Selection.KeyOrder.string.trans a b c hab hbc)
      (fun a b => by rcases Selection.KeyOrder.string.total a b with h | h <;> simp [h]) l
  exact List.Perm.eq_of_pairwise
    (fun a b _ _ hab hba => Selection.KeyOrder.string.antisymm a b hab hba) (hle l) (hle l')
    ((List.mergeSort_perm _ _).trans (hp.trans (List.mergeSort_perm _ _).symm))

/-- The outcome for a `CandidateId` does not depend on the order of the offers. -/
private theorem classify_perm {offers offers' : List (Offer m need conv)}
    (hp : offers.Perm offers') (k : CandidateId) :
    Internal.Offer.classify offers' k = Internal.Offer.classify offers k := by
  have hw : (Internal.Offer.withId offers k).Perm (Internal.Offer.withId offers' k) := hp.filter _
  unfold Internal.Offer.classify
  generalize Internal.Offer.withId offers k = w at hw ⊢
  generalize Internal.Offer.withId offers' k = w' at hw ⊢
  split
  · next o' =>
    rw [List.perm_singleton.1 hw]
  · next w'' hne =>
    split
    · next o => exact absurd (List.perm_singleton.1 hw.symm) (hne o)
    · rw [sortLabels_perm (hw.map (·.label))]

/-- The `CandidateId`s of the errors of the outcomes are a sublist of the keys. -/
private theorem errorsOf_ids_sublist (offers : List (Offer m need conv)) :
    ∀ ks : List CandidateId,
      ((Internal.errorsOf (ks.map (Internal.Offer.classify offers))).map (·.id)).Sublist ks
  | [] => List.Sublist.slnil
  | k :: ks => by
    have ih := errorsOf_ids_sublist offers ks
    cases hk : Internal.Offer.classify offers k with
    | ok o =>
      simp only [Internal.errorsOf, List.map_cons, List.filterMap_cons, hk] at ih ⊢
      exact ih.cons _
    | error c =>
      simp only [Internal.errorsOf, List.map_cons, List.filterMap_cons, hk, List.map_cons] at ih ⊢
      have hid : c.id = k := by
        unfold Internal.Offer.classify at hk
        split at hk
        · cases hk
        · cases hk; rfl
      rw [hid]
      exact ih.cons_cons _

/-- **The collisions do not depend on the order of the offers**, up to their own order; their
`CandidateId`s are distinct. -/
private theorem collect_error_perm {offers offers' : List (Offer m need conv)}
    (hp : offers.Perm offers') {cs : List Collision} (h : Offer.collect offers = .error cs) :
    ∃ cs', Offer.collect offers' = .error cs' ∧ cs.Perm cs' ∧ (cs.map (·.id)).Nodup := by
  have hn : ¬ (offers'.map Offer.candidateId).Nodup := fun hn =>
    Offer.collect_error_iff.1 ⟨cs, h⟩ ((hp.map _).nodup_iff.2 hn)
  obtain ⟨cs', h'⟩ := Offer.collect_error_iff.2 hn
  have hk : (Internal.firstKeys (offers.map Offer.candidateId)).Perm
      (Internal.firstKeys (offers'.map Offer.candidateId)) :=
    (List.perm_ext_iff_of_nodup (Internal.firstKeys_nodup _) (Internal.firstKeys_nodup _)).2
      fun k => by
      rw [Internal.mem_firstKeys, Internal.mem_firstKeys]
      exact (hp.map _).mem_iff
  refine ⟨cs', h', ?_, ?_⟩
  · rw [collect_error_eq h, collect_error_eq h']
    unfold Internal.Offer.outcomes
    rw [show Internal.Offer.classify offers' = Internal.Offer.classify offers from
      funext (classify_perm hp)]
    exact (hk.map _).filterMap _
  · rw [collect_error_eq h]
    exact (errorsOf_ids_sublist offers _).nodup (Internal.firstKeys_nodup _)

/-- Collisions with distinct `CandidateId`s, permuted, sort to one list. -/
private theorem sortCollisions_perm {cs cs' : List Collision} (hp : cs.Perm cs')
    (hn : (cs.map (·.id)).Nodup) : sortCollisions cs = sortCollisions cs' := by
  let f := fun c : Collision => { c with labels := c.labels.mergeSort Selection.KeyOrder.string.le }
  have hle : ∀ l : List Collision, (sortCollisions l).Pairwise
      fun a b => CandidateId.order.le a.id b.id = true := fun l =>
    List.pairwise_mergeSort (le := fun a b : Collision => CandidateId.order.le a.id b.id)
      (fun a b c hab hbc => CandidateId.order.trans a.id b.id c.id hab hbc)
      (fun a b => by rcases CandidateId.order.total a.id b.id with h | h <;> simp [h]) _
  have hperm : ∀ l : List Collision, (sortCollisions l).Perm (l.map f) := fun l =>
    List.mergeSort_perm _ _
  have hn' : ((cs.map f).map (·.id)).Nodup := by
    rw [List.map_map]
    exact hn
  refine List.Perm.eq_of_pairwise (fun a b ha hb hab hba => ?_) (hle cs) (hle cs')
    ((hperm cs).trans (((hp.map f).trans (hperm cs').symm)))
  have hkey := CandidateId.order.antisymm _ _ hab hba
  have ha' := (hperm cs).subset ha
  have hb' := (hp.map f).symm.subset ((hperm cs').subset hb)
  clear ha hb hab hba hle hperm hp hn
  generalize cs.map f = l at ha' hb' hn'
  induction l with
  | nil => cases ha'
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn'
    rcases List.mem_cons.1 ha' with rfl | hxa <;> rcases List.mem_cons.1 hb' with rfl | hxb
    · rfl
    · exact absurd (hkey ▸ List.mem_map_of_mem hxb) hn'.1
    · exact absurd (hkey.symm ▸ List.mem_map_of_mem hxa) hn'.1
    · exact ih hxa hxb hn'.2

/-! ## The offers dropped

What each reason of `Offer.feasible?` means, in the order its steps are taken: the claim ids of
the entries, the site, the fitting entries, the proof, the printed code, and the claims. -/

/-- **The cases of a drop.** -/
private theorem Offer.feasible?_error {o : Offer m need conv} {d : DropReason}
    (h : o.feasible? input = .error d) :
    ((∃ e ∈ o.entries, e.claim = codeLinkClaim) ∧ d = .reservedClaim codeLinkClaim) ∨
    (o.site ∉ input.available ∧ d = .siteUnavailable o.site) ∨
    (o.site ∈ input.available ∧ Internal.Offer.fitting o = [] ∧ d = Internal.Offer.fitDrop o) ∨
    (o.site ∈ input.available ∧ 2 ≤ (Internal.Offer.fitting o).length ∧
      d = .ambiguous (Internal.Offer.fitting o).length) ∨
    (o.site ∈ input.available ∧ ∃ e, Internal.Offer.fitting o = [e] ∧
      ((e.1.proof = none ∧ d = .noProof) ∨
       ∃ pf, e.1.proof = some ⟨pf⟩ ∧
        ((∃ r, Internal.Offer.code? o input.name = .error r ∧ d = .notGenerated r) ∨
         ∃ code failing, Internal.Offer.code? o input.name = .ok code ∧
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
        match hf : Internal.Offer.fitting o with
        | [] => exact absurd hf h1
        | [x] => exact absurd hf (h2 x)
        | _ :: _ :: _ => simp
    · next hav =>
      cases h
      exact .inr (.inl ⟨fun hm => hav (List.contains_iff_mem.2 hm), rfl⟩)

/-- The drop of an offer without a fitting entry is `fitUnknown`, `unfit` or `noFit`. -/
private theorem fitDrop_cases (o : Offer m need conv) :
    (∃ why, Internal.Offer.fitDrop o = .fitUnknown why ∧ ∃ e ∈ o.entries, e.fit = .unknown why) ∨
    (∃ why, Internal.Offer.fitDrop o = .unfit why ∧ ∃ e ∈ o.entries, ∃ hn, e.fit = .unfit why hn) ∨
    (Internal.Offer.fitDrop o = .noFit ∧ ∀ e ∈ o.entries, (∀ why, e.fit ≠ .unknown why) ∧
      ∀ why hn, e.fit ≠ .unfit why hn) := by
  unfold Internal.Offer.fitDrop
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
private theorem no_fits {o : Offer m need conv} (h0 : Internal.Offer.fitting o = []) :
    ∀ e ∈ o.entries, ∀ hf, e.fit ≠ .fits hf := by
  intro e he hf hfe
  obtain ⟨x, hx, -⟩ := Internal.Offer.mem_fitting.2 ⟨he, hf, hfe⟩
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
    o.site ∈ input.available ∧ (Internal.Offer.fitting o).length = n ∧ 2 ≤ n := by
  rcases Offer.feasible?_error h with ⟨-, hd⟩ | ⟨-, hd⟩ | ⟨-, -, hd⟩ | ⟨hav, h2, hd⟩ |
      ⟨-, e, -, ⟨-, hd⟩ | ⟨pf, -, ⟨r, -, hd⟩ | ⟨c, f, -, -, hd⟩⟩⟩ <;> try cases hd
  · rcases fitDrop_cases o with ⟨w, hw, -⟩ | ⟨w, hw, -⟩ | ⟨hw, -⟩ <;> rw [hw] at hd <;>
      cases hd
  · exact ⟨hav, rfl, h2⟩

/-- **What `noProof` means**: the site is available, one entry fits, and it has no proof. -/
theorem Offer.dropReason?_noProof {o : Offer m need conv}
    (h : o.feasible? input = .error .noProof) :
    o.site ∈ input.available ∧ ∃ e, Internal.Offer.fitting o = [e] ∧ e.1.proof = none := by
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
    o.site ∈ input.available ∧ Internal.Offer.code? o input.name = .error r ∧
      ((∃ msg, r = .notLowerable msg) ∨ r = .invalidName input.name) ∧
      ∃ e, Internal.Offer.fitting o = [e] ∧ ∃ pf, e.1.proof = some ⟨pf⟩ ∧
        ∀ req claims b, ∃ rs, Plan.check req claims input.available
          (Internal.Offer.planOf o ⟨e.1, e.2.1⟩ (Internal.Offer.Fitting.fit e) pf) o.lowering b
            input.name = .error rs ∧
            r ∈ rs := by
  rcases Offer.feasible?_error h with ⟨-, hd⟩ | ⟨-, hd⟩ | ⟨-, -, hd⟩ | ⟨-, -, hd⟩ |
      ⟨hav, e, he, ⟨-, hd⟩ | ⟨pf, hp, ⟨r', hr, hd⟩ | ⟨c, f, -, -, hd⟩⟩⟩ <;> try cases hd
  · rcases fitDrop_cases o with ⟨w, hw, -⟩ | ⟨w, hw, -⟩ | ⟨hw, -⟩ <;> rw [hw] at hd <;>
      cases hd
  · refine ⟨hav, hr, ?_, e, he, pf, hp, fun req claims b =>
      check_of_code?_error (by rw [Internal.Offer.planOf_code?]; exact hr) req claims _ b⟩
    revert hr
    unfold Internal.Offer.code?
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
        (Internal.Offer.planOf o ⟨e.1, e.2.1⟩ (Internal.Offer.Fitting.fit e) pf) o.lowering b
          input.name = .error rs ∧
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
    o.site ∈ input.available ∧ ∃ e, Internal.Offer.fitting o = [e] ∧
      ∃ pf, e.1.proof = some ⟨pf⟩ ∧
      ∃ code, Internal.Offer.code? o input.name = .ok code ∧
        Assurance.check input.claims (o.feasibleProfile ⟨e.1, e.2.1⟩ input code) =
          .unmet failing := by
  rcases Offer.feasible?_error h with ⟨-, hd⟩ | ⟨-, hd⟩ | ⟨-, -, hd⟩ | ⟨-, -, hd⟩ |
      ⟨hav, e, he, ⟨-, hd⟩ | ⟨pf, hp, ⟨r', -, hd⟩ | ⟨c, f, hc, hf, hd⟩⟩⟩ <;> try cases hd
  · rcases fitDrop_cases o with ⟨w, hw, -⟩ | ⟨w, hw, -⟩ | ⟨hw, -⟩ <;> rw [hw] at hd <;>
      cases hd
  · exact ⟨hav, e, he, pf, hp, c, hc, hf⟩

/-- **An offer has no drop reason exactly when it is feasible.** -/
private theorem Offer.feasible?_eq_none_iff {o : Offer m need conv} :
    (∀ d, o.feasible? input ≠ .error d) ↔ ∃ f, o.feasible? input = .ok f := by
  cases o.feasible? input with
  | ok f => exact ⟨fun _ => ⟨f, rfl⟩, fun _ d h => nomatch h⟩
  | error d => exact ⟨fun h => absurd rfl (h d), fun ⟨_, h⟩ => nomatch h⟩

/-- **Each drop is an offer of the input, by its `CandidateId`, with its reason.** -/
private theorem Offer.mem_dropped {e : CandidateId × DropReason} :
    e ∈ Internal.Offer.dropped input ↔
      ∃ o ∈ input.offers, o.candidateId = e.1 ∧ o.feasible? input = .error e.2 := by
  unfold Internal.Offer.dropped Internal.sortDrops
  rw [(List.mergeSort_perm _ _).mem_iff]
  unfold Internal.Offer.droppedRaw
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
private theorem Offer.dropped_names :
    ((Internal.Offer.dropped input).map (·.1)).Perm
      ((input.offers.filter fun o => (o.feasible? input).toOption.isNone).map
        Offer.candidateId) := by
  unfold Internal.Offer.dropped Internal.sortDrops
  refine ((List.mergeSort_perm _ _).map _).trans ?_
  unfold Internal.Offer.droppedRaw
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
private theorem Offer.checkedCode_eq {s : Internal.Offer.Selected m need conv} (hc) :
    Offer.checkedCode input s hc = s.chosen.code := by
  unfold Offer.checkedCode
  split
  · next code hp => rw [hc] at hp; cases hp; rfl
  · next hp => rw [hc] at hp; cases hp

/-- **The result of a selection**: when the offers collect to `os` and the selection on them
returns `s`, the result is its feasible offer, its code and the record. -/
private theorem Offer.generate_eq_ok {os : Collected input.offers}
    {s : Internal.Offer.Selected m need conv}
    (hp : input.profile = []) (hos : Collected.of input.offers = .ok os)
    (hs : Offer.selectFeasible (input) os = .ok s) :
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
private theorem Offer.generate_eq_error {os : Collected input.offers} {r : Internal.Offer.Refused}
    (hp : input.profile = []) (hos : Collected.of input.offers = .ok os)
    (hs : Offer.selectFeasible (input) os = .error r) :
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
    ∃ os s, Collected.of input.offers = .ok os ∧
      Offer.selectFeasible (input) os = .ok s ∧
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
        have hok := Internal.Offer.selectFeasible_ok hs
        have hck := check_of_selected hs
        simp only [Offer.checkedCode_eq]
        have hv := (Internal.Offer.feasible?_ok (Internal.Offer.mem_feasibleOffers.1 hok.1).2).2
        have hmet := Assurance.check_met_iff.1 hv.2.2.2.2
        refine ⟨os, s, hos, hs, rfl, rfl, rfl, hck,
          by simp [Offer.recordOf, List.map_map, Function.comp_def], ?_, ?_⟩
        · intro e he
          simp only [Offer.recordOf, List.mem_map] at he
          obtain ⟨r, hr, rfl⟩ := he
          have hsat : r.Satisfied input.claims := hmet r hr
          exact ⟨supportingClaims_ne_nil hsat, fun k hk =>
            ⟨(mem_supportingClaims.1 hk).1, (mem_supportingClaims.1 hk).2,
              ((Internal.mem_supportingClaims_iff_spec hsat.2.2).1 hk).2⟩⟩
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
private theorem Offer.generate_of_selectFeasible {os : Collected input.offers}
    {s : Internal.Offer.Selected m need conv} (hp : input.profile = [])
    (hos : Collected.of input.offers = .ok os)
    (hs : Offer.selectFeasible (input) os = .ok s) :
    ∃ g, Offer.generate input = .ok g ∧ g.chosen = s.chosen ∧ g.code = s.chosen.code := by
  exact ⟨_, Offer.generate_eq_ok hp hos hs, rfl, rfl⟩

/-- **A result exactly when** the profile is empty, and the offers collect and the feasible
selection on them returns an offer. -/
theorem Offer.generate_ok_iff :
    (∃ g, Offer.generate input = .ok g) ↔
      input.profile = [] ∧ ∃ os s, Collected.of input.offers = .ok os ∧
        Offer.selectFeasible (input) os = .ok s := by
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
    (∃ cs, Offer.collect input.offers = .error cs ∧
      e = .collisions (sortCollisions cs)) ∨
      ∃ os r, Collected.of input.offers = .ok os ∧
        Offer.selectFeasible (input) os = .error r ∧
        e = .selection (Offer.report r.record) (Offer.reportDrops r.dropped) r.reason := by
  unfold Offer.generateFrom at h
  split at h
  · next cs hcs => cases h; exact .inl ⟨cs, Collected.of_error_iff.1 hcs, rfl⟩
  · next os hos =>
    split at h
    · next r hr => cases h; exact .inr ⟨os, r, hos, hr, rfl⟩
    · cases h

/-- **A refusal** is a non-empty profile, a collision of `collect`, or a selection that
chose nothing, reported by reference. -/
theorem Offer.generate_error {e : Offer.GenerationRefusal} (h : Offer.generate input = .error e) :
    (input.profile ≠ [] ∧ e = .profileUnsupported) ∨
    (∃ cs, Offer.collect input.offers = .error cs ∧
      e = .collisions (sortCollisions cs)) ∨
      ∃ os r, Collected.of input.offers = .ok os ∧
        Offer.selectFeasible (input) os = .error r ∧
        e = .selection (Offer.report r.record) (Offer.reportDrops r.dropped) r.reason := by
  by_cases hp : input.profile = []
  · refine .inr ?_
    rw [Offer.generate_of_profile_nil hp] at h
    exact generateFrom_error h
  · rw [Offer.generate_profile hp] at h
    cases h
    exact .inl ⟨hp, rfl⟩

/-- **A collision refuses**, naming each `CandidateId` of two or more offers, with the labels
of all of them, and no code is generated. -/
theorem Offer.generate_collision {cs : List Collision} (hp : input.profile = [])
    (h : Offer.collect input.offers = .error cs) :
    Offer.generate input = .error (.collisions (sortCollisions cs)) ∧
      ∀ c ∈ cs, 2 ≤ (Internal.Offer.withId input.offers c.id).length ∧
        c.labels =
          Internal.sortLabels ((Internal.Offer.withId input.offers c.id).map (·.label)) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [Offer.generate_of_profile_nil hp]
    unfold Offer.generateFrom
    rw [Collected.of_error_iff.2 h]
  · exact Offer.collect_error_mem h hc

/-- **The path of the code**: collect, the feasible selection, `Plan.check`, and the printer of
the site of the offer chosen; the site was chosen with the offer. -/
theorem Offer.generate_path {g : Offer.Generated m need conv} (h : Offer.generate input = .ok g) :
    g.record.path = ⟨["Offer.collect", "Offer.selectFeasible", "Plan.check",
      printerStage g.chosen.offer.site], g.chosen.offer.site, "offer"⟩ := by
  obtain ⟨os, s, -, -, hc, -, hr, -⟩ := Offer.generate_ok h
  rw [hr, hc]
  rfl

/-- **A further requirement that does not hold refuses.** -/
theorem Offer.generate_further {r : Further} (hr : r ∈ input.request.further)
    (hn : ¬ r.requirement.Satisfied input.claims) (g : Offer.Generated m need conv) :
    Offer.generate input ≠ .ok g := fun h => by
  obtain ⟨os, s, -, hs, -⟩ := Offer.generate_ok h
  exact Internal.Offer.selectFeasible_further (input := input) (c := os) hr hn s hs

/-- **The order of the offers does not matter**: for every permutation of the offers, the
result is the same, a refusal included, and so are its code, its `CandidateId`, the plan
returned (contract and proof) and the record. `Offer.collect` merges nothing, so no offer is
chosen among several by their order. -/
theorem Offer.generate_perm {offers' : List (Offer m need conv)}
    (hp : input.offers.Perm offers') :
    Offer.generate { input with offers := offers' } = Offer.generate input := by
  by_cases hpr0 : input.profile ≠ []
  · rw [Offer.generate_profile hpr0,
      Offer.generate_profile (input := { input with offers := offers' }) hpr0]
  have hpr : input.profile = [] := Classical.not_not.1 hpr0
  have hpr' : ({ input with offers := offers' } : GenerationInput m need conv).profile = [] := hpr
  cases hos : Offer.collect input.offers with
  | error cs =>
    obtain ⟨cs', hos', hcs, hn⟩ := collect_error_perm hp hos
    rw [(Offer.generate_collision hpr hos).1,
      (Offer.generate_collision (input := { input with offers := offers' }) hpr' hos').1,
      sortCollisions_perm hcs hn]
  | ok os =>
    obtain ⟨rfl, hn⟩ := Offer.collect_ok_iff.1 hos
    have hos' : Offer.collect offers' = .ok offers' :=
      Offer.collect_of_nodup ((hp.map _).nodup_iff.1 hn)
    have hsel : Offer.selectFeasible { input with offers := offers' } ⟨offers', hos'⟩ =
        Offer.selectFeasible input ⟨input.offers, hos⟩ :=
      Internal.Offer.selectFeasible_perm (input := input) (c := ⟨input.offers, hos⟩) hp
    cases hs : Offer.selectFeasible input ⟨input.offers, hos⟩ with
    | ok s =>
      rw [Offer.generate_eq_ok hpr (Collected.of_ok hos) hs,
        Offer.generate_eq_ok (input := { input with offers := offers' }) hpr'
          (Collected.of_ok hos') (hsel.trans hs)]
      rfl
    | error r =>
      rw [Offer.generate_eq_error hpr (Collected.of_ok hos) hs,
        Offer.generate_eq_error (input := { input with offers := offers' }) hpr'
          (Collected.of_ok hos') (hsel.trans hs)]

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
        (Internal.Offer.entryRequirement g.chosen.offer g.chosen.member input.request
            input.range.bounds g.code,
          supportingClaims input.claims (Internal.Offer.entryRequirement g.chosen.offer
            g.chosen.member input.request input.range.bounds g.code)) :: rest ∧
      (∀ k ∈ supportingClaims input.claims
          (g.chosen.offer.linkRequirement input.request input.range.bounds g.code),
        k.id = codeLinkClaim ∧ k.subject = some (subject g.chosen.offer.site g.code.print)) ∧
      ∀ k ∈ supportingClaims input.claims (Internal.Offer.entryRequirement g.chosen.offer
          g.chosen.member input.request input.range.bounds g.code),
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
  · have hok := Internal.Offer.selectFeasible_ok hs
    rw [hc, hcode]
    exact hok.2.2.2.2.2.2.2.1

/-! ## Ties, tolerance and cost -/

/-- **Under the default, a result was chosen without a tie.** -/
theorem Offer.generate_refuse (ht : input.quality.tie = .refuse)
    {g : Offer.Generated m need conv} (h : Offer.generate input = .ok g) :
    g.record.tieRule = none := by
  obtain ⟨os, s, -, hs, -, -, hr, -⟩ := Offer.generate_ok h
  rw [hr]
  exact (Internal.Offer.selectFeasible_refuse (input := input) (c := os) ht hs).1

/-- **A tie refuses**: when the selection on the collected feasible offers ends in a tie, the
refusal is `selection`. When the selection was run (`notChosen`), its record has the same tie;
when a check before it refused, no selection was run and the decision is `refused`. -/
theorem Offer.generate_tie {os : Collected input.offers} {ks : List CandidateId}
    (hp : input.profile = []) (hos : Collected.of input.offers = .ok os)
    (ht : (Offer.feasibleRecord (input.withOffers os.offers)).decision =
      .tie ks) :
    ∃ r dr rs, Offer.generate input = .error (.selection r dr rs) ∧
      (rs = .notChosen → r.decision = .tie ks) ∧ (rs ≠ .notChosen → r.decision = .refused) := by
  cases hs : Offer.selectFeasible (input) os with
  | ok s =>
    have hok := Internal.Offer.selectFeasible_ok hs
    rw [← hok.2.2.1] at ht
    rcases hok.2.2.2.2.1 with ⟨_, hd, _⟩ | ⟨_, hd, _⟩ <;> rw [ht] at hd <;> cases hd
  | error r =>
    obtain ⟨-, -, -, hn, hc⟩ := Internal.Offer.selectFeasible_error hs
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
theorem Offer.generate_tie_of_checks {os : Collected input.offers}
    {ks : List CandidateId} (hp : input.profile = [])
    (hr : Offer.reservedClaims input = [])
    (hm : Offer.missingObjective (input.withOffers os.offers) = none)
    (hos : Collected.of input.offers = .ok os)
    (ht : (Offer.feasibleRecord (input.withOffers os.offers)).decision =
      .tie ks) :
    ∃ r dr, Offer.generate input = .error (.selection r dr .notChosen) ∧ r.decision = .tie ks := by
  cases hs : Offer.selectFeasible (input) os with
  | ok s =>
    have hok := Internal.Offer.selectFeasible_ok hs
    rw [← hok.2.2.1] at ht
    rcases hok.2.2.2.2.1 with ⟨_, hd, _⟩ | ⟨_, hd, _⟩ <;> rw [ht] at hd <;> cases hd
  | error r =>
    obtain ⟨hn, hrec⟩ := Internal.Offer.selectFeasible_error_notChosen
      (input := input) (c := os) hp hr hm hs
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
    {c : Collected input.offers} {s : Internal.Offer.Selected m need conv}
    (hs : Offer.selectFeasible input c = .ok s) :
    ((Offer.feasibleCandidates (input.withOffers c.offers)).map (·.key)).Nodup := by
  have hok := Internal.Offer.selectFeasible_ok hs
  have hp : (input.withOffers c.offers).profile = [] := (Internal.Offer.selectFeasible_checks hs).1
  apply Classical.byContradiction
  intro hnn
  have hdk := (selectWith_duplicateKeys_iff (o := CandidateId.order) (p := [])
    (q := (input.withOffers c.offers).quality)
    (ks := Offer.feasibleCandidates (input.withOffers c.offers))).2 ⟨hnn, rfl⟩
  rw [← Internal.Offer.feasibleRecord_eq hp, ← hok.2.2.1] at hdk
  rcases hok.2.2.2.2.1 with ⟨d, hd, -⟩ | ⟨ks, hd, -⟩ <;> rw [hd] at hdk <;> cases hdk

/-- The feasible candidate with the key of the offer chosen is the candidate of that offer. -/
private theorem selected_candidate_eq {input : GenerationInput m need conv}
    {c : Collected input.offers} {s : Internal.Offer.Selected m need conv}
    (hs : Offer.selectFeasible input c = .ok s)
    {k : Selection.Candidate CandidateId}
    (hc : k ∈ Offer.feasibleCandidates (input.withOffers c.offers))
    (hk : k.key = s.chosen.offer.candidateId) :
    k = Internal.FeasibleOffer.candidate s.chosen input.claims :=
  eq_of_nodup_map' (feasible_keys_nodup hs) hc
    (List.mem_map_of_mem (Internal.Offer.selectFeasible_ok hs).1) hk

/-- The offer chosen is a feasible candidate without a reason to exclude it. -/
private theorem selectFeasible_chosen_candidate {input : GenerationInput m need conv}
    {c : Collected input.offers} {s : Internal.Offer.Selected m need conv}
    (hs : Offer.selectFeasible input c = .ok s) :
    exclusions input.quality
      ((Internal.FeasibleOffer.candidate s.chosen input.claims).facts []) = [] := by
  have hok := Internal.Offer.selectFeasible_ok hs
  have hp : (input.withOffers c.offers).profile = [] := (Internal.Offer.selectFeasible_checks hs).1
  have key : ∀ k ∈ Offer.feasibleCandidates (input.withOffers c.offers),
      k.key = s.chosen.offer.candidateId →
      exclusions input.quality (k.facts []) = [] →
      exclusions input.quality
        ((Internal.FeasibleOffer.candidate s.chosen input.claims).facts []) = [] :=
    fun k hk hkk he => by rw [← selected_candidate_eq hs hk hkk]; exact he
  rcases hok.2.2.2.2.1 with ⟨d, hd, -⟩ | ⟨ks, hd, -⟩
  · rw [hok.2.2.1, Internal.Offer.feasibleRecord_eq hp] at hd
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
  · rw [hok.2.2.1, Internal.Offer.feasibleRecord_eq hp] at hd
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
  simp [Selection.Facts.value?, Selection.Candidate.facts, Internal.FeasibleOffer.candidate,
    Internal.Offer.values] at hv
  subst hv
  simpa [Quality.Bound.admits, errorMetric] using hadm

/-- **Best on the first objective.** Under the rule `refuse`, no other feasible candidate without
a reason to exclude it is better than the result's on the first objective: each has the same
facts, or the result's is at least as good. -/
theorem Offer.generate_best_first {mt : Metric} {ms : List Metric}
    (ht : input.quality.tie = .refuse) (hq : input.quality.objectives = mt :: ms)
    {g : Offer.Generated m need conv} (h : Offer.generate input = .ok g) :
    ∃ os, Collected.of input.offers = .ok os ∧
      ∀ c' ∈ Offer.feasibleCandidates (input.withOffers os.offers),
        exclusions input.quality (c'.facts []) = [] →
          c'.facts [] = (Internal.FeasibleOffer.candidate g.chosen input.claims).facts [] ∨
            AtLeastAsGood mt ((Internal.FeasibleOffer.candidate g.chosen input.claims).facts [])
              (c'.facts []) := by
  obtain ⟨os, s, hos, hs, hc, -⟩ := Offer.generate_ok h
  refine ⟨os, hos, ?_⟩
  obtain ⟨-, d, hd⟩ :=
    Internal.Offer.selectFeasible_refuse (input := input) (c := os) ht hs
  rw [(Internal.Offer.selectFeasible_ok hs).2.2.1,
    Internal.Offer.feasibleRecord_eq (input := input.withOffers os.offers)
      (Internal.Offer.selectFeasible_checks hs).1] at hd
  obtain ⟨c, hcm, hck, -, hbest⟩ := selectWith_chosen_best_first hq hd
  have hce : c = Internal.FeasibleOffer.candidate s.chosen input.claims :=
    selected_candidate_eq hs hcm hck
  rw [hc, ← hce]
  exact hbest

/-- **The only candidate without a reason to exclude it is the result**, without a tie rule. -/
theorem Offer.generate_of_only {os : Collected input.offers}
    {f : FeasibleOffer m need conv}
    (hp : input.profile = []) (hos : Collected.of input.offers = .ok os)
    (hf : f ∈ Offer.feasibleOffers (input.withOffers os.offers))
    (hn : ((Offer.feasibleCandidates (input.withOffers os.offers)).map
      (·.key)).Nodup)
    (hsub : ((Offer.feasibleCandidates (input.withOffers os.offers)).map
      (·.subject)).Nodup)
    (he : exclusions input.quality
      ((Internal.FeasibleOffer.candidate f input.claims).facts []) = [])
    (hother : ∀ c' ∈ Offer.feasibleCandidates (input.withOffers os.offers),
      c' ≠ Internal.FeasibleOffer.candidate f input.claims →
        exclusions input.quality (c'.facts []) ≠ [])
    (hr : Offer.reservedClaims (input.withOffers os.offers) = [])
    (hm : Offer.missingObjective (input.withOffers os.offers) = none) :
    ∃ g, Offer.generate input = .ok g ∧ g.chosen = f ∧ g.record.tieRule = none := by
  have hd := selectWith_chosen_of_only (o := CandidateId.order) hn hsub
    (List.mem_map_of_mem hf) he hother
  have hd' : (Offer.feasibleRecord (input.withOffers os.offers)).decision =
      .chosen (Internal.FeasibleOffer.candidate f input.claims).key none := by
    rw [Internal.Offer.feasibleRecord_eq (input := input.withOffers os.offers) hp]
    exact hd
  obtain ⟨s, hs, hk, hnone⟩ :=
    Internal.Offer.selectFeasible_of_chosen (input := input) (c := os) hr hm hd'
  obtain ⟨g, hg, hgc, -⟩ := Offer.generate_of_selectFeasible hp hos hs
  have hn' : ((Offer.feasibleOffers (input.withOffers os.offers)).map
      (·.offer.candidateId)).Nodup := by
    simpa [Offer.feasibleCandidates, Internal.FeasibleOffer.candidate, Function.comp_def] using hn
  have hsf : s.chosen = f := eq_of_nodup_map' hn' (Internal.Offer.selectFeasible_ok hs).1 hf hk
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
    ∃ os rf, Collected.of input.offers = .ok os ∧
      Offer.selectFeasible (input) os = .error rf ∧
      r = Offer.report rf.record ∧ dr = Offer.reportDrops rf.dropped ∧
      (rf.reason = .notChosen →
        rf.record = Offer.feasibleRecord (input.withOffers os.offers)) ∧
      (rf.reason ≠ .notChosen → rf.record = unrunRecord []) ∧
      r.profile = some [] := by
  rcases Offer.generate_error h with ⟨-, he⟩ | ⟨cs, -, he⟩ | ⟨os, rf, hos, hs, he⟩
  · cases he
  · cases he
  · cases he
    obtain ⟨-, -, -, hn, hc⟩ := Internal.Offer.selectFeasible_error hs
    have hp : input.profile = [] := profile_nil_of_ne h (by intro h'; cases h')
    have hsp : (input).profile = [] := hp
    refine ⟨os, rf, hos, hs, rfl, rfl, hn, fun h' => by rw [(hc h').1, hsp], ?_⟩
    show rf.record.profile = some []
    by_cases h' : rf.reason = .notChosen
    · rw [hn h', Internal.Offer.feasibleRecord_eq
        (input := input.withOffers os.offers) hp]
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
private theorem mem_sortCollisions {cs : List Collision} {c : Collision} :
    c ∈ sortCollisions cs ↔ ∃ c0 ∈ cs, c.id = c0.id ∧
      c.labels = c0.labels.mergeSort Selection.KeyOrder.string.le := by
  unfold sortCollisions
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map]
  constructor
  · rintro ⟨c0, hc0, rfl⟩
    exact ⟨c0, hc0, rfl, rfl⟩
  · rintro ⟨c0, hc0, hid, hl⟩
    exact ⟨c0, hc0, by cases c; simp only at hid hl; subst hid hl; rfl⟩

/-- **No offers are merged.** The record lists the one label of the offer returned, which is
the only offer of the input with its `CandidateId`. -/
theorem Offer.generate_merged {g : Offer.Generated m need conv}
    (h : Offer.generate input = .ok g) :
    g.record.merged = [g.chosen.offer.label] ∧
      Internal.Offer.withId input.offers g.record.chosen = [g.chosen.offer] := by
  obtain ⟨os, s, -, hs, hc, -, hr, -⟩ := Offer.generate_ok h
  rw [hr, hc]
  have hmem : s.chosen.offer ∈ os.offers := (Internal.Offer.selectFeasible_ok hs).2.1
  exact ⟨rfl, (Internal.Offer.collect_ok_mem os.collected hmem).2⟩

/-- **The chosen code meets the request.** Every requirement checked for it holds of the claims:
the code link and the entry's claim, both at the level the request asks and about the code
returned, and every further requirement of the request. -/
theorem Offer.generate_meets_request {g : Offer.Generated m need conv}
    (h : Offer.generate input = .ok g) :
    (∀ r ∈ g.chosen.offer.feasibleProfile g.chosen.member input g.code,
        r.Satisfied input.claims) ∧
      (g.chosen.offer.linkRequirement input.request input.range.bounds g.code).required =
        input.request.evidence.toStatus ∧
      (Internal.Offer.entryRequirement g.chosen.offer g.chosen.member input.request
        input.range.bounds g.code).required = input.request.evidence.toStatus ∧
      ∀ r ∈ input.request.further, r.requirement.Satisfied input.claims := by
  obtain ⟨os, s, -, hs, hc, hcode, -⟩ := Offer.generate_ok h
  have hok := Internal.Offer.selectFeasible_ok hs
  have hv := (Internal.Offer.feasible?_ok (Internal.Offer.mem_feasibleOffers.1 hok.1).2).2
  obtain ⟨gc, gcode, grec⟩ := g
  simp only at hc hcode ⊢
  subst hc hcode
  exact ⟨Assurance.check_met_iff.1 hv.2.2.2.2, rfl, rfl, hok.2.2.2.2.2.2.2.2⟩

/-- **The chosen offer meets the hard constraints** of the quality requirement, with values that
are present. -/
theorem Offer.generate_meets_hard {g : Offer.Generated m need conv}
    (h : Offer.generate input = .ok g) :
    ∀ b ∈ input.quality.hard,
      ((Internal.FeasibleOffer.candidate g.chosen input.claims).facts []).Meets b := by
  obtain ⟨os, s, -, hs, hc, -⟩ := Offer.generate_ok h
  rw [hc]
  exact (meets_of_exclusions_nil (selectFeasible_chosen_candidate hs)).2.1

end Evidentc.Realization
