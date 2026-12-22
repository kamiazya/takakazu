import Evidentc.Realization.Feasible
import Evidentc.Sha256

/-!
# From a requirement to the generated code, with its record

`Offer.generate` takes the inputs of `Offer.selectFeasible` (`Evidentc.Realization.Feasible`)
once, runs the selection once, and gives either

* the offer, the code generated for its plan, with which that plan passes `Plan.check`
  (`Offer.generate_ok`), and a record (`Offer.GenerationRecord`): the record of the selection,
  reported by reference (`Offer.report`); the offers left out before the selection, each with
  its reason (`Offer.dropped`); and each requirement that `Plan.check` checks
  (`Plan.requirements`) with the claims at hand that serve it (`supportingClaims`). The tie
  rule that was applied is read from the decision (`Offer.GenerationRecord.tieRule`); or
* a refusal (`Offer.GenerationRefusal`): the record of the selection on the feasible
  candidates, reported by reference, and the offers left out.

**No generated text on a refusal.** A refusal holds no value of type `Code`. The record of a
selection (`Selection.Record`) states the failing requirements of each excluded candidate,
whose subject is the site with the printed text of that candidate's code (`subject`,
`Plan.claimRequirement`), and a decision `duplicateSubjects` lists such subjects. `Offer.report`
replaces every such subject by a reference: `sha256:` and the SHA-256 of the subject
(`Offer.subjectRef`), so that the excluded candidate is named by its realization (the entry of
the record), its site is that of the named offer, and its text is given only by its digest
(`Offer.report_subjects`). The report is characterized field by field: each failing requirement
keeps its claim id, level and range and has the digest of its original subject, other reasons
and decisions are kept (`Offer.report_excluded`, `Offer.report_decision_eq`,
`Offer.reportRequirement_fields`, `Offer.reportExclusion_eq`, `Offer.reportDecision_eq`), and the
rest of the record is kept (`Offer.report_same`). The text of a
refused offer is not returned; a caller who wants it calls the unchecked `Plan.code?` on purpose,
and can compare its digest. A claim still binds to the full text: the requirements that the
selection and `Plan.check` ask are unchanged, and only the record is reported by reference.

**What a successful record holds.** The code returned (`Generated.code`); the requirements that
`Plan.check` checks about it, with their supporting claims, whose subject is the text of that code;
the selection record by reference, so that the text of no other candidate's code appears; and
the offers left out, whose reasons carry no generated text (`DropReason`: the fit, the refusal of
the generation, or the site).

No name is matched by the caller, no claim id is written for a candidate, and nothing is
cached between calls. The selection runs `selectWith` once and generates each offer's code
once; the offers left out (`Offer.dropped`) are computed in a second pass, which generates the
code of each offer that fits once more.

What is proved, for every input:

* `Offer.generate_ok`: a result is the offer and the code that `Offer.selectFeasible` returned,
  with its record reported by reference and its tie rule; the offer fits, and its plan passes
  `Plan.check` with the code returned, which `Plan.toRust?` or `Plan.toWgsl?` returns by its site;
  the requirements listed in the support are `Plan.requirements` for that code, and each lists a
  claim at hand that serves it, and only claims that meet `ServesSpec`. `Offer.generate_ok_iff`:
  a result exists exactly when `Offer.selectFeasible` returns an offer whose plan passes
  `Plan.check`; the conjunct on `Plan.check` adds nothing to the existence of the offer, since it
  follows from `Offer.selectFeasible_ok`.
* `Offer.generate_meets_profile`: each requirement of the caller's profile `p`, asked about the
  subject of the code returned when it states no subject, is satisfied by the claims at hand.
  `Plan.check` does not read `p`; the selection does.
* `mem_supportingClaims_iff_spec`: on a requirement whose ranges are well-formed
  (`Requirement.WellRanged`, which every satisfied requirement meets), the supporting claims are
  exactly the claims at hand that meet `ServesSpec`, a specification written from the fields
  of the claim and the requirement and the meaning of a range, without the library's test. This
  specifies the record's support independently of the library's tests; it is not an
  independent check of the verdict (see `ServesSpec`).
* `Offer.generate_error`: a refusal occurs only when `Offer.selectFeasible` returns no offer;
  `Offer.generate_further`: a further requirement that the claims do not meet gives a refusal.
* `Offer.dropped_names`: the offers left out are exactly those without a feasible candidate,
  in their order; `Offer.dropReason?_eq_none_iff`, `Offer.dropReason?_unfit`,
  `Offer.dropReason?_notGenerated` and `Offer.dropReason?_siteUnavailable` say what a reason
  means: an unfit offer, or a refusal that `Plan.check` states for the offer's plan.
* `Offer.generate_own_support` and `Offer.generate_foreign_claim_unused`: a claim that supports
  the requirement on the realization's claim (`Offer.claimRequirement`) has its claim id and is
  about the text of the code returned; so when every claim at hand with that id is about another
  text, the offer is never the one returned.
* `Offer.generate_refuse` and `Offer.generate_tie`: under the default rule `refuse`, the result
  was chosen without a tie, and a tie of the selection gives a refusal.
* `Offer.generate_within`: under a hard bound `maxError ≤ t`, the realization returned states an
  error of at most `t`; `Offer.generate_best_first`: under the rule `refuse`, no other feasible
  candidate without a reason is better on the first objective. `Offer.generate_of_only`: the
  offer of the only feasible candidate without a reason, among distinct names and subjects, is
  the offer returned.
* `Offer.generate_perm`: the offer, the code, the reported selection and the support, and the
  reported selection of a refusal, do not depend on the order of the offers; only the order of
  the offers left out follows it.

What is not proved: which offer is returned for given offers and claims (that depends on the
printer and on the sort by name, which the kernel does not evaluate here; it is pinned by
`#guard` in `Evidentc.Realization.GenerateExamples`); that the listed supporting claims are the
only ones that decide (`Requirement.Satisfied` also reads refutations and the ranges of other
claims, which the support does not list); that an offer that passes `Plan.check` is returned (it
can still be excluded by the profile `p` or by the hard bounds, as for `Offer.selectFeasible`);
and anything about SHA-256 beyond its definition: two texts with one digest are not ruled out.

## Writing an offer and its claim

What a caller writes, and where each part is defined:

* the model `m : α → Nat` and the need (`Need`: the interface, the inputs of the use, the
  accuracy asked, the sites allowed). For a function of one `u32` word, `wordInterface` and
  `wordConvention` (`Evidentc.Realization.Plan`) are the interface and the convention;
* the bounds of the use (`Bounds need conv`): one interval per argument word, with the proof
  that every input of the use is inside them;
* for each implementation `f : BitVec 32 → BitVec 32`, its frontend model, read by the command
  `model_frontend M from f` of `Evidentc.Frontend.Reify` (import that module; the fragment it
  accepts is documented there). It declares `M : Frontend.Model` and the theorem `M.denote_eq`;
* the realization (`Realization`: name, site, claim id, domain, accuracy, `impl := f` and the
  proof `realizes`). The first condition of `Realizes` asks that every input of the domain has
  a representation, so a domain such as `fun _ => True` over `Nat` cannot be proved for a word
  interface; state the domain the words can represent, for example `fun a => a < 2 ^ 32`
  (`Evident.Computation.Realizes`);
* the lowering (`Lowering conv r`: `model := M`, `arity`, and `agrees` from `M.denote_eq`), and
  the fit decision (`FitDecision`: `.fits` with a proof of `Fit need r`, or `.unfit` with the
  part that fails and the proof);
* the offer: `⟨r, lowering, fit⟩ : Offer m need conv`.

A claim about an offer's code is about its exact printed text. To issue one, generate the text
first with the unchecked `Plan.code? ⟨r, fit⟩ lowering name`, under the same function name
`name` that is later passed to `Offer.generate`; the claim then has the realization's claim id
`r.claim`, the subject `subject r.site code.print`, and the range
`lowering.range bounds.intervals` (or a range that covers it), at the level that the request
asks. These are the fields of `Offer.claimRequirement`. That the claim is true of the text is
the issuer's business: nothing here tests it.

A sketch, from the model to the record (not compiled; a full version is a file of the user,
not of the library):

```
def bucket (x : Nat) : Nat := x % 16
def need : Need Site Nat :=
  { interface := wordInterface, space := fun a => a < 1000, accuracy := .exact,
    sites := fun s => s == .rust }
def bounds : Bounds need wordConvention := { intervals := [⟨0, 999⟩], inside := … }

def maskImpl (x : BitVec 32) : BitVec 32 := x &&& 15
def remImpl (x : BitVec 32) : BitVec 32 := x % 16
model_frontend maskModel from maskImpl
model_frontend remModel from remImpl

def mask : Realization Site bucket need.interface :=
  { name := "mask", site := .rust, claim := "sample.mask", domain := fun a => a < 2 ^ 32,
    accuracy := .exact, impl := maskImpl, realizes := … }
def maskLowering : Lowering wordConvention mask :=
  { model := maskModel, arity := fun _ => rfl, agrees := fun x => maskModel.denote_eq x }
def maskOffer : Offer bucket need wordConvention := ⟨mask, maskLowering, .fits maskFit⟩
-- `remOffer` likewise.

-- The claims: the text from `Plan.code? ⟨mask, maskFit⟩ maskLowering "bucket"`, as above.
def request : Request := { evidence := .tested, further := [] }
def quality : Quality.Requirement :=
  { hard := [⟨Metrics.divisions, 0⟩], objectives := [Metrics.operations] }

def result := Offer.generate request bounds claims [.rust] "bucket" [] quality
  [remOffer, maskOffer]
-- .ok g:    g.offer.chosen.name, g.code.print, g.record.selection, g.record.dropped,
--           g.record.support
-- .error e: e.selection.decision, e.selection.excluded, e.dropped
```

Here `mask` is returned with its Rust text; `rem` is in `g.record.selection.excluded` with
`.violates ⟨Metrics.divisions, 0⟩ 1`; an offer whose fit is `.unfit` is in `g.record.dropped`.
Asking `.proven` of claims that are only `.tested` gives a refusal whose excluded entry for
`mask` is `.unmetAssurance` with the subject given by `Offer.subjectRef`.

The library builds this module by its globs. `Evidentc.lean` does not import it.
-/

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric TieRule)
open Selection (Candidate Decision Exclusion Record)

/-- Why an offer was left out before the selection: it does not fit the need, its code is not
generated, or its site is not available. `notGenerated r` carries the refusal of `Plan.code?`;
the type admits any `Refusal`, and the theorem `Offer.dropReason?_notGenerated` states that `r`
is `notLowerable` or `invalidName`. None of these carries generated text: the diagnostic of
`notLowerable` is a fixed message of the frontend or of the IR check, except the frontend's
message on a name bound twice, which names that variable of the model; `invalidName` carries
the function name the caller asked for. -/
inductive DropReason where
  | unfit (why : FitReason)
  | notGenerated (r : Refusal)
  | siteUnavailable (s : Site)
  deriving DecidableEq, Repr

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- The reason to leave out an offer before the selection, in the order of
`Offer.feasibleCandidate`: the fit, then the generation of its code, then its site. None for an
offer that has a feasible candidate. -/
def Offer.dropReason? (available : List Site) (name : String) (o : Offer m need conv) :
    Option DropReason :=
  match o.fit with
  | .unfit why _ => some (.unfit why)
  | .fits h =>
    match Plan.code? ⟨o.chosen, h⟩ o.lowering name with
    | .error r => some (.notGenerated r)
    | .ok _ =>
      if available.contains o.chosen.site then none
      else some (.siteUnavailable o.chosen.site)

/-- The offers left out before the selection, by the name of their realization, each with its
reason, in the order of the offers. -/
def Offer.dropped (available : List Site) (name : String) (offers : List (Offer m need conv)) :
    List (String × DropReason) :=
  offers.filterMap fun o => (o.dropReason? available name).map (o.chosen.name, ·)

/-- The claims at hand that serve the requirement `r` as `Requirement.Satisfied` reads it: a
claim that `r` supports, at the level asked and without an assumption, such that every claim
that `r` reads over the same range is so too (`Requirement.Serves`). It filters with the
library's own test `Requirement.serves`, with the condition of `Requirement.holds`, so that it is
the same judgment as the check; `mem_supportingClaims_iff_spec` checks it against the independent
specification `ServesSpec`. -/
def supportingClaims (claims : List Assurance.Claim) (r : Assurance.Requirement) :
    List Assurance.Claim :=
  claims.filter (r.serves (fun c => r.required.ble c.status && c.carried.isEmpty) claims)


/-- A subject reported by reference: `sha256:` and the SHA-256 of the subject. For generated
code the subject is the site with the printed text (`subject`). -/
def Offer.subjectRef (s : String) : String := "sha256:" ++ Sha256.hex s

/-- A requirement as reported: its subject by reference. -/
def Offer.reportRequirement (r : Assurance.Requirement) : Assurance.Requirement :=
  { r with subject := r.subject.map Offer.subjectRef }

/-- A reason as reported: the failing requirements by reference. -/
def Offer.reportExclusion : Exclusion → Exclusion
  | .unmetAssurance failing => .unmetAssurance (failing.map Offer.reportRequirement)
  | e => e

/-- A decision as reported: repeated subjects by reference. -/
def Offer.reportDecision : Decision → Decision
  | .duplicateSubjects subjects => .duplicateSubjects (subjects.map Offer.subjectRef)
  | d => d

/-- **The record of a selection, reported by reference.** The same record, with the subject of
every failing requirement of an excluded candidate, and every repeated subject of a decision
`duplicateSubjects`, replaced by `Offer.subjectRef`. -/
def Offer.report (r : Record) : Record :=
  { r with excluded := r.excluded.map fun e => (e.1, e.2.map Offer.reportExclusion),
           decision := Offer.reportDecision r.decision }

/-- **The record of a generation**: the record of the selection, reported by reference
(`Offer.report`); the offers left out before the selection; and each requirement that
`Plan.check` checks about the code returned, in its order, with the claims at hand that serve
it. The code itself is `Offer.Generated.code`. -/
structure Offer.GenerationRecord where
  selection : Record
  dropped : List (String × DropReason)
  support : List (Assurance.Requirement × List Assurance.Claim)

/-- The tie rule that was applied: `leastName` when the decision of the selection is
`tieBroken`, which only that rule gives, and none otherwise. -/
def Offer.GenerationRecord.tieRule (r : Offer.GenerationRecord) : Option TieRule :=
  match r.selection.decision with
  | .tieBroken _ _ => some .leastName
  | _ => none

/-- **Generated code**: the offer returned, the code generated for its plan, with which the plan
passes `Plan.check` (`Offer.generate_ok`), and the record. -/
structure Offer.Generated (m : α → Nat) (need : Need Site α) (conv : Convention need.interface)
    where
  offer : Offer m need conv
  code : Code
  record : Offer.GenerationRecord

/-- **A refusal to generate**: the record of the selection on the feasible candidates, reported
by reference (`Offer.report`), and the offers left out before it. It holds no value of type
`Code`, and the subjects of its requirements are references, not generated text
(`Offer.report_subjects`). -/
structure Offer.GenerationRefusal where
  selection : Record
  dropped : List (String × DropReason)

/-- **From the requirement to the code.** `Offer.selectFeasible` on the inputs, once; the offer
and the code it returns, with the record; otherwise a refusal with the record of the selection
and the offers left out.

The arguments:

* `req`: the level asked of each realization's claim (`Request.evidence`) and the further
  requirements (`Request.further`), which `Plan.check` checks as written;
* `b`: the bounds of the use, which the range of each realization's claim must cover;
* `claims`: the claims at hand, the same list for every offer;
* `available`: the sites at which code may run; an offer at another site is left out
  (`DropReason.siteUnavailable`);
* `name`: the name of the generated function, which is part of the printed text and so of the
  subject of a claim; an offer whose code cannot be generated under it is left out
  (`DropReason.notGenerated`);
* `p`: a profile of the caller, asked of each candidate by the selection only, each
  requirement that states no subject about the candidate's own code (`Selection.retarget`);
  `Plan.check` does not read it, and `Offer.generate_meets_profile` states that it holds of the
  result. Put a requirement in `req.further` when it is part of what the code must have
  (`Plan.check` checks it, and it applies to every offer as written); put it in `p` only for a
  requirement asked about each candidate's own code. Do not put `req.further` in `p` as well:
  it would be asked twice, once retargeted. `[]` asks nothing more;
* `q`: the quality requirement: the hard bounds, the objectives in their order, and the tie
  rule (`refuse` by default, or `leastName`);
* `offers`: the offers, in any order (`Offer.generate_perm`). -/
def Offer.generate (req : Request) (b : Bounds need conv) (claims : List Assurance.Claim)
    (available : List Site) (name : String) (p : Assurance.Profile) (q : Quality.Requirement)
    (offers : List (Offer m need conv)) :
    Except Offer.GenerationRefusal (Offer.Generated m need conv) :=
  match Offer.selectFeasible req b claims available name p q offers with
  | .error r =>
    .error { selection := Offer.report r, dropped := Offer.dropped available name offers }
  | .ok s =>
    .ok { offer := s.offer, code := s.code,
          record := { selection := Offer.report s.record,
                      dropped := Offer.dropped available name offers,
                      support := (s.offer.claimRequirement req b s.code ::
                          req.further.map (·.requirement)).map
                        fun r => (r, supportingClaims claims r) } }

variable {req : Request} {b : Bounds need conv} {claims : List Assurance.Claim}
  {available : List Site} {name : String} {p : Assurance.Profile} {q : Quality.Requirement}

/-! ## The record by reference -/

/-- The excluded candidates of the report: the same names, in the same order, each reason through
`Offer.reportExclusion`. -/
theorem Offer.report_excluded (r : Record) :
    (Offer.report r).excluded = r.excluded.map fun e => (e.1, e.2.map Offer.reportExclusion) :=
  rfl

/-- The decision of the report is the decision through `Offer.reportDecision`. -/
theorem Offer.report_decision_eq (r : Record) :
    (Offer.report r).decision = Offer.reportDecision r.decision := rfl

/-- A reported requirement has the claim id, the level and the range of the requirement, and
the reference of its subject (the digest of the original subject). -/
theorem Offer.reportRequirement_fields (r : Assurance.Requirement) :
    (Offer.reportRequirement r).claim = r.claim ∧ (Offer.reportRequirement r).required = r.required ∧
      (Offer.reportRequirement r).domain = r.domain ∧
      (Offer.reportRequirement r).subject = r.subject.map Offer.subjectRef :=
  ⟨rfl, rfl, rfl, rfl⟩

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
theorem Offer.reportDecision_eq (d : Decision) :
    (∀ ss, d = .duplicateSubjects ss →
      Offer.reportDecision d = .duplicateSubjects (ss.map Offer.subjectRef)) ∧
    ((∀ ss, d ≠ .duplicateSubjects ss) → Offer.reportDecision d = d) := by
  cases d with
  | duplicateSubjects ss => exact ⟨fun _ h => (by cases h; rfl), fun h => absurd rfl (h ss)⟩
  | _ => exact ⟨fun _ h => (by cases h), fun _ => rfl⟩

/-- **The rest of the record is kept.** The report has the profile, the names considered, the
names excluded, in their order, and the comparison of the record, and its decision unless that
is `duplicateSubjects`. -/
theorem Offer.report_same (r : Record) :
    (Offer.report r).profile = r.profile ∧ (Offer.report r).considered = r.considered ∧
      (Offer.report r).excluded.map (·.1) = r.excluded.map (·.1) ∧
      (Offer.report r).comparison = r.comparison ∧
      ((∀ ss, r.decision ≠ .duplicateSubjects ss) → (Offer.report r).decision = r.decision) := by
  refine ⟨rfl, rfl, by simp [Offer.report], rfl, fun h => ?_⟩
  rw [Offer.report_decision_eq]
  generalize r.decision = d at h ⊢
  cases d <;> first | rfl | exact absurd rfl (h _)

/-- **No subject in clear.** Every subject of a failing requirement of an excluded candidate in
the report, and every repeated subject of its decision, is a reference `Offer.subjectRef`. -/
theorem Offer.report_subjects (r : Record) :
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
      simp only [Offer.reportRequirement, Option.map_eq_some_iff] at hs
      obtain ⟨t, _, rfl⟩ := hs
      exact ⟨t, rfl⟩
    | _ => simp [Offer.reportExclusion] at hxf
  · intro ss hss s hs
    rw [Offer.report_decision_eq] at hss
    generalize r.decision = d at hss
    cases d with
    | duplicateSubjects ss0 =>
      simp only [Offer.reportDecision, Decision.duplicateSubjects.injEq] at hss
      subst hss
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hs
      exact ⟨t, rfl⟩
    | _ => simp [Offer.reportDecision] at hss


/-! ## The offers left out -/

/-- **An offer is left out exactly when it has no feasible candidate.** -/
theorem Offer.dropReason?_eq_none_iff {o : Offer m need conv} :
    o.dropReason? available name = none ↔
      (o.feasibleCandidate req b claims available name).isSome := by
  obtain ⟨r, l, fit⟩ := o
  cases fit with
  | unfit why h =>
    simp [Offer.dropReason?, Offer.feasibleCandidate, Offer.toCandidate, Offer.code?]
  | fits h =>
    simp only [Offer.dropReason?, Offer.feasibleCandidate, Offer.toCandidate, Offer.code?]
    cases Plan.code? ⟨r, h⟩ l name with
    | error e => simp
    | ok code => by_cases hs : available.contains r.site = true <;> simp

/-- The refusal of `Plan.code?` is `notLowerable` or `invalidName`. -/
private theorem code?_error {p : Plan m need} {l : Lowering conv p.chosen} {name : String}
    {r : Refusal} (h : p.code? l name = .error r) :
    (∃ msg, r = .notLowerable msg) ∨ ∃ n, r = .invalidName n := by
  unfold Plan.code? at h
  repeat' split at h
  all_goals (cases h <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩)

/-- **What the reason `notGenerated` means.** For an offer left out with the reason
`notGenerated r`, `r` is `notLowerable` or `invalidName`, the offer fits, `Plan.code?` refuses
to generate its code with `r`, and
`Plan.check` refuses its plan, for every request, claims and bounds, with `r` among its
refusals. -/
theorem Offer.dropReason?_notGenerated {o : Offer m need conv} {r : Refusal}
    (h : o.dropReason? available name = some (.notGenerated r)) :
    ((∃ msg, r = .notLowerable msg) ∨ ∃ n, r = .invalidName n) ∧
    ∃ hf : Fit need o.chosen, o.fit = .fits hf ∧
      Plan.code? ⟨o.chosen, hf⟩ o.lowering name = .error r ∧ ∃ rs,
        Plan.check req claims available ⟨o.chosen, hf⟩ o.lowering b name = .error rs ∧
          r ∈ rs := by
  obtain ⟨ch, l, fit⟩ := o
  cases fit with
  | unfit why _ => simp [Offer.dropReason?] at h
  | fits hf =>
    simp only [Offer.dropReason?] at h
    cases hcode : Plan.code? ⟨ch, hf⟩ l name with
    | error e =>
      rw [hcode] at h
      cases h
      refine ⟨code?_error hcode, hf, rfl, hcode, ?_⟩
      unfold Plan.check
      rw [hcode]
      exact ⟨_, rfl, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
    | ok code =>
      rw [hcode] at h
      by_cases hs : available.contains ch.site = true
      · simp only [hs, ↓reduceIte, reduceCtorEq] at h
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq] at h

/-- **What the reason `siteUnavailable` means.** For an offer left out with the reason
`siteUnavailable s`, `s` is the offer's site and is not available, the offer fits, its code is
generated, and `Plan.check` refuses its plan, for every request, claims and bounds, with
`siteUnavailable s` among its refusals. -/
theorem Offer.dropReason?_siteUnavailable {o : Offer m need conv} {s : Site}
    (h : o.dropReason? available name = some (.siteUnavailable s)) :
    s = o.chosen.site ∧ s ∉ available ∧ ∃ hf : Fit need o.chosen, o.fit = .fits hf ∧
      (∃ code, Plan.code? ⟨o.chosen, hf⟩ o.lowering name = .ok code) ∧ ∃ rs,
        Plan.check req claims available ⟨o.chosen, hf⟩ o.lowering b name = .error rs ∧
          Refusal.siteUnavailable s ∈ rs := by
  obtain ⟨ch, l, fit⟩ := o
  cases fit with
  | unfit why _ => simp [Offer.dropReason?] at h
  | fits hf =>
    simp only [Offer.dropReason?] at h
    cases hcode : Plan.code? ⟨ch, hf⟩ l name with
    | error e => rw [hcode] at h; cases h
    | ok code =>
      rw [hcode] at h
      by_cases hs : available.contains ch.site = true
      · simp only [hs, ↓reduceIte, reduceCtorEq] at h
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          DropReason.siteUnavailable.injEq] at h
        subst h
        refine ⟨rfl, fun hm => hs (List.contains_iff_mem.2 hm), hf, rfl, ⟨code, hcode⟩, ?_⟩
        unfold Plan.check
        rw [hcode]
        simp only [hs, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        exact ⟨_, rfl, List.mem_cons_self ..⟩

/-- **What the reason `unfit` means.** The offer's fit decision is `unfit` with that reason, with
its proof that the realization does not fit the need. -/
theorem Offer.dropReason?_unfit {o : Offer m need conv} {why : FitReason}
    (h : o.dropReason? available name = some (.unfit why)) :
    ∃ hn : ¬ Fit need o.chosen, o.fit = .unfit why hn := by
  obtain ⟨ch, l, fit⟩ := o
  cases fit with
  | unfit why' hn =>
    simp only [Offer.dropReason?, Option.some.injEq, DropReason.unfit.injEq] at h
    subst h
    exact ⟨hn, rfl⟩
  | fits hf =>
    simp only [Offer.dropReason?] at h
    split at h
    · cases h
    · split at h <;> cases h


/-- **The offers left out are exactly those without a feasible candidate**, by name, in their
order and as many times as they are given. -/
theorem Offer.dropped_names (offers : List (Offer m need conv)) :
    (Offer.dropped available name offers).map (·.1) =
      (offers.filter fun o => (o.feasibleCandidate req b claims available name).isNone).map
        (·.chosen.name) := by
  induction offers with
  | nil => rfl
  | cons o os ih =>
    unfold Offer.dropped at ih ⊢
    rw [List.filterMap_cons, List.filter_cons]
    cases hd : o.dropReason? available name with
    | none =>
      have hs := (Offer.dropReason?_eq_none_iff (req := req) (b := b) (claims := claims)).1 hd
      simp only [Option.map_none, Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none, hs,
        not_true_eq_false, ↓reduceIte]
      exact ih
    | some d =>
      have hs : (o.feasibleCandidate req b claims available name).isNone = true := by
        rw [Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none]
        intro hsome
        rw [(Offer.dropReason?_eq_none_iff (req := req) (b := b) (claims := claims)).2 hsome]
          at hd
        cases hd
      simp only [Option.map_some, hs, ↓reduceIte, List.map_cons]
      exact congrArg _ ih

/-- Each entry of `Offer.dropped` is an offer of the list, by its name, with its reason. -/
theorem Offer.mem_dropped {offers : List (Offer m need conv)} {e : String × DropReason} :
    e ∈ Offer.dropped available name offers ↔
      ∃ o ∈ offers, ∃ d, o.dropReason? available name = some d ∧ e = (o.chosen.name, d) := by
  unfold Offer.dropped
  simp only [List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨o, ho, d, hd, rfl⟩
    exact ⟨o, ho, d, hd, rfl⟩
  · rintro ⟨o, ho, d, hd, rfl⟩
    exact ⟨o, ho, d, hd, rfl⟩

/-! ## The supporting claims -/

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
satisfied requirement is (`Requirement.WellRanged`). On a range that is not well-formed they
differ (`GenerateExamples.servesSpec_illFormed`): `Domain.sub` is a sufficient test of inclusion only. -/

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


/-! ## The result -/

/-- **A result is the selected offer, and its plan passes the check with the code returned.**
When `Offer.generate` returns `g`: `Offer.selectFeasible` returned `s`; `g.offer` and `g.code`
are its offer and its code; the record holds its record of the selection, reported by
reference, the same tie rule, and the offers left out. The offer fits; its plan passes
`Plan.check` with `g.code`; `Plan.toRust?` or `Plan.toWgsl?` returns the function of `g.code`,
by its site. The requirements of the support are `Plan.requirements` for that code, in their
order, and each lists a claim at hand that serves it, and only such claims, each of which meets
the independent specification `ServesSpec`. -/
theorem Offer.generate_ok {offers : List (Offer m need conv)} {g : Offer.Generated m need conv}
    (h : Offer.generate req b claims available name p q offers = .ok g) :
    ∃ s, Offer.selectFeasible req b claims available name p q offers = .ok s ∧
      g.offer = s.offer ∧ g.code = s.code ∧ g.record.selection = Offer.report s.record ∧
      g.record.tieRule = s.tieRule ∧ g.record.dropped = Offer.dropped available name offers ∧
      ∃ hf : Fit need g.offer.chosen, g.offer.fit = .fits hf ∧
        Plan.check req claims available ⟨g.offer.chosen, hf⟩ g.offer.lowering b name =
          .ok g.code ∧
        g.record.support.map (·.1) =
          Plan.requirements req ⟨g.offer.chosen, hf⟩ g.offer.lowering b g.code ∧
        (∀ e ∈ g.record.support, e.2 ≠ [] ∧
          ∀ k ∈ e.2, k ∈ claims ∧
            e.1.Serves (fun c => e.1.required ≤ c.status ∧ c.carried = []) claims k ∧
            ServesSpec claims e.1 k) ∧
        match g.code with
        | .rust f =>
          Plan.toRust? req claims available ⟨g.offer.chosen, hf⟩ g.offer.lowering b name = .ok f
        | .wgsl f =>
          Plan.toWgsl? req claims available ⟨g.offer.chosen, hf⟩ g.offer.lowering b name
            = .ok f := by
  unfold Offer.generate at h
  split at h
  · cases h
  · next s hs =>
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨_, _, _, _, _, _, _, _, _, hf, hfit, _, _, hcr, hfur, hchk⟩ := Offer.selectFeasible_ok hs
    refine ⟨s, hs, rfl, rfl, rfl, ?_, rfl, hf, hfit, hchk, ?_, ?_, ?_⟩
    · unfold Offer.GenerationRecord.tieRule Offer.Selected.tieRule
      simp only [Offer.report_decision_eq]
      cases s.record.decision <;> rfl
    · simp only [List.map_cons, List.map_map]
      rfl
    · intro e he
      simp only [List.mem_map, List.mem_cons] at he
      obtain ⟨r, hr, rfl⟩ := he
      have hsat : r.Satisfied claims := by
        rcases hr with rfl | hr
        · exact hcr
        · obtain ⟨f, hfu, rfl⟩ := hr
          exact hfur f hfu
      exact ⟨supportingClaims_ne_nil hsat, fun k hk =>
        ⟨(mem_supportingClaims.1 hk).1, (mem_supportingClaims.1 hk).2,
          ((mem_supportingClaims_iff_spec hsat.2.2).1 hk).2⟩⟩
    · show match s.code with
        | .rust f =>
          Plan.toRust? req claims available ⟨s.offer.chosen, hf⟩ s.offer.lowering b name = .ok f
        | .wgsl f =>
          Plan.toWgsl? req claims available ⟨s.offer.chosen, hf⟩ s.offer.lowering b name = .ok f
      revert hchk
      cases s.code <;> intro hchk
      · unfold Plan.toRust?
        rw [hchk]
      · unfold Plan.toWgsl?
        rw [hchk]

/-- **Every offer that the feasible selection returns gives a result**, with that offer. -/
theorem Offer.generate_of_selectFeasible {offers : List (Offer m need conv)}
    {s : Offer.Selected m need conv}
    (hs : Offer.selectFeasible req b claims available name p q offers = .ok s) :
    ∃ g, Offer.generate req b claims available name p q offers = .ok g ∧ g.offer = s.offer := by
  unfold Offer.generate
  rw [hs]
  exact ⟨_, rfl, rfl⟩

/-- **A result exactly when the selected offer's plan passes the check.** `Offer.generate`
returns code exactly when `Offer.selectFeasible` returns an offer that fits and whose plan
passes `Plan.check`; the code is then the one `Plan.check` returns. -/
theorem Offer.generate_ok_iff {offers : List (Offer m need conv)} :
    (∃ g, Offer.generate req b claims available name p q offers = .ok g) ↔
      ∃ s, Offer.selectFeasible req b claims available name p q offers = .ok s ∧
        ∃ (hf : Fit need s.offer.chosen) (code : Code), s.offer.fit = .fits hf ∧
          Plan.check req claims available ⟨s.offer.chosen, hf⟩ s.offer.lowering b name = .ok code := by
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨s, hs, _⟩ := Offer.generate_ok h
    obtain ⟨_, _, _, _, _, _, _, _, _, hf, hfit, _, _, _, _, hchk⟩ := Offer.selectFeasible_ok hs
    exact ⟨s, hs, hf, s.code, hfit, hchk⟩
  · rintro ⟨s, hs, _⟩
    obtain ⟨g, hg, _⟩ := Offer.generate_of_selectFeasible hs
    exact ⟨g, hg⟩

/-- **A refusal: no offer was selected.** When `Offer.generate` refuses, the refusal holds the
record of the selection on the feasible candidates, reported by reference, and the offers left
out, and `Offer.selectFeasible` returned no offer. -/
theorem Offer.generate_error {offers : List (Offer m need conv)} {e : Offer.GenerationRefusal}
    (h : Offer.generate req b claims available name p q offers = .error e) :
    e.selection =
        Offer.report (selectWith p q (Offer.feasibleCandidates req b claims available name offers)) ∧
      e.dropped = Offer.dropped available name offers ∧
      ∀ s, Offer.selectFeasible req b claims available name p q offers ≠ .ok s := by
  unfold Offer.generate at h
  split at h
  · next r hr =>
    simp only [Except.error.injEq] at h
    subst h
    exact ⟨by rw [Offer.selectFeasible_error hr], rfl, fun s hs => by rw [hs] at hr; cases hr⟩
  · cases h

/-- **A further requirement that does not hold refuses.** When the claims do not meet a further
requirement of the request, nothing is generated, whatever the offers. -/
theorem Offer.generate_further {offers : List (Offer m need conv)} {f : Further}
    (hf : f ∈ req.further) (hn : ¬ f.requirement.Satisfied claims) :
    ∃ e, Offer.generate req b claims available name p q offers = .error e := by
  cases h : Offer.generate req b claims available name p q offers with
  | error e => exact ⟨e, rfl⟩
  | ok g =>
    obtain ⟨s, hs, _⟩ := Offer.generate_ok h
    exact absurd hs (Offer.selectFeasible_further hf hn s)

/-- **The order of the offers does not matter** for whether code is returned, for the offer
returned, its code, the reported selection and the support, and for the reported selection of a
refusal. Only the order of the offers left out (`Offer.dropped`) follows the order of the
offers. -/
theorem Offer.generate_perm {offers offers' : List (Offer m need conv)}
    (hp : offers.Perm offers') :
    ((Offer.generate req b claims available name p q offers).mapError (·.selection)).map
        (fun g => (g.offer, g.code, g.record.selection, g.record.support)) =
      ((Offer.generate req b claims available name p q offers').mapError (·.selection)).map
        (fun g => (g.offer, g.code, g.record.selection, g.record.support)) := by
  unfold Offer.generate
  rw [Offer.selectFeasible_perm hp]
  cases Offer.selectFeasible req b claims available name p q offers' <;> rfl

/-- **The caller's profile holds of the result.** Each requirement of the profile `p`, asked
about the subject of the code returned when it states no subject (`Selection.retarget`), and as
written otherwise, is satisfied by the claims at hand: the selection read `p` so. `Plan.check`
does not read `p`. -/
theorem Offer.generate_meets_profile {offers : List (Offer m need conv)}
    {g : Offer.Generated m need conv}
    (h : Offer.generate req b claims available name p q offers = .ok g) :
    ∀ r ∈ p,
      (Selection.retarget (subject g.offer.chosen.site g.code.print) r).Satisfied claims := by
  obtain ⟨s, hs, ho, hcode, _⟩ := Offer.generate_ok h
  obtain ⟨_, _, c, _, _, hcl, he, _, hsub, _⟩ := Offer.selectFeasible_ok hs
  have hmet := Assurance.check_met_iff.1 (Candidate.meets_of_exclusions_nil he).2.2
  intro r hr
  have hr' := hmet _ (by
    rw [Candidate.profile_eq]
    exact List.mem_append_right _ (List.mem_map_of_mem hr))
  rw [hcl, hsub] at hr'
  rw [ho, hcode]
  exact hr'

/-! ## The evidence of the result -/

/-- **The support of the realization's own requirement.** The first entry of the support is the
requirement on the realization's claim about the code returned (`Offer.claimRequirement`), and
every claim it lists has that requirement's claim id and subject: the site with the printed
text of that code. -/
theorem Offer.generate_own_support {offers : List (Offer m need conv)}
    {g : Offer.Generated m need conv}
    (h : Offer.generate req b claims available name p q offers = .ok g) :
    ∃ ks, g.record.support.head? = some (g.offer.claimRequirement req b g.code, ks) ∧ ks ≠ [] ∧
      ∀ k ∈ ks, k ∈ claims ∧ k.id = (g.offer.claimRequirement req b g.code).claim ∧
        k.subject = (g.offer.claimRequirement req b g.code).subject := by
  obtain ⟨s, hs, _, _, _, _, _, hf, _, _, hreq, hsup, _⟩ := Offer.generate_ok h
  cases hg : g.record.support with
  | nil => rw [hg] at hreq; cases hreq
  | cons e es =>
    rw [hg] at hreq hsup
    simp only [List.map_cons, Plan.requirements, List.cons.injEq] at hreq
    obtain ⟨hne, hks⟩ := hsup e (List.mem_cons_self ..)
    refine ⟨e.2, ?_, hne, fun k hk => ?_⟩
    · rw [List.head?_cons]
      exact congrArg some (Prod.ext hreq.1 rfl)
    · obtain ⟨hkc, _, hid, hsub, _⟩ := hks k hk
      rw [hreq.1] at hid hsub
      exact ⟨hkc, hid, hsub⟩

/-- **A claim about another text does not serve.** Let the offer `o'`, possibly of another model
or need, state the claim id that `o`'s requirement on its realization's claim asks, and let
every claim at hand with that id be about the text of a function `code'` at the site of `o'`,
which is not the subject of that requirement for the code generated for `o`. Then `o` is never
the offer returned: its own requirement has no supporting claim. -/
theorem Offer.generate_foreign_claim_unused {α' : Type} {m' : α' → Nat} {need' : Need Site α'}
    {conv' : Convention need'.interface} {o' : Offer m' need' conv'} {code' code : Code}
    {offers : List (Offer m need conv)} {o : Offer m need conv} {hf : Fit need o.chosen}
    (hfit : o.fit = .fits hf) (hc : Plan.code? ⟨o.chosen, hf⟩ o.lowering name = .ok code)
    (hclaim : o'.chosen.claim = (o.claimRequirement req b code).claim)
    (hs : some (subject o'.chosen.site code'.print) ≠ (o.claimRequirement req b code).subject)
    (hk : ∀ k ∈ claims, k.id = o'.chosen.claim →
      k.subject = some (subject o'.chosen.site code'.print))
    {g : Offer.Generated m need conv}
    (h : Offer.generate req b claims available name p q offers = .ok g) : g.offer ≠ o := by
  intro ho
  obtain ⟨_, _, _, _, _, _, _, hf', _, hchk, _⟩ := Offer.generate_ok h
  obtain ⟨ks, _, hne, hks⟩ := Offer.generate_own_support h
  obtain ⟨k, hkm⟩ := List.exists_mem_of_ne_nil ks hne
  obtain ⟨hkc, hid, hsub⟩ := hks k hkm
  obtain ⟨offer, gcode, record⟩ := g
  simp only at ho hf' hchk hid hsub
  subst ho
  obtain rfl : gcode = code := Except.ok.inj ((Plan.check_ok_iff.1 hchk).1.symm.trans hc)
  exact hs ((hk k hkc (hid.trans hclaim.symm)).symm.trans hsub)

/-! ## Ties -/

/-- **Under the default, a result was chosen without a tie.** Under the rule `refuse`, the
selection's decision is `chosen` with the name of the offer returned, and no tie rule was
applied. -/
theorem Offer.generate_refuse {offers : List (Offer m need conv)}
    {g : Offer.Generated m need conv} (ht : q.tie = .refuse)
    (h : Offer.generate req b claims available name p q offers = .ok g) :
    g.record.tieRule = none ∧ ∃ d, g.record.selection.decision = .chosen g.offer.chosen.name d := by
  obtain ⟨s, hs, ho, _, hsel, htie, _⟩ := Offer.generate_ok h
  obtain ⟨hr, d, hd⟩ := Offer.selectFeasible_refuse ht hs
  refine ⟨htie.trans hr, d, ?_⟩
  rw [hsel, Offer.report_decision_eq, hd, ho]
  rfl

/-- **A tie refuses.** When the selection on the feasible candidates ends in a tie, nothing is
generated, and the refusal records the tie. Under the rule `refuse`, the decision of the
selection is never a broken tie (`selectWith_tie_not_broken`). -/
theorem Offer.generate_tie {offers : List (Offer m need conv)} {names : List String}
    (hd : (selectWith p q (Offer.feasibleCandidates req b claims available name offers)).decision
      = .tie names) :
    ∃ e, Offer.generate req b claims available name p q offers = .error e ∧
      e.selection.decision = .tie names := by
  cases hs : Offer.selectFeasible req b claims available name p q offers with
  | ok s =>
    obtain ⟨_, hrec, _, _, _, _, _, hdec, _⟩ := Offer.selectFeasible_ok hs
    rw [← hrec] at hd
    rcases hdec with ⟨_, hd', _⟩ | ⟨_, hd', _⟩ <;> rw [hd] at hd' <;> cases hd'
  | error r =>
    refine ⟨{ selection := Offer.report r, dropped := Offer.dropped available name offers }, ?_, ?_⟩
    · unfold Offer.generate
      rw [hs]
    · show (Offer.report r).decision = _
      rw [Offer.report_decision_eq, Offer.selectFeasible_error hs, hd]
      rfl

/-! ## Tolerance and cost -/

/-- The value of the bound of the error, read from a feasible candidate. -/
private theorem Offer.feasible_maxError {o : Offer m need conv} {c : Candidate}
    (hc : o.feasibleCandidate req b claims available name = some c) :
    (c.facts p).value? Metrics.maxError = some (errorBound o.chosen.accuracy) := by
  obtain ⟨_, _, _, _, _, _, _, _, hv, _⟩ := Offer.feasibleCandidate_spec hc
  simp [Selection.Facts.value?, Candidate.facts, hv, Offer.values]

/-- **Within the tolerance.** Under a hard bound `maxError ≤ t`, the realization returned states
an error of at most `t` (`errorBound`; for `t = 0` it is exact on every input, by
`errorBound_holds`). -/
theorem Offer.generate_within {offers : List (Offer m need conv)} {t : Nat}
    {g : Offer.Generated m need conv} (hb : { metric := Metrics.maxError, limit := t } ∈ q.hard)
    (h : Offer.generate req b claims available name p q offers = .ok g) :
    errorBound g.offer.chosen.accuracy ≤ t := by
  obtain ⟨s, hs, ho, _⟩ := Offer.generate_ok h
  obtain ⟨_, _, c, hc, _, _, he, _⟩ := Offer.selectFeasible_ok hs
  obtain ⟨v, hv, hadm⟩ := (Candidate.meets_of_exclusions_nil he).2.1 _ hb
  rw [Offer.feasible_maxError hc] at hv
  cases hv
  rw [ho]
  simpa [Quality.Bound.admits, Metrics.maxError] using hadm

/-- **Best on the first objective.** Under the rule `refuse`, no other feasible candidate without
a reason to exclude it is better than the result's on the first objective: each has a value for
it that is not better, or the same facts. -/
theorem Offer.generate_best_first {offers : List (Offer m need conv)} {mt : Metric}
    {ms : List Metric} {g : Offer.Generated m need conv} (ht : q.tie = .refuse)
    (hq : q.objectives = mt :: ms)
    (h : Offer.generate req b claims available name p q offers = .ok g) :
    ∃ c, g.offer.feasibleCandidate req b claims available name = some c ∧
      ∀ c' ∈ Offer.feasibleCandidates req b claims available name offers,
        exclusions q (c'.facts p) = [] →
          c'.facts p = c.facts p ∨ AtLeastAsGood mt (c.facts p) (c'.facts p) := by
  obtain ⟨s, hs, ho, _⟩ := Offer.generate_ok h
  obtain ⟨hsm, hrec, c, hc, hn, _⟩ := Offer.selectFeasible_ok hs
  obtain ⟨_, d, hd⟩ := Offer.selectFeasible_refuse ht hs
  rw [hrec] at hd
  obtain ⟨c0, hc0, hn0, _, hbest⟩ := selectWith_chosen_best_first hq hd
  have hnd := Offer.feasible_names_nodup hd fun _ => Decision.noConfusion
  have hcm : c ∈ Offer.feasibleCandidates req b claims available name offers :=
    List.mem_filterMap.2 ⟨s.offer, hsm, hc⟩
  obtain rfl := eq_of_map_nodup hnd hc0 hcm (hn0.trans hn.symm)
  rw [ho]
  exact ⟨c0, hc, hbest⟩

/-- **The only admissible offer is the result.** When the feasible candidates have distinct names
and distinct subjects, and the feasible candidate of `o` is the only one without a reason to
exclude it, `Offer.generate` returns code from `o` itself, chosen without a tie. -/
theorem Offer.generate_of_only {offers : List (Offer m need conv)} {o : Offer m need conv}
    {c : Candidate} (ho : o ∈ offers)
    (hc : o.feasibleCandidate req b claims available name = some c)
    (hn : ((Offer.feasibleCandidates req b claims available name offers).map (·.name)).Nodup)
    (hsub : ((Offer.feasibleCandidates req b claims available name offers).map (·.subject)).Nodup)
    (he : exclusions q (c.facts p) = [])
    (hother : ∀ c' ∈ Offer.feasibleCandidates req b claims available name offers, c' ≠ c →
      exclusions q (c'.facts p) ≠ []) :
    ∃ g, Offer.generate req b claims available name p q offers = .ok g ∧
      g.offer = o ∧ g.record.tieRule = none := by
  have hd := selectWith_chosen_of_only hn hsub (List.mem_filterMap.2 ⟨o, ho, hc⟩) he hother
  obtain ⟨s, hs, hname, htie⟩ := Offer.selectFeasible_of_chosen hd
  obtain ⟨g, hg, hgo⟩ := Offer.generate_of_selectFeasible hs
  obtain ⟨hsm, _, c', hc', hn', _⟩ := Offer.selectFeasible_ok hs
  obtain ⟨s', hs', _, _, _, htie', _⟩ := Offer.generate_ok hg
  rw [hs] at hs'
  cases hs'
  have heq : s.offer = o :=
    Offer.eq_of_feasible_name (f := Offer.feasibleCandidate req b claims available name) hn hsm ho
      hc' hc (hn'.trans hname)
  exact ⟨g, hg, hgo.trans heq, by rw [htie', htie]⟩

end Evidentc.Realization
