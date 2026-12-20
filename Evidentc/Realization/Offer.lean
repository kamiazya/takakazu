import Evidentc.Backend.Count
import Evidentc.Realization.Plan
import Evidentc.Realization.Select

/-!
# Candidates of a selection, derived from realizations

`Evidentc.Realization.Select` reads a candidate (`Selection.Candidate`) as it is given: its
name, the subject its claims must be about, its values and its claims. This module builds
such a candidate from a realization, so that nothing the selection reads about the
realization is written by hand:

* `FitReason` and `FitDecision need r`: whether the realization `r` fits the need, with the
  proof either way. The fit is a `Prop` and is not computed: whoever offers the realization
  supplies the decision, and the kernel checks its proof;
* `Offer m need conv`: a realization of the model `m` for the need's interface, its lowering
  for the convention `conv` (`Lowering`, indexed by the realization), and its fit decision. An
  offer has no field for a name, a subject, a value or a claim id other than those of its
  realization;
* `Offer.plan?`, the plan of an offer that fits; `Offer.program?`, the checked program of its
  lowering; `Offer.code?`, the function that `Plan.code?` generates for that plan, and none
  for an offer that does not fit;
* `Offer.values`: the bound of the error, read from the realization's accuracy (`errorBound`,
  the field that `Realization.realizes` proves), and the static counts
  (`Backend.Program.staticCost`) of the program that `Plan.code?` lowers, under the metrics
  `Metrics.maxError`, `Metrics.divisions`, `Metrics.selections`, `Metrics.loops` and
  `Metrics.operations`;
* `Offer.ownRequirement`: the requirement on the realization's claim about the generated code,
  the same value as `Plan.claimRequirement` (`Offer.ownRequirement_eq`);
* `Offer.toCandidate req b claims name o`: the candidate of an offer whose code is generated,
  and none otherwise. Its name is the realization's, its subject is computed from the printed
  text of the generated code exactly as `Plan.claimRequirement` computes it, its values are
  `Offer.values`, and its own requirement (`Selection.Candidate.own`) is the plan's
  requirement on the realization's claim (`Offer.toCandidate_spec`);
* `Offer.check`, `Plan.check` on the plan of an offer that fits, and none for one that does
  not;
* `Offer.select`: `selectWith` on the derived candidates, and the offer whose candidate is
  chosen, not its name; any other decision as it is (`Offer.select_of_chosen`,
  `Offer.select_error`). The chosen offer's plan passes `Plan.check` exactly when its site is
  available and the claims meet the further requirements of the request: the claims that the
  selection read already meet the plan's requirement on the realization's claim
  (`Offer.select_ok`).

**What a claim id does not give.** The own requirement of a derived candidate states the
claim id of the realization, and a subject: the site with the printed text of the
candidate's own code. A claim with that id about another candidate's code is therefore not
read for it, also when the two realizations state one id: when every claim at hand with the
id is about another text, the candidate is excluded and never chosen
(`Offer.excluded_of_no_claim_about_code`, `Offer.foreign_claim_unused`). A candidate chosen
from derived candidates has a claim at hand with its realization's id, about its own code,
over the bounds of the use, at the level asked and without an assumption
(`Offer.chosen_supported`).

**What is a theorem, and what is evaluated.** The theorems are about the terms
`code.print` and `Program.staticCost`, for every offer. That two given realizations print
different texts, which values a given offer has, and what `selectWith` decides on given
derived candidates depend on the printer and on the sort by name, which the kernel does not
evaluate here; those results are pinned by `#guard` in `Evidentc.Realization.OfferExamples`,
and are not kernel-checked facts.

What this does not establish: that the claim id means the same guarantee to the issuer as to
the realization, that the issuer examined the text, and that the fit decision was given by
whoever wrote the realization; these are the trust boundary of `Plan.check` as well. The
static counts are those of the program before any rewrite: they count the same checked
program that `Plan.code?` lowers, not the printed text, and a count is not a time. Offers are
for `u32` lowerings only. Selection is still by `selectWith` on an explicit list; no target
capability, environment or tie rule is added here. The further requirements of the request
and the availability of the site are not examined by the selection: `Offer.select_ok` reduces
`Plan.check` of the chosen offer to them, and does not show that they hold. The profile `p` given
to `Offer.select` is the caller's and is not derived from the request's further requirements:
a requirement of `p` that states no subject is asked about each candidate's own subject, so `p`
and `req.further` are not the same requirements even when written alike. A decision
`tieBroken` gives no offer from `Offer.select`: `Offer.select_ok` rests on the decision
`chosen`, and the offer a tie rule picks is left to a later step with its own theorem. A hand-written `Candidate` with an empty `own`
can still be chosen on a claim about another realization; only derived candidates carry their
own requirement.

**Open point.** `selectWith` records, for an excluded candidate, the reasons of the first
step that excludes it, in the order ambiguity, hard constraints, assurance. A derived
candidate that is outside a hard constraint and whose own requirement is unmet is recorded
with the hard constraint only. Whether the record should list the reasons of every step is
not decided here, and `Evidentc.Realization.Select` is unchanged in that respect.

The library builds this module by its globs. `Evidentc.lean` does not import it.
-/

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric)
open Selection (Candidate)

/-- The part of the fit that fails. -/
inductive FitReason where
  | domain
  | accuracy
  | site
  deriving DecidableEq, Repr

variable {α : Type} {m : α → Nat}

/-- Whether the realization `r` fits the need, with the proof either way. The fit is not
decidable in general, so whoever offers the realization supplies the decision. -/
inductive FitDecision (need : Need Site α) (r : Realization Site m need.interface) : Type where
  | fits (h : Fit need r)
  | unfit (why : FitReason) (h : ¬ Fit need r)

/-- **An offer**: a realization of the model `m` for the need's interface, its lowering for the
convention `conv`, and whether it fits the need. Its name, its claim id and its accuracy are
those of the realization, and its values and its subject are computed. -/
structure Offer (m : α → Nat) (need : Need Site α) (conv : Convention need.interface) where
  /-- The realization offered. -/
  chosen : Realization Site m need.interface
  /-- Its lowering, for this realization only. -/
  lowering : Lowering conv chosen
  /-- Whether it fits the need, with the proof. -/
  fit : FitDecision need chosen

namespace Metrics

/-- The bound of the error that the realization's accuracy states. Lower is better. -/
def maxError : Metric := { name := "maxError", lowerIsBetter := true }

/-- The static count of division and remainder operations (`StaticCost.divisions`). -/
def divisions : Metric := { name := "divisions", lowerIsBetter := true }

/-- The static count of selections (`StaticCost.selections`). -/
def selections : Metric := { name := "selections", lowerIsBetter := true }

/-- The static count of loops (`StaticCost.loops`). -/
def loops : Metric := { name := "loops", lowerIsBetter := true }

/-- The static count of operations (`StaticCost.operations`). -/
def operations : Metric := { name := "operations", lowerIsBetter := true }

end Metrics

/-- The bound of the error that an accuracy states: `0` when exact, `t` when within `t`. -/
def errorBound : Accuracy → Nat
  | .exact => 0
  | .within t => t

/-- The bound is a bound of the error: where the accuracy holds, the value is within
`errorBound` of the model's. -/
theorem errorBound_holds {a : Accuracy} {mv v : Nat} (h : a.Holds mv v) :
    v ≤ mv + errorBound a ∧ mv ≤ v + errorBound a := by
  cases a with
  | exact =>
    simp only [Accuracy.Holds] at h
    simp only [errorBound]
    omega
  | within t => exact h

/-- The static counts of a program, as values of the metrics. -/
def costValues (c : Backend.StaticCost) : List (Metric × Nat) :=
  [(Metrics.divisions, c.divisions), (Metrics.selections, c.selections),
   (Metrics.loops, c.loops), (Metrics.operations, c.operations)]

variable {need : Need Site α} {conv : Convention need.interface}

/-- The plan of an offer that fits: its realization, with the proof of the fit. -/
def Offer.plan? (o : Offer m need conv) : Option (Plan m need) :=
  match o.fit with
  | .fits h => some ⟨o.chosen, h⟩
  | .unfit _ _ => none

/-- The checked program of the offer's lowering: the program that `Plan.code?` lowers. -/
def Offer.program? (o : Offer m need conv) : Except Refusal Ir.Program :=
  match o.lowering.model.toChecked with
  | .ok program => .ok program
  | .error msg => .error (.notLowerable msg)

/-- The function generated for an offer that fits, under the name `name`: that of
`Plan.code?` for its plan. None for an offer that does not fit: nothing is generated for it. -/
def Offer.code? (o : Offer m need conv) (name : String) : Option (Except Refusal Code) :=
  match o.fit with
  | .fits h => some (Plan.code? ⟨o.chosen, h⟩ o.lowering name)
  | .unfit _ _ => none

/-- The values of an offer: the bound of the error from the realization's accuracy, then the
static counts of its checked program, when the program is checked. -/
def Offer.values (o : Offer m need conv) : List (Metric × Nat) :=
  (Metrics.maxError, errorBound o.chosen.accuracy) ::
    match o.program? with
    | .ok program => costValues (Backend.Program.staticCost program)
    | .error _ => []

/-- The requirement on the realization's claim about the code `code`: the id of the
realization's claim, the level of the request, the subject computed from the site and the
printed text of `code`, and the bounds on the parameters of the lowered model. -/
def Offer.ownRequirement (req : Request) (b : Bounds need conv) (o : Offer m need conv)
    (code : Code) : Assurance.Requirement where
  claim := o.chosen.claim
  required := req.evidence.toStatus
  subject := some (subject o.chosen.site code.print)
  domain := some (o.lowering.range b.intervals)

/-- **The candidate of an offer**, when its code is generated under the name `name`; none
otherwise. The claims `claims` are those at hand, given to every candidate alike. -/
def Offer.toCandidate (req : Request) (b : Bounds need conv) (claims : List Assurance.Claim)
    (name : String) (o : Offer m need conv) : Option Candidate :=
  match o.code? name with
  | some (.ok code) =>
    some { name := o.chosen.name, subject := subject o.chosen.site code.print,
           values := o.values, claims, own := [o.ownRequirement req b code] }
  | _ => none

/-! ## The derived candidate -/

variable {req : Request} {b : Bounds need conv} {claims : List Assurance.Claim}
  {name : String}

/-- The own requirement of an offer is the requirement that its plan puts on the realization's
claim, for every proof of the fit. -/
theorem Offer.ownRequirement_eq (o : Offer m need conv) (h : Fit need o.chosen) (code : Code) :
    o.ownRequirement req b code = Plan.claimRequirement req ⟨o.chosen, h⟩ o.lowering b code :=
  rfl

/-- **What a derived candidate is.** A candidate is derived only from an offer that fits and
whose code `Plan.code?` generates for its plan; its name is the realization's, its subject is
the site with the printed text of that code, its values are `Offer.values`, its claims are
those given, and its one own requirement is the plan's requirement on the realization's claim
about that code. -/
theorem Offer.toCandidate_spec {o : Offer m need conv} {c : Candidate}
    (hc : o.toCandidate req b claims name = some c) :
    ∃ (h : Fit need o.chosen) (code : Code),
      o.fit = .fits h ∧ o.plan? = some ⟨o.chosen, h⟩ ∧
      Plan.code? ⟨o.chosen, h⟩ o.lowering name = .ok code ∧
      c.name = o.chosen.name ∧ c.subject = subject o.chosen.site code.print ∧
      c.values = o.values ∧ c.claims = claims ∧
      c.own = [Plan.claimRequirement req ⟨o.chosen, h⟩ o.lowering b code] := by
  obtain ⟨r, l, fit⟩ := o
  cases fit with
  | unfit _ _ => simp [Offer.toCandidate, Offer.code?] at hc
  | fits h =>
    simp only [Offer.toCandidate, Offer.code?] at hc
    split at hc
    · next code hcode =>
      cases hc
      exact ⟨h, code, rfl, rfl, Option.some.inj hcode, rfl, rfl, rfl, rfl, rfl⟩
    · cases hc

/-- The own requirements of a derived candidate are exactly the plan's requirement on the
realization's claim about the generated code. -/
theorem Offer.toCandidate_own {o : Offer m need conv} {c : Candidate}
    (hc : o.toCandidate req b claims name = some c) :
    ∃ (h : Fit need o.chosen) (code : Code),
      Plan.code? ⟨o.chosen, h⟩ o.lowering name = .ok code ∧
      c.own = [Plan.claimRequirement req ⟨o.chosen, h⟩ o.lowering b code] := by
  obtain ⟨h, code, _, _, hcode, _, _, _, _, hown⟩ := Offer.toCandidate_spec hc
  exact ⟨h, code, hcode, hown⟩

/-- The subject of a derived candidate is the subject of the plan's requirement: the site with
the printed text of the generated code. -/
theorem Offer.toCandidate_subject {o : Offer m need conv} {c : Candidate}
    (hc : o.toCandidate req b claims name = some c) :
    ∃ (h : Fit need o.chosen) (code : Code),
      Plan.code? ⟨o.chosen, h⟩ o.lowering name = .ok code ∧
      some c.subject = (Plan.claimRequirement req ⟨o.chosen, h⟩ o.lowering b code).subject := by
  obtain ⟨h, code, _, _, hcode, _, hs, _, _, _⟩ := Offer.toCandidate_spec hc
  exact ⟨h, code, hcode, by rw [hs]; rfl⟩

/-- The values of an offer whose program is checked. -/
theorem Offer.values_of_program {o : Offer m need conv} {program : Ir.Program}
    (h : o.program? = .ok program) :
    o.values = (Metrics.maxError, errorBound o.chosen.accuracy) ::
      costValues (Backend.Program.staticCost program) := by
  unfold Offer.values
  rw [h]

/-- **The values of a derived candidate are computed.** The bound of the error is that of the
realization's accuracy, and the static counts are those of the checked program of its
lowering, from which the candidate's code is generated under the name asked. -/
theorem Offer.toCandidate_values {o : Offer m need conv} {c : Candidate}
    (hc : o.toCandidate req b claims name = some c) :
    ∃ (program : Ir.Program) (code : Code),
      o.program? = .ok program ∧
      c.values = (Metrics.maxError, errorBound o.chosen.accuracy) ::
        costValues (Backend.Program.staticCost program) ∧
      c.subject = subject o.chosen.site code.print ∧
      match code with
      | .rust f => program.toRust? name = .ok f
      | .wgsl f => program.toWgsl? name = .ok f := by
  obtain ⟨_, code, _, _, hcode, _, hs, hv, _, _⟩ := Offer.toCandidate_spec hc
  obtain ⟨program, hprog, hgen⟩ := Plan.code?_checked hcode
  have hp : o.program? = .ok program := by
    unfold Offer.program?
    rw [hprog]
  refine ⟨program, code, hp, hv.trans (Offer.values_of_program hp), hs, ?_⟩
  cases code <;> exact hgen

/-! ## A claim about another candidate's code -/

variable {p : Assurance.Profile} {q : Quality.Requirement}

/-- **A claim about another text does not count.** When no claim at hand with the
realization's claim id is about the derived candidate's own subject, the candidate has a
reason to exclude it, whatever the profile and the quality requirement. -/
theorem Offer.excluded_of_no_claim_about_code {o : Offer m need conv} {c : Candidate}
    (hc : o.toCandidate req b claims name = some c)
    (h : ∀ k ∈ claims, k.id = o.chosen.claim → k.subject ≠ some c.subject) :
    exclusions q (c.facts p) ≠ [] := by
  obtain ⟨hf, code, _, _, _, _, hs, _, hcl, hown⟩ := Offer.toCandidate_spec hc
  refine Candidate.excluded_of_no_own_claim_about
    (r := Plan.claimRequirement req ⟨o.chosen, hf⟩ o.lowering b code)
    (by rw [hown]; exact List.mem_singleton.2 rfl) (s := c.subject) (by rw [hs]; rfl) ?_
  rw [hcl]
  exact h

/-- **A claim about another offer's code does not serve.** Let the offer `o'` state the claim
id of `o`, possibly of another model or need, and let `code'` be any function whose subject
at the site of `o'` is not that of the candidate derived from `o`. When every claim at hand
with that id is about `code'`, the candidate derived from `o` is never chosen, and is not the
name that a tie rule chose, among any candidates it is one of. In particular a realization
that states the claim id of another one is not admitted on that one's claim. -/
theorem Offer.foreign_claim_unused {α' : Type} {m' : α' → Nat} {need' : Need Site α'}
    {conv' : Convention need'.interface} {o' : Offer m' need' conv'} {code' : Code}
    {o : Offer m need conv} {c : Candidate} {ks : List Candidate}
    (hc : o.toCandidate req b claims name = some c) (hk : c ∈ ks)
    (hclaim : o'.chosen.claim = o.chosen.claim)
    (hs : subject o'.chosen.site code'.print ≠ c.subject)
    (h : ∀ k ∈ claims, k.id = o'.chosen.claim →
      k.subject = some (subject o'.chosen.site code'.print)) :
    (∀ d, (selectWith p q ks).decision ≠ .chosen c.name d) ∧
      ∀ names, (selectWith p q ks).decision ≠ .tieBroken c.name names :=
  selectWith_excluded_not_chosen hk <|
    Offer.excluded_of_no_claim_about_code hc fun k hk' hid hsub =>
      hs (Option.some.inj ((h k hk' (hid.trans hclaim.symm)).symm.trans hsub))

/-- **The evidence of a candidate chosen from offers.** When `selectWith` chooses the name `n`
among the candidates derived from `offers`, an offer of the list fits, has that name, its code
is generated for its plan, and a claim at hand supports the plan's requirement on its
realization's claim about that code (the id, the site with the printed text, a range that
covers the bounds), at the level asked and without an assumption. -/
theorem Offer.chosen_supported {offers : List (Offer m need conv)} {n : String}
    {d : Option Metric}
    (hd : (selectWith p q (offers.filterMap (Offer.toCandidate req b claims name))).decision =
      .chosen n d) :
    ∃ o ∈ offers, ∃ (h : Fit need o.chosen) (code : Code),
      o.chosen.name = n ∧ Plan.code? ⟨o.chosen, h⟩ o.lowering name = .ok code ∧
      ∃ k ∈ claims, (Plan.claimRequirement req ⟨o.chosen, h⟩ o.lowering b code).Supports k ∧
        req.evidence.toStatus ≤ k.status ∧ k.carried = [] := by
  obtain ⟨c, hc, hn, _, _, hmet⟩ := selectWith_chosen_meets hd
  obtain ⟨o, ho, hoc⟩ := List.mem_filterMap.1 hc
  obtain ⟨h, code, _, _, hcode, hname, _, _, hcl, hown⟩ := Offer.toCandidate_spec hoc
  have hr : Plan.claimRequirement req ⟨o.chosen, h⟩ o.lowering b code ∈ c.profile p := by
    rw [Candidate.profile_eq]
    rw [hown]
    exact List.mem_append_left _ (List.mem_singleton.2 rfl)
  obtain ⟨⟨k, hk, hsup, ⟨hlevel, hcarried⟩, _⟩, _⟩ := Assurance.check_met_iff.1 hmet _ hr
  rw [hcl] at hk
  exact ⟨o, ho, h, code, hname.symm.trans hn, hcode, k, hk, hsup, hlevel, hcarried⟩

/-! ## From the decision to the plan -/

/-- The check of the plan of an offer that fits (`Plan.check` on `Offer.plan?` and the offer's
lowering), and none for an offer that does not fit: it has no plan. -/
def Offer.check (req : Request) (claims : List Assurance.Claim) (available : List Site)
    (b : Bounds need conv) (name : String) (o : Offer m need conv) :
    Option (Except (List Refusal) Code) :=
  match o.fit with
  | .fits h => some (Plan.check req claims available ⟨o.chosen, h⟩ o.lowering b name)
  | .unfit _ _ => none

/-- **The offer that the selection chooses.** `selectWith` decides on the candidates derived
from `offers`, with the claims `claims`; when it chooses the name `n`, the result is the offer
whose derived candidate has that name, and otherwise it is the decision as it is. The names of
the candidates are distinct whenever a name is chosen (`selectWith_duplicateNames_iff`), so the
name says which offer is meant (`Offer.select_ok`); the `none` case of the lookup does not
occur (`Offer.select_of_chosen`). A decision `tieBroken` is returned as it is, so that every offer returned is one that
`Offer.select_ok` covers. -/
def Offer.select (req : Request) (b : Bounds need conv) (claims : List Assurance.Claim)
    (name : String) (p : Assurance.Profile) (q : Quality.Requirement)
    (offers : List (Offer m need conv)) : Except Selection.Decision (Offer m need conv) :=
  match (selectWith p q (offers.filterMap (Offer.toCandidate req b claims name))).decision with
  | .chosen n d =>
    match offers.find? fun o => (o.toCandidate req b claims name).any (·.name == n) with
    | some o => .ok o
    | none => .error (.chosen n d)
  | d => .error d

/-- **A chosen offer passes `Plan.check` exactly when what the selection does not examine
holds.** When `Offer.select` gives the offer `o`: `o` is one of `offers`; its derived candidate
is the one whose name `selectWith` chose; `o` fits, its code is generated for its plan, and the
claims satisfy the plan's requirement on its realization's claim about that code
(`Plan.claimRequirement`, the first of `Plan.requirements`). So, for every list of available
sites, the plan passes the check with that code exactly when its site is available and the
claims satisfy every further requirement of the request, and `Offer.check` gives that result. -/
theorem Offer.select_ok {offers : List (Offer m need conv)} {o : Offer m need conv}
    (h : Offer.select req b claims name p q offers = .ok o) :
    o ∈ offers ∧
      ∃ (c : Candidate) (d : Option Metric), o.toCandidate req b claims name = some c ∧
        (selectWith p q (offers.filterMap (Offer.toCandidate req b claims name))).decision =
          .chosen c.name d ∧
        ∃ (hf : Fit need o.chosen) (code : Code),
          o.fit = .fits hf ∧ o.plan? = some ⟨o.chosen, hf⟩ ∧
          Plan.code? ⟨o.chosen, hf⟩ o.lowering name = .ok code ∧
          (Plan.claimRequirement req ⟨o.chosen, hf⟩ o.lowering b code).Satisfied claims ∧
          ∀ available : List Site,
            (Plan.check req claims available ⟨o.chosen, hf⟩ o.lowering b name = .ok code ↔
              o.chosen.site ∈ available ∧ ∀ f ∈ req.further, f.requirement.Satisfied claims) ∧
            o.check req claims available b name =
              some (Plan.check req claims available ⟨o.chosen, hf⟩ o.lowering b name) := by
  unfold Offer.select at h
  split at h
  · next n d hd =>
    split at h
    · next o' hfind =>
      cases h
      have ho := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      cases hc : o.toCandidate req b claims name with
      | none => simp [hc] at hpred
      | some c =>
        simp only [hc, Option.any_some, beq_iff_eq] at hpred
        have hcm : c ∈ offers.filterMap (Offer.toCandidate req b claims name) :=
          List.mem_filterMap.2 ⟨o, ho, hc⟩
        have hnd : ((offers.filterMap (Offer.toCandidate req b claims name)).map
            (·.name)).Nodup := Classical.byContradiction fun hn =>
          Selection.Decision.noConfusion
            ((selectWith_duplicateNames_iff.2 ⟨hn, rfl⟩).symm.trans hd)
        obtain ⟨c0, hc0, hn0, _, _, hmet⟩ := selectWith_chosen_meets hd
        obtain rfl := eq_of_map_nodup hnd hc0 hcm (hn0.trans hpred.symm)
        obtain ⟨hf, code, hfit, hplan, hcode, _, _, _, hcl, hown⟩ := Offer.toCandidate_spec hc
        have hr : Plan.claimRequirement req ⟨o.chosen, hf⟩ o.lowering b code ∈ c0.profile p := by
          rw [Candidate.profile_eq]
          rw [hown]
          exact List.mem_append_left _ (List.mem_singleton.2 rfl)
        have hsat := Assurance.check_met_iff.1 hmet _ hr
        rw [hcl] at hsat
        refine ⟨ho, c0, d, rfl, hn0 ▸ hd, hf, code, hfit, hplan, hcode, hsat,
          fun available => ⟨?_, by unfold Offer.check; rw [hfit]⟩⟩
        rw [Plan.check_ok_iff]
        constructor
        · rintro ⟨_, hs, hm⟩
          exact ⟨hs, fun f hfu => Assurance.check_met_iff.1 hm _
            (List.mem_cons_of_mem _ (List.mem_map_of_mem hfu))⟩
        · rintro ⟨hs, hfur⟩
          refine ⟨hcode, hs, Assurance.check_met_iff.2 fun r hr' => ?_⟩
          rcases List.mem_cons.1 hr' with rfl | hr'
          · exact hsat
          · obtain ⟨f, hfu, rfl⟩ := List.mem_map.1 hr'
            exact hfur f hfu
    · cases h
  · cases h

/-- **A chosen name always gives its offer.** When `selectWith` chooses the name `n` among the
candidates derived from `offers`, `Offer.select` gives an offer, and its realization has that
name. -/
theorem Offer.select_of_chosen {offers : List (Offer m need conv)} {n : String}
    {d : Option Metric}
    (hd : (selectWith p q (offers.filterMap (Offer.toCandidate req b claims name))).decision =
      .chosen n d) :
    ∃ o, Offer.select req b claims name p q offers = .ok o ∧ o.chosen.name = n := by
  obtain ⟨c, hc, hn, _⟩ := selectWith_chosen_mem hd
  obtain ⟨o, ho, hoc⟩ := List.mem_filterMap.1 hc
  have hpred : (o.toCandidate req b claims name).any (·.name == n) = true := by
    simp [hoc, hn]
  unfold Offer.select
  rw [hd]
  simp only
  cases hfind : offers.find? (fun o => (o.toCandidate req b claims name).any (·.name == n)) with
  | none => exact absurd hpred (by simpa using List.find?_eq_none.1 hfind o ho)
  | some o' =>
    refine ⟨o', rfl, ?_⟩
    have hpred' := List.find?_some hfind
    cases hc' : o'.toCandidate req b claims name with
    | none => simp [hc'] at hpred'
    | some c' =>
      simp only [hc', Option.any_some, beq_iff_eq] at hpred'
      obtain ⟨_, _, _, _, _, hname, _⟩ := Offer.toCandidate_spec hc'
      exact hname.symm.trans hpred'

/-- **Otherwise the decision, as it is.** `Offer.select` gives a decision only when that is the
decision of `selectWith` on the derived candidates, and it is not `chosen`. -/
theorem Offer.select_error {offers : List (Offer m need conv)} {e : Selection.Decision}
    (h : Offer.select req b claims name p q offers = .error e) :
    (selectWith p q (offers.filterMap (Offer.toCandidate req b claims name))).decision = e ∧
      ∀ n d, e ≠ .chosen n d := by
  cases hd : (selectWith p q (offers.filterMap (Offer.toCandidate req b claims name))).decision
  all_goals first
    | (obtain ⟨o, ho, _⟩ := Offer.select_of_chosen hd; rw [ho] at h; cases h)
    | (unfold Offer.select at h; rw [hd] at h; cases h
       exact ⟨rfl, fun _ _ => Selection.Decision.noConfusion⟩)

/-- **The evidence of a candidate chosen from offers, with allowed assumptions.** As
`Offer.chosen_supported`, for `selectWithAllowing` under any allowing profile `ap`: the
requirement on the realization's claim about the generated code is the candidate's own
requirement, which allows no assumption, so a claim at hand supports it at the level asked and
without an assumption, whatever `ap` allows. -/
theorem Offer.chosen_supported_allowing {ap : Assurance.AllowingProfile}
    {offers : List (Offer m need conv)} {n : String} {d : Option Metric}
    (hd : (selectWithAllowing ap q
      (offers.filterMap (Offer.toCandidate req b claims name))).record.decision = .chosen n d) :
    ∃ o ∈ offers, ∃ (h : Fit need o.chosen) (code : Code),
      o.chosen.name = n ∧ Plan.code? ⟨o.chosen, h⟩ o.lowering name = .ok code ∧
      ∃ k ∈ claims, (Plan.claimRequirement req ⟨o.chosen, h⟩ o.lowering b code).Supports k ∧
        req.evidence.toStatus ≤ k.status ∧ k.carried = [] := by
  obtain ⟨c, hc, hn, he⟩ := selectRecordAllowing_chosen_mem hd
  obtain ⟨o, ho, hoc⟩ := List.mem_filterMap.1 hc
  obtain ⟨h, code, _, _, hcode, hname, _, _, hcl, hown⟩ := Offer.toCandidate_spec hoc
  obtain ⟨⟨k, hk, hsup, ⟨hlevel, hcarried⟩, _⟩, _⟩ :=
    Candidate.own_satisfied_of_factsAllowing_met (meets_of_exclusions_nil he).2.2 _
      (by rw [hown]; exact List.mem_singleton.2 rfl)
  rw [hcl] at hk
  exact ⟨o, ho, h, code, hname.symm.trans hn, hcode, k, hk, hsup, hlevel, hcarried⟩

end Evidentc.Realization
