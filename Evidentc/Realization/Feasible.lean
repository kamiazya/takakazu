import Evidentc.Realization.Collect

/-!
# A selection among the offers whose plan passes the check

`Offer.selectFeasible input c` chooses among `c.offers`, the offers that `Offer.collect` returned
from those of `input` (one for each `CandidateId`): `c : Collected input.offers` holds the proof
that `collect` returned them, so no other list is selected from (`Collected.of`). It first
checks the input, and refuses with a reason (`Offer.RefusalReason`):

* a non-empty profile refuses (`profileUnsupported`);
* a further requirement of the request with the claim id of the code link refuses
  (`reservedClaim`, naming the id, `selectFeasible_reserved`): that id is kept for the code link,
  so that no one claim answers both the code link and another requirement;
* an objective of the quality requirement without a value for a feasible offer refuses
  (`missingObjective`, `selectFeasible_missingObjective`), also when that offer is the only
  feasible one, where `selectWith` would choose it without consulting the objective.

The record of a refusal by one of these checks is `unrunRecord`: no selection was run, and
nothing is chosen (`Internal.Offer.selectFeasible_error`). Then, offer by offer, in this order:

0. an offer with an entry whose claim id is that of the code link is dropped
   (`reservedClaim`), before its site is looked at, so that the drop names it; such an offer is
   never selected (`Internal.Offer.selectFeasible_checks`), and the others proceed;
1. an offer whose site is not among the available ones is dropped (`siteUnavailable`);
2. an offer without exactly one fitting entry is dropped: with none, as `fitUnknown` when an
   entry's fit is unknown, otherwise as `unfit` with the reason of the first entry that does not
   fit, or as `noFit` when it has no entry; with several, as `ambiguous` (Q-i8);
3. an offer whose fitting entry has no proof is dropped (`noProof`), whatever level the request
   asks: the result of this module is code, and code is output only through `Plan.check`, which
   needs a plan, and so a proof;
4. an offer whose function is not generated is dropped (`notGenerated`);
5. **an offer whose claims do not meet what is asked of it is dropped** (`unmetAssurance`, with
   the failing requirements of the verdict): `Assurance.check claims (o.asks e req b code ++
   further)`, which is the code link (`Offer.linkRequirement`), the requirement on the entry's
   claim, and every further requirement of the request, as written;
6. the offers left are the feasible ones. Their candidates, which are those that
   `Offer.toCandidate` forms (`FeasibleOffer.toCandidate_eq`), keyed by `CandidateId`, are
   compared by `selectWith` with `CandidateId.order`, the quality requirement of
   the input and the empty profile; a tie is broken only under the rule `leastName`;
7. `Offer.selectFeasible` returns the feasible offer whose candidate was chosen, with its fitting
   entry, its proof, its code and its plan, the record of the selection, the offers dropped and
   why, and the tie rule applied, if any (`Internal.Offer.Selected`).

**The caller's profile is not applied** (Q-p). `GenerationInput.profile` has no default, and a
non-empty one refuses the selection, until the shared policy decides where a profile goes; the
record is then `unrunRecord`, which considers nothing. The further
requirements of the request are not a substitute: a requirement of a profile without a subject
is asked of each candidate's own subject, while a further requirement is read as written. What is
checked of the evidence is what the offer asks (step 5).

**Where the asks are checked, and why `own` is not used.** The requirements of an offer are
checked in step 5, offer by offer, before the selection, and not by the selection's assurance
step. The selection takes the empty profile, so its assurance step admits every feasible
candidate, and the record lists no exclusion for evidence: an offer dropped for its evidence is
in the dropped list, with the verdict's failing requirements. This leaves the selection's
candidates without requirements of their own (`own`, a separate change that is held), and leaves
the caller's profile unapplied until the shared policy decides it (Q-p). The selection
never makes anything proven: the offer chosen passes `Plan.check` with its code
(`Internal.Offer.selectFeasible_ok`), and the code link is met.

**What is proved.** `Internal.Offer.selectFeasible_ok`: the offer returned is an offer of the
input, feasible, its candidate is the one chosen or the one the tie rule chose, its site is
available, its one fitting entry has the proof, its plan passes `Plan.check` with its code and
the claims, and the code link, the entry's claim and every further requirement are met.
`Internal.Offer.selectFeasible_checks`: the checks above passed, and no entry of the offer chosen
has the claim id of the code link. `Internal.Offer.selectFeasible_error`: a refusal is a failed
check, whose record is `unrunRecord`, or a decision that chooses no candidate; in both, the
record chooses nothing. `Internal.Offer.selectFeasible_refuse`: under the rule `refuse` no tie
is broken. `selectFeasible_tieBroken`: a broken tie is broken by the least key, among feasible
candidates. `selectFeasible_reservedEntry`: an offer with an entry with the claim id of the code
link is dropped with its `CandidateId`, and is never chosen.
`Internal.Offer.selectFeasible_further`: when a further requirement does not hold, no offer is
returned. `Internal.Offer.selectFeasible_of_chosen`, `selectFeasible_of_tieBroken`: when the
record chooses a key, or the rule `leastName` breaks a tie by it, the offer with that key is
returned. `Internal.Offer.selectFeasible_perm`: the collected offers have distinct keys
(`Internal.Offer.collect_ok_nodup`), and the result is the same for every order of them, a
refusal included (the dropped offers are sorted by key); a choice is kept with the same record
and offer. `feasible_iff_check`: an offer with one fitting entry and its proof, and no entry
with the claim id of the code link, is feasible exactly when its plan passes `Plan.check` and the
code link is met, at an available site. `dropReason?_fitUnknown`: an offer whose entries do not
fit and one of which is unknown is dropped as `fitUnknown`: an unknown fit is neither a fit nor a
refutation.

**Open.** Selecting an offer with tested evidence only, without code, is out of scope: it
touches the held questions on what `proven` requires and which assumptions are allowed.
-/

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (TieRule)

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- What is given to the generator: the request, the input range of the use, the claims at hand,
the available sites, the name of the function, the quality requirement, the caller's assurance
profile and the offers. The selection takes the offers through `Collected`, which only
`Offer.collect` produces. The profile is not applied (Q-p): a non-empty one refuses. -/
structure GenerationInput (m : α → Nat) (need : Need Site α) (conv : Convention need.interface)
    where
  request : Request
  range : RangeForm need conv
  claims : List Assurance.Claim
  available : List Site
  name : String
  quality : Quality.Requirement
  /-- The caller's assurance profile. It has no default: a caller states it. -/
  profile : Assurance.Profile
  offers : List (Offer m need conv)

/-- **Offers as `Offer.collect` returned them** from the offers `raw`: the list, with the proof
that `collect` returned it. Without that proof no value is formed, so a selection takes only
collected offers (one for each `CandidateId`). -/
structure Collected (raw : List (Offer m need conv)) where
  offers : List (Offer m need conv)
  collected : Offer.collect raw = .ok offers

/-- **Collect the offers `raw`**: their collisions, or the collected offers. -/
def Collected.of (raw : List (Offer m need conv)) : Except (List Collision) (Collected raw) :=
  match h : Offer.collect raw with
  | .ok os => .ok ⟨os, h⟩
  | .error cs => .error cs

/-- The input with the offers `os`. -/
def GenerationInput.withOffers (input : GenerationInput m need conv)
    (os : List (Offer m need conv)) : GenerationInput m need conv :=
  { input with offers := os }

/-- Why an offer is dropped before the selection. -/
inductive DropReason where
  /-- An entry of the offer has the claim id `id` of the code link, kept for the code link. -/
  | reservedClaim (id : String)
  | unfit (why : FitReason)
  | fitUnknown (why : FitReason)
  | noFit
  | ambiguous (n : Nat)
  | siteUnavailable (s : Site)
  | noProof
  | notGenerated (r : Refusal)
  | unmetAssurance (failing : List Assurance.Requirement)

/-- A feasible offer: its one fitting entry, the proof of the entry's contract, and its code. -/
structure FeasibleOffer (m : α → Nat) (need : Need Site α) (conv : Convention need.interface)
    where
  offer : Offer m need conv
  entry : offer.Fitting
  proof : entry.1.contract.Holds offer.impl.impl
  code : Code

/-- The entry of a feasible offer, as an entry of the offer. -/
def FeasibleOffer.member (f : FeasibleOffer m need conv) : Internal.Offer.Member f.offer :=
  ⟨f.entry.1, f.entry.2.1⟩

/-- The fit of the entry of a feasible offer. -/
theorem Internal.FeasibleOffer.fit (f : FeasibleOffer m need conv) :
    Fit need f.entry.1.contract f.offer.site := by
  obtain ⟨h, _⟩ := f.entry.2.2
  exact h

/-- **The plan of a feasible offer**: its implementation with the entry's contract and proof, at
its site, with the entry's claim id. -/
def FeasibleOffer.plan (f : FeasibleOffer m need conv) : Plan m need :=
  Internal.Offer.planOf f.offer f.member (Internal.FeasibleOffer.fit f) f.proof

/-- The candidate of a feasible offer, keyed by its `CandidateId`. -/
def Internal.FeasibleOffer.candidate (f : FeasibleOffer m need conv)
    (claims : List Assurance.Claim) : Selection.Candidate CandidateId :=
  { key := f.offer.candidateId, subject := subject f.offer.site f.code.print,
    values := Internal.Offer.values f.offer f.entry, claims }

/-- The drop of an offer without a fitting entry: `fitUnknown` when an entry is unknown,
otherwise `unfit` with the first reason, and `noFit` without an entry. -/
def Internal.Offer.fitDrop (o : Offer m need conv) : DropReason :=
  match o.entries.findSome? fun e => match e.fit with | .unknown why => some why | _ => none with
  | some why => .fitUnknown why
  | none =>
    match o.entries.findSome? fun e => match e.fit with | .unfit why _ => some why | _ => none with
    | some why => .unfit why
    | none => .noFit

/-- What is checked of the claims for an offer and its entry: the asks, then the further
requirements of the request. -/
def Offer.feasibleProfile (o : Offer m need conv) (e : Internal.Offer.Member o)
    (input : GenerationInput m need conv) (code : Code) : Assurance.Profile :=
  Internal.Offer.asks o e input.request input.range.bounds code ++
    input.request.further.map (·.requirement)

/-- Whether an entry of the offer has the claim id of the code link. -/
def Offer.reservedEntry (o : Offer m need conv) : Bool :=
  o.entries.any (·.claim == codeLinkClaim)

/-- **Whether an offer is feasible**, and why not. -/
def Offer.feasible? (input : GenerationInput m need conv) (o : Offer m need conv) :
    Except DropReason (FeasibleOffer m need conv) :=
  if o.reservedEntry then .error (.reservedClaim codeLinkClaim) else
  if input.available.contains o.site then
    match Internal.Offer.fitting o with
    | [] => .error (Internal.Offer.fitDrop o)
    | [e] =>
      match e.1.proof with
      | none => .error .noProof
      | some ⟨pf⟩ =>
        match Internal.Offer.code? o input.name with
        | .error r => .error (.notGenerated r)
        | .ok code =>
          match Assurance.check input.claims (o.feasibleProfile ⟨e.1, e.2.1⟩ input code) with
          | .met => .ok ⟨o, e, pf, code⟩
          | .unmet failing => .error (.unmetAssurance failing)
    | fs => .error (.ambiguous fs.length)
  else .error (.siteUnavailable o.site)

/-- The feasible offers of the input, in order. -/
def Offer.feasibleOffers (input : GenerationInput m need conv) : List (FeasibleOffer m need conv) :=
  input.offers.filterMap fun o => (o.feasible? input).toOption

/-- The offers dropped, with why. -/
def Internal.Offer.droppedRaw (input : GenerationInput m need conv) :
    List (CandidateId × DropReason) :=
  input.offers.filterMap fun o =>
    match o.feasible? input with
    | .error r => some (o.candidateId, r)
    | .ok _ => none

/-- A list of drops in the order of their keys (`CandidateId.order`). -/
def Internal.sortDrops (l : List (CandidateId × DropReason)) : List (CandidateId × DropReason) :=
  l.mergeSort fun a b => CandidateId.order.le a.1 b.1

/-- The offers dropped, with why, in the order of their keys, so that the order of the input does
not change it. -/
def Internal.Offer.dropped (input : GenerationInput m need conv) :
    List (CandidateId × DropReason) :=
  Internal.sortDrops (Internal.Offer.droppedRaw input)

/-- The candidates of the feasible offers. -/
def Offer.feasibleCandidates (input : GenerationInput m need conv) :
    List (Selection.Candidate CandidateId) :=
  (Offer.feasibleOffers input).map (Internal.FeasibleOffer.candidate · input.claims)

/-- The record of a selection that was not run: the profile given, nothing considered, and the
decision `refused`. -/
def unrunRecord (p : Assurance.Profile) : Selection.Record CandidateId :=
  { profile := some p, considered := [], excluded := [], comparison := [], decision := .refused }

/-- **The record of the selection among the feasible candidates**, under the empty profile. With
a non-empty profile the selection is not run (Q-p), and the record says so (`unrunRecord`). -/
def Offer.feasibleRecord (input : GenerationInput m need conv) : Selection.Record CandidateId :=
  match input.profile with
  | [] => selectWith CandidateId.order [] input.quality (Offer.feasibleCandidates input)
  | p => unrunRecord p

/-- The result of a selection among feasible offers. -/
structure Internal.Offer.Selected (m : α → Nat) (need : Need Site α)
    (conv : Convention need.interface) where
  chosen : FeasibleOffer m need conv
  record : Selection.Record CandidateId
  dropped : List (CandidateId × DropReason)
  tieRule : Option TieRule

/-- Why a selection chose nothing. -/
inductive Offer.RefusalReason where
  /-- The caller's profile is not empty: it is not applied until the shared policy decides
  where it goes (Q-p). -/
  | profileUnsupported
  /-- A further requirement of the request has the claim id `id` of the code link, which is
  kept for the code link only. -/
  | reservedClaim (id : String)
  /-- The objective `m` of the quality requirement has no value for a feasible offer. -/
  | missingObjective (m : Quality.Metric)
  /-- The record of the selection chose no candidate. -/
  | notChosen

/-- A selection that chose nothing: the record, the offers dropped, and why. -/
structure Internal.Offer.Refused where
  record : Selection.Record CandidateId
  dropped : List (CandidateId × DropReason)
  reason : Offer.RefusalReason

/-- The first feasible offer with the key `k`. -/
private def Offer.findFeasible (input : GenerationInput m need conv) (k : CandidateId) :
    Option (FeasibleOffer m need conv) :=
  (Offer.feasibleOffers input).find? (·.offer.candidateId == k)

/-- **The claim ids that are the code link's** among the further requirements of the request.
(An entry of an offer with that id drops the offer: `DropReason.reservedClaim`.) -/
def Offer.reservedClaims (input : GenerationInput m need conv) : List String :=
  (input.request.further.map (·.requirement.claim)).filter (· == codeLinkClaim)

/-- The feasible offer `f` has a value for the metric `mt`. -/
def FeasibleOffer.hasValue (f : FeasibleOffer m need conv) (mt : Quality.Metric) : Bool :=
  (Internal.Offer.values f.offer f.entry).any (·.1 == mt)

/-- The first objective of the quality requirement without a value for some feasible offer.

This check is stricter than `selectWith`: it looks at every objective, not only the ones the
comparison reaches; at every feasible offer, including the ones that a hard constraint would
remove; and also when there is one feasible offer, where `selectWith` compares nothing. -/
def Offer.missingObjective (input : GenerationInput m need conv) : Option Quality.Metric :=
  input.quality.objectives.find? fun mt => (Offer.feasibleOffers input).any fun f => !f.hasValue mt

/-- The selection by the record, without the checks of `Offer.selectFeasible`. -/
private def selectAmong (input : GenerationInput m need conv) :
    Except Internal.Offer.Refused (Internal.Offer.Selected m need conv) :=
  let r := Offer.feasibleRecord input
  match r.decision with
  | .chosen k _ =>
    match Offer.findFeasible input k with
    | some f => .ok ⟨f, r, Internal.Offer.dropped input, none⟩
    | none => .error ⟨r, Internal.Offer.dropped input, .notChosen⟩
  | .tieBroken k _ =>
    match Offer.findFeasible input k with
    | some f => .ok ⟨f, r, Internal.Offer.dropped input, some input.quality.tie⟩
    | none => .error ⟨r, Internal.Offer.dropped input, .notChosen⟩
  | _ => .error ⟨r, Internal.Offer.dropped input, .notChosen⟩

/-- The checks, then the selection, on an input whose offers are collected. A failed check
returns the record of a selection not run. -/
private def selectChecked (input : GenerationInput m need conv) :
    Except Internal.Offer.Refused (Internal.Offer.Selected m need conv) :=
  match input.profile, Offer.reservedClaims input, Offer.missingObjective input with
  | _ :: _, _, _ =>
    .error ⟨unrunRecord input.profile, Internal.Offer.dropped input, .profileUnsupported⟩
  | [], k :: _, _ =>
    .error ⟨unrunRecord input.profile, Internal.Offer.dropped input, .reservedClaim k⟩
  | [], [], some mt =>
    .error ⟨unrunRecord input.profile, Internal.Offer.dropped input, .missingObjective mt⟩
  | [], [], none => selectAmong input

/-- **The selection among the feasible collected offers.** A non-empty profile, a further
requirement with the claim id of the code link, or an objective without a value for a feasible
offer refuses; otherwise the record chooses. -/
def Offer.selectFeasible (input : GenerationInput m need conv) (c : Collected input.offers) :
    Except Internal.Offer.Refused (Internal.Offer.Selected m need conv) :=
  selectChecked (input.withOffers c.offers)

/-! ## Feasible offers -/

variable {input : GenerationInput m need conv}

/-- What holds of a feasible offer: its site is available, its one fitting entry is its entry,
with the proof, its code is the offer's function, and the claims meet the code link, the entry's
claim and every further requirement. -/
def FeasibleOffer.Valid (input : GenerationInput m need conv) (f : FeasibleOffer m need conv) :
    Prop :=
  f.offer.site ∈ input.available ∧ Internal.Offer.fitting f.offer = [f.entry] ∧
    f.entry.1.proof = some ⟨f.proof⟩ ∧
    Internal.Offer.code? f.offer input.name = .ok f.code ∧
    Assurance.check input.claims (f.offer.feasibleProfile f.member input f.code) = .met

/-- A feasible offer is that offer, and is valid. -/
theorem Internal.Offer.feasible?_ok {o : Offer m need conv} {f : FeasibleOffer m need conv}
    (h : o.feasible? input = .ok f) : f.offer = o ∧ f.Valid input := by
  unfold Offer.feasible? at h
  split at h
  · cases h
  · split at h
    · next hav =>
      split at h
      · cases h
      · next e he =>
        split at h
        · cases h
        · next pf hp =>
          split at h
          · cases h
          · next code hcode =>
            split at h
            · next hmet =>
              cases h
              exact ⟨rfl, List.contains_iff_mem.1 hav, he, hp, hcode, hmet⟩
            · cases h
      · cases h
    · cases h

/-- No entry has the claim id of the code link, exactly when `reservedEntry` is false. -/
private theorem Offer.reservedEntry_eq_false_iff {o : Offer m need conv} :
    o.reservedEntry = false ↔ ∀ e ∈ o.entries, e.claim ≠ codeLinkClaim := by
  simp [Offer.reservedEntry, List.any_eq_false]

/-- **An offer with an entry with the claim id of the code link is dropped** as `reservedClaim`,
before its site, its fit or its evidence is looked at. -/
private theorem Offer.feasible?_reserved {o : Offer m need conv}
    (h : ∃ e ∈ o.entries, e.claim = codeLinkClaim) :
    o.feasible? input = .error (.reservedClaim codeLinkClaim) := by
  have hr : o.reservedEntry = true := by
    obtain ⟨e, he, hc⟩ := h
    exact List.any_eq_true.2 ⟨e, he, by simp [hc]⟩
  unfold Offer.feasible?
  simp only [hr, ↓reduceIte]

/-- **No entry of a feasible offer has the claim id of the code link.** -/
private theorem Offer.feasible?_unreserved {o : Offer m need conv} {f : FeasibleOffer m need conv}
    (h : o.feasible? input = .ok f) : ∀ e ∈ o.entries, e.claim ≠ codeLinkClaim := by
  refine Offer.reservedEntry_eq_false_iff.1 ?_
  cases hr : o.reservedEntry with
  | false => rfl
  | true =>
    unfold Offer.feasible? at h
    simp only [hr, ↓reduceIte] at h
    cases h

theorem Internal.Offer.mem_feasibleOffers {f : FeasibleOffer m need conv} :
    f ∈ Offer.feasibleOffers input ↔ f.offer ∈ input.offers ∧ f.offer.feasible? input = .ok f := by
  simp only [Offer.feasibleOffers, List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, hf⟩
    cases hr : o.feasible? input with
    | error r => rw [hr] at hf; cases hf
    | ok f' =>
      rw [hr] at hf
      cases hf
      obtain ⟨rfl, -⟩ := Internal.Offer.feasible?_ok hr
      exact ⟨ho, hr⟩
  · rintro ⟨ho, hf⟩
    exact ⟨_, ho, by rw [hf]; rfl⟩

/-- **The candidate of a feasible offer is the one `Offer.toCandidate` forms** from its one
fitting entry and its function. -/
theorem FeasibleOffer.toCandidate_eq {f : FeasibleOffer m need conv} (h : f.Valid input)
    (claims : List Assurance.Claim) :
    f.offer.toCandidate input.name claims = .ok (Internal.FeasibleOffer.candidate f claims) := by
  obtain ⟨-, hfit, -, hcode, -⟩ := h
  unfold Offer.toCandidate
  rw [hfit]
  simp only [hcode]
  rfl

/-- **A valid offer's plan passes `Plan.check`** with its code, and the code link is met. -/
theorem FeasibleOffer.check_of_valid {f : FeasibleOffer m need conv} (h : f.Valid input) :
    Plan.check input.request input.claims input.available f.plan f.offer.lowering
        input.range.bounds input.name = .ok f.code ∧
      (f.offer.linkRequirement input.request input.range.bounds f.code).Satisfied input.claims ∧
      ∀ r ∈ input.request.further, r.requirement.Satisfied input.claims := by
  obtain ⟨hav, -, -, hcode, hmet⟩ := h
  have hall := Assurance.check_met_iff.1 hmet
  refine ⟨Plan.check_ok_iff.2 ⟨hcode, hav, Assurance.check_met_iff.2 fun r hr => hall r ?_⟩,
    hall _ (by simp [Offer.feasibleProfile, Internal.Offer.asks]),
    fun r hr => hall _ (by simp [Offer.feasibleProfile]; exact .inr ⟨r, hr, rfl⟩)⟩
  simp only [Plan.requirements, List.mem_cons] at hr
  rcases hr with rfl | hr
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact List.mem_append_right _ hr

/-- The fit of a fitting entry. -/
theorem Internal.Offer.Fitting.fit {o : Offer m need conv} (e : o.Fitting) :
    Fit need e.1.contract o.site := by
  obtain ⟨h, _⟩ := e.2.2
  exact h

/-- **An offer with one fitting entry and its proof, and no entry with the claim id of the code
link, is feasible exactly when** its site is available, its plan passes `Plan.check` with some
code, and the code link is met. -/
theorem Offer.feasible_iff_check {o : Offer m need conv} {e : o.Fitting}
    {pf : e.1.contract.Holds o.impl.impl} (he : Internal.Offer.fitting o = [e])
    (hp : e.1.proof = some ⟨pf⟩)
    (hres : ∀ e ∈ o.entries, e.claim ≠ codeLinkClaim) :
    (∃ f, o.feasible? input = .ok f) ↔
      ∃ code, Plan.check input.request input.claims input.available
          (Internal.Offer.planOf o ⟨e.1, e.2.1⟩ (Internal.Offer.Fitting.fit e) pf) o.lowering
            input.range.bounds input.name = .ok code ∧
        (o.linkRequirement input.request input.range.bounds code).Satisfied input.claims := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨rfl, hv⟩ := Internal.Offer.feasible?_ok hf
    have hc := FeasibleOffer.check_of_valid hv
    have hent : f.entry = e := by
      have := hv.2.1; rw [he] at this; exact (List.cons.inj this).1.symm
    subst hent
    exact ⟨f.code, hc.1, hc.2.1⟩
  · rintro ⟨code, hck, hlink⟩
    obtain ⟨hcode, hav, hmet⟩ := Plan.check_ok_iff.1 hck
    have hall := Assurance.check_met_iff.1 hmet
    have hmet' :
        Assurance.check input.claims (o.feasibleProfile ⟨e.1, e.2.1⟩ input code) = .met := by
      refine Assurance.check_met_iff.2 fun r hr => ?_
      simp only [Offer.feasibleProfile, Internal.Offer.asks, List.cons_append, List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · exact hlink
      · exact hall _ (List.mem_cons_self ..)
      · exact hall _ (List.mem_cons_of_mem _ hr)
    refine ⟨⟨o, e, pf, code⟩, ?_⟩
    have hav' : input.available.contains o.site = true :=
      List.contains_iff_mem.2 (show o.site ∈ input.available from hav)
    unfold Offer.feasible?
    simp only [Offer.reservedEntry_eq_false_iff.2 hres, hav', Bool.false_eq_true, ↓reduceIte]
    split
    · next h0 => rw [he] at h0; cases h0
    · next e' he' =>
      rw [he] at he'
      obtain rfl := (List.cons.inj he').1
      split
      · next hn => rw [hp] at hn; cases hn
      · next pf' hp' =>
        have hcode' : Internal.Offer.code? o input.name = .ok code := hcode
        split
        · next r hr => rw [hcode'] at hr; cases hr
        · next code' hc' =>
          rw [hcode'] at hc'
          cases hc'
          split
          · rfl
          · next fl hfl => rw [hmet'] at hfl; cases hfl
    · next fs h1 h2 => exact absurd he (h2 e)

/-- **An unknown fit is dropped with its own reason**: at an available site, an offer none of
whose entries fits, none of whose entries has the claim id of the code link, and one of whose
entries is unknown is dropped as `fitUnknown`, neither as a fit nor as `unfit`. Conversely,
`fitUnknown` is given only when no entry fits, none is reserved, and one is unknown. -/
theorem Offer.dropReason?_fitUnknown {o : Offer m need conv} :
    (∃ why, o.feasible? input = .error (.fitUnknown why)) ↔
      (∀ e ∈ o.entries, e.claim ≠ codeLinkClaim) ∧ o.site ∈ input.available ∧
        (∀ e ∈ o.entries, ∀ h, e.fit ≠ .fits h) ∧
        ∃ e ∈ o.entries, ∃ why, e.fit = .unknown why := by
  have hnil : Internal.Offer.fitting o = [] ↔ ∀ e ∈ o.entries, ∀ h, e.fit ≠ .fits h := by
    constructor
    · intro h0 e he hf hfe
      obtain ⟨x, hx, -⟩ := Internal.Offer.mem_fitting.2 ⟨he, hf, hfe⟩
      rw [h0] at hx; cases hx
    · intro hn
      cases h0 : Internal.Offer.fitting o with
      | nil => rfl
      | cons x _ =>
        have := Internal.Offer.mem_fitting.1 ⟨x, h0 ▸ List.mem_cons_self .., rfl⟩
        obtain ⟨hx, hf, hfe⟩ := this
        exact absurd hfe (hn _ hx hf)
  let pick := fun (e : Entry m need o.impl o.site) =>
    match e.fit with | .unknown why => some why | _ => none
  have hpick : ∀ e why, pick e = some why ↔ e.fit = .unknown why := by
    intro e why
    simp only [pick]
    split <;> simp_all
  constructor
  · rintro ⟨why, h⟩
    unfold Offer.feasible? at h
    split at h
    · cases h
    · next hres =>
        split at h
        · next hav =>
          split at h
          · next h0 =>
            refine ⟨Offer.reservedEntry_eq_false_iff.1 (by simpa using hres),
          List.contains_iff_mem.1 hav, hnil.1 h0, ?_⟩
            unfold Internal.Offer.fitDrop at h
            split at h
            · next w hw =>
              obtain ⟨e, he, hs⟩ := List.exists_of_findSome?_eq_some hw
              exact ⟨e, he, w, (hpick e w).1 hs⟩
            · split at h <;> cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · cases h
          · cases h
        · cases h
  · rintro ⟨hres, hav, hn, e, he, why, hwhy⟩
    have h0 := hnil.2 hn
    have hs : o.entries.findSome? pick ≠ none := by
      intro hnone
      have := List.findSome?_eq_none_iff.1 hnone e he
      rw [(hpick e why).2 hwhy] at this
      cases this
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hs
    refine ⟨w, ?_⟩
    unfold Offer.feasible?
    simp only [Offer.reservedEntry_eq_false_iff.2 hres, List.contains_iff_mem.2 hav,
      Bool.false_eq_true, ↓reduceIte]
    split
    · unfold Internal.Offer.fitDrop
      split
      · next w' hw' => rw [hw'] at hw; cases hw; rfl
      · next hn' => exact absurd hw (by rw [hn']; simp)
    · next e' he' => rw [h0] at he'; cases he'
    · next fs h1 _ => exact absurd h0 h1

/-! ## The selection -/

/-- Two elements of a list with no repeated image under `f` and one image are equal. -/
private theorem eq_of_nodup_map {β γ : Type} {f : β → γ} :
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
      · exact eq_of_nodup_map hn.2 hxl hyl he


private theorem Offer.findFeasible_some {k : CandidateId} {f : FeasibleOffer m need conv}
    (h : Offer.findFeasible input k = some f) :
    f ∈ Offer.feasibleOffers input ∧ f.offer.candidateId = k := by
  unfold Offer.findFeasible at h
  have hk := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using hk⟩

/-- A key of a feasible candidate is that of a feasible offer, which `findFeasible` finds. -/
private theorem Offer.findFeasible_isSome {k : CandidateId}
    (h : ∃ c ∈ Offer.feasibleCandidates input, c.key = k) :
    ∃ f, Offer.findFeasible input k = some f := by
  obtain ⟨c, hc, hk⟩ := h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc
  cases hfind : Offer.findFeasible input k with
  | some f' => exact ⟨f', rfl⟩
  | none =>
    have := List.find?_eq_none.1 hfind f hf
    simp [Internal.FeasibleOffer.candidate] at hk
    exact absurd (beq_iff_eq.2 hk) this

/-- With the empty profile, the record is the selection among the feasible candidates. -/
theorem Internal.Offer.feasibleRecord_eq (hp : input.profile = []) :
    Offer.feasibleRecord input =
      selectWith CandidateId.order [] input.quality (Offer.feasibleCandidates input) := by
  unfold Offer.feasibleRecord
  rw [hp]

/-- **With a non-empty profile, no selection is run**: the record considers nothing and its
decision is `refused` (Q-p). -/
private theorem Offer.feasibleRecord_profile (hp : input.profile ≠ []) :
    Offer.feasibleRecord input = unrunRecord input.profile := by
  unfold Offer.feasibleRecord
  cases h : input.profile with
  | nil => exact absurd h hp
  | cons _ _ => rfl

/-- A record whose decision is not `refused` was a selection, under the empty profile. -/
private theorem record_select {d : Selection.Decision CandidateId}
    (hd : (Offer.feasibleRecord input).decision = d) (hne : d ≠ .refused) :
    input.profile = [] ∧
      (selectWith CandidateId.order [] input.quality (Offer.feasibleCandidates input)).decision
        = d := by
  by_cases hp : input.profile = []
  · rw [Internal.Offer.feasibleRecord_eq hp] at hd
    exact ⟨hp, hd⟩
  · rw [Offer.feasibleRecord_profile hp] at hd
    exact absurd hd.symm hne

/-- Inputs that differ only in their offers, with permuted feasible candidates, have one
record. -/
private theorem record_perm {input' : GenerationInput m need conv}
    (hpq : input'.profile = input.profile) (hq : input'.quality = input.quality)
    (hc : (Offer.feasibleCandidates input).Perm (Offer.feasibleCandidates input')) :
    Offer.feasibleRecord input = Offer.feasibleRecord input' := by
  unfold Offer.feasibleRecord
  rw [hpq, hq]
  cases input.profile with
  | nil => exact selectWith_perm hc
  | cons _ _ => rfl

/-- **What a selected offer is.** It is a feasible offer of the input; the record is the
selection among the feasible candidates; its key is the one chosen, or the one the rule
`leastName` chose; its plan passes `Plan.check` with its code; and the code link and every
further requirement are met. -/
private theorem selectAmong_ok {s : Internal.Offer.Selected m need conv}
    (h : selectAmong input = .ok s) :
    s.chosen ∈ Offer.feasibleOffers input ∧ s.chosen.offer ∈ input.offers ∧
      s.record = Offer.feasibleRecord input ∧ s.dropped = Internal.Offer.dropped input ∧
      ((∃ d, s.record.decision = .chosen s.chosen.offer.candidateId d ∧ s.tieRule = none) ∨
        (∃ ks, s.record.decision = .tieBroken s.chosen.offer.candidateId ks ∧
          s.tieRule = some .leastName)) ∧
      Internal.Offer.fitting s.chosen.offer = [s.chosen.entry] ∧
      Plan.check input.request input.claims input.available s.chosen.plan s.chosen.offer.lowering
        input.range.bounds input.name = .ok s.chosen.code ∧
      (s.chosen.offer.linkRequirement input.request input.range.bounds s.chosen.code).Satisfied
        input.claims ∧
      ∀ r ∈ input.request.further, r.requirement.Satisfied input.claims := by
  unfold selectAmong at h
  simp only at h
  split at h
  · next k d hd =>
    split at h
    · next f hf =>
      cases h
      obtain ⟨hmem, hk⟩ := Offer.findFeasible_some hf
      have hv := (Internal.Offer.feasible?_ok (Internal.Offer.mem_feasibleOffers.1 hmem).2).2
      have hc := FeasibleOffer.check_of_valid hv
      exact ⟨hmem, (Internal.Offer.mem_feasibleOffers.1 hmem).1, rfl, rfl,
        .inl ⟨d, hk ▸ hd, rfl⟩, hv.2.1, hc.1, hc.2.1, hc.2.2⟩
    · cases h
  · next k ks hd =>
    split at h
    · next f hf =>
      cases h
      obtain ⟨hmem, hk⟩ := Offer.findFeasible_some hf
      have hv := (Internal.Offer.feasible?_ok (Internal.Offer.mem_feasibleOffers.1 hmem).2).2
      have hc := FeasibleOffer.check_of_valid hv
      have ht := (selectWith_tieBroken (record_select hd (by intro h; cases h)).2).1
      exact ⟨hmem, (Internal.Offer.mem_feasibleOffers.1 hmem).1, rfl, rfl,
        .inr ⟨ks, hk ▸ hd, by rw [ht]⟩, hv.2.1, hc.1, hc.2.1, hc.2.2⟩
    · cases h
  · cases h

/-- **A refusal chooses no candidate**: the record is the selection among the feasible
candidates, and its decision is neither `chosen` nor `tieBroken`. -/
private theorem selectAmong_error {r : Internal.Offer.Refused} (h : selectAmong input = .error r) :
    r.record = Offer.feasibleRecord input ∧ r.dropped = Internal.Offer.dropped input ∧
      (∀ k d, r.record.decision ≠ .chosen k d) ∧ ∀ k ks, r.record.decision ≠ .tieBroken k ks := by
  unfold selectAmong at h
  simp only at h
  split at h
  · next k d hd =>
    split at h
    · cases h
    · next hf =>
      obtain ⟨c, hc, hk, -⟩ := selectWith_chosen_mem (record_select hd (by intro h; cases h)).2
      obtain ⟨f, hf'⟩ := Offer.findFeasible_isSome ⟨c, hc, hk⟩
      rw [hf'] at hf; cases hf
  · next k ks hd =>
    split at h
    · cases h
    · next hf =>
      have ht := selectWith_tieBroken (record_select hd (by intro h; cases h)).2
      obtain ⟨c, hc, hk, -⟩ := ht.2.2.2 k ht.2.1
      obtain ⟨f, hf'⟩ := Offer.findFeasible_isSome ⟨c, hc, hk⟩
      rw [hf'] at hf; cases hf
  · next d hc ht =>
    cases h
    exact ⟨rfl, rfl, fun k d' he => hc k d' he, fun k ks he => ht k ks he⟩

/-- A refusal of the selection by the record has the reason `notChosen`. -/
private theorem selectAmong_reason {r : Internal.Offer.Refused} (h : selectAmong input = .error r) :
    r.reason = .notChosen := by
  unfold selectAmong at h
  simp only at h
  split at h
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · cases h; rfl

/-- **Under the rule `refuse`, no tie is broken**: a selected offer was chosen. -/
private theorem selectAmong_refuse (ht : input.quality.tie = .refuse)
    {s : Internal.Offer.Selected m need conv} (h : selectAmong input = .ok s) :
    s.tieRule = none ∧ ∃ d, s.record.decision = .chosen s.chosen.offer.candidateId d := by
  rcases (selectAmong_ok h).2.2.2.2.1 with ⟨d, hd, hr⟩ | ⟨ks, hd, -⟩
  · exact ⟨hr, d, hd⟩
  · rw [(selectAmong_ok h).2.2.1] at hd
    exact absurd (record_select hd (by intro h; cases h)).2 (selectWith_tie_not_broken ht _ _)

/-- **A broken tie** is broken under the rule `leastName` by the least key in `CandidateId.order`,
and every tied key is that of a feasible offer. -/
private theorem selectAmong_tieBroken {s : Internal.Offer.Selected m need conv} {t : TieRule}
    (h : selectAmong input = .ok s) (ht : s.tieRule = some t) :
    t = .leastName ∧ input.quality.tie = .leastName ∧
      ∃ ks, s.record.decision = .tieBroken s.chosen.offer.candidateId ks ∧
        (∀ k ∈ ks, CandidateId.order.le s.chosen.offer.candidateId k = true) ∧
        ∀ k ∈ ks, ∃ f ∈ Offer.feasibleOffers input, f.offer.candidateId = k := by
  have hok := selectAmong_ok h
  rcases hok.2.2.2.2.1 with ⟨d, hd, hr⟩ | ⟨ks, hd, hr⟩
  · rw [hr] at ht; cases ht
  · rw [hr] at ht
    cases ht
    have hd' := hd
    rw [hok.2.2.1] at hd'
    have hw := selectWith_tieBroken (record_select hd' (by intro h; cases h)).2
    refine ⟨rfl, hw.1, ks, hd, hw.2.2.1, fun k hk => ?_⟩
    obtain ⟨c, hc, hck, -⟩ := hw.2.2.2 k hk
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc
    exact ⟨f, hf, hck⟩

/-- **The order of the offers does not change a selection that chose**: with the offers permuted,
the record is the same, the offer chosen is the same, and the dropped offers are permuted. No
hypothesis on the keys of the input is needed. -/
private theorem selectAmong_perm_ok {offers' : List (Offer m need conv)}
    (hp : input.offers.Perm offers') {s : Internal.Offer.Selected m need conv}
    (h : selectAmong input = .ok s) :
    ∃ s', selectAmong { input with offers := offers' } = .ok s' ∧
      s'.chosen = s.chosen ∧ s'.record = s.record ∧ s'.dropped.Perm s.dropped ∧
      s'.tieRule = s.tieRule := by
  let input' : GenerationInput m need conv := { input with offers := offers' }
  have hfo : (Offer.feasibleOffers input).Perm (Offer.feasibleOffers input') :=
    hp.filterMap _
  have hdr : (Internal.Offer.dropped input).Perm (Internal.Offer.dropped input') :=
    (List.mergeSort_perm _ _).trans ((hp.filterMap _).trans (List.mergeSort_perm _ _).symm)
  have hrec : Offer.feasibleRecord input = Offer.feasibleRecord input' :=
    record_perm (input := input) (input' := input') rfl rfl (hfo.map _)
  have hok := selectAmong_ok h
  -- the keys of the feasible candidates have no repetition, since a candidate was chosen
  have hnd : ((Offer.feasibleCandidates input).map (·.key)).Nodup := by
    apply Classical.byContradiction
    intro hn
    have hdk := (selectWith_duplicateKeys_iff (o := CandidateId.order) (p := [])
      (q := input.quality)).2 ⟨hn, rfl⟩
    have hp : input.profile = [] := by
      rcases hok.2.2.2.2.1 with ⟨d, hd, -⟩ | ⟨ks, hd, -⟩ <;> rw [hok.2.2.1] at hd <;>
        exact (record_select hd (by intro h; cases h)).1
    rw [← Internal.Offer.feasibleRecord_eq hp, ← hok.2.2.1] at hdk
    rcases hok.2.2.2.2.1 with ⟨d, hd, -⟩ | ⟨ks, hd, -⟩ <;> rw [hd] at hdk <;> cases hdk
  have hnd' : ((Offer.feasibleOffers input').map (·.offer.candidateId)).Nodup := by
    have : ((Offer.feasibleOffers input).map (·.offer.candidateId)).Nodup := by
      simpa [Offer.feasibleCandidates, Internal.FeasibleOffer.candidate, Function.comp_def]
        using hnd
    exact (hfo.map _).nodup_iff.1 this
  have hfind : Offer.findFeasible input' s.chosen.offer.candidateId = some s.chosen := by
    have hmem : s.chosen ∈ Offer.feasibleOffers input' := hfo.subset hok.1
    obtain ⟨f, hf⟩ := Offer.findFeasible_isSome (input := input')
      (k := s.chosen.offer.candidateId) ⟨_, List.mem_map_of_mem hmem, rfl⟩
    obtain ⟨hfm, hfk⟩ := Offer.findFeasible_some hf
    rw [hf, eq_of_nodup_map hnd' hfm hmem hfk]
  unfold selectAmong
  simp only
  rw [← hrec]
  rcases hok.2.2.2.2.1 with ⟨d, hd, hr⟩ | ⟨ks, hd, hr⟩
  · rw [← hok.2.2.1, hd]
    simp only
    rw [hfind]
    exact ⟨_, rfl, rfl, rfl, by rw [hok.2.2.2.1]; exact hdr.symm, hr.symm⟩
  · rw [← hok.2.2.1, hd]
    simp only
    rw [hfind]
    have ht := (selectWith_tieBroken (record_select (hok.2.2.1 ▸ hd) (by intro h; cases h)).2).1
    exact ⟨_, rfl, rfl, rfl, by rw [hok.2.2.2.1]; exact hdr.symm, by rw [hr, ht]⟩


/-- The keys of the raw drops are a sublist of the keys of the offers. -/
private theorem droppedRaw_sublist (input : GenerationInput m need conv) :
    ∀ offers : List (Offer m need conv),
      ((offers.filterMap fun o =>
          match o.feasible? input with
          | .error r => some (o.candidateId, r)
          | .ok _ => none).map (·.1)).Sublist (offers.map Offer.candidateId)
  | [] => List.Sublist.slnil
  | o :: os => by
    have ih := droppedRaw_sublist input os
    simp only [List.filterMap_cons]
    cases o.feasible? input with
    | error r => exact ih.cons_cons _
    | ok _ => exact ih.cons _

/-- The keys of the feasible offers are a sublist of the keys of the offers. -/
private theorem feasibleOffers_sublist (input : GenerationInput m need conv) :
    ∀ offers : List (Offer m need conv),
      ((offers.filterMap fun o => (o.feasible? input).toOption).map (·.offer.candidateId)).Sublist
        (offers.map Offer.candidateId)
  | [] => List.Sublist.slnil
  | o :: os => by
    have ih := feasibleOffers_sublist input os
    simp only [List.filterMap_cons, List.map_cons]
    cases hf : o.feasible? input with
    | error r => simpa [Except.toOption] using ih.cons _
    | ok f =>
      have hfo : f.offer = o := (Internal.Offer.feasible?_ok hf).1
      simp only [Except.toOption, List.map_cons, hfo]
      exact ih.cons_cons _

/-- Drops with distinct keys have one order, whatever order they are given in. -/
private theorem sortDrops_perm {l l' : List (CandidateId × DropReason)} (hp : l.Perm l')
    (hn : (l.map (·.1)).Nodup) : Internal.sortDrops l = Internal.sortDrops l' := by
  have hle : ∀ l : List (CandidateId × DropReason),
      (Internal.sortDrops l).Pairwise fun a b => CandidateId.order.le a.1 b.1 = true := fun l =>
    List.pairwise_mergeSort (le := fun a b => CandidateId.order.le a.1 b.1)
      (fun a b c hab hbc => CandidateId.order.trans a.1 b.1 c.1 hab hbc)
      (fun a b => by rcases CandidateId.order.total a.1 b.1 with h | h <;> simp [h]) l
  refine List.Perm.eq_of_pairwise (fun a b ha hb hab hba => ?_) (hle l) (hle l')
    ((List.mergeSort_perm l _).trans (hp.trans (List.mergeSort_perm l' _).symm))
  exact eq_of_nodup_map hn ((List.mergeSort_perm l _).subset ha)
    (hp.symm.subset ((List.mergeSort_perm l' _).subset hb))
    (CandidateId.order.antisymm _ _ hab hba)

/-- On two permuted lists with distinct keys, the first element with a key is the same. -/
private theorem find?_perm {l l' : List (FeasibleOffer m need conv)} (hp : l.Perm l')
    (hn : (l.map (·.offer.candidateId)).Nodup) (k : CandidateId) :
    l'.find? (·.offer.candidateId == k) = l.find? (·.offer.candidateId == k) := by
  cases h : l.find? (·.offer.candidateId == k) with
  | none =>
    rw [List.find?_eq_none] at h ⊢
    exact fun x hx => h x (hp.mem_iff.2 hx)
  | some x =>
    have hx := List.mem_of_find?_eq_some h
    have hxk := List.find?_some h
    cases h' : l'.find? (·.offer.candidateId == k) with
    | none => exact absurd hxk (List.find?_eq_none.1 h' x (hp.mem_iff.1 hx))
    | some y =>
      have hy := hp.mem_iff.2 (List.mem_of_find?_eq_some h')
      have hyk := List.find?_some h'
      rw [eq_of_nodup_map hn hy hx (by simp at hxk hyk; rw [hxk, hyk])]

/-- **The order of the offers does not change the selection**: for offers with distinct keys,
which `Offer.collect` returns (`collect_ok_nodup`), the result is the same for every order of
them, a refusal as well as a choice. The dropped offers are in the order of their keys. With a
key repeated in the input, two offers dropped with one key and different reasons would have no
fixed order, which is why the keys are asked to be distinct. -/
private theorem selectAmong_perm {offers' : List (Offer m need conv)}
    (hn : (input.offers.map Offer.candidateId).Nodup) (hp : input.offers.Perm offers') :
    selectAmong { input with offers := offers' } = selectAmong input := by
  let input' : GenerationInput m need conv := { input with offers := offers' }
  have hfo : (Offer.feasibleOffers input).Perm (Offer.feasibleOffers input') := hp.filterMap _
  have hrec : Offer.feasibleRecord input' = Offer.feasibleRecord input :=
    (record_perm (input := input) (input' := input') rfl rfl (hfo.map _)).symm
  have hdrop : Internal.Offer.dropped input' = Internal.Offer.dropped input := by
    have hraw : (Internal.Offer.droppedRaw input).Perm (Internal.Offer.droppedRaw input') :=
      hp.filterMap _
    have hnr : ((Internal.Offer.droppedRaw input).map (·.1)).Nodup :=
      (droppedRaw_sublist input input.offers).nodup hn
    exact (sortDrops_perm hraw hnr).symm
  have hfind : Offer.findFeasible input' = Offer.findFeasible input := by
    funext k
    exact find?_perm hfo ((feasibleOffers_sublist input input.offers).nodup hn) k
  unfold selectAmong
  simp only
  rw [hrec, hfind, hdrop]

/-- **When the record chooses the key `k`, the offer with the key `k` is returned**, with no tie
rule. -/
private theorem selectAmong_of_chosen {k : CandidateId} {d : Option Quality.Metric}
    (hd : (Offer.feasibleRecord input).decision = .chosen k d) :
    ∃ s, selectAmong input = .ok s ∧ s.chosen.offer.candidateId = k ∧
      s.tieRule = none := by
  obtain ⟨c, hc, hk, -⟩ := selectWith_chosen_mem (record_select hd (by intro h; cases h)).2
  obtain ⟨f, hf⟩ := Offer.findFeasible_isSome ⟨c, hc, hk⟩
  refine ⟨⟨f, Offer.feasibleRecord input, Internal.Offer.dropped input, none⟩, ?_,
    (Offer.findFeasible_some hf).2, rfl⟩
  unfold selectAmong
  simp only
  rw [hd]
  simp only [hf]

/-- **When the rule `leastName` breaks a tie by the key `k`, the offer with the key `k` is
returned**, with the rule recorded. -/
private theorem selectAmong_of_tieBroken {k : CandidateId} {ks : List CandidateId}
    (hd : (Offer.feasibleRecord input).decision = .tieBroken k ks) :
    ∃ s, selectAmong input = .ok s ∧ s.chosen.offer.candidateId = k ∧
      s.tieRule = some .leastName := by
  have ht := selectWith_tieBroken (record_select hd (by intro h; cases h)).2
  obtain ⟨c, hc, hk, -⟩ := ht.2.2.2 k ht.2.1
  obtain ⟨f, hf⟩ := Offer.findFeasible_isSome ⟨c, hc, hk⟩
  refine ⟨⟨f, Offer.feasibleRecord input, Internal.Offer.dropped input, some input.quality.tie⟩, ?_,
    (Offer.findFeasible_some hf).2, by rw [ht.1]⟩
  unfold selectAmong
  simp only
  rw [hd]
  simp only [hf]

/-! ## The checks before the selection -/

/-- **No further requirement with the claim id of the code link**, exactly when `reservedClaims`
is empty. -/
private theorem Offer.reservedClaims_eq_nil_iff :
    Offer.reservedClaims input = [] ↔
      ∀ r ∈ input.request.further, r.requirement.claim ≠ codeLinkClaim := by
  simp only [Offer.reservedClaims, List.filter_eq_nil_iff, List.mem_map, beq_iff_eq]
  exact ⟨fun h r hr he => h _ ⟨r, hr, rfl⟩ he, fun h _ ⟨r, hr, hrc⟩ he => h r hr (hrc ▸ he)⟩

/-- A reserved claim id is the claim id of the code link. -/
private theorem Offer.mem_reservedClaims {k : String} (h : k ∈ Offer.reservedClaims input) :
    k = codeLinkClaim := by
  simp only [Offer.reservedClaims, List.mem_filter, beq_iff_eq] at h
  exact h.2

/-- The reserved claim ids do not depend on the offers. -/
private theorem Offer.reservedClaims_withOffers (os : List (Offer m need conv)) :
    Offer.reservedClaims (input.withOffers os) = Offer.reservedClaims input := rfl

/-- **Every objective has a value for every feasible offer**, exactly when no objective is
missing. -/
private theorem Offer.missingObjective_eq_none_iff :
    Offer.missingObjective input = none ↔
      ∀ mt ∈ input.quality.objectives, ∀ f ∈ Offer.feasibleOffers input, f.hasValue mt = true := by
  simp only [Offer.missingObjective, List.find?_eq_none, List.any_eq_true, Bool.not_eq_true',
    not_exists, not_and, Bool.not_eq_false]

/-- **A missing objective** is an objective of the quality requirement without a value for a
feasible offer, the first such. -/
private theorem Offer.missingObjective_some {mt : Quality.Metric}
    (h : Offer.missingObjective input = some mt) :
    mt ∈ input.quality.objectives ∧ ∃ f ∈ Offer.feasibleOffers input, f.hasValue mt = false := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [List.any_eq_true, Bool.not_eq_true'] at hp
  exact ⟨hm, hp⟩

private theorem selectChecked_ok {s : Internal.Offer.Selected m need conv}
    (h : selectChecked input = .ok s) :
    input.profile = [] ∧ Offer.reservedClaims input = [] ∧ Offer.missingObjective input = none ∧
      selectAmong input = .ok s := by
  unfold selectChecked at h
  cases hp : input.profile <;> cases hr : Offer.reservedClaims input <;>
    cases hm : Offer.missingObjective input <;> simp only [hp, hr, hm] at h <;>
    first | cases h | exact ⟨rfl, rfl, rfl, h⟩

private theorem selectChecked_eq (hp : input.profile = []) (hr : Offer.reservedClaims input = [])
    (hm : Offer.missingObjective input = none) : selectChecked input = selectAmong input := by
  unfold selectChecked
  rw [hp, hr, hm]

/-- The refusals of the checks, whose record is that of a selection not run, and of the
selection. -/
private theorem selectChecked_error {r : Internal.Offer.Refused}
    (h : selectChecked input = .error r) :
    r.dropped = Internal.Offer.dropped input ∧
    ((input.profile ≠ [] ∧ r.reason = .profileUnsupported ∧ r.record = unrunRecord input.profile) ∨
      (input.profile = [] ∧ (∃ k ks, Offer.reservedClaims input = k :: ks ∧
        r.reason = .reservedClaim k) ∧ r.record = unrunRecord input.profile) ∨
      (input.profile = [] ∧ Offer.reservedClaims input = [] ∧
        (∃ mt, Offer.missingObjective input = some mt ∧ r.reason = .missingObjective mt) ∧
        r.record = unrunRecord input.profile) ∨
      (input.profile = [] ∧ Offer.reservedClaims input = [] ∧
        Offer.missingObjective input = none ∧ selectAmong input = .error r)) := by
  unfold selectChecked at h
  cases hp : input.profile with
  | cons a l =>
    simp only [hp] at h
    cases h
    exact ⟨rfl, .inl ⟨by simp, rfl, rfl⟩⟩
  | nil =>
    cases hr : Offer.reservedClaims input with
    | cons k ks =>
      simp only [hp, hr] at h
      cases h
      exact ⟨rfl, .inr (.inl ⟨rfl, ⟨k, ks, rfl, rfl⟩, rfl⟩)⟩
    | nil =>
      cases hm : Offer.missingObjective input with
      | some mt =>
        simp only [hp, hr, hm] at h
        cases h
        exact ⟨rfl, .inr (.inr (.inl ⟨rfl, rfl, ⟨mt, rfl, rfl⟩, rfl⟩))⟩
      | none =>
        simp only [hp, hr, hm] at h
        have he := selectAmong_error h
        exact ⟨he.2.1, .inr (.inr (.inr ⟨rfl, rfl, rfl, h⟩))⟩

/-! ## The selection among collected offers -/

variable {c : Collected input.offers}

/-- **What a selected offer is.** It is a feasible offer among the collected ones; the record is
the selection among the feasible candidates; its key is the one chosen, or the one the rule
`leastName` chose; its plan passes `Plan.check` with its code; and the code link and every
further requirement are met. -/
theorem Internal.Offer.selectFeasible_ok {s : Internal.Offer.Selected m need conv}
    (h : Offer.selectFeasible input c = .ok s) :
    s.chosen ∈ Offer.feasibleOffers (input.withOffers c.offers) ∧ s.chosen.offer ∈ c.offers ∧
      s.record = Offer.feasibleRecord (input.withOffers c.offers) ∧
      s.dropped = Internal.Offer.dropped (input.withOffers c.offers) ∧
      ((∃ d, s.record.decision = .chosen s.chosen.offer.candidateId d ∧ s.tieRule = none) ∨
        (∃ ks, s.record.decision = .tieBroken s.chosen.offer.candidateId ks ∧
          s.tieRule = some .leastName)) ∧
      Internal.Offer.fitting s.chosen.offer = [s.chosen.entry] ∧
      Plan.check input.request input.claims input.available s.chosen.plan s.chosen.offer.lowering
        input.range.bounds input.name = .ok s.chosen.code ∧
      (s.chosen.offer.linkRequirement input.request input.range.bounds s.chosen.code).Satisfied
        input.claims ∧
      ∀ r ∈ input.request.further, r.requirement.Satisfied input.claims :=
  selectAmong_ok (selectChecked_ok h).2.2.2

/-- **What a selection checked first**: the profile is empty, no further requirement has the claim
id of the code link, no entry of the offer chosen has it, and every objective has a value for
every feasible offer. -/
theorem Internal.Offer.selectFeasible_checks {s : Internal.Offer.Selected m need conv}
    (h : Offer.selectFeasible input c = .ok s) :
    input.profile = [] ∧
      (∀ r ∈ input.request.further, r.requirement.claim ≠ codeLinkClaim) ∧
      (∀ e ∈ s.chosen.offer.entries, e.claim ≠ codeLinkClaim) ∧
      ∀ mt ∈ input.quality.objectives, ∀ f ∈ Offer.feasibleOffers (input.withOffers c.offers),
        f.hasValue mt = true := by
  obtain ⟨hp, hr, hm, -⟩ := selectChecked_ok h
  have hmem := (Internal.Offer.selectFeasible_ok h).1
  exact ⟨hp, Offer.reservedClaims_eq_nil_iff.1 hr,
    Offer.feasible?_unreserved (Internal.Offer.mem_feasibleOffers.1 hmem).2,
    Offer.missingObjective_eq_none_iff.1 hm⟩

/-- **An offer with an entry with the claim id of the code link is dropped**, named by its
`CandidateId`, and is never the offer chosen; the other offers are not refused for it. -/
theorem Offer.selectFeasible_reservedEntry {o : Offer m need conv} (ho : o ∈ c.offers)
    (he : ∃ e ∈ o.entries, e.claim = codeLinkClaim) :
    (o.candidateId, .reservedClaim codeLinkClaim) ∈
        Internal.Offer.dropped (input.withOffers c.offers) ∧
      ∀ s, Offer.selectFeasible input c = .ok s → s.chosen.offer ≠ o := by
  refine ⟨?_, fun s hs heq => ?_⟩
  · have hraw : (o.candidateId, DropReason.reservedClaim codeLinkClaim) ∈
        Internal.Offer.droppedRaw (input.withOffers c.offers) :=
      List.mem_filterMap.2 ⟨o, ho, by rw [Offer.feasible?_reserved he]⟩
    exact (List.mergeSort_perm _ _).symm.subset hraw
  · obtain ⟨e, hem, hec⟩ := he
    subst heq
    exact (Internal.Offer.selectFeasible_checks hs).2.2.1 e hem hec

/-- **A refusal**: the drops are those of the collected offers, and the record chooses nothing.
For a failed check (any reason but `notChosen`), the record is that of a selection not run, whose
decision is `refused`; for `notChosen`, it is the record of the feasible candidates. -/
theorem Internal.Offer.selectFeasible_error {r : Internal.Offer.Refused}
    (h : Offer.selectFeasible input c = .error r) :
    r.dropped = Internal.Offer.dropped (input.withOffers c.offers) ∧
      (∀ k d, r.record.decision ≠ .chosen k d) ∧ (∀ k ks, r.record.decision ≠ .tieBroken k ks) ∧
      (r.reason = .notChosen → r.record = Offer.feasibleRecord (input.withOffers c.offers)) ∧
      (r.reason ≠ .notChosen →
        r.record = unrunRecord input.profile ∧ r.record.decision = .refused) := by
  obtain ⟨hdr, hcases⟩ := selectChecked_error h
  have hpr : (input.withOffers c.offers).profile = input.profile := rfl
  rw [hpr] at hcases
  have unrun : r.record = unrunRecord input.profile → r.reason ≠ .notChosen →
      r.dropped = Internal.Offer.dropped (input.withOffers c.offers) ∧
      (∀ k d, r.record.decision ≠ .chosen k d) ∧ (∀ k ks, r.record.decision ≠ .tieBroken k ks) ∧
      (r.reason = .notChosen → r.record = Offer.feasibleRecord (input.withOffers c.offers)) ∧
      (r.reason ≠ .notChosen →
        r.record = unrunRecord input.profile ∧ r.record.decision = .refused) :=
    fun hrec hn => ⟨hdr, (fun k d hc => by rw [hrec] at hc; cases hc),
      (fun k ks hc => by rw [hrec] at hc; cases hc), (fun h' => absurd h' hn),
      fun _ => ⟨hrec, by rw [hrec]; rfl⟩⟩
  rcases hcases with ⟨-, he, hrec⟩ | ⟨-, ⟨k, ks, -, he⟩, hrec⟩ | ⟨-, -, ⟨mt, -, he⟩, hrec⟩ |
      ⟨-, -, -, ha⟩
  · exact unrun hrec (by rw [he]; intro h'; cases h')
  · exact unrun hrec (by rw [he]; intro h'; cases h')
  · exact unrun hrec (by rw [he]; intro h'; cases h')
  · obtain ⟨hrec, -, hn1, hn2⟩ := selectAmong_error ha
    exact ⟨hdr, hn1, hn2, fun _ => hrec, fun hn => absurd (selectAmong_reason ha) hn⟩

/-- **When the checks pass, a refusal is the selection's own**: with an empty profile, no
reserved further claim id and no missing objective, the reason is `notChosen` and the record is
that of the feasible candidates. -/
theorem Internal.Offer.selectFeasible_error_notChosen {r : Internal.Offer.Refused}
    (hp : input.profile = [])
    (hr : Offer.reservedClaims input = [])
    (hm : Offer.missingObjective (input.withOffers c.offers) = none)
    (h : Offer.selectFeasible input c = .error r) :
    r.reason = .notChosen ∧ r.record = Offer.feasibleRecord (input.withOffers c.offers) := by
  have hp' : (input.withOffers c.offers).profile = [] := hp
  unfold Offer.selectFeasible at h
  rw [selectChecked_eq hp' hr hm] at h
  exact ⟨selectAmong_reason h, (selectAmong_error h).1⟩

/-- **A non-empty profile refuses** (Q-p): the reason is `profileUnsupported`, and the record
says that no selection was run. -/
private theorem Offer.selectFeasible_profile (hp : input.profile ≠ []) :
    ∃ r, Offer.selectFeasible input c = .error r ∧ r.reason = .profileUnsupported ∧
      r.record = unrunRecord input.profile := by
  refine ⟨⟨unrunRecord input.profile, Internal.Offer.dropped (input.withOffers c.offers),
    .profileUnsupported⟩, ?_, rfl, rfl⟩
  obtain ⟨a, l, hal⟩ : ∃ a l, input.profile = a :: l := by
    cases h : input.profile with
    | nil => exact absurd h hp
    | cons a l => exact ⟨a, l, rfl⟩
  unfold Offer.selectFeasible selectChecked
  have hw : (input.withOffers c.offers).profile = a :: l := hal
  rw [hw, hal]

/-- **A further requirement with the claim id of the code link refuses**, naming that id, and
no selection is run. -/
theorem Offer.selectFeasible_reserved (hp : input.profile = [])
    (h : ∃ r ∈ input.request.further, r.requirement.claim = codeLinkClaim) :
    ∃ r, Offer.selectFeasible input c = .error r ∧ r.reason = .reservedClaim codeLinkClaim ∧
      r.record = unrunRecord [] := by
  have hr : Offer.reservedClaims input ≠ [] := by
    intro hn
    obtain ⟨r, hr, he⟩ := h
    exact Offer.reservedClaims_eq_nil_iff.1 hn r hr he
  obtain ⟨k, ks, hks⟩ : ∃ k ks, Offer.reservedClaims input = k :: ks := by
    cases h' : Offer.reservedClaims input with
    | nil => exact absurd h' hr
    | cons k ks => exact ⟨k, ks, rfl⟩
  have hk : k = codeLinkClaim := Offer.mem_reservedClaims (hks ▸ List.mem_cons_self ..)
  refine ⟨⟨unrunRecord [], Internal.Offer.dropped (input.withOffers c.offers), .reservedClaim k⟩,
    ?_, by rw [hk], rfl⟩
  unfold Offer.selectFeasible selectChecked
  have hp' : (input.withOffers c.offers).profile = [] := hp
  rw [hp', Offer.reservedClaims_withOffers, hks]

/-- **An objective without a value for a feasible offer refuses**, also when that offer is the
only feasible one: the reason names the first such objective, and no selection is run. -/
theorem Offer.selectFeasible_missingObjective (hp : input.profile = [])
    (hr : Offer.reservedClaims (input.withOffers c.offers) = [])
    (h : ∃ mt ∈ input.quality.objectives, ∃ f ∈ Offer.feasibleOffers (input.withOffers c.offers),
      f.hasValue mt = false) :
    ∃ r mt, Offer.selectFeasible input c = .error r ∧ r.reason = .missingObjective mt ∧
      r.record = unrunRecord [] ∧ mt ∈ input.quality.objectives ∧
      ∃ f ∈ Offer.feasibleOffers (input.withOffers c.offers), f.hasValue mt = false := by
  have hm : Offer.missingObjective (input.withOffers c.offers) ≠ none := by
    intro hn
    obtain ⟨mt, hmt, f, hf, hv⟩ := h
    rw [Offer.missingObjective_eq_none_iff.1 hn mt hmt f hf] at hv
    cases hv
  obtain ⟨mt, hmt⟩ := Option.ne_none_iff_exists'.1 hm
  refine ⟨⟨unrunRecord [], Internal.Offer.dropped (input.withOffers c.offers),
    .missingObjective mt⟩, mt, ?_, rfl, rfl, Offer.missingObjective_some hmt⟩
  unfold Offer.selectFeasible selectChecked
  have hp' : (input.withOffers c.offers).profile = [] := hp
  rw [hp', hr, hmt]

/-- **Under the rule `refuse`, no tie is broken**: a selected offer was chosen. -/
theorem Internal.Offer.selectFeasible_refuse (ht : input.quality.tie = .refuse)
    {s : Internal.Offer.Selected m need conv} (h : Offer.selectFeasible input c = .ok s) :
    s.tieRule = none ∧ ∃ d, s.record.decision = .chosen s.chosen.offer.candidateId d :=
  selectAmong_refuse (input := input.withOffers c.offers) ht (selectChecked_ok h).2.2.2

/-- **A broken tie** is broken under the rule `leastName` by the least key in `CandidateId.order`,
and every tied key is that of a feasible offer. -/
theorem Offer.selectFeasible_tieBroken {s : Internal.Offer.Selected m need conv} {t : TieRule}
    (h : Offer.selectFeasible input c = .ok s) (ht : s.tieRule = some t) :
    t = .leastName ∧ input.quality.tie = .leastName ∧
      ∃ ks, s.record.decision = .tieBroken s.chosen.offer.candidateId ks ∧
        (∀ k ∈ ks, CandidateId.order.le s.chosen.offer.candidateId k = true) ∧
        ∀ k ∈ ks, ∃ f ∈ Offer.feasibleOffers (input.withOffers c.offers),
          f.offer.candidateId = k :=
  selectAmong_tieBroken (input := input.withOffers c.offers) (selectChecked_ok h).2.2.2 ht

/-- **When a further requirement does not hold, no offer is returned.** -/
theorem Internal.Offer.selectFeasible_further {r : Further} (hr : r ∈ input.request.further)
    (hn : ¬ r.requirement.Satisfied input.claims) (s : Internal.Offer.Selected m need conv) :
    Offer.selectFeasible input c ≠ .ok s := fun h =>
  hn ((Internal.Offer.selectFeasible_ok h).2.2.2.2.2.2.2.2 r hr)

/-- The checks do not depend on the order of the offers. -/
private theorem checks_perm {offers' : List (Offer m need conv)} (hp : input.offers.Perm offers') :
    Offer.reservedClaims { input with offers := offers' } = Offer.reservedClaims input ∧
    Offer.missingObjective { input with offers := offers' } = Offer.missingObjective input := by
  have hfo :
      (Offer.feasibleOffers input).Perm (Offer.feasibleOffers { input with offers := offers' }) :=
    hp.filterMap _
  refine ⟨rfl, ?_⟩
  unfold Offer.missingObjective
  congr 1
  funext mt
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  exact ⟨fun ⟨f, hf, hv⟩ => ⟨f, hfo.symm.subset hf, hv⟩,
    fun ⟨f, hf, hv⟩ => ⟨f, hfo.subset hf, hv⟩⟩

/-- **The order of the offers does not change a selection that chose**: with the collected
offers permuted, the record is the same, the offer chosen is the same, and the dropped offers
are permuted. -/
private theorem Offer.selectFeasible_perm_ok {offers' : List (Offer m need conv)}
    {c' : Collected offers'} (hp : c.offers.Perm c'.offers)
    {s : Internal.Offer.Selected m need conv}
    (h : Offer.selectFeasible input c = .ok s) :
    ∃ s', Offer.selectFeasible { input with offers := offers' } c' = .ok s' ∧
      s'.chosen = s.chosen ∧ s'.record = s.record ∧ s'.dropped.Perm s.dropped ∧
      s'.tieRule = s.tieRule := by
  obtain ⟨hpr, hr, hm, ha⟩ := selectChecked_ok h
  have hc := checks_perm (input := input.withOffers c.offers) hp
  obtain ⟨s', hs', hrest⟩ := selectAmong_perm_ok (input := input.withOffers c.offers) hp ha
  refine ⟨s', ?_, hrest⟩
  let w' : GenerationInput m need conv := { input.withOffers c.offers with offers := c'.offers }
  show selectChecked w' = _
  rw [selectChecked_eq (input := w') hpr (hc.1.trans hr) (hc.2.trans hm)]
  exact hs'

/-- **The order of the offers does not change the selection**: for collected offers, whose keys
are distinct (`collect_ok_nodup`), the result is the same for every order of them, a refusal as
well as a choice. The dropped offers are in the order of their keys. -/
theorem Internal.Offer.selectFeasible_perm {offers' : List (Offer m need conv)}
    {c' : Collected offers'} (hp : c.offers.Perm c'.offers) :
    Offer.selectFeasible { input with offers := offers' } c' = Offer.selectFeasible input c := by
  have hn := Internal.Offer.collect_ok_nodup c.collected
  have hc := checks_perm (input := input.withOffers c.offers) hp
  let w : GenerationInput m need conv := input.withOffers c.offers
  let w' : GenerationInput m need conv := { w with offers := c'.offers }
  have hdrop : Internal.Offer.dropped w' = Internal.Offer.dropped w := by
    have hraw : (Internal.Offer.droppedRaw w).Perm (Internal.Offer.droppedRaw w') := hp.filterMap _
    have hnr : ((Internal.Offer.droppedRaw w).map (·.1)).Nodup :=
      (droppedRaw_sublist w c.offers).nodup hn
    exact (sortDrops_perm hraw hnr).symm
  have ha := selectAmong_perm (input := w) hn hp
  show selectChecked w' = selectChecked w
  unfold selectChecked
  have hpr : w'.profile = w.profile := rfl
  rw [hpr, hc.1, hc.2, hdrop]
  cases hw : w.profile with
  | cons _ _ => rfl
  | nil =>
    cases Offer.reservedClaims w with
    | cons _ _ => rfl
    | nil =>
      cases Offer.missingObjective w with
      | some _ => rfl
      | none => exact ha

/-- **When the record chooses the key `k`, and the checks pass, the offer with the key `k` is
returned**, with no tie rule. -/
theorem Internal.Offer.selectFeasible_of_chosen {k : CandidateId} {d : Option Quality.Metric}
    (hr : Offer.reservedClaims (input.withOffers c.offers) = [])
    (hm : Offer.missingObjective (input.withOffers c.offers) = none)
    (hd : (Offer.feasibleRecord (input.withOffers c.offers)).decision = .chosen k d) :
    ∃ s, Offer.selectFeasible input c = .ok s ∧ s.chosen.offer.candidateId = k ∧
      s.tieRule = none := by
  have hp := (record_select hd (by intro h; cases h)).1
  unfold Offer.selectFeasible
  rw [selectChecked_eq hp hr hm]
  exact selectAmong_of_chosen hd

/-- **When the rule `leastName` breaks a tie by the key `k`, and the checks pass, the offer with
the key `k` is returned**, with the rule recorded. -/
theorem Offer.selectFeasible_of_tieBroken {k : CandidateId} {ks : List CandidateId}
    (hr : Offer.reservedClaims (input.withOffers c.offers) = [])
    (hm : Offer.missingObjective (input.withOffers c.offers) = none)
    (hd : (Offer.feasibleRecord (input.withOffers c.offers)).decision = .tieBroken k ks) :
    ∃ s, Offer.selectFeasible input c = .ok s ∧ s.chosen.offer.candidateId = k ∧
      s.tieRule = some .leastName := by
  have hp := (record_select hd (by intro h; cases h)).1
  unfold Offer.selectFeasible
  rw [selectChecked_eq hp hr hm]
  exact selectAmong_of_tieBroken hd

end Evidentc.Realization
