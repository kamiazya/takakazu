import Evidentc.Realization.Offer
import Evidentc.Realization.Negative

/-!
# Examples and controls of the derived candidates

The fixtures of `Evidentc.Realization.Examples`: the model `scale x = 7 * x / 10` and its
three realizations `direct`, `split` and `fixed`, each with its lowering through the `u32`
frontend. Here they are offered for one need, inputs below `65536` within `2` at either site
(`needBoth`), where each fits, and the candidates of the selection are derived from the
offers (`Offer.toCandidate`): no name, subject, value or claim id is written for a candidate.

What is evaluated (`#guard`, compiled code, not kernel-checked facts), since it depends on
the printer and on the sort by name of `selectWith`:

* the subject of each derived candidate is the site with the text that `Examples` states for
  its function (`directRust`, `splitRust`, `fixedWgsl`);
* the bound of the error and the count of divisions derived for each are the values written
  by hand for the candidates of the same names in the examples of
  `Evidentc.Realization.Select` (`0`, `1`; `0`, `3`; `2`, `0`). Those examples keep their
  hand-written values and shortened subjects: that module cannot import this one, which
  builds on it;
* the selection on the three derived candidates, with the claims of `Examples`;
* **the impostor** (`impostor`): the implementation of `direct` under the claim id of
  `split`. With only the claim of `split` at hand, the derived candidate of the impostor is
  excluded at the assurance step, with its own requirement about the text of `direct` as the
  failing requirement, alone and beside `split`, which is chosen. The same implementation
  under the name of `split` (`Negative.impostor`) makes the selection refuse every candidate
  with `duplicateNames`. A claim with the id of `split` issued about the text generated for
  the impostor admits it: the id is a convention, as for `Plan.check`.

What is a theorem: an offer that does not fit gives no candidate (`directFull_no_candidate`);
and for every list of claims, when the impostor is chosen, a claim at hand with the id of
`split` is about the text generated for the impostor, not about another text
(`impostor_evidence`, from `Offer.chosen_supported`). That this text is not the text of
`split` depends on the printer and is evaluated.

From the offers to the generated text (`pipeline`, evaluated): `Offer.select` and
`Offer.check` with one list of claims give the Rust text of `direct`, the WGSL text of
`fixed` and, beside the impostor, the Rust text of `split`; the impostor alone is refused by
the selection; and a chosen offer is refused by the check on what the selection does not
examine, the site (`siteUnavailable`) and a further requirement of the request (`reviewed`).
-/

namespace Evidentc.Realization.OfferExamples

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Examples
open Evident.Computation.Quality (Metric)
open Selection (Candidate Record)

/-- Inputs below `65536`, within `2`, at either site. -/
def needBoth : Need Site Nat where
  interface := wordInterface
  space := fun a => a < 65536
  accuracy := .within 2
  sites := fun _ => true

/-- The words below `65536` are passed. -/
def boundsBoth : Bounds needBoth wordConvention where
  intervals := [⟨0, 65535⟩]
  inside := fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩

def directOffer : Offer scale needBoth wordConvention where
  chosen := direct
  lowering := directLowering
  fit := .fits { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
                 accuracy := rfl, site := rfl }

def splitOffer : Offer scale needBoth wordConvention where
  chosen := split
  lowering := splitLowering
  fit := .fits { covers := fun a (h : a < 65536) => show a < 2 ^ 32 by omega,
                 accuracy := rfl, site := rfl }

def fixedOffer : Offer scale needBoth wordConvention where
  chosen := fixed
  lowering := fixedLowering
  fit := .fits { covers := fun _ h => h, accuracy := rfl, site := rfl }

/-- The candidates derived from `offers` for the request `askProven`, with the claims `cs`,
for functions named `scale`. -/
def derive (cs : List Assurance.Claim) (offers : List (Offer scale needBoth wordConvention)) :
    List Candidate :=
  offers.filterMap (Offer.toCandidate askProven boundsBoth cs "scale")

/-- The value of the metric among the values. -/
def valueOf (vs : List (Metric × Nat)) (metric : Metric) : Option Nat :=
  (vs.find? (·.1 == metric)).map (·.2)

/-- Accuracy first, then the fewest divisions. -/
def accuracyFirst : Quality.Requirement :=
  { hard := [], objectives := [Metrics.maxError, Metrics.divisions] }

/-- The profile of the request: its further requirements, none here. -/
def further : Assurance.Profile := askProven.further.map (·.requirement)

/-! ## The derived subjects and values -/

#guard (derive claims [directOffer]).map (·.subject) == [subject .rust directRust]
#guard (derive claims [splitOffer]).map (·.subject) == [subject .rust splitRust]
#guard (derive claims [fixedOffer]).map (·.subject) == [subject .wgsl fixedWgsl]

-- The derived bound of the error and count of divisions are the hand-written values of the
-- candidates of the same names in the examples of `Select`.
#guard [(directOffer.values, Example.direct.values), (splitOffer.values, Example.split.values),
    (fixedOffer.values, Example.fixed.values)].all fun (derived, written) =>
  [Metrics.maxError, Metrics.divisions].all fun metric =>
    valueOf derived metric == valueOf written metric && (valueOf derived metric).isSome

-- The own requirement of a derived candidate: the claim id of its realization, about its own
-- text, over the bounds.
#guard (derive claims [directOffer]).map (·.own) ==
  [[{ claim := "scale.direct.realizes", required := .proven,
      subject := some (subject .rust directRust), domain := some (inputs 0 65535) }]]

/-- An offer that does not fit gives no candidate: `direct` for every word. -/
def directFullOffer : Offer scale needFull wordConvention where
  chosen := direct
  lowering := directLowering
  fit := .unfit .domain Negative.direct_not_fit_full

theorem directFull_no_candidate (req : Request) (b : Bounds needFull wordConvention)
    (cs : List Assurance.Claim) (name : String) :
    directFullOffer.toCandidate req b cs name = none :=
  rfl

/-! ## The selection on derived candidates -/

-- With the claims of `Examples`, every candidate is admitted; `direct` and `split` are exact,
-- and `direct` has fewer divisions.
#guard (selectWith further accuracyFirst (derive claims [splitOffer, fixedOffer, directOffer])) ==
  { profile := some [], considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := Metrics.maxError, best := 0, kept := ["direct", "split"] },
      { metric := Metrics.divisions, best := 1, kept := ["direct"] }],
    decision := .chosen "direct" (some Metrics.divisions) : Record }

/-! ## The impostor -/

/-- The implementation of `direct`, under another name and the claim id of `split`. -/
def impostor : Realization Site scale wordInterface :=
  { direct with name := "impostor", claim := split.claim }

def impostorOffer : Offer scale needBoth wordConvention where
  chosen := impostor
  lowering := { model := directModel, arity := fun _ => rfl, agrees := directModel.denote_eq }
  fit := .fits { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
                 accuracy := rfl, site := rfl }

/-- The claim of `split`, about the text of `split`, on every word. -/
def splitClaim : Assurance.Claim :=
  provenAbout "scale.split.realizes" .rust splitRust 0 4294967295

/-- What the impostor asks of its own evidence: the claim id of `split`, about the text
generated for the impostor, which is that of `direct`. -/
def impostorAsked : Assurance.Requirement :=
  { claim := "scale.split.realizes", required := .proven,
    subject := some (subject .rust directRust), domain := some (inputs 0 65535) }

-- Alone, with only the claim of `split` at hand: excluded at the assurance step, and nothing
-- is chosen.
#guard (selectWith further accuracyFirst (derive [splitClaim] [impostorOffer])) ==
  { profile := some [], considered := ["impostor"],
    excluded := [("impostor", [.unmetAssurance [impostorAsked]])], comparison := [],
    decision := .refused : Record }

-- Beside `split`, with only the claim of `split`: the impostor is excluded and `split` is
-- chosen.
#guard (selectWith further accuracyFirst (derive [splitClaim] [impostorOffer, splitOffer])) ==
  { profile := some [], considered := ["impostor", "split"],
    excluded := [("impostor", [.unmetAssurance [impostorAsked]])], comparison := [],
    decision := .chosen "split" none : Record }

-- What remains a convention: a claim with the id of `split` issued about the text generated
-- for the impostor admits it. The check cannot tell what the issuer meant by the id.
#guard (selectWith further accuracyFirst
    (derive [provenAbout "scale.split.realizes" .rust directRust 0 65535]
      [impostorOffer])).decision ==
  .chosen "impostor" none

/-- The impostor under the name of `split`. -/
def namedSplitOffer : Offer scale needBoth wordConvention where
  chosen := Negative.impostor
  lowering := { model := directModel, arity := fun _ => rfl, agrees := directModel.denote_eq }
  fit := .fits { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
                 accuracy := rfl, site := rfl }

-- Under the name of `split`, beside `split`: the names repeat, and nothing is evaluated.
#guard (selectWith further accuracyFirst
    (derive [splitClaim] [namedSplitOffer, splitOffer])).decision ==
  .duplicateNames ["split"]

/-- **The impostor is chosen only on a claim about its own text.** For every list of claims,
profile and quality requirement, with the impostor as the only offer (the general form for any
list of offers is `Offer.chosen_supported`): when the impostor's derived candidate is chosen,
a claim at hand with the claim id of `split` is about the site with the text generated for the
impostor, over a range that covers the bounds, at the level asked and without an
assumption. -/
theorem impostor_evidence {cs : List Assurance.Claim} {p : Assurance.Profile}
    {q : Quality.Requirement} {n : String} {d : Option Metric}
    (h : (selectWith p q
      ([impostorOffer].filterMap (Offer.toCandidate askProven boundsBoth cs "scale"))).decision =
        .chosen n d) :
    ∃ code, impostorOffer.code? "scale" = some (.ok code) ∧
      ∃ k ∈ cs, k.id = "scale.split.realizes" ∧ k.subject = some (subject .rust code.print) ∧
        k.status = .proven ∧ k.carried = [] := by
  obtain ⟨o, ho, _, code, _, hcode, k, hk, ⟨⟨hid, hsub⟩, _⟩, hlevel, hcarried⟩ :=
    Offer.chosen_supported h
  obtain rfl := List.mem_singleton.1 ho
  refine ⟨code, congrArg some hcode, k, hk, hid, hsub, ?_, hcarried⟩
  revert hlevel
  generalize k.status = st
  cases st <;> decide

/-! ## From the offers to the generated text

`Offer.select` gives the chosen offer, not a name, and `Offer.check` checks its plan: one list
of claims serves the selection and the check, and nothing here matches a name to a
realization. -/

/-- The selection among `offers`, then the check of the chosen offer's plan, with one list of
claims `cs`, under the request `req`, for the sites `available`. -/
def pipeline (req : Request) (cs : List Assurance.Claim) (available : List Site)
    (offers : List (Offer scale needBoth wordConvention)) :
    Except Selection.Decision (Option (Except (List Refusal) Code)) :=
  (Offer.select req boundsBoth cs "scale" further accuracyFirst offers).map
    (·.check req cs available boundsBoth "scale")

-- With the claims of `Examples`: `direct` is chosen, and its plan passes with the Rust text of
-- `direct`.
#guard match pipeline askProven claims [.rust, .wgsl] [splitOffer, fixedOffer, directOffer] with
  | .ok (some (.ok (.rust f))) => f.print == directRust
  | _ => false

-- `fixed` alone: its plan passes with the WGSL text of `fixed`.
#guard match pipeline askProven claims [.rust, .wgsl] [fixedOffer] with
  | .ok (some (.ok (.wgsl f))) => f.print == fixedWgsl
  | _ => false

-- Beside `split`, with only the claim of `split`: `split` is chosen and passes with its text.
#guard match pipeline askProven [splitClaim] [.rust] [impostorOffer, splitOffer] with
  | .ok (some (.ok (.rust f))) => f.print == splitRust
  | _ => false

-- A claim about another offer's code: with only the claim of `split`, the impostor is refused
-- by the selection, and no plan is checked.
#guard match pipeline askProven [splitClaim] [.rust] [impostorOffer] with
  | .error .refused => true
  | _ => false

/-- The name of the offer that the selection chooses among `offers`, under the request `req`. -/
def chosenName (req : Request) (cs : List Assurance.Claim)
    (offers : List (Offer scale needBoth wordConvention)) : Except Selection.Decision String :=
  (Offer.select req boundsBoth cs "scale" further accuracyFirst offers).map (·.chosen.name)

-- The choice below does not depend on the sites or on the further requirements of the request.
#guard match chosenName askProven claims [splitOffer, fixedOffer, directOffer] with
  | .ok n => n == "direct"
  | .error _ => false

-- What the selection does not examine. The site: `direct` is chosen, and its plan is refused
-- when Rust is not available.
#guard match pipeline askProven claims [.wgsl] [splitOffer, fixedOffer, directOffer] with
  | .ok (some (.error rs)) => rs == [.siteUnavailable .rust]
  | _ => false

/-- A further requirement that no claim at hand meets. -/
def reviewed : Further := { requirement := { claim := "scale.reviewed", required := .proven },
                            level := .proven }

/-- The request `askProven` with the further requirement `reviewed`. -/
def askReviewed : Request := { evidence := .proven, further := [reviewed] }

-- The further requirements of the request: the selection, under the profile `further` of
-- `askProven`, chooses `direct`, and its plan is refused on `reviewed` alone.
#guard match chosenName askReviewed claims [splitOffer, fixedOffer, directOffer] with
  | .ok n => n == "direct"
  | .error _ => false

#guard match pipeline askReviewed claims [.rust, .wgsl] [splitOffer, fixedOffer, directOffer] with
  | .ok (some (.error rs)) => rs == [.unmetAssurance reviewed.requirement]
  | _ => false

/-! ## The impostor with allowed assumptions

`selectWithAllowing` asks a derived candidate its own requirement too, with no assumption
allowed, whatever the profile allows. These are the regressions of the integration of the
selection with allowed assumptions with the own requirements of derived candidates: before
the allowing path asked the own requirements, the impostor was chosen on the claim of
`split` alone. -/

/-- The profile of the request, each further requirement allowing `allowed`. `askProven` has
no further requirement, so this profile is empty whatever `allowed` is: the guards below run
the allowing path with an empty profile, where only the own requirements are asked. That an
own requirement allows no assumption under every allowing profile is a theorem
(`impostor_evidence_allowing` below, and `Candidate.excludedAllowing_of_own_unsatisfied`). -/
def furtherAllowing (allowed : List String) : Assurance.AllowingProfile :=
  further.map fun r => { toRequirement := r, allowed }

-- With nothing allowed, the allowing path records what the plain path records.
#guard (selectWithAllowing (furtherAllowing []) accuracyFirst
    (derive [splitClaim] [impostorOffer])).record ==
  selectWith further accuracyFirst (derive [splitClaim] [impostorOffer])

-- Alone, with only the claim of `split`: refused on the allowing path (empty profile).
#guard (selectWithAllowing (furtherAllowing ["sqrtModel"]) accuracyFirst
    (derive [splitClaim] [impostorOffer])).record.decision == .refused

-- Beside `split`: `split` is chosen.
#guard (selectWithAllowing (furtherAllowing ["sqrtModel"]) accuracyFirst
    (derive [splitClaim] [impostorOffer, splitOffer])).record.decision == .chosen "split" none

-- The requirement refused is the impostor's own requirement, with nothing allowed.
#guard ((selectWithAllowing (furtherAllowing ["sqrtModel"]) accuracyFirst
    (derive [splitClaim] [impostorOffer])).refusals.map fun e => (e.1, e.2.map (·.1))) ==
  [("impostor", [{ toRequirement := impostorAsked }])]

/-- **The impostor is chosen only on a claim about its own text, with allowed assumptions
too.** As `impostor_evidence`, for `selectWithAllowing` under every allowing profile. -/
theorem impostor_evidence_allowing {cs : List Assurance.Claim}
    {p : Assurance.AllowingProfile} {q : Quality.Requirement} {n : String} {d : Option Metric}
    (h : (selectWithAllowing p q
      ([impostorOffer].filterMap (Offer.toCandidate askProven boundsBoth cs "scale"))
        ).record.decision = .chosen n d) :
    ∃ code, impostorOffer.code? "scale" = some (.ok code) ∧
      ∃ k ∈ cs, k.id = "scale.split.realizes" ∧ k.subject = some (subject .rust code.print) ∧
        k.status = .proven ∧ k.carried = [] := by
  obtain ⟨o, ho, _, code, _, hcode, k, hk, ⟨⟨hid, hsub⟩, _⟩, hlevel, hcarried⟩ :=
    Offer.chosen_supported_allowing h
  obtain rfl := List.mem_singleton.1 ho
  refine ⟨code, congrArg some hcode, k, hk, hid, hsub, ?_, hcarried⟩
  revert hlevel
  generalize k.status = st
  cases st <;> decide

/-! ### Selection time and plan time

The selection with allowed assumptions allows an assumption in a further requirement of the
request when its profile says so; `Plan.check` checks every requirement with
`Assurance.check`, which allows none. A candidate chosen on an allowed assumption is then
refused by the check of its plan. The own requirement allows nothing at either time. -/

/-- A further requirement about the subject `review`. -/
def reviewedAbout : Further :=
  { requirement := { claim := "scale.reviewed", required := .proven, subject := some "review" },
    level := .proven }

/-- The request `askProven` with the further requirement `reviewedAbout`. -/
def askReviewedAbout : Request := { evidence := .proven, further := [reviewedAbout] }

/-- A proven claim about `review` that names the assumption `reviewModel`. -/
def reviewAssumed : Assurance.Claim :=
  { id := "scale.reviewed", status := .proven, evidence := "", scope := "", premises := [],
    assumptions := ["reviewModel"], subject := some "review" }

/-- The further requirements of `req`, each allowing `allowed`. -/
def allowingOf (req : Request) (allowed : List String) : Assurance.AllowingProfile :=
  req.further.map fun f => { toRequirement := f.requirement, allowed }

-- With `reviewModel` allowed, the selection chooses `direct`.
#guard (selectWithAllowing (allowingOf askReviewedAbout ["reviewModel"]) accuracyFirst
    (derive (reviewAssumed :: claims) [splitOffer, fixedOffer, directOffer])).record.decision ==
  .chosen "direct" (some Metrics.divisions)

-- With nothing allowed, it refuses every candidate.
#guard (selectWithAllowing (allowingOf askReviewedAbout []) accuracyFirst
    (derive (reviewAssumed :: claims) [splitOffer, fixedOffer, directOffer])).record.decision ==
  .refused

-- The plan of `direct` is refused on that further requirement: `Plan.check` allows nothing.
#guard match directOffer.fit with
  | .fits h =>
    match Plan.check askReviewedAbout (reviewAssumed :: claims) [.rust, .wgsl]
        ⟨directOffer.chosen, h⟩ directOffer.lowering boundsBoth "scale" with
    | .error rs => rs == [.unmetAssurance reviewedAbout.requirement]
    | .ok _ => false
  | .unfit _ _ => false

end Evidentc.Realization.OfferExamples
