# Applying a caller's profile to generation without losing it

Research notes, not a design decision: three designs for applying a non-empty caller profile
later, read from `claude/generate-offers` at `3f69531`. Nothing here is implemented; today a
non-empty profile refuses generation. Tags: **[code]** = read from the source; **[prop]** =
proposal.

## 0. What the code does today

- [code] `GenerationInput.profile : Assurance.Profile` has no default. `Offer.generate` matches on
  it, and `_ :: _` gives `.error .profileUnsupported` (`generate_profile`, `generate_ok_profile`).
  `selectChecked` refuses the same way and records `unrunRecord input.profile`
  (`feasibleRecord_profile`).
- [code] `Assurance.Requirement` = {claim, required : Status, subject?, domain?}. A `Profile` is a
  list of these. There is no field for an allowed assumption, a forbidden one, or a site.
- [code] Allowed assumptions exist only as `AllowingRequirement extends Requirement` with
  `allowed : List String := []`, checked by `checkAllowing`. Plain `check` is `checkAllowing` with
  nothing allowed (`check_met_iff_checkAllowing_nil`).
- [code] `Status` includes `refuted`, `unknown` and `assumed`, and `refuted` is the least status
  (`Status.ble .refuted _ = true`). A requirement whose `required` is `refuted` therefore asks for
  nothing: any claim with the id and subject meets it, a refuting one included. This does not make a
  refutation read as a stronger status, but a requirement met at that level carries no assurance,
  and a reader of "requirement met" could take it as some. `Further.level : Level` only allows
  `proven` and `tested` (`Further.asks_guarantee`). Any design below accepts only `proven` and
  `tested` levels in a profile.
- [code] What is checked per offer = `feasibleProfile` = `asks` (code link and entry claim, both
  with subject `subject site code.print` and domain `lowering.range bounds`) followed by `further`,
  as written. The selection runs `selectWith … []`. `Selection.retarget` sets a subject-less
  requirement's subject to `Candidate.subject`, and leaves its domain alone.
- [code] `Plan.check req claims available p l b name` checks `Plan.requirements` =
  `claimRequirement :: further`, built after `Plan.code?`, with the subject taken from the code it
  generates. It has no code link and no extra-profile parameter. So a profile applied only in the
  selection would never reach the step that returns code.
- [code] `GenerationRecord` has no profile field. `support` = `feasibleProfile` paired with
  `supportingClaims`. `Selection.Record.profile : Option Profile`. `reservedClaims` scans
  `request.further` for `codeLinkClaim = "code-link"`.

## 1. Where each kind of requirement is checked [prop]

| Kind | Per offer before selection | Selection | Plan.check | Result and record |
|---|---|---|---|---|
| Required level for a claim | yes, retargeted to the offer's subject and range | no (stays `[]`) | yes, retargeted inside, with the code it generated | met, listed in `support` with origin `profile i` |
| Allowed assumption | as part of the requirement it qualifies | no | yes, same list | the adopted names in the record |
| Forbidden assumption | yes, on the support of every requirement | no | yes | invariant on `support` |
| Site restriction | yes, as a drop (`siteExcluded`) | no | through `available ∩ sites` | site ∈ sites |

- Level: the evidence must be the offer's own claim, about its own text and range. Retargeting
  needs the code, which exists per offer and inside `Plan.check`. Checking it before selection makes
  a failure a drop naming the requirement; checking it again in `Plan.check` covers the only step
  that returns code, so no path skips the profile. The selection stays at `[]`, so no second verdict
  can disagree.
- Allowed assumption: a modifier of one requirement. Global, it would also relax the code link, the
  entry claim and `further`, which nobody asked for.
- Forbidden assumption: constrains every supporting claim, so it is checked over the whole support.
  Under strict checking it holds vacuously, but it is still checked and stated.
- Site restriction: eligibility, not evidence. A separate drop reason keeps "excluded by profile"
  apart from "not available".

## 2. Designs [prop]

### D1. Structured profile, applied per offer and in `Plan.checkUnder`

- Fields: `GenerationProfile {requirements : List ProfileRequirement, forbidden : List String,
  sites : Option (List Site)}`; `ProfileRequirement {claim, level : Level, subject?, domain?,
  allowed}`; `Plan.checkUnder (extra)` with `Plan.check := checkUnder []`; drop reasons
  `siteExcluded`, `forbiddenAssumption`; `GenerationRecord.profile`, `support` tagged by origin,
  `adopted`; `reservedClaims` also scans the profile.
- "Nothing dropped" theorem: (a) every result carries `input.profile` unchanged; (b) on success,
  every profile requirement, retargeted to the chosen site, code and range, is satisfied with its own
  allowed list, is in `support` with origin `profile i`, and is among what `Plan.checkUnder` checked
  to return the code; (c) no supporting claim carries a forbidden name, and only names allowed by its
  own requirement; (d) the site is in `sites` when given; (e) every refusal names the requirement,
  name or site behind it. Also `checkUnder_nil` and `generate_empty` (an empty profile is today's
  strict generation).
- Expressible: all four kinds. Not expressible: levels `refuted`, `unknown`, `assumed`; relaxing
  the code link or the entry claim.
- `further`: read as written, not retargeted, checked separately. A profile requirement with the
  code-link id refuses (`reservedClaim`), as for `further`.

### D2. Plain `Assurance.Profile` passed to `selectWith`

- Fields: none new. `feasibleRecord` passes `input.profile`; `Plan.check` gains `own : Profile`; a
  guard refuses `required ∉ {proven, tested}` and the code-link id.
- Theorem: (a), (b), (e) under strict satisfaction; failures appear as `Exclusion.unmetAssurance`,
  not as drops.
- Expressible: levels only. Two places for evidence failures; `retarget` does not set the domain;
  selection takes a non-empty profile again, which partly reopens the held own-requirements
  question.

### D3. Profile as `Further` entries for each offer, `Plan.check` unchanged

- Fields: `Offer.requestFor input f : Request` = the request with `further ++ profile retargeted to
  f's subject and range`; `check_of_selected`, `checkedCode` and `generate_ok` use it;
  `GenerationRecord.profile` with origins on `support`; validation when the entries are built.
- Theorem: as D1 (a), (b), (e) under strict satisfaction, plus `Plan.check (requestFor input
  g.chosen) … = .ok g.code` with the retargeted profile in `further`. Needs a lemma that the code
  used for retargeting is the code `Plan.check` regenerates.
- Expressible: levels only. Allowed assumptions keep refusing (strict by default); forbidden names
  either accepted as vacuous with a theorem, or refused until D1; sites as `available ∩ sites`.
- The record must keep the origin, or "as written" and "retargeted" become indistinguishable.

## 3. Recommendation and smallest first step [prop]

Aim for D1; start with D3 restricted to levels, since it changes neither the assurance model nor
`Plan.check`, and its theorems carry over to D1.

1. Split the profile into accepted and unsupported parts. Accept a requirement only if its level is
   `proven` or `tested` and its id is not the code-link id; until Q1 is answered, only if it states a
   domain or exactly the offer's range.
2. Any unsupported requirement refuses as today, with the requirements named
   (`profileUnsupported (unsupported : List Requirement)`); a code-link one is `reservedClaim`.
3. Accepted requirements get the D3 treatment; the record gains the profile and origins.
4. Prove (a), (b), (e), `generate_empty` and that any unsupported requirement refuses naming it;
   keep `generate_perm`.

Allowed and forbidden assumptions and sites cannot be stated in a plain `Profile`, so nothing of
them can be ignored before D1 adds the fields.

## 4. Open questions for the maintainer

- Q1: over what range is a requirement without one asked: the offer's own range, or none, matched
  exactly as `retarget` does today? This decides whether "no reuse from another input range" holds
  by construction.
- Q2: may an allowed assumption in the profile relax the code link or the entry claim? Proposed: no.
- Q3: a name both forbidden and allowed: refuse as a conflict, or forbidden wins? Under strict
  checking, is a forbidden list accepted as vacuous or refused?
- Q4: `sites = some []`: refuse every offer, or invalid input? The empty policy must be `none`.
- Q5: should `Selection.Record.profile` show the caller's profile (D2), or `some []` with the
  profile only in the generation record (D1, D3)?
- Q6: a requirement at level `refuted` asks for nothing (section 0). Should the shared policy
  restrict profiles to `proven` and `tested` for every caller of the assurance check?
- Q7: should a profile requirement that states a subject be accepted, since it duplicates
  `further`, or must a profile state no subject?
