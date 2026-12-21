# Context of the assurance policy design

This file records the state of the code when the design
[`docs/assurance-policy.md`](../../docs/assurance-policy.md) was written. The design describes
the final form only; what is built, what is a draft and where the existing code departs from the
design are here. It is a research record and may go out of date.

## State

- The Lean in the design is a sketch of signatures and propositions. It has not been built.
- `main` is at 357c838. Several pieces the design builds on are in pull requests that are not
  merged:
  - [Derive selection candidates from realizations](https://github.com/kamiazya/takakazu/pull/828)
    (`Candidate.own`, `Offer`, `Offer.toCandidate`);
  - [Select with an explicit set of allowed assumptions](https://github.com/kamiazya/takakazu/pull/829),
    head ff60cbd (`selectWithAllowing`, `Candidate.allowingProfile`, `Candidate.factsAllowing`,
    `Candidate.refusals`, `Candidate.adopted`, `AllowingRecord`);
  - the feasible selection of #847 (`Offer.feasibleCandidate`, `Offer.Selected`,
    `Offer.selectFeasible`);
  - [Ask a candidate's own requirements on every selection path](https://github.com/kamiazya/takakazu/pull/848),
    whose integration commit 04d801f stacks #828, #829 and #834 and is the base B0 of the
    preregistration.

## The counterexample in code

On the integration commit 04d801f (`Evidentc/Realization/OfferExamples.lean`, section
"Selection time and plan time"), the request `askReviewedAbout` has one further requirement,
`reviewedAbout`: claim `scale.reviewed`, level `proven`, subject `review`. The only claim with
that id is `reviewAssumed`: `proven`, about `review`, naming the assumption `reviewModel`.

```lean
-- With `reviewModel` allowed, the selection chooses `direct`.
#guard (selectWithAllowing (allowingOf askReviewedAbout ["reviewModel"]) accuracyFirst
    (derive (reviewAssumed :: claims) [splitOffer, fixedOffer, directOffer])).record.decision ==
  .chosen "direct" (some Metrics.divisions)

-- The plan of `direct` is refused on that further requirement: `Plan.check` allows nothing.
#guard match directOffer.check askReviewedAbout (reviewAssumed :: claims) [.rust, .wgsl]
    boundsBoth "scale" with
  | some (.error rs) => rs == [.unmetAssurance reviewedAbout.requirement]
  | _ => false
```

## Where each reused piece lives today

| Piece | Where it lives on 357c838 or in a draft |
| --- | --- |
| `Assurance.*` (requirements, claims, `check`, `checkAllowing` and their theorems) | `std/Evident/Verification/Assurance.lean` on `main` |
| `Evidentc.Level`, `parseAllowingRequirement` | `Evidentc/Claim.lean` on `main` |
| `Further`, `Request`, `Plan.*`, `Lowering.range` | `Evidentc/Realization/Plan.lean` on `main` |
| `Selection.Candidate`, `retarget`, `select`, `Record`, `selectWith` | `Evidentc/Realization/Select.lean` on `main` |
| `Candidate.own : Assurance.Profile`, `Offer`, `Offer.toCandidate`, `Offer.ownRequirement_eq` | draft #828 |
| `Candidate.asked`, `Offer.chosen_supported_allowing` | draft #829 (re-stacked on #828) and #848 |
| `selectWithAllowing`, `selectRecordAllowing`, `Candidate.allowingProfile`, `factsAllowing`, `refusals`, `adopted`, `allowingVerdict`, `AllowingRecord`, `recordProfile` | draft #829 |
| `Offer.feasibleCandidate`, `Offer.Selected`, `Offer.selectFeasible`, `Offer.selectFeasible_ok` | draft #847 |

The design names `Offer.PolicySelected` because `Offer.Selected` is taken by #847.

## Where existing code departs from the design

Each item is code on `main` or in a draft that does not follow the principles of the design.
The design removes it on the policy path or leaves it as stated.

- **A caller profile that the plan never reads.** `Offer.select` and `Offer.selectFeasible`
  (drafts #828 and #847) take a caller `Assurance.Profile` `p` beside the request. `Plan.check`
  never reads it, so a requirement can be mandatory at selection and absent at plan time (the
  silent case). The policy path has no caller profile.
- **`Plan.check` returns `Code` only.** `Plan.check`, `Plan.toRust?` and `Plan.toWgsl?` return no
  policy and no adopted names. For the strict entries nothing is lost; the policy entries return
  `Generated`.
- **Own requirements fixed to allow nothing.** Draft #829's `Candidate.allowingProfile` writes
  `allowed := []` for every own requirement. It is the stage 1 meaning; the policy path gives the
  own claim `pol.ownAllowed`.
- **A flat, over-approximate adopted list.** Draft #829's `Candidate.adopted` is one list for all
  requirements, so it does not say which requirement allowed a name, and it may list a name the
  verdict does not need. `adoptedBy` keeps the list per requirement; the over-approximation is
  kept and stated (P4 of the design).
- **`Plan.admits` restates part of the judgement.** It tests `carried.isEmpty` and
  `Level.satisfiedBy` itself, tied back to the check by `Plan.check_admits`. `Plan.admitsUnder`
  keeps that link for every policy.
- **`selectRecordAllowing` repeats the body of `selectWith`.** Draft #829 writes the
  duplicate-subjects branch and the call of `select` a second time. `selectRecordWith` is the one
  body, and `selectWith` its strict case.
- **Levels `refuted` and `unknown` can be asked in a profile.** A caller `Assurance.Profile` can
  ask a level that a `refuted` or `unknown` claim meets. A `Policy` asks `Evidentc.Level` only
  (P6 of the design).
