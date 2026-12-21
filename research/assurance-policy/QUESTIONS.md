# Open questions on the assurance policy design

The design [`docs/assurance-policy.md`](../../docs/assurance-policy.md) takes one answer to each
question below so that it can be stated; each is open and is for the maintainer to decide.

1. Is the policy a type of its own (`Policy`), or are the allowed lists fields of `Request` and
   `Further`?
2. On the path to code, is the caller's selection profile removed, or kept beside the policy?
3. Is a preference that reads evidence (for example between `proven` and `tested`) in scope? If
   it is, where is it stated?
4. Does `adoptedBy` keep the over-approximation of draft #829, or list exactly what the serving
   claims carry?
5. Does `Refusal.unmetAssurance` keep its argument, or carry the allowed list and the reasons of
   `Assurance.Requirement.refusals`?
6. Which commit is the base of the trial, given that drafts #828, #847 and #829 are not merged:
   the integration commit 04d801f, or another?
7. Stage 2 makes allowed assumptions reach generated code, which is the first re-evaluation
   condition of #816. Does that re-evaluation come before stage 2, with it, or after it?
8. Where does the strict reference `PlanV0` live: only in the research package, or in the
   library as a pinned reference?
9. Hard constraints of `Quality.Requirement` exclude candidates at selection and are not read at
   plan time. Are they preferences, or mandatory requirements shared with the plan?
