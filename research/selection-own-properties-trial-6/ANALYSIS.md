# Why the selection change cannot yet be placed, and what would remove the blocker

Status: analysis and design only. Nothing here changes a registered verdict. Trials 4 and 5
remain **refuted as registered** for S (the change of `Candidate.profile` to
`c.own ++ p.map (retarget c.subject)` in `Evidentc/Realization/Select.lean`, draft #828, the
kind-5b scope change of `realization-selection/select` in draft #853). This file re-describes
their mutation outcomes by mechanism, explains why the same refutation recurs, and compares ways
to make the next trial able to hold without loosening any rule.

References are `path:line` at these commits:

| Short name | Commit | Contents |
| --- | --- | --- |
| T4-pre | `19d6880` | `research/realization-offer-trial/PREREGISTRATION.md` (trial 4) |
| T4-log | `19d6880` | `research/realization-offer-trial/results/c82823c.log` (trial 4 run log) |
| T4-rec | `19d6880` | `docs/incubation/realization-offer.md` (trial 4 record, with Correction) |
| T5-pre | `92b53fd` | `research/realization-offer-trial-2/PREREGISTRATION.md` (trial 5, Amendments 1-2) |
| T5-res | `92b53fd` | `research/realization-offer-trial-2/results/RESULTS.md` |
| T5-S | `92b53fd` | `research/realization-offer-trial-2/OfferTrial/T5S.lean` |
| Sel-E | `eb2b02f` | `Evidentc/Realization/Select.lean` (the head trial 5 judged) |
| Policy | `e810e5f` (main) | `docs/placement-policy.md`, version 7 |

## 0. Where the requirement comes from

Placement policy V7 has **no clause about mutations**: the word occurs only in the description of
the destination `test-infrastructure` (Policy:40). What the policy requires of the change is:

- a trial "in which code outside the result's own modules uses the result and checks what it
  states", recorded and reviewed (Policy:58), with incubation holding when the record has a trial
  with every item (Policy:81-86), and each theorem marked changed or new staying within what a
  trial tried (Policy:86);
- for kind 5b, "a trial of the extended responsibility, as for a new result" (Policy:287);
- for `evidentc-core`, claims at status `proven` (Policy:200); no update relaxes a criterion or
  drops a guarantee (Policy:291, :294);
- a proof that does not compile is invalid evidence, not a refutation (Policy:218).

The rule that **a control not caught falsifies the prediction it serves**, and the counting of
mutations, are the trials' own preregistered verdict rules (T4-pre:797, :825, :834-838;
T5-pre:394, :414-446, :597-616), adopted under the maintainer's decisions to keep trial 4's
refutation, to distinguish "a proof of a true theorem broke" from "a false property was
detected", and never to relax a criterion for the trial's convenience (T5-pre:41-45). The experiment acceptance policy
(`docs/experiment-acceptance-policy.md`) mentions mutants in its criteria A-observed and A-oracle,
but it governs changes under `experiments/` and only reports, so it is not the source either. #853
treats "a trial holds" as the condition for leaving Draft. The blocker is therefore a
preregistered verdict that no trial has yet met, not a policy clause that the change fails.

## 1. Classification of every mutation outcome

Classes, exactly one per row:

- **A**: a theorem's statement is false under the mutation, and that theorem's failure detected
  the defect (the theorem named);
- **B**: the mutation made an existing proof fail to elaborate while the statement stays true
  (a build failure, not a semantic catch);
- **C**: an independent executable check (a control on a copy, an oracle, an instrument)
  detected a difference;
- **not caught**, **incomplete**.

Classes are defined per theorem, but they are applied per pair (mutation, prediction). **A pair is
B when its error set holds no theorem that is false under the mutation and about that
prediction's property**, even if the error set holds a false theorem about another prediction. So
L6/P4 and L6/P8 are B, although L6's error set holds `excluded_of_no_own_claim_about`, which is
false under L6 and is about P3.

In Lean a false theorem also shows as a build failure, so A and B are told apart only by whether
the failing statement is false under the mutant. The column "how falsity is shown" says whether
that was a proof (a negation theorem) or a judgement written in the log.

### Trial 4 (verdict per mutation, as registered; T4-pre:816-825, Amendment 2 T4-pre:1054-1075)

| Mutation | Commit | Registered outcome | Class | Theorem, how falsity is shown | Reference |
| --- | --- | --- | --- | --- | --- |
| M1 `toCandidate` sets `own := []` | C2 | caught by proof | A | `Offer.toCandidate_spec` (clause `c.own = [...]`); judged in the log | T4-log:1810-1814 |
| M2 subject from the name | C2 | caught by proof (P11) | A | `Offer.toCandidate_spec` (clause on `c.subject`); judged | T4-log:1816-1818 |
| M3 site filter dropped | C6a | caught by proof | A | `Offer.feasibleCandidate_spec` (clause `site ∈ available`); judged | T4-log:1820-1822 |
| M4 further requirements dropped | C6a | caught by proof | A | `Offer.feasibleCandidate_spec`, `Offer.feasibleCandidate_of_code` (`own = Plan.requirements ...`); judged | T4-log:1824-1829 |
| M5 tie branch returns first tied | C6a | caught by proof (P21(a)) | A | `Offer.selectFeasible_perm` (order independence); judged | T4-log:1831-1835 |
| M6 `profile := p.map (retarget c.subject)` | C1 | caught by proof (P3, P8) | A | `Candidate.excluded_of_no_own_claim_about` (P3(b)); judged. The P8 part rests on `selectWith_chosen_supported` by name; trial 5 recorded, without re-judging, that this theorem stays true under M6 (B) | T4-log:1787-1791; T5-pre:492-498; T5-res:171-173 |
| M7 profile first, then `own` | C1 | not built, **not caught** | B | error set {`excluded_of_no_claim_about`, `excluded_of_no_own_claim_about`, `profile_of_own_nil`, `selectWith_chosen_supported`}, all true under M7 | T4-log:1793-1800; T4-rec:88, :150-156 |
| M8 own requirements retargeted | C1 | not built, **not caught** | B | error set {`excluded_of_no_own_claim_about`, `profile_of_own_nil`}, both true under M8 | T4-log:1802-1808; T4-rec:88, :150-156 |

Other trial 4 controls: the extra-axiom controls at C1, C2, C6a were flagged (C, instrument);
oracle A agreed with the product on the grids (C), but was never run against a mutant, because
none of M1-M5 built (T4-log:1837); P1 is **incomplete** (tool E's self-test, T4-rec:157-159 and
Correction T4-rec:205-212). Guard twins test the guards, not the product, and are not mutation
outcomes.

### Trial 5 (verdict per mutation and prediction; T5-pre:402-462, Amendments 1-2 T5-pre:698-797)

| Pair | Registered outcome | Class | Theorem, how falsity is shown | Reference |
| --- | --- | --- | --- | --- |
| L6 (= M6), P3 | **caught** | A | `excluded_of_no_own_claim_about` in the error set; falsity **proved** by the negation theorem N6-P3 (axioms `propext`, `Classical.choice`, `Quot.sound`) | T5-res:52; T5-S:230-236; T5-pre:721-728, :792-797 |
| L6, P4 | not built, **not caught** | B | no theorem about P4's property in the error set; no negation registered | T5-res:53 |
| L6, P8 | not built, **not caught** | B | `selectWith_chosen_supported` (named by P8) stays true; overriding rule | T5-res:54; T5-pre:419-424, :443-446 |
| L7 (= M7), P4 | not built, **not caught** | B | `excluded_of_no_claim_about`, `excluded_of_no_own_claim_about`, `selectWith_chosen_supported` true; `profile_eq` excluded by rule | T5-res:55 |
| L8 (= M8), P3(c) | not built, **not caught** | B | `excluded_of_no_own_claim_about` true (its hypothesis `r.subject = some s`); `profile_eq` excluded | T5-res:56 |

Other trial 5 outcomes:

- **C, counted in addition, never in place of the L pairs** (T5-pre:502-503, T5-res:116-118):
  W6, W7, W8, W6-P8, W8-P8 all caught on the copy `factsVia profileMk` (T5-res:108-114); the
  discrimination proofs D6, D7, D8, D6-P8, D8-P8 about the copy elaborate (T5-res:97; T5-S:189-
  209). They are proofs, but about wrapper definitions, not the library, so they are C here.
- **Rule F, post hoc, enters no verdict**: `Candidate.profile_eq` is false under L6, L7 and L8
  (F2_6, F2_7, F2_8), but it restates the definition and discriminates no property (T5-res:153-
  173; T5-pre:464-490).
- **C, instrument**: the extra axiom at E was flagged (T5-res:99).
- **Incomplete**, in run 1, the registered run: the text checks P1b(a), U1(a), U2(a), U3(a)
  (deviation D3, T5-res:193-207). These are not mutation outcomes; they make the unit 5 mapping
  and U3 incomplete (T5-res:35-38).

### Counts

| | A | B (not caught) | C | incomplete |
| --- | --- | --- | --- | --- |
| Trial 4 mutations (8) | 6 (M1-M6; falsity judged, not proved) | 2 (M7, M8) | — | — |
| Trial 5 pairs (5) | 1 (L6/P3, proved by N6-P3) | 4 | — | — |
| Other controls | — | — | trial 5: 5 W caught, 5 D proofs; extra axiom flagged in both trials | trial 4: P1; trial 5 run 1: 4 text checks |

Every not-caught outcome in either trial is class B. No mutation of `Candidate.profile` that
keeps own requirements at all (M7/L7, M8/L8), and no pair of L6 other than P3, has an A outcome.
The only A outcomes for the profile are where a library theorem pins an own requirement with a
stated subject (M6/L6 through `excluded_of_no_own_claim_about`).

## 2. The structural cause

The refutations follow from the **theorem set of `Select`**, not from the behaviour of the code:
every guard holds, and every W control shows the product's values on the registered cases
(T5-res:84-98, :106-114). Trial 5 predicted its own refutation before it ran (T5-pre:447-462).
The theorems that a mutation of `Candidate.profile` can reach fall into four groups, and none of
them can be false under L7, L8, or L6 for P4 and P8:

1. **Statements relative to the definition.** `Candidate.meets_of_exclusions_nil` (Sel-E:1428),
   `selectWith_chosen_meets` (Sel-E:1448), `Candidate.excluded_of_unmet` (Sel-E:1742) and
   `Selection.Admitted.meets` (Sel-E:1858) conclude `Assurance.check c.claims (c.profile p) = .met`
   or assume its negation. Whatever `Candidate.profile` is, these stay true. They state that the
   selection agrees with the profile, never what the profile is.
2. **Order-free, subject-stating statements.** `excluded_of_no_own_claim_about` (Sel-E:1765)
   needs `r.subject = some s`, which `retarget` leaves unchanged, and it is a membership
   statement. `excluded_of_no_claim_about` (Sel-E:1751) and `selectWith_chosen_supported`
   (Sel-E:1813) quantify over `r ∈ p` only. So these are true under a reordering (L7), under
   retargeting own requirements (L8), and, except the first, under dropping them (L6).
3. **A restatement.** `Candidate.profile_eq` (Sel-E:1405) is the only theorem that fixes the order
   and the "as written", and it is false under **every** change of the value. Trial 4's Amendment
   2 excludes it (T4-pre:1066-1070), and trial 5 shows it discriminates no property
   (T5-res:171-172).
4. **Proofs that follow the shape.** The proofs use `List.mem_append_left`/`_right` on the
   `own ++ ...` form and `rfl` (Sel-E:1405-1424, :1771, :1822). Any change of the shape breaks
   them. Every change of `Candidate.profile`'s value also falsifies `profile_eq` (proved by `rfl`).
   So every such mutant library fails to build, L6 to L8 among them. This sentence does not cover a
   mutant of `retarget` or of another definition, and such a mutant could build. When it fails, no guard ever runs against it
   (T5-res:120-121, :267), and the trials' rule "a mutation that builds is judged by the guards"
   is never used. In addition, a theorem proved through a lemma that failed is elaborated with
   `sorryAx` and leaves the error set (T5-res:71-73). A false theorem can be hidden in this way.

The properties that the new scope sentence of #853 states are that the own requirements are
included, that each is asked **as written**, and that they come **then** before the profile `p`.
Predictions P3(c), P4 and P8 test the last two, and the inclusion for own-met. The library has
no theorem that states the last two, except `profile_eq` (group 3). So every mutant that breaks
only those properties breaks proofs of true statements (group 4) and is class B. Under the
registered rules (strict reading, overriding rule, per prediction) a B outcome is never counted
as caught. The refutation therefore comes back each time, whatever the harness. **The cause is
an assurance gap: the extended responsibility has no theorems that state it**, and the shape of
the proofs makes every mutant a build failure, so the gap shows only as class B.

## 3. Ways to remove the blocker

The sketches give signatures only. `Profile`, `Requirement` and `failing` are
`Assurance.Profile`, `Assurance.Requirement` and `Assurance.failing`
(`std/Evident/Verification/Assurance.lean`; `failing` filters the profile in its order).

### (1) Property theorems that are false under each mutant (outcome A), within the current rules

Add theorems to `Select.lean` (same module as `Candidate.profile`, so that they are elaborated in
a mutant build). Each is stated through `Candidate.facts`, the only reader of the profile, and
each is about one property that a prediction names:

```lean
-- P3(b), P3(c) "about": an own requirement unsatisfied as written excludes (false under L6, L8; true under L7)
theorem Candidate.excluded_of_own_unsatisfied {c : Candidate} {r : Requirement}
    (hr : r ∈ c.own) (h : ¬ r.Satisfied c.claims) : exclusions q (c.facts p) ≠ []
-- P3(a), P3(c) "bare": own requirements met as written, and p as asked, give `met` (false under L8; true under L6, L7)
theorem Candidate.assurance_met_of_satisfied {c : Candidate}
    (hown : ∀ r ∈ c.own, r.Satisfied c.claims)
    (hp : ∀ r ∈ p, (Selection.retarget c.subject r).Satisfied c.claims) :
    (c.facts p).assurance = .met
-- P4: the unmet own requirements come first, as written (false under L6, L7)
theorem Candidate.unmet_own_first {c : Candidate} {f : List Requirement}
    (h : (c.facts p).assurance = .unmet f) : failing c.claims c.own <+: f
-- P4: then the unmet requirements of p, as asked, in p's order (false under L7; true under L6, L8)
theorem Candidate.unmet_profile_last {c : Candidate} {f : List Requirement}
    (h : (c.facts p).assurance = .unmet f) :
    failing c.claims (p.map (Selection.retarget c.subject)) <:+ f
-- P8: a candidate without a reason meets its own requirements (false under L6, L8; true under L7)
theorem Candidate.own_met_of_exclusions_nil {c : Candidate}
    (h : exclusions q (c.facts p) = []) : Assurance.check c.claims c.own = .met
```

In the trial, for each registered pair (Lk, Pj), a **negation theorem** in the style of N6-P3
proves the statement false with the mutant profile in place:

```lean
def Stmt_ownFirst (F : Profile → Candidate → Selection.Facts) : Prop :=
  ∀ p c f, (F p c).assurance = .unmet f → failing c.claims c.own <+: f
theorem N7_P4 : ¬ Stmt_ownFirst (factsVia profileM7)      -- at P4's case fff
theorem Sel_ownFirst : Stmt_ownFirst (factsVia profileX1)  -- selectivity: true for a different profile
```

`factsVia profileMk` is, by the text of `Candidate.facts`, exactly what `c.facts p` becomes under
Lk. Because the statements read the profile only through `Candidate.facts`, this needs **no
assumption about `selectWith`**, unlike the W controls (T5-pre:539-543). A mechanical identity
check ties the abstracted statement `Stmt_j (fun p c => c.facts p)` to the library theorem's
type (the expressions are compared after unfolding `Stmt_j` and β-reduction).

- *Policy clauses met:* Policy:58 (the trial checks what the result states); Policy:200 (each new
  claim is a library theorem, `proven`); Policy:86 (the new theorems are marked new in the
  mapping and are what the trial tries); Policy:284-285 (theorems within the responsibility that
  #853 sets); Policy:291 (nothing is relaxed or dropped: only theorems are added). It changes no
  policy or evaluator file.
- *Cost:* low to moderate. About five theorems and a regenerated axiom shard at a research commit
  E′ whose parent is #828's head, about ten negation and selectivity theorems in the trial, and the
  harness of trial 5 reused. P1, P1b, P2-P10 and P40 are re-run at E′. #828's head changes only if
  the maintainer later adopts E′.
- *Risk that the evidence is disallowed:* low to moderate. (a) A reviewer may read
  `unmet_own_first` as a restatement like `profile_eq`. The selectivity theorems answer this: a
  profile with a different value under which the statement stays true. (b) If a new theorem is
  proved through `profile_eq` or another lemma that fails, it is elaborated with `sorryAx` and
  leaves the error set, so the counting rule makes its pair not caught; a proof-style rule and a descriptive direct-proof check (DP) guard against it.
  (c) The precedent is good: N6-P3 is exactly this mechanism, and it was accepted as registered
  evidence (T5-pre:721-728).

A variant, **(1b) robust proofs so that mutants build**, would let the guards run against a
mutant library (the registered "a mutation that builds" path). It needs every theorem that the
mutant falsifies removed or weakened, `profile_eq` among them. That makes the library state
less, it depends on automation working for both shapes, and it cannot help L6 (whose
`excluded_of_no_own_claim_about` is false). It is not recommended.

### (2) Correspondence to an independent specification

```lean
structure AskedSpec (c : Candidate) (p : Profile) (L : Profile) : Prop where
  own_first : c.own <+: L
  rest      : L.drop c.own.length = p.map (Selection.retarget c.subject)
theorem Candidate.profile_spec : AskedSpec c p (c.profile p)
def selectSpec (p : Profile) (q : Quality.Requirement) (ks : List Candidate) : Selection.Record → Prop
theorem selectWith_spec : selectSpec p q ks (selectWith p q ks)
```

- A **decision-level** `selectSpec` (minimal admitted candidate under the order, membership, own
  requirements met) is order-free. It is true under L7, so it cannot catch P4. The spec must
  include the record, with the order of `unmetAssurance`.
- A **complete** characterization of a deterministic function is logically equivalent to its
  defining equation (`AskedSpec` has a unique solution). `profile_spec`, or `selectWith_spec`
  with a record-level spec, is then false under **every** mutant, as `profile_eq` is. By trial
  5's rule it discriminates no property (T5-res:171-172; T4-pre:1066-1070). To count per
  prediction, it must be split into clauses, one per property, and that is option (1).
- *Policy clauses:* the same as (1), if the clauses are library theorems. Independence of the
  spec (for example written from oracle A's `SELECT_SPEC.md`) is a reviewer's judgement, which
  no check enforces.
- *Cost:* high. A spec of `selectWith` with its records, and proofs of the correspondence.
- *Risk:* medium to high. The objection of non-discrimination for a monolithic correspondence,
  and doubt that the spec is independent when it is written next to the definition.
- *Value:* it is the best long-term evidence that the implementation is right. It is worth doing
  later, as clauses that each state one property.

### (3) A small checked core with an independent reference or oracle

```lean
def refAsked (own p : Profile) (s : String) : Profile   -- written independently (a fold)
theorem profile_agrees_ref : ∀ p c, c.profile p = refAsked c.own p c.subject
-- or: oracle A (Python) compared with the product on a grid, or the W controls on a copy
```

- An in-Lean `profile_agrees_ref` is again a full equation, as non-discriminating as `profile_eq`.
- An external oracle, or a check on a copy, is **class C**. A mutant library does not build, so
  an oracle can be compared only with a copy. This is the evidence that #853 says is "different
  evidence": part (b), not part (a), of the registered verdict (T5-res:116-118; T5-pre:502-503).
- *Policy clauses:* Policy:58 and the observed criteria (Policy:195). It does not meet part (a)
  of the registered verdict.
- *Cost:* moderate (oracle A and the W harness exist). *Risk:* high that it is disallowed for
  part (a) without a change of rules, which is option (4).

### (4) A change of the criteria (only if 1-3 fail)

To count class C (W controls or oracles on a copy) for part (a) would be a **relaxation** of the
preregistered counting rule. That runs against the maintainer's decision not to relax for the
trial's convenience (T5-pre:41-45). It could be made in only two ways:

- (i) in the next trial's preregistration, stated in full as a relaxation, with the maintainer's
  approval, before any result; or
- (ii) as a policy rule (change kind 7, Policy:289, approved on its own in a pull request that
  makes no update; condition 5, Policy:320). For example, a process rule in Incubation that
  defines when a control on a copy, tied by a bridge such as B1, counts as catching a mutation.

*Effect on placed units:* records and assessments bind to their own commit and policy version
(Policy:79, :213). A process rule under Incubation changes no placed unit. A new **criterion**,
however, would be assessed for every unit at its next update, and "an update adds no gap"
(Policy:295) could then block updates of units that are already placed. If (4) is ever needed,
it should be a process rule, not a criterion. It is not needed if (1) works.

### Comparison

| | Turns B into A | Policy clauses | Cost | Risk of being disallowed |
| --- | --- | --- | --- | --- |
| (1) property theorems + negation + selectivity | yes, per pair | :58, :86, :200, :284-285, :291 | low-moderate | low-moderate (restatement; sorry hiding) |
| (2) correspondence to a spec | only when split into clauses | the same | high | medium-high (non-discrimination) |
| (3) core + oracle or copy | no (class C) | :58, :195 | moderate | high for part (a) |
| (4) rule change | n/a (relaxation) | kind 7, :289, :320 | approval | it is the relaxation itself |

## Recommendation

**Option (1).** Write five property theorems into `Select.lean` at a research commit E′:
`excluded_of_own_unsatisfied`, `assurance_met_of_satisfied`, `unmet_own_first`,
`unmet_profile_last` and `own_met_of_exclusions_nil`.

- E′ is on the research branch `claude/select-own-properties`, and its parent is #828's head
  `eb2b02f`.
- #828's head is not changed. The branch is kept reachable while the record relies on it.
- Each theorem reaches `Candidate.profile`'s body only by `show` or `change`, and never through
  `profile_eq`.

Then run trial 6. Its statements are fixed before E′ is written, and it is registered with
Amendment 0 after E′, before any trial code.

In trial 6, a registered pair (Lk, Pj) is caught only by outcome A, and only if all of these hold:

- the library theorem that states Pj's property is in Lk's error set;
- a negation theorem proves it false with Lk's profile;
- an identity check ties the negated statement to the library theorem's type;
- a selectivity theorem, itself checked by a negative control against a restatement, shows that
  the theorem is not a restatement.

For L6/P3, trial 5's N6-P3 path is recorded in addition, never alone.

The changes to the rules are all stricter than trial 5:

- Trial 5's part (b) is kept in full.
- The pair L8/P8 is added.
- The held-out mutants K1 and K2 are registered, to show how far the five theorems cover #853's
  scope sentence.

This uses only the mechanism that trial 5 already accepted (N6-P3). Options (2) and (3) are kept
for later, as additional evidence. The draft preregistration is `trial6-prereg-draft.md`.

**Needs the maintainer first.** These consequences arise only if the maintainer later adopts E′
into #828, carrying E′'s `Select.lean` blob unchanged:

- five public theorem names are added;
- `Select.lean`'s blob moves away from `eb2b02f`, to which earlier reviews are bound;
- the unit 5 mapping becomes a later trial's work.

If E′'s blob is not carried unchanged, trial 6 does not map to the head to be placed.

Also, #853 returned the case to the maintainer as a question of criteria, and this is a different
path. The analysis and the draft are shown to the maintainer before E′ is written. The main session
commits on the research branch, and the trial runs there under a Draft pull request. Nothing
merges before the maintainer's review.

Trials 4 and 5 stay refuted as registered for S. A holding trial 6 would be a new trial of the
new head. It would not re-read either refutation, and the record would hold all three. Whether
to approve #853 remains the maintainer's decision.

## Changes after review

These changes answer the independent review of the first version. No verdict and no rule
changed.

- **Classification (finding 13).** Section 1 now says how classes defined per theorem apply per
  pair. L6/P4 and L6/P8 are B because their error sets hold no false theorem about *their*
  property.
- **Wording and citations (finding 14).**
  - The citation of the maintainer's decisions is now T5-pre:41-45.
  - The sentence "every mutant library fails to build" is narrowed to changes of
    `Candidate.profile`'s value, through `profile_eq`.
  - One sentence now places the experiment acceptance policy.
- **The recommendation (findings 1 to 12).** It now carries the review's strictness additions and
  the need for the maintainer's sight first (finding 3). Their details are in the draft
  preregistration's own "Changes after review".
- **Re-review.**
  - E′ is now a commit on the research branch `claude/select-own-properties` with parent
    `eb2b02f`. #828's head is unchanged.
  - The maintainer's item is conditional on adopting E′ with its `Select.lean` blob unchanged.
  - The proof-style wording is `show`/`change` only.
  - The held-out mutants are renamed K1 and K2.
