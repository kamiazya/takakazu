# Evidence contracts: amendment to the P0 pre-registration

- Written: **2026-12-22T08:29Z** (UTC). It amends `PREREG.md` (commit `27aa269`), which is not
  edited. It responds to the independent review of that file (verdict "proceed after
  amendments"; findings B1, S1–S8, N1–N9). Still before any Lean file of this study exists and
  before any build. Everything here is a plan or a prediction.
- Precedence: where this file and `PREREG.md` differ, this file holds. Every change below is
  pre-run, so none is post hoc. An item not mentioned here is unchanged.
- `PREREG-P1.md` (`b05a6cf`) reuses P0 names. §12 lists the changes it has to follow.

## 0. Responses in short

| finding | response | where |
|---|---|---|
| B1 refutation precedence untested; lost in D and B-full | **accept**. The registered B-full stays as a column, predicted to lose it. D's id is redesigned (`cidR`), a B-full′ column is added, and KREF, KREF2, KREF3 and KSUP are added | §1, §2, §6 |
| S1 two product calls weaker than the product's precedence | **accept**. `support` is replaced by the product's own `Requirement.serves` on `e.claim`. KSR is added, and so is an anti-monotonicity property | §1 |
| S2 environment-row prediction wrong; two levels undefined | **accept**. The levels are defined and the predictions corrected | §3 |
| S3 S2 has no convention; `Use.env` against a plain profile; `Candidate.claims` | **accept**. `Use.conv` is added with a proof argument, plus K6-S2 and KENV-S2 (a product limit, reported). The claims are every claim of the evidence | §5 |
| S4 semantic witnesses only for the range row | **accept**. Honest witnesses are added for the handle, convention and accuracy rows. The reference row has none by construction, as stated | §4 |
| S5 range well-formedness | **accept**. Invariants, `intervalsSub` and its soundness lemma are added, and `Same` is called "sufficient" | §7 |
| S6 kind versus status | **partly accept**. `estimate` gets status `unknown`. `sampledRun` at `tested` is kept, as a stated limit handed to P1, because P1's `Method.status` maps a sampled pass to `tested`. K8f (a fabricated exhaustive record) is added as a reported limit | §8 |
| S7 `toolCompiled`, `directV` in no copied file | **accept**. Both are restated locally, with their sources | §9 |
| S8 both adapters; D's cache unused | **accept**. Every control is run on both adapters, and the threat to validity is stated. The fast path becomes a proved, used equivalence. An external cache stores evidence only | §10 |
| N1–N9 | accepted as listed in §11 (N2 is answered with a reason instead of a change) | §11 |

## 1. `Admit`, restated in the product's terms (B1, S1)

The registered `Admit` had two product calls: `support` (`adopts [e.claim] …`) and
`noRefutation` (`adopts all …`). `support` is replaced:

```lean
/-- Every claim of the evidence list; the product reads from these. -/
def claimsOf (evs : List (Evid m I)) : List Assurance.Claim := evs.map (·.claim)
structure Admit (evs : List (Evid m I)) (r : EContract m I) (lv : Level) : Prop where
  -- as an existential: ∃ e ∈ evs, ...
  serves  : Serves e r                                   -- the contract (research)
  eServes : (askFor e r lv).toReq.toRequirement.serves good (claimsOf evs) e.claim = true
                                                         -- product `Requirement.serves`: e itself
                                                         -- supports, is good, and no claim read over
                                                         -- the same range is weaker (F1)
  product : adopts (claimsOf evs) [askFor e r lv] = true -- product `checkAllowing`: no applicable
                                                         -- refutation (F2), well-ranged
```

- `good` is the product's own condition of `Requirement.SatisfiedAllowing`:
  `fun c => r.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed`, in the computable form the
  product uses. It is written by referring to the product definitions, not by restating them. If
  the product exposes no computable `good`, the Bool is `decide` of that `Prop`, which is a
  deviation to record.
- **Theorem to prove (S1), EC-P:** `Admit evs r lv → ∃ e ∈ evs, Serves e r ∧
  Requirement.Serves Good (claimsOf evs) req e.claim ∧ req.SatisfiedAllowing allowed (claimsOf evs)`,
  with `req = (askFor e r lv).toReq.toRequirement`. So the supporting claim is `e`'s, `e`'s range
  is not defeated by a weaker record over the same range, and the product's precedence holds over
  every claim at hand. This is what the product itself requires, with `e` named.
- **New property EC10 (reading more never admits more):** if `e ∈ evs` and
  `Admit (evs ++ more) r lv` holds with witness `e`, then `Admit evs r lv` holds with `e`.
  [proof] predicted: `serves` and `product` are anti-monotone in the claims read, and `e`'s own
  support does not depend on the others. Consequence: in C and D, an identifier that makes more
  claims read can only refuse more. It can never admit.
- The two mutants of `Admit` are **M-eServes** (drop `eServes`) and **M-product** (drop
  `product`). The controls that must falsify them are KSUP and KSR, and KREF.

## 2. Identifiers redesigned for refutations to be read (B1)

The product reads a refutation, and a same-range weaker record, only through `Reads`: same id
and same subject. So the id decides *which claims are read together*. In C and D the id is
therefore the product's **reading key**. It is still never a ground for `Serves` (§1, EC10).

**D, amended: `cidR`.** `EvidD.id_eq : claim.id = cidR contract.key`, with `cidR` over
`(subject, errorDef, params)` only:

| field | in `cidR`? | reason |
|---|---|---|
| range | no | the product compares ranges itself (`covers`, `elsewhere`, `sameRange`). In the id, it would hide every refutation over another range (the review's B1) |
| env | no | the product compares carried assumptions itself (`allowed`) |
| accuracy | no | a refutation of a weaker contract at `p` also refutes every stronger one there. With accuracy in the id, the stronger asks would not read it (KREF2). Leaving it out is the safe direction, and it costs over-refusal (KREF3, KF1) |
| convName | no | a label. Leaving it out makes the D fast path an equivalence (§10). The cost: a refutation under another convention is read too, which over-refuses (counted under KREF3) |
| subject, errorDef, params | yes | records about different subjects, error definitions or argument names are never the same proposition |

`cidR` is the length-prefixed serialisation (`cidPrefixed` of the registered plan) over those
three fields. `cidNaive` is kept only for KCOL.

**Scheme columns after the amendment.**

- **A** stays, with one shared free id per realization (as E3's `c1`–`c3`).
- **B-prev** stays.
- **B-full**, as registered (every `Key` field in the id), stays as a registered column. It is
  predicted to lose refutation precedence (KREF ✗).
- **B-full′** is added (pre-run): the id is `(subject, errorDef, accuracy, params)`, with range,
  env and convName left out. Accuracy stays in, since B has no structural accuracy check, so K1
  and K2 need it. It is predicted to read range refutations (KREF ✓) but not cross-accuracy ones
  (KREF2 ✗).
- **C** keeps free ids. Its refutation reading then depends on the issuer sharing one id per
  `(subject, errorDef, params)`, which nothing checks. This is predicted and controlled by
  KREF-C.
- **D** as amended above. The amendment makes D's id checked where C's is a convention. So D is
  now predicted to be strictly stronger than C on refutations.

**New controls (B1).** The fixtures are `fixedImpl`, `wordConvention`, `ErrorDef.model`,
`params = ["x"]` and level `tested`, unless said otherwise.

| id | witness | property it must falsify (under the mutant) |
|---|---|---|
| KREF | evidence `e`: tested, `within 2`, `[65536, 100000]` (a false record, which an issuer can write), plus the refutation `c3` (`within 2` refuted at `[93624, 93624]`); requirement `within 2` over `[65536, 100000]` | F2 at `Admit`: "an applicable refutation read by the ask blocks admission". Mutant: M-product |
| KREF-C | as KREF, with the refutation issued under a different free id | C only: shows that C's precedence rests on an unchecked id convention |
| KREF2 | as KREF, with `e` claiming `exact`, and the requirement `exact` over `[65536, 100000]` | cross-accuracy refutation: a refutation of `within 2` at `p` blocks `exact` over a range containing `p` |
| KREF3 (cost) | `c3`, and evidence `within 65536` tested over `[65536, 93624]` (true: the error at 93624 is 65536); requirement `within 65536` | a **permissiveness** control. It measures over-refusal, and falsifies nothing |
| KSUP | `e`: handle `⟨fixedSubject, fixedImpl⟩`, `exact`, tested, `[0, 65535]` (false); `f`: handle `⟨fixedSubject, splitImpl⟩`, `exact`, proof kind (true for `split`), the same id, subject and range; requirement: handle `⟨fixedSubject, fixedImpl⟩`, `exact`, `[0, 65535]`, at `proven` | EC8 (`Admit … .proven → r.Holds`); `r.Holds` is false at 10. Mutant: M-eServes, which admits through `f` |
| KSR (S1) | `e` proven on `[0, 65535]`, `d` tested on `[0, 65535]`, `f` proven on `[0, 93623]`, all one id and subject; ask at `proven` over `[0, 65535]` with witness `e` | EC-P (F1 for the supporting record). Mutant: the registered two-call `Admit`, which admits |
| KF1 (cost) | `split` exact proof kind on every word, and a tested `within 2` record of `split` over every word; requirement `within 2` at `proven` | a permissiveness control: under D the two share an id (accuracy is not in `cidR`), so the tested record defeats the proof over the same range |

**Predictions for the new controls** (✓ = misuse refused or reuse admitted, as wanted;
✗ = counterexample; "cost" = a spurious refusal, reported as a permissiveness loss):

| | A (shared id) | B-prev | B-full (registered) | B-full′ | C (shared id) | D (`cidR`) |
|---|---|---|---|---|---|---|
| KREF | ✓ | ✓ | ✗ (range in id) | ✓ | ✓ | ✓ |
| KREF-C | n/a | n/a | n/a | n/a | ✗ | n/a (id checked) |
| KREF2 | ✓ | ✗ | ✗ | ✗ | ✓ | ✓ |
| KREF3 | refused (cost) | admitted | admitted | admitted | refused (cost) | refused (cost) |
| KSUP | ✗ (no contract check) | ✗ | ✗ | ✗ | ✓ | ✓ |
| KSR | ✓ (product) | ✓ | ✓ | ✓ | ✓ | ✓ |
| KF1 | refused (cost, with one shared id) | admitted | admitted | admitted | refused (cost, with one shared id) | refused (cost) |

The registered predictions for K1–K9, KID, KCOL and R1–R5 (`PREREG.md` §5) stand for D under
`cidR` as they were. One exception: **R1–R4 stay admitted under D only if no weaker record over
the same range is in the list** (KF1). That condition is added to the R fixtures, which hold one
record each.

## 3. The two mutant levels (S2)

- **`Serves` level.** The mutant changes `Serves` alone. It is judged by the property stated on
  `Serves` (`Serves e r → row k`), and by EC7 (`serves_sound`) through its semantic witness (§4).
- **`Admit` level.** The mutant changes the same row inside `Admit`. The product conjuncts stay,
  and it is judged by EC1–EC6 stated on `Admit`.

**Corrected predictions:**

| row | `Serves` level | `Admit` level |
|---|---|---|
| accuracy (K1, K2) | non-vacuous | non-vacuous |
| error definition (K3) | non-vacuous | non-vacuous |
| range (K4) | non-vacuous (K4, and EC7's semantic witness) | redundant with the product's `covers` (via `domain_eq`) |
| handle (K5a, K5b) | non-vacuous | non-vacuous through K5b. K5a alone is redundant with the product subject |
| convention (K6) | non-vacuous | non-vacuous |
| environment (K7) | **non-vacuous** (the registered "vacuous at both levels" was wrong) | redundant with the product's allowed names (via `env_eq`) |

**H1 amended:** H1 is refuted if C or D admits any of K1–K7, K5b, KID, KREF, KREF2 (D only),
KSUP or KSR, or refuses any of R1–R6. It is also refuted if any of EC1–EC6 is vacuous **at the
`Serves` level**, or if EC-P, EC7, EC8 or EC10 cannot be proved. A row that is redundant at the
`Admit` level is reported as "redundant with the product check", not as vacuous.

**H3 amended:** H3 is refuted if B-full or B-full′ admits K1–K3, or refuses K5b, or admits any of
R1–R4. It is also refuted if no `cidNaive` collision exists, if B-full refuses KREF, if B-full′
admits KREF, or if B-full′ refuses KREF2 (it is predicted to admit KREF2's misuse).

## 4. Honest semantic witnesses for EC7 (S4)

Each one is a pair with `e.contract.Holds` [proof], `¬ r.Holds` [proof by a counterexample
input], and `Serves` false. Under the row's `Serves`-level mutant, the pair "serves". So
`serves_sound` fails under that mutant: the mutant is semantically unsound, not merely
different.

| row | `e` (proof kind, true) | `r` (false) | counterexample |
|---|---|---|---|
| range (registered) | `direct`, exact, `[0, 613566756]` | exact, `[0, 4294967295]` | `maxWord`: 429496728 against 3006477106 |
| handle | `split`, exact, `[0, 65535]`, handle `⟨splitSubject, splitImpl⟩` | handle `⟨splitSubject, fixedImpl⟩`, exact, `[0, 65535]` | 10: 6 against 7 |
| convention | `fixedImpl`, `within 2`, under `flipConvention` on `[4294901760, 4294967295]` (`~~~x ≥ 4294901760 ⇔ x ≤ 65535`, so this is `fixed` on `[0, 65535]`) | the same numbers under `wordConvention` | `maxWord`: `fixedImpl` is not within 2 of `scale 4294967295` |
| accuracy | `fixed`, `within 2`, `[0, 65535]` | exact, `[0, 65535]` | 10: 6 against 7 |
| error definition | none by construction: `Holds` requires `errorDef = .model`, so proof-kind evidence with another definition cannot be built. Reported as "no semantic witness possible", not as vacuous (K3 still falsifies the row at both levels) | | |
| environment | none: the environment has no semantics in `Holds` | | |

K5b and K6 of the registered plan stay as they were: they test the logic. The witnesses above
add the semantics.

## 5. S2: convention, environment and claims of a `Valued2` (S3)

```lean
structure Use (I : Interface α) where
  conv : Convention I
  errorDef : ErrorDef; params : List String; range : List Assurance.Interval; env : List String
def Valued2.toCandidate (v : Valued2 m I) (u : Use I) (h : v.conv = u.conv) : Selection.Candidate
-- claims := claimsOf v.evidence   (every claim, so that refutations and weaker records reach the check)
```

- S2-2 is restated over `u.conv.args`, using `h`.
- **K6-S2:** `fixedFlipV`, a `Valued2` under `flipConvention` with the convention witness of §4
  as its proof-kind value 2, and a `wordConvention` use over `[4294901760, 4294967295]`.
  - Real check: `h : flipConvention = wordConvention` cannot be given, because
    `¬ flipConvention = wordConvention` holds by `args` at 0 [proof].
  - Mutant (no `h`; S2-2 over `v.conv`): `maxErrorProven 2` is offered to the word use, where
    the error at `maxWord` exceeds 2. The mutant falsifies S2-2 [proof].
- **KENV-S2 (product limit):** an exhaustive-run value with `env = [envFloat32]` and a use with
  `env = [envFloat32]`.
  - `selectWith` checks the profile with the plain `Assurance.check`, which "carries no
    assumption". So the candidate is excluded (`unmetAssurance`) although the use allows the
    environment.
  - Predicted [eval/proof]: excluded.
  - Reported as a limit of the product's selection, which has no allowing form. It is not worked
    around, and changing it is an author decision.
  - `Use.env` therefore only filters the served values (`env ⊆ u.env`). It never admits a value
    whose claim carries a name.

## 6. Refutation and the D id under P0's S2

`Valued2.profile` asks each served exhaustive value's claim by its own id, over the use's range.
Under D, that id is `cidR`, so the refutations of the same `(subject, errorDef, params)` are read
too. The control **KREF-S2** is KREF's data as a `Valued2` observed value. It is predicted
excluded under D, and its mutant is a profile that asks by a range-specific id.

## 7. Range well-formedness (S5)

Added invariants on `EContract`, carried as fields of `Evid` and as hypotheses of the adapters:

- `params.length = range.length`;
- `params.Nodup`;
- `∀ x, (conv.args x).length = range.length`.

The adapters get them from `Bounds` (through `Within`'s length clause) and from the fixture's
params.

```lean
def intervalsSub : List Assurance.Interval → List Assurance.Interval → Bool
  | [], [] => true
  | i :: is, j :: js => i.sub j && intervalsSub is js
  | _, _ => false
theorem intervalsSub_sound : intervalsSub rs es = true → Within rs ws → Within es ws
  -- from `Interval.sub_sound`, by induction
```

`EContract.Same` is now described as **sufficient** for "same contract", not as characterising
it, because `Interval.sub` answers `false` for some empty intervals.

## 8. Kind and status (S6)

- New invariant `estimate_unknown : kind = .estimate → claim.status = .unknown`.
- **Not added:** a ban on `sampledRun` at `tested`.
  - The reason: P1's `Method.status` maps a sampled pass to `tested` by design, and `MEvid`
    extends `Evid`. The ban would make P1 unbuildable.
  - Instead, it is a **stated limit handed to P1**: "`Admit … .tested` accepts `sampledRun`
    evidence; only P1's `MethodAsk` excludes it".
  - Control **KSAMP** (limit): a sampled tested record serves a tested ask [proof]. It is
    reported as a limit, not as a refutation.
- **K8f (limit):** a fabricated record "direct, exact, `[0, maxWord]`, `exhaustiveRun`, tested"
  can be built. It gives `maxErrorObserved 0` for a full-word use [eval].
  - Reported with K9b as the record-integrity limit. No Lean check can catch a record that lies
    about a run it did not make (RE §12).

## 9. Fixtures restated (S7)

- `toolCompiled : String := "tool:lean-compiled-evaluation"`, restated with its source: research
  `RealizationEvidence/Examples.lean:61` at `8884eb3`, which is not copied.
- `directV : Valued` (the old `Valued` of the copied `Small.lean`):
  `{ name := "direct", subject := directSubject, impl := directImpl, proven := [⟨direct, rfl⟩],
  observed := [], estimated := [], claims := [] }`.
  - Its source is the re-review's probe for R2-S1 (it was never in the previous package).
  - It is restated locally, and K8's old-design half uses it.

## 10. Both adapters, and D's fast path (S8)

- **Both adapters.** K1–K9, KID, KREF, KREF2, KSUP, KSR, R1–R6, EC8 and K6-S2 are each
  instantiated twice: through `reqOfLink` (C′) and through `reqOfCandidate` (B). A case that
  cannot be instantiated on one adapter is reported with its reason.
- **Threat to validity, stated for P1:** on this core, B's `CandidateRealization.domain`,
  `.accuracy` and `.claim` are not read; only `CFit` stays. So on the core, B and C′ differ only
  in the adapter and in what their own records keep. Equal results on the core say nothing about
  the B and C′ designs beyond the adapter.
- **D's fast path, proved and used.**
  - Lemma: `Serves e r → cidR e.contract.key = cidR r.key`. It follows from handle equality
    (subject) and `servesKey`'s error-definition and params rows.
  - Hence every claim the product reads under `askFor e r lv` has id `cidR r.key`.
  - **Theorem D-hit:** `AdmitD (hit evs r) r lv ↔ AdmitD evs r lv` [proof predicted, from the
    product's `satisfiedWith_cons_of_not_reads` or an induction of the same shape].
  - `AdmitD` is then *computed* through `hit`. The registered statement "`hit` is used by no
    judgement" is withdrawn.
- **External cache.**
  - `Cache m I := List (String × EvidD m I)`, keyed by `cidR`. It stores **evidence**, never a
    verdict.
  - `lookup cache r = hit (cache.map (·.2)) r` when every key equals `cidR` of its entry (an
    invariant of `Cache.insert`).
  - Theorem: admission over `lookup` equals admission over the whole cache.
- **KID** stays as the control that `hit evs r ≠ []` does not give `AdmitD`: the K5b-shaped
  record is in `hit` and `Serves` fails.
- **KCOL under D:** a collision is safe, but it costs. A colliding record with the same subject
  is read by the product and can refute or defeat. So KCOL is also predicted as a **cost** under
  `cidNaive` (a spurious refusal), and as no cost under `cidR` (prefixed) [hyp: no collision is
  constructed for the prefixed form; its injectivity is not proved].

## 11. Nits

- **N1.** The accuracy table also has `within 0 ⇒ exact` (`s == 0`). New reuse case **R6**: `split`
  stated as `within 0` serves an exact requirement. Predicted admitted under C and D; refused
  under B-full and B-full′ (the ids differ).
- **N2.** The answer is a reason, not a change. The tolerance is the product `Accuracy` so that
  `Accuracy.implies` and `implies_sound` (product, proved) do the accuracy row. `Accuracy.Distance`
  of the copied file carries the tolerance inside the distance, so using it would mean
  re-proving the implication. `DistanceKind` is `Distance` without its numbers. This is stated
  in the module docstring.
- **N3.** `EContract.Holds` does not read `conv.read`. So `e.conv = r.conv` is stricter than the
  semantics needs: a convention that differs only in `read` is refused. This is stated, not
  changed (the conservative side).
- **N4.** EC8 recovers the conclusion of `Fit.meets`, not `Fit.serves` (representability). Kept
  explicit.
- **N5.** `evidOfRealization r conv params range` takes the explicit hypothesis
  `∀ x, Within range (conv.args x) → r.domain (readIn x)`. `Bounds.inside` gives the other
  direction.
- **N6.** Taken into §10 (KCOL as a cost).
- **N7.** K5b's witness reads: the handles differ at input 10 (`fixedImpl 10 = 6`,
  `splitImpl 10 = 7`). `M18_caught`, which uses 93624, is a separate lemma about `split.impl`.
- **N8.** The axiom check is `Axioms.lean`: one `#print axioms` per theorem, with the list
  compared against the declared theorems as the copied `check.sh` does, read by
  `scripts/check-axioms.py check --count N`. `N` is fixed in the results.
- **N9.** At `assumed`, the product's `carried` adds the claim's own id to the names it must
  allow. Under `Admit` this matters only if `r.env` names that id, which no fixture does. Noted
  as unreachable in the fixtures.

## 12. Effects on PREREG-P1

P1 (`PREREG-P1.md`, `b05a6cf`) reuses P0's names with P0's meaning. These changes reach it:

1. **`Admit`'s fields.** `support` is replaced by `eServes` (the product's `Requirement.serves`
   on `e.claim`). `noRefutation` is renamed `product` (the same call, `adopts (claimsOf evs) …`).
   P1's `AdmitM` should carry `accepted`, `serves`, `eServes` and `product`.
   - P1's theorem `AdmitM → Admit` uses `claimsOf ⊇ map claim`. That direction is now P0's EC10
     (reading more never admits more), so P1 can cite it. The fan-out records are extra claims
     read, which only refuse more.
2. **`claimsOf`.** P0 now defines `claimsOf (evs : List (Evid m I))`. P1's
   `claimsOf (es : List (MEvid m I))` (with fan-out) should take another name, for example
   `claimsOfM`, or be stated as `claimsOf (es.map toEvid) ++ fanOuts`.
3. **`cid`.** D's id is `cidR` over `(subject, errorDef, params)`. Accuracy, range, env and
   convName are not in it.
   - P1's `baseId c := cid { c.key with env := [] }` becomes simply `cidR c.key`, since the env
     is not in it anyway.
   - **N's `id_eqN` now equals D's `id_eq`**, so the "planned deviation from scheme D" (P1 §3)
     disappears.
   - P1 §13's row on `baseId` (`cidNaive` versus `cidPrefixed`) is settled: `cidR` is prefixed.
4. **Ids no longer separate accuracies.** Under `cidR`, records of one subject, error definition
   and params share one id across accuracies and conventions. So F1 (same-range weaker record
   defeats) also acts across accuracies (KF1).
   - P1's CX2 is unaffected (it uses one contract).
   - P1's fixtures should not put records of two accuracies over one range unless the defeat is
     intended.
5. **`Evid` gains invariants:** `params.length = range.length`, `params.Nodup`, the arity of
   `conv`, and `estimate_unknown`. `MEvid extends Evid` inherits them.
   - `Method.toKind` never yields `.estimate`, so `estimate_unknown` does not constrain P1.
6. **`sampledRun` at `tested`** is allowed by P0 (KSAMP is a P0 limit). Excluding it is left to
   P1's `MethodAsk`, which is the design P1 registered.
7. **`Use` gains `conv`, and `Valued2.toCandidate` takes `h : v.conv = u.conv`.**
   `Candidate.claims` is every claim of `v.evidence`.
8. **The environment row of `Serves`** is non-vacuous at the `Serves` level and redundant at the
   `Admit` level (§3). P1 §6 and §13 ("tokens are matched by P0's environment row"; "if the row
   is needed, Q4 and Q9 are killed at the `Serves` level") should read as follows: MQ4 and MQ9
   are killed at the `Serves` level by the row, and at the `Admit` level by the product's
   allowed names.
9. **New P0 names P1 must not reuse:** KREF, KREF-C, KREF2, KREF3, KREF-S2, KSUP, KSR, KF1,
   KSAMP, K6-S2, KENV-S2, K8f, R6, EC-P, EC10, D-hit, `Cache`, `lookup`, `cidR`, B-full′,
   M-eServes, M-product. None of them clashes with P1's Q, MQ, CX, KE, T or E names.
10. **KENV-S2 is a product limit.** An environment-restricted observed value cannot pass
    `selectWith`. P1-b's E7 (an exhaustive run under `env:a` and a sampled run under `env:b` on
    one implementation) can use those values for adoption (`Admit`), but not for selection
    through `Valued2`.
11. **Threat to validity for P1-b (§10):** on P0's core, B's own `domain`, `accuracy` and
    `claim` are not read. P1-b's "one spec" comparison should report this when it uses P0's
    adapters.
