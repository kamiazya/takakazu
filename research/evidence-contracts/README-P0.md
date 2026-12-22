# Evidence contracts, P0: claim identification and tied error values (results)

Research record. It reports the run of `PREREG.md`, as amended by `PREREG-AMEND.md`. The study
compares four schemes for identifying what a piece of evidence is about, A to D, plus B-prev,
B-full and B-full′. Each scheme faces the seven misuse controls of the task and the controls added
before the run. Allowed reuse, from a stronger contract to a weaker one, is checked under each
scheme. The study also redesigns S2, so that every error value is tied to its implementation and
contract.

The work is research only. It changes no product file and no existing theorem, and it adds no
axiom. Everything runs against product `main` at `fee578ce`.

Labels: **[proof]** a Lean theorem, whose axioms are printed and checked; **[exh]** exhaustive over
a stated finite set; **[meas]** a measured run; **[eval]** a reduction by the kernel inside a
proof; **[code]** a reading of the code; **[hyp]** a hypothesis.

In this package every control is a theorem. Building the package checks each one. Where a value
is computed (adoption, selection), the kernel computes it inside `decide +kernel`, and the result
is still a [proof]. No `#guard` is used.

## Results in short

1. **Only C and D refuse all seven misuse controls** (K1–K7), and with them K5b (the same subject
   string over another implementation) and K6b (a convention under a false label) [proof]. Both
   admit every allowed reuse R1–R6 [proof].
2. **A** fails K1, K2, K3, K5b and K6. **B-prev** fails K1's sibling K3 (its id has no reference),
   K5b and K6. **B-full** and **B-full′** fail K5b, the reason being that no id can determine a
   function. Both also refuse the allowed reuses whose ids differ (R1, R2 and R6, and for B-full
   also R3 and R4) [proof].
3. **Refutation precedence.** The registered B-full (range in the id) admits KREF: a refutation
   over a narrower range is not read. C reads refutations only when the issuer keeps one id per
   contract family, and KREF-C admits when it does not. D's id `cidR` is made of subject, error
   definition and parameter names, so the product reads every refutation of the same family. D
   refuses KREF and KREF2, the latter being a refutation of a weaker contract that blocks a
   stronger one [proof].
4. **The cost of D's id is over-refusal.** KREF3 and KF1 are refused although true, and A (with
   shared ids) and C behave the same [proof].
5. **Identifiers grant nothing in C or D.** `Serves` is the only ground for admission. Reading more
   claims never admits more (EC10, `admit_antimono`). D's fast path through `hit` is an
   equivalence (`admitD_hit_iff`). A record whose id matches is still refused (KID) [proof].
6. **S2.** `Valued2` ties each error value to its implementation, contract, range, error
   definition, environment and evidence kind. A proven value bounds the error on the *use's* range
   (`Valued2.proven_sound`) [proof].
   - The direct / bound-0 regression is reproduced on the old `Valued` (`K8_old`).
   - The regression is closed by `Valued2` (`K8_new`, `K8_unbuildable`) [proof].
7. **Limits found, not hidden:**
   - a fresh record can re-wrap another implementation's product claim under the same subject
     (K9b);
   - a fabricated exhaustive record is accepted (K8f);
   - a sampled record satisfies `tested` (KSAMP);
   - an environment-restricted observed value cannot pass the product's selection (KENV-S2).
8. **Predictions:** five cells differ from the registered predictions or had none (§7).
   - The amended H3 is refuted on its B-full′ clause: B-full′ admits R3 and R4.
   - H5 is refuted on its import clause: the core imports `DesignB` transitively through the copied
     `Accuracy.lean`, although it uses no declaration of it.
9. `check.sh` passes. It builds 107 jobs. `check-axioms.py` accepts 177 reports
   (propext, Classical.choice and Quot.sound only), and control H is rejected (§10).

## Files

| file | content |
|---|---|
| `RealizationEvidence/*.lean` (10) | copied byte for byte from the previous study at `8884eb3`; check C2 compares each with `git show` |
| `RealizationEvidence.lean` | root of the copies |
| `EvidenceContracts/Core.lean` | `Handle`, `ErrorDef`, `EContract`, `Key`, `intervalsSub`, `Serves`, the `Serves` mutants, `Kind`, `Evid`, `askFor`, `goodFor`, `AdmitG`/`Admit`, `AdmitReg`, and the core theorems (EC-P, EC7, EC8, EC10) |
| `EvidenceContracts/Schemes.lean` | the serialisations `cidR`, `cidFullP`, `cidFull`, `cidNaive`, `cidPrev`; schemes A and B; `EvidD`, `hit`, `AdmitD`, D-hit, `Cache` |
| `EvidenceContracts/Fixtures.lean` | the handles, `ct`, `claimOf`, `runE`, `proofE`, `estimateE`, what each fixture contract states, `flipConvention` |
| `EvidenceContracts/Controls.lean` | K1–K7, K5a/K5b, K6b, KREF, KREF-C, KREF2, KREF3, KSUP, KSR, KF1, R1–R6, KID, KCOL, the EC7 witnesses, KSAMP |
| `EvidenceContracts/Adapters.lean` | C′ (`reqOfLink`, `LinkE`) and B (`reqOfCandidate`, `AdoptedE`); `adapters_agree`; controls through both |
| `EvidenceContracts/ValuedS2.lean` | `Valued2`, `Use`, `usable`, `toCandidate`, `profile`; S2-1, S2-2, S2-4; E6, K8, K8f, K9, K6-S2, KENV-S2, KREF-S2 |
| `Axioms.lean`, `NegAxiom.lean`, `check.sh` | the axiom report of every theorem, control H, the check |

## 1. The core, as built [code]

- **`EContract m I`** is made of:
  - the handle (subject and function);
  - the convention, with a label used only in records;
  - the `ErrorDef` (reference, distance kind, specials, input encoding);
  - the product's `Accuracy`;
  - the parameter names and intervals;
  - the environment names.
- **`EContract.Holds`** requires the product's error definition and states the accuracy on every
  representation whose argument words lie in the range.
- **`Serves e r`** holds when:
  - the handles are equal and the conventions are equal (both are proofs);
  - `servesKey` holds: equal error definitions, `Accuracy.implies`, equal names, the required
    range inside the provided one (`intervalsSub`), and `e.env ⊆ r.env`.
- **`Evid`** carries a contract, a kind and a product claim, with these invariants:
  - `subject_eq`, `domain_eq` and `env_eq`;
  - `proven_kind` (a proven status needs proof kind);
  - `estimate_unknown`;
  - `sound` (proof kind needs `Holds`);
  - well-formed ranges: names as long as intervals, distinct names, and the convention's arity.
- **`Admit evs r lv`**: some `e ∈ evs` satisfies all three of the following:
  - `Serves e.contract r`;
  - `e`'s own claim serves the ask by the product's `Requirement.serves` (`eServesB`);
  - the product's `adopts` over every claim at hand accepts the ask (`productB`).

  The ask's id is `e.claim.id`. It only says which claims the product reads.

Theorems [proof]:

| name | statement |
|---|---|
| `Serves.rows` | EC1–EC6 at the `Serves` level |
| `Admit.rows` | EC1–EC6 at the `Admit` level |
| `serves_sound` (EC7) | `Serves e r → e.Holds → r.Holds` |
| `Admit.product` (EC-P) | `e`'s claim is a product serving claim (`Requirement.Serves` with the condition of `SatisfiedAllowing`), and the ask is `SatisfiedAllowing` over all claims |
| `Admit.holds_of_proven` (EC8) | admission at `proven` gives `r.Holds` |
| `admit_antimono`, `admit_of_append` (EC10) | admission over a list is admission over every sublist that contains the witness |
| `cidR_of_serves`, `admit_of_unread`, `admitD_hit_iff` (D-hit), `Cache.lookup_admit_iff` | D's fast path and an evidence-only cache are equivalent to admission |
| `LinkE.meets_of_proven`, `AdoptedE.meets_of_proven` | at `proven`, the conclusion of `Fit.meets` on C′ and on B |
| `adapters_agree` | both adapters compute the same contract for the same subject and function |

## 2. Schemes × misuse controls

In the A and B columns, an entry is the Boolean that the product's `adopts` returns [proof], and
`true` on a misuse is a counterexample. In C and D the entry is the outcome of the `Admit`
theorem. ✓ means the misuse is refused; ✗ means it is admitted.

| control | witness | A | B-prev | B-full | B-full (naive id) | B-full′ | C | D |
|---|---|---|---|---|---|---|---|---|
| K1 within 2 → exact | `fixedImpl` `[0, 65535]` | ✗ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| K2 within 4 → within 1 | as K1 | ✗ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| K3 other reference | differential against `direct` | ✗ | ✗ | ✓ | ✓ | ✓ | ✓ | ✓ |
| K4 other range | `[0, 65535]` → `[0, 93623]` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| K5a other implementation, other subject | `split` → `fixedImpl` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| K5b other implementation, same subject | `fixedImpl` → `⟨fixedSubject, splitImpl⟩` | ✗ | ✗ | ✗ | ✗ | ✗ | ✓ | ✓ |
| K6 other convention, labelled `flip` | `flipConvention` → `wordConvention` | ✗ | ✗ | ✓ | ✓ | ✗ | ✓ | ✓ |
| K6b other convention, labelled `word` | as K6 | ✗ | ✗ | ✗ | ✗ | ✗ | ✓ | ✓ |
| K7 other environment | `[envFloat32]` against allowed `[toolCompiled]` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| KREF refutation at 93624 | tested `[65536, 100000]` + `c3` | ✓ | ✓ | ✗ | ✗ | ✓ | ✓ (shared id) | ✓ |
| KREF-C refutation under another free id | as KREF | n/a | n/a | n/a | n/a | n/a | ✗ (`KREF_C_limit`) | ✓ (`KREF_C_fixed_by_D`) |
| KREF2 weaker refutation, stronger ask | exact `[65536, 100000]` + `c3` | ✓ | ✗ | ✗ | ✗ | ✗ | ✓ | ✓ |
| KSUP supporting claim of another function | tested false exact + mixed proof `[0, 93623]` | ✗ | ✗ | ✓ | ✓ | ✗ | ✓ | ✓ |
| KSR same-range weaker record (witness level) | see §4 | not run | — | — | — | — | ✓ | ✓ (same `Admit`) |
| KID equal `cidR`, other function | K5b's record on `hit` | n/a | n/a | n/a | n/a | n/a | n/a | ✓ |
| KCOL naive collision | `"a/b","c"` against `"a","b/c"` | n/a | n/a | collision-free | collision | n/a | n/a | n/a |

Theorem names: `K<n>_ids` (the five id-only columns, in the order A, B-prev, B-full, B-full′,
naive), `K<n>_C` and `K<n>_D`; likewise `KREF*_`, `KSUP_`, `KF1_`, `KID` and `KCOL`.

**Costs (true contracts refused)** [proof]:

| case | A | B-prev | B-full | naive | B-full′ | C | D |
|---|---|---|---|---|---|---|---|
| KREF3: `within 65536` on `[65536, 93624]`, which is true, beside `c3` | refused | admitted | admitted | admitted | admitted | refused | refused |
| KF1: exact proof of `split` beside a tested `within 2` record, same range, proven ask | refused | refused | refused | refused | refused | refused | refused |

In KF1, the B schemes refuse for another reason. Their ask carries `within 2`, so it reads only the
tested record, and the exact proof is never read (the R1 incompleteness).

## 3. Allowed reuse (stronger to weaker)

| case | provided | required | A | B-prev | B-full | naive | B-full′ | C | D |
|---|---|---|---|---|---|---|---|---|---|
| R1 exact ⇒ within 2 | `split`, proof, every word | within 2, `proven` | ✓ | ✗ | ✗ | ✗ | ✗ | ✓ | ✓ |
| R2 within 1 ⇒ within 4 | `fixedImpl`, run (max 1), `[0, 65535]` | within 4, `tested` | ✓ | ✗ | ✗ | ✗ | ✗ | ✓ | ✓ |
| R3 wider range | `fixedImpl` within 2 proof `[0, 93623]` | `[65536, 93623]`, `proven` | ✓ | ✓ | ✗ | ✗ | ✓ | ✓ | ✓ |
| R4 fewer assumptions | env `[]` | allowed `[envFloat32]`, `proven` | ✓ | ✓ | ✗ | ✗ | ✓ | ✓ | ✓ |
| R5 several pieces on one implementation | proof T1, run T2, refutation at 93624 | T1 `proven` ✓, T2 `tested` ✓, `[65536, 93624]` refused | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| R6 within 0 ⇒ exact | `split` within 0, proof | exact, `proven` | ✓ | ✗ | ✗ | ✗ | ✗ | ✓ | ✓ |

The direction of the range row: the required range must lie inside the provided one. The converse
is K4, which every scheme refuses.

A admits R1–R6, but it also admits K1 and K2: one free id makes reuse and misuse look the same to
it.

## 4. Mutants and vacuity

Each row of `Serves` has a mutant `ServesM k` that drops the row. A property is non-vacuous if a
control is refused by the real check and admitted by the mutant, both as theorems.

| row | `Serves` level | `Admit` level | EC7 semantic witness (`e.Holds ∧ ¬ r.Holds` under the mutant) |
|---|---|---|---|
| accuracy | non-vacuous (K1, K2) | non-vacuous (`K1_mutA`, `K2_mutA`) | `EC7_accuracy`: `fixed` within 2 read as exact, false at 10 |
| error definition | non-vacuous (K3) | non-vacuous (`K3_mutA`) | none possible: `Holds` needs the product's definition (`EC7_errorDef_none`) |
| range | non-vacuous (K4) | **redundant** with the product's `covers` (`K4_mutA_refused`) | `EC7_range`: `direct` exact on `[0, 613566756]`, false at the top word |
| handle | non-vacuous (K5a, K5b) | non-vacuous through K5b (`K5b_mutA`); K5a alone is redundant (`K5a_mutA_refused`) | `EC7_handle`: `split`'s proof read for `fixedImpl`, false at 10 |
| convention | non-vacuous (K6b) | non-vacuous (`K6_mutA`) | `EC7_conv`: `fixed` under `flipConvention` on `[4294901760, 2^32 − 1]`, read under `wordConvention`, false at the top word |
| environment | non-vacuous (K7) | **redundant** with the product's allowed names (`K7_mutA_refused`) | none: the environment has no semantics in `Holds` |

The product conjuncts of `Admit` and the registered first form:

- **M-product** (drop `productB`): `KREF_mut` admits KREF. The conjunct is non-vacuous.
- **M-eServes** (drop `eServesB`): `KSUP_mut` admits `ksupE` at `proven` through `ksupF`, and the
  required contract is false at 10, so EC8 fails under the mutant. The conjunct is non-vacuous.
- **The registered two-call form** (`AdmitReg`):
  - With `ksrE` as the witness, `KSR` shows that the amended check refuses it (`eServesB = false`:
    the product sees the same-range tested record `ksrD`), while the two-call form accepts it.
  - `Admit` still holds through `ksrF`, the proof over the wider range, which is legitimate. So
    the amendment changes which record is named as support, not the admission.

No property of the core is vacuous at the `Serves` level. At the `Admit` level, the range and
environment rows are redundant with the product, as the amendment predicted. They are kept,
because `serves_sound` needs the range row.

## 5. S2: `Valued2` with the six ties

| tie | held by | theorem |
|---|---|---|
| target implementation | `Valued2.handle` and `tied` (a proof, functions included) | `Valued2.about_run`, `K9a` |
| mathematical contract | each value is an `Evid` with an `EContract` | `Valued2.tie` |
| input range | `usable`: the use's range lies inside the evidence's | `Valued2.proven_sound` (bound on the use's range) |
| error definition | `usable`: equal definitions | `Valued2.tie` |
| environment and assumptions | `usable`: `e.env ⊆ u.env`; `env_eq` ties it to the claim | `KENV_S2` |
| evidence kind | `metricOf`: proof → `maxErrorProven'`, exhaustive run → `maxErrorObserved`, sampled run or estimate → `maxErrorEstimated` | `kind_of_metric`, `Valued2.tie` |

- The subject is not a field: `Valued2.subject = handle.subject`.
- The use's convention is a proof argument of `toCandidate`.
- The candidate passes every claim of its evidence to the product's check.

Worked values for E6, `fixedImpl` on `[0, 65535]`, with proof within 2, observed 1 and estimate 1
[proof]:

- `E6_values` gives `[(maxErrorProven', 2), (maxErrorObserved, 1), (maxErrorEstimated, 1)]`, and
  `[]` for a full-word use.
- `E6_selection`:
  - `bound maxErrorObserved 1` admits;
  - `bound maxErrorProven' 1` excludes with `violates … 2`;
  - a full-word use is excluded as `missing maxErrorObserved`.

The observed value of 1 comes from the previous study's compiled run on its host [meas there]. It
was not re-run here.

### The direct / bound-0 regression control (K8)

- **Old design** (`K8_old`) [proof]:
  - `directV` (`impl := directImpl`, `proven := [⟨direct, rfl⟩]`) is admitted under
    `bound maxErrorProven' 0` with no range;
  - `directImpl 4294967295 ≠ scale 4294967295`.
- **New design** (`K8_new`, `K8_unbuildable`) [proof]:
  - The proof-kind evidence of `direct` has its honest range `[0, 613566756]` (`7a < 2^32`).
  - A full-word use is excluded as `missing maxErrorProven'`.
  - The use on `[0, 613566756]` is admitted with value 0.
  - Over every word, the contract is false, so no proof-kind evidence for it can be built.

### Subject ↔ implementation (K9)

- **Old** (`K9_old`): `fixed`'s subject with `splitImpl` and `split`'s bound 0 is admitted
  [proof].
- **K9a** [proof]: evidence of `fixedImpl` cannot be listed for a handle `⟨fixedSubject,
  splitImpl⟩`.
- **K9b, a limit** [proof]: a fresh record for that handle carries exactly `fixed`'s product claim
  (`mixedE.claim = k1e.claim`, `rfl`), and its observed value is admitted.
  - A product claim is text: nothing ties it to a function.
  - This is the integrity of a record, which no check here can reach.

### Further S2 controls [proof]

- **K6-S2:** under `flipConvention`, `toCandidate` for a `wordConvention` use needs
  `flipConvention = wordConvention`, which is false. The mutant without that proof offers the proven
  value 2 where it does not hold.
- **KREF-S2:** under D's ids, the refutation at 93624 reaches the observed value's check and
  excludes the candidate. With range-specific ids (B-full's), the candidate is admitted.
- **KENV-S2, a product limit:** an observed value whose claim names `envFloat32` is excluded even
  when the use allows `envFloat32`. The product's `selectWith` checks the profile with the plain
  `Assurance.check`.
- **K8f, a limit:** a fabricated exhaustive record of `direct`, exact on every word, yields
  `maxErrorObserved 0` and is admitted.
- **KSAMP, a limit handed to P1:** a `sampledRun` record at `tested` serves a `tested` ask.

## 6. On both bases (C′ and B)

The adapters hold three declarations each: `reqOfLink`, `LinkE` and `LinkE.meets_of_proven` for
C′; `reqOfCandidate`, `AdoptedE` and `AdoptedE.meets_of_proven` for B. No copied file changes.

`adapters_agree` [proof] says that the two compute the same contract whenever the subject and the
function agree. Through the product's needs and bounds, these were stated on both adapters:

- `K1`, `K5b`, `K6` and `KSUP` (`*_C'`, `*_B`);
- `R6`, with the conclusion of `Fit.meets` on both (`r6_meets`);
- R5's tier T2 (`t2Link`, `t2Adopted`).

The other controls carry over through `adapters_agree` and are not restated (D4).

**Threat to validity for the B-versus-C′ comparison.**
- On this core, B's `CandidateRealization.domain`, `accuracy` and `claim` are not read, and only
  `CFit` stays. C′'s `Contract'` is not used.
- So on the core, the two designs differ only in their adapter. Equal results here say nothing
  about the designs beyond that.

## 7. Predictions against outcomes

- **H1 (C and D are safe and permissive): not refuted.**
  - C and D refuse K1–K7, K5b, K6b, KREF, KSUP and KID, and D refuses KREF2.
  - Both admit R1–R6.
  - EC1–EC6 are non-vacuous at the `Serves` level.
  - EC-P, EC7, EC8 and EC10 are proved.
  - KREF-C, a C limit predicted by the amendment, is admitted by C as predicted.
- **H2 (A fails as predicted): as predicted.**
  - A admits K1, K2, K3, K5b and K6.
  - A refuses K4, K5a and K7.
- **H3 (amended): refuted on one clause.**
  - As predicted: B-full and B-full′ refuse K1–K3, admit K5b, and B-full refuses R1–R4. A naive
    collision exists (KCOL). B-full admits KREF, and B-full′ refuses KREF and admits KREF2.
  - **Wrong:** the amendment extended "refuses R1–R4" to B-full′, but B-full′'s id has no range or
    environment, so it **admits R3 and R4** [proof: `R3_ids`, `R4_ids`]. The clause was a drafting
    error carried over from B-full. The outcome stands as measured.
- **H4 (S2 ties): not refuted.** S2-1, S2-2 and S2-4 are proved, K8 is closed and K9a is not
  expressible.
- **H5 (one layer, two bases): refuted on the import clause.**
  - `Core.lean` names no declaration of `DesignB` or `DesignC2` [code: grep].
  - But it imports the copied `Accuracy.lean`, for `Reference`, `UlpUnit`, `Specials` and
    `Encoding`. That file imports `F32.lean`, which imports `DesignB.lean`.
  - Removing the edge needs those four inductives moved out of a copied file, and the copied files
    are not edited.
  - The size clause holds: 3 declarations per adapter, against a prediction of at most 6.

**Cell-level mismatches:**

| cell | predicted | outcome | why |
|---|---|---|---|
| KF1, B-prev / B-full / B-full′ | admitted | refused | the ask's id carries `within 2`, so only the tested record is read; this is B's incompleteness, not F1 |
| KSUP, B-full | ✗ | ✓ | `ksupF` is over `[0, 93623]`, so its range-specific id differs from the ask's. A same-range `ksupF` would be defeated by `ksupE` under F1. KSUP's misuse in B is K5b, which B-full admits |
| K6, B-full′ | not stated | ✗ | `cidFullP` omits the convention label |
| H3, B-full′ R3, R4 | refused | admitted | see H3 |
| H5 import | no import | transitive import | see H5 |

**Minimal counterexamples, and the condition under which each holds:**

- **A:** `K1_ids` (k1e, within 2 on `[0, 65535]`, read for exact). It holds when the evidence
  carries the ask's free id. The same holds for K2, K3, K5b and K6.
- **B-prev:** `K3_ids` holds whenever the misuse differs only in a field its id omits: the
  reference, the convention or the function.
- **B-full:** `K5b_ids` holds always, since an id cannot determine a function. `K6b_ids` holds when
  the label is false. `KREF_ids` holds when the refutation's range differs from the ask's.
- **B-full′:** `K5b_ids` and `K6_ids` hold always. `KREF2_ids` holds when the refutation is of
  another accuracy.
- **C:** `KREF_C_limit` holds when the refutation is filed under another free id.

## 8. Measures

| | A | B (any id) | C | D |
|---|---|---|---|---|
| guarantee | the product's check only; no contract | as A, plus whatever the id encodes; never the function or the convention | `serves_sound`, EC8, EC-P, EC10 [proof] | as C, plus D-hit and `cidR` checked by the type (`EvidD.id_eq`) |
| refutations read | when the issuer shares ids | B-full: never across ranges; B-full′: never across accuracies | when the issuer shares ids (KREF-C) | always within one subject, error definition and names |
| permissive | R1–R6, and also the misuses | refuses R1, R2, R6 (and R3, R4 for B-full) | R1–R6 | R1–R6 |
| cost | KREF3, KF1 | KF1 | KREF3, KF1 | KREF3, KF1 |
| user-written facts left unchecked | the id, the subject | the subject; the label | none for admission; the record's truth (K8f, K9b) | the same as C |

**Extensibility [code]:**

- **A new realization** needs a `Handle`, or an existing `Impl'` or candidate, plus its records
  (`proofE`/`runE`, one or two lines each) and one `LinkE` or `AdoptedE` (seven lines). No core
  declaration changes.
- **A new error definition** is a constructor of `ErrorDef`. `Holds` stays restricted to the
  product's definition, so no proof-kind evidence exists for it until a semantics is written.

**Clarity [code]:**

- In C and D, every field has one meaning, and the only identifier is the product's reading key.
- In A and B, the id carries the contract and the reading key at once.

**User lines [code], counted on the fixtures here:**

- E1 (`split`, proven): about 10 lines on C′ (`implSplitC`, `r6E`, `r6Link`) and 9 on B
  (`r6Adopted`, with the existing `splitB`).
- E3 (three tiers): three records of 1–2 lines each, and one `LinkE` or `AdoptedE` per tier.
- E6: `fixedV2`, 9 lines, plus three records.

**Declarations [code]:**

| module | definitions and structures | theorems |
|---|---|---|
| Core | 29 | 16 |
| Schemes | 23 | 5 |
| Fixtures | 17 | 18 |
| Controls | 50 | 90 |
| Adapters | 12 | 12 |
| ValuedS2 | 30 | 20 |

The minimal product candidate is Core plus D's part of Schemes. It is not counted separately.

## 9. Deviations

- **D1.** `Admit` is the predicate `AdmitG Serves true true` (an existential with three
  conjuncts), not a structure. Its meaning is as amended.
- **D2.** `goodFor` restates the condition that `Requirement.holdsAllowing` uses inline.
  `goodFor_iff` proves it equal to `SatisfiedAllowing`'s condition.
- **D3.** In the B columns, the ids are assigned at judgement time (`admitB idf`), and the
  evidence keeps its fixture ids.
- **D4.** The controls are stated through both adapters only for K1, K5b, K6, KSUP, R5-T2 and R6.
  The rest carry over by `adapters_agree` and by definitional equality, without a theorem of their
  own.
- **D5.** KCOL's predicted cost under D (a spurious refusal through a colliding id) was not built.
  Only the collision itself was.
- **D6.** The optional code-derived handle (P0-opt) was not built, so K9b remains a limit.
- **D7.** The core imports `DesignB` transitively (see H5).
- **D8.** `Evid.withId` and `Evid.toD` were added in order to build D's fixtures from C's.
- **D9.** KSR is stated at the witness level (§4).
- **D10.** S2-3 is shown by exclusion as `missing` for a wider use (`E6_selection`) and by KREF-S2
  for the check path. A smaller-range claim never reaches the check, because `usable` filters by
  range first.
- **D11.** The user lines are counted by hand [code], not by a committed script.

## 10. Checks run

`bash check.sh` ran on Linux x86_64 with Lean 4.36.0, under `MALLOC_ARENA_MAX=2` and
`LEAN_NUM_THREADS=3`:

- No `native_decide` or `bv_decide` is found. No `sorry` is found outside `NegAxiom.lean`, and no
  `axiom` is declared.
- C2: 10 copied files equal their source at `8884eb3`.
- C1: the product is unchanged against `fee578ce` (`std`, `Evidentc`, `Evidentc.lean`, the root
  Lake files, `scripts`, `experiments`, `docs`).
- `lake build RealizationEvidence EvidenceContracts` completes (107 jobs).
- `check-axioms.py check --count 177` accepts all reports, which use only propext,
  Classical.choice and Quot.sound. The list of theorems equals the theorems declared.
- Control H: `forged_holds`, proved by `sorry`, is rejected.

## 11. Recommendation and author decisions

No ordered decision rule was pre-registered for P0. Its refutation conditions (H1–H4) and the
first measure, guarantee strength, give the following:

- A and every B variant have counterexamples among the seven misuse controls.
- C has none, but its refutation reading rests on an unchecked id convention (KREF-C).
- **D has no counterexample, and its id is checked by the type.**

**The identification scheme this outcome supports is D** (C with `cidR` as the product's
reading key and as a cache key), on C′ or on B alike. It is a proposal, not a decision. As a
product change, it would be one additive module beside `Evident.Computation.Realization`, holding
`Handle`, `ErrorDef`, `EContract`, `Serves`, `Evid`, `Admit`, `cidR` and `EvidD`. No existing
declaration would change.

These stay with the author:

- whether to take D, and with it the over-refusal it costs (KREF3, KF1);
- whether record integrity (K8f, K9b) is to be addressed, for example by a subject computed from
  generated code, which is a change in the plan modules;
- whether the product's selection gets an allowing form (KENV-S2);
- whether `sampledRun` at `tested` is to be restricted (P1's method axis);
- the choice between B and C′ (P1);
- any merge into the product.

## 12. Not established

- the truth of any record: a record may be false, as K8f and K9b show;
- that `cidPrefixed`/`cidR` is injective [hyp]. D does not need it for safety;
- the predicted cost of a `cidNaive` collision under D (D5);
- semantics for error definitions other than the product's, and for environments;
- the code-derived handle (D6);
- the observed maximum of 1 on any host other than the one that measured it in the previous study.
