# P1: the branch taken on P0's outcome

Written 2026-12-22T09:05Z, before any P1 build. It applies the dependency table of `PREREG-P1.md` §13 as amended
by `PREREG-P1-AMEND.md` §13 to P0's outcome as reported in `README-P0.md`. Re-checked against P0's review fixes,
commit `1e436f8` (deviations D12–D17), which was under re-review at the time of writing; the first version was
read at `dc88a57`. Rows marked **changed at `1e436f8`** say what moved. Nothing here changes a registered property, prediction or decision rule; the
deviations it records are listed in §3.

**Condition.** The decision rests on the P0 facts listed in §1. If the independent review of P0 changes any of
them, this file is superseded by a new file that says which row changed. It is not edited.

## 1. The P0 facts used

| # | P0 fact | label in `README-P0.md` |
|---|---|---|
| F1 | H1 not refuted: schemes C and D refuse K1–K7, K5b and K6b, and C refuses KREF, KSUP and KID; D refuses all of these and KREF2; both admit R1–R6. **Changed at `1e436f8`:** H1 is not refuted only under the witness-level reading of KSR (D9): C and D admit KSR, through a legitimate proof over a wider range | [proof] |
| F2 | KREF-C, a predicted limit of C, is admitted by C as predicted (`KREF_C_limit`) | [proof] |
| F3 | EC-P, EC7, EC8 and EC10 are proved (`Admit.product`, `serves_sound`, `Admit.holds_of_proven`, `admit_antimono`, `admit_of_append`). **Changed at `1e436f8` (wording only, D17):** EC10 (`admit_of_append`) is stated, and now described, for a witness already in the list; new evidence that itself serves can still admit. The statement is unchanged | [proof] |
| F4 | KF1 and KREF3 are refused at their registered cost. **Changed at `1e436f8` (D13, D15):** both requirements are now proved true (`KF1_true`, `kref3_holds`), so these refusals are over-refusals. C refuses them only when the related records share one free id; with separate ids C admits both (`KREF3_C_distinct`, `KF1_C_distinct`). D refuses them in every arrangement of ids | [proof] |
| F11 | **New at `1e436f8` (D13).** D also over-refuses across conventions (`KCONV`) and across functions under one subject (`KFUN`), because `cidR` leaves both out; C admits both | [proof] |
| F12 | **New at `1e436f8` (D14).** S2 candidates are typed by their selection ask (`SelAsk`, `ForAsk m a`, `selectFor`, `ForAsk.tie`, `ForAsk.proven_sound`). `Valued2`, `toCandidate` (S2's) and `profile` are unchanged. `S3_probe_raw` is a new limit of the product's `Selection.Candidate` | [proof] |
| F13 | **New at `1e436f8` (D17).** Three docstrings in the core's kept files (`Schemes.lean` twice, `Fixtures.lean` once) now name the earlier study's directory by its path | [code] |
| F5 | H3 refuted on its B-full′ clause only (B-full′ admits R3 and R4) | [proof] |
| F6 | H5 refuted on its import clause only. The core uses no declaration of either design, but imports one design transitively (`Core` → `RealizationEvidence.Accuracy` → `F32` → `DesignB`). The adapter-size clause holds: 3 declarations per adapter against a bound of 6 | [code] |
| F7 | `adapters_agree`: the two adapters compute the same `EContract` for the same subject and function | [proof] |
| F8 | Deviation D4: controls are restated on both adapters only for K1, K5b, K6, KSUP, R5-T2 and R6 | [code] |
| F9 | Limits K8f, K9b, KSAMP and KENV-S2 | [proof] |
| F10 | On the core, B's `domain`, `accuracy` and `claim` are not read, and C′'s `Contract'` is not used | [code] |

## 2. The branch, row by row

| row (P1 §13 / amendment §13) | condition | P0 outcome | branch taken |
|---|---|---|---|
| S is built on `Evid` (scheme C); if C is refuted, P1-a is suspended | H1 for C | not refuted (F1) | **P1-a proceeds** on `Evid`, with `idOf` = `cidR` plus the method-tag suffix (amendment §1) |
| `baseId` | closed in the amendment | — | closed |
| `cidR` as amended; if KREF fails, Q6 is suspended | KREF under D | refused (F1) | **Q6 proceeds**. Q6's fixture is re-checked against P0's `krefE`/`krefR` before use |
| `Admit`'s `eServes`; if EC-P or EC10 is unproved, `AdmitM → Admit` and Q11b are suspended | EC-P, EC10 | proved (F3) | **`AdmitM → Admit` and Q11b proceed** |
| KF1/KREF3 costs | reproduced in P0 | refused (F4); **changed at `1e436f8`**: proved over-refusals, conditional for C and unconditional for D | CX10's prediction stands: S's `idOf` extends `cidR`, so S reproduces them as D does, in every arrangement of ids. They are reported as over-refusals of true contracts |
| (new at `1e436f8`) KCONV/KFUN | no row registered | D over-refuses (F11) | No P1 property is added. S and N both build ids on `cidR`, so they are predicted [hyp] to inherit KCONV and KFUN. This is reported beside CX10 as an inherited cost; registering it as a property would need a further amendment |
| (new at `1e436f8`) H1 qualified on KSR | — | F1 | No row changes. P1 inherits the witness-level reading of KSR: S's `AdmitM` reduces to `Admit`, which admits KSR the same way |
| (new at `1e436f8`) S2 by ask | — | F12 | No effect: P1-a does not use `Valued2` (amendment effect 7), and the P1-b builder base holds no S2 module |
| P1-b's one spec is P0's two adapters; if H5 is refuted, the spec does not exist and P1-b compares on RE forms | H5 | refuted on the import clause only (F6) | **P1-b proceeds on P0's adapters** (deviation P1D1, §3) |
| E7's method data come from P1-a if P1-a has passed, else P0 `Kind` | P1-a passed | P1-a not yet run | **E7 uses P0 `Kind` only** (`proof`, `exhaustiveRun`, `sampledRun`) |
| (amendment effect 10) KENV-S2 | — | a limit (F9) | E7's environment-restricted runs are used for admission only, never for selection through `Valued2` |
| (amendment effect 11) B's unread fields | — | F10 | counted as unchecked in `COUNTING.md`, as committed |

**Rows with no effect on P1.**

- F5 (H3's B-full′ clause): P1-b admits through `Admit` (scheme C) via the adapters, never through B-full′.
- F2 (KREF-C): P1-b inherits this limit of `Admit` equally for both designs, through `adapters_agree` (F7). KREF
  is therefore not used to tell the two designs apart; it is reported per design as the same limit.

- F4, F11 (C's conditional and D's unconditional over-refusals): P1-b admits through `Admit` (scheme C), so for
  both designs alike `KREF3_C_distinct`, `KF1_C_distinct`, `KCONV` and `KFUN` admit, by their first conjunct.

**D4 (F8).** Each builder restates through their own adapter the scheme-C controls that are not yet restated,
as a required item of `SPEC.md` §6. That file lists them, including those added at `1e436f8`. A missing one is
reported as "not expressible" with a reason.

**F13, for blinding.** The kept core files are copied unchanged, so the three docstrings stay in the builder
trees. They name a directory path and give no content, and that directory is absent from every builder tree.
`BUILDER-BASE.md` §5 allows exactly these three occurrences, and its read audit flags any attempt to reach that
path. Reviewer and counter packets replace the path in comments under the renaming rule.

## 3. Deviations recorded

**P1D1. P1-b keeps P0's adapters as the one spec although H5 is marked refuted.**

- What the row protects: that one common contract exists, which both designs reach through small adapters, so
  that P1-b compares the designs on equal terms rather than on each one's RE form.
- Why that holds: both adapters exist and are small (F6, adapter-size clause), they agree (F7), and the core uses
  no declaration of either design (F6). The failed clause is a transitive import of a module the core does not
  use.
- What follows from the failed clause, for blinding: a builder tree that contains P0's core unchanged also
  contains `DesignB.lean`, and through `RealizationEvidence.Fixtures` also `DesignC.lean` and `DesignD.lean`. The
  builder of the other design would therefore see design B. This is resolved by the neutral builder base of
  `BUILDER-BASE.md`, which removes those imports by deletion only and is accepted only if every kept P0
  declaration has the same statement and axioms as in the full tree.
- What is not done: the comparison on RE forms is not run.

**P1D2. The two builder prompts are identical except for the labels X and Y.** The amendment allowed them to
differ in the design's own record names. Both builders find their design at the same neutral module path
(`P1Design.Own`), so no record name needs to appear in a prompt. This is stricter than registered.

**P1D3. The X/Y coin and the renaming map are sealed, not committed in clear, before the build.** The amendment
said that the coin is recorded "in the commit". A coin in clear in the repository would name the design behind X
to anyone who reads it. The coin and the map are instead committed now as sha256 values (`SEALED.md`), and the
files are committed in clear after the six comprehension answers and the UUF counts have been recorded. A sealed
file whose hash does not match `SEALED.md` invalidates the comprehension test and the UUF counts.

**P1D4. The comprehension keys are scored against Lean, not against the sealed prediction.** Each of the twelve
questions has a Lean harness over P0's core (sealed with the keys). The scoring key is the value the harness
checks. The sealed key is a prediction; a mismatch is reported as a missed prediction and changes no score. A
harness item that does not compile voids that question for both designs.

## 4. The files of the blinding package

| file | committed | read by |
|---|---|---|
| `P1-BRANCH.md` (this file) | now | integrator, analysts |
| `BUILDER-BASE.md` | now | integrator only |
| `SPEC.md` | now | both builders, the integrator |
| `PROMPT-X.md`, `PROMPT-Y.md` | now | one builder each |
| `QUESTIONS.md` | now | the six reviewers (in the renamed packet) |
| `COUNTING.md` | now | integrator; the counters receive the renamed table only |
| `SEALED.md` | now | anyone |
| `RENAMING.md` | sealed; in clear after the measures | integrator only until then |
| `QUESTIONS-KEY.md` (keys and harness) | sealed; in clear after the measures | integrator only until then |
