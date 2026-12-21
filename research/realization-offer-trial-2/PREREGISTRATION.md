# Preregistration: trial 5, a supplementary trial of the change to `realization-selection/select`, and the mapping of `realization-offer/select` to later heads

Status: see [Amendment 1](#amendment-1-2026-12-21-before-any-run) (committed at `d495026`, not run). Date: 2026-12-21.

This file is committed together with exactly the files of `expected/` and the README of this
directory, and with nothing else, before any trial code of this directory exists and before any outcome of
this trial is evaluated. The README names that commit after it exists. Later edits are only appended under
[Amendments](#amendments).

Placeholders are written `«PENDING: …»`. A row whose placeholder is still open at the run is
**incomplete**.

## Why this trial

Trial 4 (`research/realization-offer-trial/`, preregistration `5511130`, run `3c92aab`, log
`results/c82823c.log`, record `docs/incubation/realization-offer.md`) judged S, the change of
draft pull request #828 to the placed unit `realization-selection/select` (unit 4 of
`docs/incubation/realization-quality-selection.md`), **refuted as registered**:

- the mutations M7 and M8 of `Candidate.profile` stop the library from building, because the
  library theorems that break stay true under each mutation; under Amendment 2 of trial 4, as
  its independent review confirmed, they count as not caught, which falsifies P4 and P3(c);
- P1 is incomplete: tool E's self-test failed at its step 4, and the classifier of P1 missed
  `Selection.Candidate.mk._flat_ctor`; the classifier was changed after that output was seen
  (deviation D3, post hoc).

The change adds own requirements to every candidate, while the responsibility of reference of
unit 4 judges each candidate "under the one profile p". It is therefore change kind 5b of
[Updating a placed unit](https://github.com/kamiazya/takakazu/blob/357c838655ef32fc438a1c6545add3d042545d65/docs/placement-policy.md#updating-a-placed-unit) (policy at main `357c838`), which asks for
"a trial of the extended responsibility, as for a new result". This trial is that further
trial, narrowed to what trial 4 left refuted or incomplete and to what changed since.

**What this trial does not change.** Trial 4's verdicts stay as recorded, every one: S refuted
as registered at C1 `140d63b9212e8b6d8ec798c681d7fd10f7749b9a` (P4 and P3(c) falsified by M7
and M8, P1 incomplete), the P32 findings, and every row trial 4 left unverified. C1 has no
`Candidate.profile_eq`; nothing below is evidence about C1, and no reading below is applied to
trial 4's data to change its verdict. One finding about trial 4's controls is recorded without
re-judging it (M6 and P8, under "Rule F: an additional analysis").
A result of this trial is a result of trial 5 only. The record will hold both trials.

**Decisions of the maintainer that this file follows.** Keep trial 4's refutation unchanged,
M7 and M8 included, with the P32 findings and the unverified scope; distinguish "a proof of a
true theorem broke" from "a false property was detected"; redo P1 under a new preregistration;
narrow the trial to what is needed; state the commit and scope of every reuse; never relax a
criterion for the trial's convenience.

## Where the trial lives

Route 3 of [Incubation](https://github.com/kamiazya/takakazu/blob/357c838655ef32fc438a1c6545add3d042545d65/docs/placement-policy.md#incubation): this research directory,
`research/realization-offer-trial-2/`, on the branch `claude/realization-offer-trial-2`, based on
trial 4's branch at `19d688028acc6146238febe92e1585cae240cd4d` (the record correction, a
fast-forward of `62fec543dce5` that changes only `docs/incubation/realization-offer.md`; trial 4's
directory and its oracles are present by path and unchanged),
with its own draft pull request «PENDING: #». Nothing of it is merged; nothing is added under
`experiments/`; no unit file is added or changed. Every commit under trial is the head of a
draft pull request, `main`, or an ancestor of one (below). Commits the trial creates are
scratch worktrees only (mutations, the self-test's scratch change) and are not committed.

## Exact objects (fixed now)

### Commits

| Name | Commit | What it is |
| --- | --- | --- |
| main | `357c838655ef32fc438a1c6545add3d042545d65` | `origin/main` on 2026-12-21; unit 4 placed |
| E | `eb2b02f8156515ef665b7b2bde70d38dd0d526eb` | head of #828 (`claude/realization-offers`); **the blobs of S placed** |
| C1 | `140d63b9212e8b6d8ec798c681d7fd10f7749b9a` | trial 4's C1; ancestor of E; used only for the bridge P1b |
| C2 | `5033e8012ef3e1d66ef24fbc33b1fa04e2b94c2f` | trial 4's C2; ancestor of H2 |
| C6a | `c97b816dae44866d933214413355db09cd3775d0` | trial 4's C6a; ancestor of H3 |
| H2 | `2ae12ed8f98ef34e114afcee6dc6f12dff10e013` | head of #844 (`claude/selection-to-plan`) |
| H3 | `3cfcbcb5f058f7cc3421fc404466fe61053a1e3d` | head of #847 (`claude/feasible-selection`) |
| M51 | `f33f1d83165ec5fae0b0169529ce8dd58ffe291f` | head of #851 (`claude/realization-metrics`, base #828): merge of E into `15f5eff` |

Checked on 2026-12-21 with `gh api repos/kamiazya/takakazu/pulls/<n>`: those are the heads of
#828, #844, #847 and #851. `check.sh` checks each by full SHA and stops if a pinned commit is
missing.

### Blobs (checked now with `git rev-parse <commit>:<path>`; `check.sh` checks again)

| File | main | C1 | E | C2 | H2 | C6a | H3 | M51 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Evidentc/Realization/Select.lean` | `ec2f2b94debb` | `901c1f1973cc` | `eef01c020130` | `901c1f1973cc` | `eef01c020130` | `901c1f1973cc` | `eef01c020130` | `23e5a732f665` |
| `Evidentc/Realization/SelectControls.lean` | `a698571d16d7` | `1feca24f7ec2` | `1feca24f7ec2` | `1feca24f7ec2` | `1feca24f7ec2` | `1feca24f7ec2` | `1feca24f7ec2` | `00fc2d2228b8` |
| `Evidentc/Realization/Offer.lean` | — | `e79ed8f1ea6d` | `65cb679ae7a5` | `5a78d7ea0ad0` | `56a8a2a1aadd` | `5a78d7ea0ad0` | `56a8a2a1aadd` | `77b7bcbb458f` |
| `Evidentc/Realization/OfferExamples.lean` | — | `2d35b4cbeb8e` | `2d35b4cbeb8e` | `c0c26935cdf1` | `c0c26935cdf1` | `c0c26935cdf1` | `c0c26935cdf1` | `2d35b4cbeb8e` |
| `Evidentc/Realization/Feasible.lean` | — | — | — | — | — | `cafd815948eb` | `8c9931896090` | — |
| `Evidentc/Realization/FeasibleExamples.lean` | — | — | — | — | — | `7b5a70162ad9` | `7b5a70162ad9` | — |
| `Evidentc/Realization/Metrics.lean` | — | — | — | — | — | — | — | `2de7d9df170f` |

Full blobs of S placed: `Select.lean` `eef01c020130270207bcb00c6cea703484f4af9f` (=
`git show eb2b02f:Evidentc/Realization/Select.lean | git hash-object --stdin`), `SelectControls.lean`
`1feca24f7ec2e26beabf265ed1c664eec2dbad0e`.

**R1 (reused from trial 4, re-checked now).** These blobs are equal at main, E, H2, H3 and M51:
`Plan.lean` `a418474b667c`, `Examples.lean` `35389fd742cc`, `Negative.lean` `a9c191573793`,
`Evidentc/Backend/Count.lean` `f73e04f72bd9`, `std/Evident/Computation/Quality.lean`
`5923a7e798ec`, `std/Evident/Computation/Realization.lean` `75afe0243beb`,
`std/Evident/Verification/Assurance.lean` `00c1a8a98b82`, `lake-manifest.json` `d84184521a0e`,
`std/lake-manifest.json` `fb0bf700f7a0`, `tests/library/check.sh` `961fa2bb53cc`,
`scripts/check-axioms.py` `1bea7d6e2640`. `lean-toolchain` is `leanprover/lean4:v4.36.0` at
every commit above.

**Main and trial 4's base.** `git diff 7a527f6 357c838` touches only `AGENTS.md`,
`docs/placement-policy.md` and `governance/` (#846); no file of `Evidentc/`, `std/` or
`tests/library/` differs. So every library observation of trial 4 at `7a527f6` is about the same
library tree as main.

### The change S: every declaration added, changed, restated or proof-only (main → E)

From `git diff 357c838 eb2b02f -- Evidentc/Realization/Select.lean Evidentc/Realization/SelectControls.lean`.
Names relative to `Evidentc.Realization`.

| Declaration | Change | Kind of evidence here |
| --- | --- | --- |
| `Selection.Candidate` | new field `own : Assurance.Profile := []`; with it every name Lean generates for the structure (`expected/P1-generated.txt`) | P1 (statements), P2 (behaviour for `own = []`), P41 (printing) |
| `Selection.Candidate.own`, `Selection.Candidate.own._default` | new projection and default value | P1 |
| `Selection.instReprCandidate` (derived `Repr`, name per `P1-generated.txt`) | **value changed**: every candidate now prints a field `own`; a candidate written without it prints `own := []`. Not conservative for printing. Tool E cannot see it (it prints only the type of this constant) | P41 |
| `Candidate.profile` | value changed from `p.map (retarget c.subject)` to `c.own ++ p.map (retarget c.subject)`; docstring changed | P1, P3, P4, controls |
| `Candidate.profile_eq` | **new** theorem, `c.profile p = c.own ++ p.map (Selection.retarget c.subject)`, proved by `rfl`; not tried by trial 4 (absent at C1) | P1, P1b, P10. It is expected in the error sets of L6, L7 and L8; its failure there never counts as a catch for the verdict, because Amendment 2 names it as its example of a theorem that does not count. Rule F reports that failure separately, as an analysis only |
| `Candidate.profile_of_own_nil`, `Candidate.facts_of_own_nil` | new theorems | P1, P2(a) |
| `Candidate.excluded_of_no_own_claim_about` | new theorem | P1, P3(b), L6 |
| `Candidate.facts_claims_perm` | **restated**: added hypothesis `ho : c.own = c'.own`; proof changed | P1, P7, P40 |
| `selectWith_claims_perm` | **restated**: `(f c).own = c.own` added to the hypothesis; proof changed | P1, P7, P40 |
| `SelectControls.realizesAbout_as_written` | **restated**: added `h : c.own = []`; proof changed | P1, P9, P40 |
| `Candidate.excluded_of_unmet`, `Candidate.meets_of_exclusions_nil`, `selectWith_chosen_meets`, `Selection.Admitted.meets` | same statement text; "the profile" they state now includes the own requirements | P8 |
| `Candidate.excluded_of_no_claim_about`, `selectWith_chosen_supported` | proof only (`List.mem_append_right`); same statement; the second covers the requirements of `p` only | P8 |
| module documentation of `Select` | new section "Relative to the fourth version"; item list of the structure; docstrings of `Candidate`'s field and of `Candidate.profile` | P3 to P6 test its claims |
| shard `tests/library/axioms/Evidentc.Realization.Select.txt` | four lines added (`excluded_of_no_own_claim_about`, `facts_of_own_nil`, `profile_eq`, `profile_of_own_nil`): 103 theorems | P10 |

From C1 to E (`expected/hunks-C1-eb2b02f.diff`, byte for byte `git diff` as below): the new
`Candidate.profile_eq`; the proofs of `Candidate.profile_of_own_nil` and
`Candidate.facts_claims_perm` rewrite with it instead of `unfold Candidate.profile`;
`SelectControls.lean` unchanged. Outside S, `Offer.lean` changes the proof of
`Offer.chosen_supported` the same way.

**What #851 changes in S, outside this trial's object.** At M51, `Select.lean` (blob
`23e5a732f665`) imports the new module `Evidentc.Realization.Metrics`, and removes the
definitions `Example.maxError` and `Example.divisions` (replaced by `open Metrics (maxError
divisions)`); `SelectControls.lean` opens `Metrics`. These are not the blobs placed by S and are
not tried here as part of S. U4 records them descriptively; if #851 is placed, its pull request
maps them.

## P1 again: the instruments, fixed before the run

### Tool E, reused unchanged

Tool E is trial 4's `oracle/stmtdiff/`, used by path from
`research/realization-offer-trial/oracle/stmtdiff/`, unchanged since trial 4's preregistration
commit `5511130e6a4169244aadc24919516f8c227b21dd`. `check.sh` checks, before anything else,
`git diff --quiet 5511130 HEAD -- research/realization-offer-trial/oracle/` and these SHA-256
values (from `research/realization-offer-trial/oracle/SHA256SUMS`, whose own SHA-256 is
`71f66b1517a0bf5b5bf3d8ca7171dd6f0454e929837af45d75dd11ba7a71dc56`):

```
02a5566a13e5cebae516243d55024b81dddf4322fcf9a10081c36b48b412777f  stmtdiff/StmtDiff.lean
b490eb93c89f1e71b5be4ed79729d8b80939b77ee2c27ce59130198bd4128383  stmtdiff/selftest.sh
671797c49eadee23afa7bee2927c473b051b3271883ae6b0fd5c4ec03d1b7ab9  stmtdiff/README.md
```

**What tool E sees.** One line per constant declared in the given modules (full name, tab,
type), and a value line for 23 fixed constants of `Select`. It does not print the value of any
other constant: not the values of `Offer`'s or `Feasible`'s definitions, not the derived `Repr`.
Those are covered here by other means (P41, the hunk checks of U1 to U3).

### Tool E's self-test expected file: corrected, with the reason

`expected/stmtdiff_selftest.diff` (SHA-256
`c3327b81d95a3d77444b51c2889c481d27f09fc3c9cb1829d3ac387fef15adb9`) holds the two lines that
step 4 of the self-test must find between ENV_A = main and ENV_B = main with the scratch change
of trial 4 (`(selectWith p q ks).profile = some p` written as `some p = (selectWith p q ks).profile`
on the line `    (ks : List Candidate) : (selectWith p q ks).profile = some p := by`, line 1340 of
`Select.lean` at main). The lines are written with `Eq`:

```
- Evidentc.Realization.selectWith_profile<TAB>∀ (p : …) (q : …) (ks : …), Eq (Evidentc.Realization.selectWith p q ks).profile (Option.some p)
+ Evidentc.Realization.selectWith_profile<TAB>∀ (p : …) (q : …) (ks : …), Eq (Option.some p) (Evidentc.Realization.selectWith p q ks).profile
```

**Why.** Tool E prints `Eq a b`, not `a = b`. Trial 4's expected file held `a = b`; the
self-test printed `diff "$expected" "$actual"`, whose lines marked `<` (the expected file) show
`… = Option.some p` and whose lines marked `>` (what the tool printed) show `Eq (…) (…)`
(trial 4 log, `results/c82823c.log`, lines 295 to 301). The reason is in the Lean source of the pinned toolchain:
tool E calls `importModules … {}` with its default `loadExts := false`
(`Lean/Environment.lean`, lines 2797 to 2809: "If not set, every extension will have its
initial value as its state"), so the environment extension that holds notation unexpanders is
empty, and `=` is printed as the application `Eq a b`; built-in delaborators (binders, field
notation `.profile`) still apply. The two lines are copied byte for byte from that log, since
`Select.lean` and every file it imports are the same at main as at `7a527f6` (R1 and the main
paragraph above).

**Correction of a statement elsewhere.** Trial 4's record (`docs/incubation/realization-offer.md`,
P1 row and Negative result 2) says the expected text predicted `Eq a b` and the tool prints
`a = b`. The log shows the reverse. The record was corrected in
`19d688028acc6146238febe92e1585cae240cd4d` on `claude/realization-trial-offer` (verdict
unchanged: P1 incomplete), and the correction is noted publicly on draft pull request #850.
This trial does not edit that record.

**This is not a blind prediction.** The expected lines are the tool's observed output in trial 4.
Step 4 of the self-test therefore checks that tool E, at main, finds exactly the scratch change
and nothing else, and that it is deterministic (steps 1 to 3). That is what P1 needs of it.

**Arguments.** `bash selftest.sh <ENV_A> <ENV_B> expected/stmtdiff_selftest.diff Evidentc.Realization.Select`,
with ENV_A a worktree of main and ENV_B a worktree of main with the scratch change: the single
module `Evidentc.Realization.Select`, as in trial 4. The expected file covers that module only;
the scratch change is in it.

**Order.** The self-test runs first, before any tool E measurement. If it does not pass, no
tool E output of this trial is used: P1, P1b, U1, U2, U3 and U4 are incomplete, and S and the
unit 5 mapping are incomplete unless another critical prediction is refuted. Trial 4's D4 is
kept: ENV_B gets a copy of ENV_A's root build and a link to its `std` build, so both are built at
once; the copy is deleted afterwards.

### The classifier of P1, fixed now

The classifier (trial code, written after this commit) reads `expected/P1.txt` and
`expected/P1-generated.txt` and applies these rules to the constants whose type or value line
differs between two tool E outputs:

1. Strip a prefix `_private.<module>.0.` from the name for matching.
2. A constant is **listed** if its name is an entry of `P1.txt` (under `Evidentc.Realization.`)
   or begins with an entry followed by a dot.
3. Otherwise it is **generated for `Selection.Candidate`** if it matches a pattern of
   `P1-generated.txt`, with `S = Evidentc.Realization.Selection.Candidate`, `<n>` a decimal
   natural number, `<field>` one of `name`, `subject`, `values`, `claims`, `own`, and `<ns>` a
   prefix of `Evidentc.Realization.Selection` of at least `Evidentc.Realization`.
4. Otherwise it is an **equation lemma** if its last component is `eq_<n>`, `eq_def` or
   `eq_unfold` and its stem is listed or generated; it is then attributed to that stem.
5. Anything else is **not listed**.

The list of generated names comes from the Lean sources of v4.36.0, cited line by line in
`P1-generated.txt`, not from trial 4's output. It includes `mk._flat_ctor`
(`Lean/Structure.lean` line 245, added by `Lean/Elab/Structure.lean` `mkFlatCtor`) and every
other name that `mkAuxConstructions`, `mkSizeOfInstances`, `mkInjectiveTheorems`, the
structure's default values and `deriving Repr` produce, and the reserved suffixes of
`Lean/AutoDecl.lean`. It is wider than what changes: a generated name that does not differ is
simply not reported. Any change to these files or rules after this commit is a deviation, and a
deviation made after an output is seen is labelled post hoc and **does not change the verdict**
(unlike trial 4's D3, which this rule replaces).

## Predictions

Kinds of evidence as in trial 4: **proof** (kernel-checked theorem, including an instance of a
library theorem), **exhaustive check** (every point of a finite set), **single case** (`#guard`,
with a twin that must fail), **build** (the set of declarations that report an error),
**statement diff** (tool E), **text check** (a byte comparison of a file or a `git diff`). (C)
marks a critical prediction. Every prediction bears on one tag: **S** (the change to unit 4),
**U** (the mapping of unit 5 `realization-offer/select` to later heads), or **D** (descriptive,
backs nothing). Where a number matches trial 4's, the object is the same, re-judged at E.

### S, judged at E (`eb2b02f`)

- **P1 (C) [S] The changed declarations are exactly the listed ones.** Tool E at main and at E
  on `Evidentc.Realization.Select` and `Evidentc.Realization.SelectControls`: every differing
  constant is listed, generated for `Selection.Candidate`, or an equation lemma of either; every
  entry of `P1.txt` differs (its own constant or one attributed to it); at least one generated
  constant differs. Expected: the 18 constants trial 4 found at C1 and `Candidate.profile_eq`,
  possibly with equation lemmas of `Selection.Candidate.profile` that disappear at E: main
  unfolds `Candidate.profile` once (`unfold Candidate.facts Candidate.profile`, `Select.lean`
  line 1439, in `Candidate.facts_claims_perm`), C1 twice (lines 1409 and 1489), E never (checked
  with `git show <commit>:Evidentc/Realization/Select.lean | grep -n 'unfold.*Candidate\.profile'`;
  `SelectControls.lean` has none at any of the three). This expectation is informed by trial 4's
  output and is reported, not judged; the rule above is what is judged. **Auxiliary constants
  have no exception in P1 or P1b** (unlike U1 to U3): a differing constant whose name ends in
  `proof_<n>`, `_proof_<n>`, `match_<n>`, `_auxLemma…` or `_sparseCasesOn_<n>` counts only if
  rule 2 attributes it to a listed entry (its stem is the entry) or rule 4 applies; otherwise it
  is "not listed" and falsifies P1 (resp. P1b). Falsified if a constant is not listed, or an
  entry does not differ.
- **P1b (C) [S] Bridge from C1 to E.** (a) Completeness check, not a prediction (its text was
  verified when `expected/` was written, and is checked again at the run): text check: `git diff` C1..E on `Select.lean` and
  `SelectControls.lean`, with the options of [Reproduction](#reproduction-and-resources), equals
  `expected/hunks-C1-eb2b02f.diff` byte for byte. Its changed lines are the new theorem
  `Candidate.profile_eq` and lines inside the proofs of `Candidate.profile_of_own_nil` and
  `Candidate.facts_claims_perm` (read now from the file). (b) Tool E at C1 and at E on the same
  modules: the only differing constants are `Candidate.profile_eq` (added) and equation lemmas
  of `Selection.Candidate.profile` (by rule 4), with no exception for auxiliary constants (as in
  P1). Falsified otherwise. Only (b) is a prediction. If (a) fails, the unit 5 mapping does not
  hold, as for U1 to U3, and P1b(b) is still reported.
  P1b lets this trial cite trial 4's observations at C1 as context, and it is a condition of the
  unit 5 mapping (`Select` at H2 and H3 is E's blob); no verdict of S rests on trial 4's
  observations.
- **P2 (C) [S] Conservativity for `own = []`, at E.** (a) Proof: `Candidate.profile_of_own_nil`
  and `Candidate.facts_of_own_nil` instantiated for trial 2's `cD`, `cS`, `cF` and the twins
  `hD`, `hS`, `hF`. (b) Single cases: trial 2's records (P2 to P12), as literals, equal at E; the
  sources and their SHA-256 values are those of trial 4's P2(b) (`experiments/realization-product-path/`
  at `13ee2394d474d14096c2ba056fd78b6868150672`), recomputed by `check.sh`. (c) Exhaustive check:
  the twins' records (trial 4's `twinLines`, 30,720 lines) built and run at main and at E are
  byte-equal. Falsified by any theorem that does not elaborate as stated or any record that
  differs.
- **P41 (C) [S] The printed form of a candidate is not conservative, and changes by exactly the
  new field.** For `xr : Candidate := { name := "a", subject := "s", values := [], claims := [] }`,
  written without `own`: (i) `reprStr xr` at main is
  `{ name := "a", subject := "s", values := [], claims := [] }`, and at E is
  `{ name := "a", subject := "s", values := [], claims := [], own := [] }` (single cases at each
  commit); derived from `Lean/Elab/Deriving/Repr.lean` `mkBodyForStruct` (lines 26 to 46: every
  field in declaration order, `field := repr`, separated by `,` and a line break, inside
  `Format.bracket "{ " … " }"`, a default-valued field not omitted), and the line fits in the
  default width 120 of `Format.pretty` (`Init/Data/Format/Basic.lean` lines 382 and 415), which
  `reprStr` uses (`Init/Data/Repr.lean` line 46). (ii) Descriptive: for `cD`, `cS`, `cF`, `reprStr` at E with
  the substring `, own := []` removed is compared with `reprStr` at main; each is recorded
  (line wrapping may differ). This is stated as a **finding of the change**: for every candidate
  written without the field, the selection, its record and its facts are the same (P2), but its
  printed form is not; no listed theorem is about the printed form. Falsified if (i) differs.
- **P3 (C) [S] An own requirement is asked as written.** Trial 4's P3 (a), (b), (c), with the same
  inputs and expected values, at E; `Candidate.excluded_of_no_own_claim_about` instantiated for
  (b). Falsified if (a) is excluded, (b) admitted, or (c) acts as retargeted.
- **P4 (C) [S] Own requirements beside a profile of two requirements.** Trial 4's P4, all 8
  cases, at E: excluded exactly when one is unmet, with `unmetAssurance` listing the unmet ones in
  the order own, `pA`, `pB`.
- **P5 (C) [S]**, **P6 [S]**, **P7 (C) [S]**, **P9 [S]**: trial 4's P5, P6, P7 and P9, with the
  same inputs, expected values and falsifiers, at E.
- **P8 (C) [S] "The profile" includes own requirements; `selectWith_chosen_supported` does not.**
  Trial 4's P8 (its three proofs) at E, and, new here, the single cases P8.a, P8.b, P8.c of
  `p8` (defined under [Scratch controls](#scratch-controls-that-let-the-library-build-w-d)), each
  `true` for the product, with twins. Falsified if a proof does not elaborate or a case is
  `false`.
- **P10 (C) [S] Build, theorems, axioms, imports at E.** The library builds;
  `tests/library/check.sh` passes; the shard of `Select` lists main's 99 theorems and the four
  new ones (103), that of `SelectControls` its 37; each theorem depends on a subset of `propext`,
  `Classical.choice`, `Quot.sound`, and `Candidate.profile_eq` and `Candidate.profile_of_own_nil`
  depend on none (as the committed shard at E states); `Select` and `SelectControls` import
  neither `Plan`, `Offer` nor `Feasible`, transitively.
- **P40 (C) [S] Each restated theorem keeps its old guarantee for the inputs it was about.**
  Proof, three trial theorems, each derived from the restated library theorem only:
  - from `Candidate.facts_claims_perm`: for `c c'` with `c.own = []` and `c'.own = []`, the
    statement at main (`hn`, `hs`, `hv`, `hc` ⊢ `c.facts p = c'.facts p`);
  - from `selectWith_claims_perm`: for `f` and `ks` with `∀ c ∈ ks, c.own = [] ∧ (f c).own = []`,
    the statement at main (the hypothesis without `own`, ⊢ `selectWith p q (ks.map f) = selectWith p q ks`);
  - from `SelectControls.realizesAbout_as_written`: for `c` with `c.own = []`,
    `c.profile realizesAbout = realizesAbout`.
  The inputs of the old statements are candidates without own requirements: before the change
  the field did not exist, and every candidate written then has `own = []` by its default. For
  `selectWith_claims_perm`, the old `f` also produced only such candidates, hence the condition
  on `f c`. Falsified if a derivation does not elaborate. P40 is a proof local to the trial. It
  does not meet, and does not replace, the policy's requirement for a restated theorem that "a
  listed theorem of the unit derives the old statement for those inputs, or the old statement
  stays a listed theorem" ([Updating a placed unit](https://github.com/kamiazya/takakazu/blob/357c838655ef32fc438a1c6545add3d042545d65/docs/placement-policy.md#updating-a-placed-unit)); that is
  for the placing pull request and its review.

### U: the mapping of unit 5 to later heads

Trial 4 found O holds at C2 and at C6a, and F holds at C6a, at blob `901c1f19` of `Select`.
The heads have moved to H2 and H3, and #851 adds a module. These predictions show what differs.

U1 to U3 are **completeness checks**, not predictions: their text parts ((a), and the shard
comparisons) were verified when `expected/` was written, and the reviewer of this file
regenerated them; tool E, the builds and the `rfl` theorems are checked at the run. A failure of
any part still makes the unit 5 mapping (or U3) not hold.

- **U1 [U] C2 → H2 changes only proofs.** (a) Text check: `git diff` C2..H2 on `Offer.lean`
  and `OfferExamples.lean` equals `expected/hunks-C2-2ae12ed.diff` byte for byte; its two hunks
  each replace `unfold Candidate.profile` by `rw [Candidate.profile_eq]` inside a proof
  (`Offer.chosen_supported`, `Offer.select_ok`; read now). (b) Tool E at C2 and at H2 on
  `Offer` and `OfferExamples`: no constant differs except **auxiliary** ones, defined as a
  name whose last component (after rule 1) begins with `proof_`, `match_`, `_proof_`,
  `_sparseCasesOn_`, `_auxLemma` or is an equation-lemma suffix: the generated and internal
  names of `Lean/AutoDecl.lean` lines 26 to 37 (`proof_`, `match_`, and `Name.isInternal` for a
  component that begins with `_`) and `Lean/Meta/Eqns.lean` lines 52 to 65; each auxiliary
  difference is listed. The value line of `Selection.Candidate.profile` is the same at both.
  (c) Text check: the shards of `Offer` (13) and `OfferExamples` (2) are byte-equal at C2 and H2
  (checked now: equal). (d) H2 builds and `tests/library/check.sh` passes. Falsified by a
  differing hunk, a non-auxiliary difference, a shard difference or a failure.
- **U2 [U] C6a → H3 changes only proofs.** As U1, on `Offer`, `OfferExamples`, `Feasible`,
  `FeasibleExamples`, against `expected/hunks-C6a-3cfcbcb.diff` (three hunks: the two of U1 and
  one in the proof of `Offer.check_of_admitted`); shards of `Offer` 13, `OfferExamples` 2,
  `Feasible` 19, byte-equal at C6a and H3 (checked now: equal).
- **U3 [U] The definitions moved by #851 are renamed-same.** At M51 the definitions
  `Evidentc.Realization.Metrics.maxError` and `Metrics.divisions`, declared in `Offer` at E,
  are declared in the new module `Evidentc.Realization.Metrics`, with the same full names.
  (a) Text check: `git diff` E..M51 on `Offer.lean`, `OfferExamples.lean`, `Metrics.lean`,
  `Select.lean`, `SelectControls.lean` equals `expected/hunks-eb2b02f-f33f1d8.diff`. (b) Tool E
  on `Offer`, `OfferExamples` at E, and on `Offer`, `OfferExamples`, `Metrics` at M51: the two
  sets of lines are equal (the module of a constant is not printed), apart from auxiliary
  constants as in U1; `Metrics` declares exactly the two constants (apart from auxiliary ones).
  (c) Proof, at E and at M51: `Metrics.maxError = { name := "maxError", lowerIsBetter := true }`
  and `Metrics.divisions = { name := "divisions", lowerIsBetter := true }` by `rfl` (trial
  theorems; tool E does not print these values). (d) M51 builds and `tests/library/check.sh`
  passes; the shards of `Offer` (10) and `OfferExamples` (2) are byte-equal at E and M51 (checked
  now: equal). Falsified by any difference or failure.

  **Declared outside unit 5.** At M51 `Select` (unit 4) imports `Metrics`. A module that a
  module of unit 4 imports cannot belong to unit 5, which depends on unit 4. So `Metrics` is
  outside unit 5 as this trial maps it: it is unit 4's (a change of its modules, under its own
  kind) or a unit of its own placed before unit 4's change. This trial tries only the
  renamed-same property of the two definitions that unit 5 had at C2 and C6a.
- **U4 [D] What #851 changes in `Select` and `SelectControls`.** Tool E at E and at M51 on
  `Select` and `SelectControls`; every differing constant is listed in the log. Expected:
  `Example.maxError` and `Example.divisions` removed, and the type lines of declarations of
  `Example` and `SelectControls` that mention them now name `Metrics.maxError`,
  `Metrics.divisions`; nothing else. Descriptive: backs no unit, and is not a trial of #851's
  change to unit 4.

## Controls

A control that is not caught falsifies the prediction it serves, as in trial 4.

### Guard twins

As trial 4's: for each single case of a critical prediction, a separate control with one
expected field changed must fail to elaborate. `check.sh` fails unless guards and twins are
equal in number per prediction and every twin fails.

### Library mutations at E (L6, L7, L8): trial 4's strict reading, applied more strictly

Each applied, as an exact text replacement of the line
`  c.own ++ p.map (retarget c.subject)` in `Candidate.profile`, in a scratch worktree of E, never
committed:

| # | Replacement | Trial 4 name | Serves |
| --- | --- | --- | --- |
| L6 | `  p.map (retarget c.subject)` | M6 | P3, P4, P8 |
| L7 | `  p.map (retarget c.subject) ++ c.own` | M7 | P4 |
| L8 | `  c.own.map (retarget c.subject) ++ p.map (retarget c.subject)` | M8 | P3(c) |

**The counting rule.** It starts from trial 4's Amendment 2 in the strict reading that trial
4's record and review state (trial 4's preregistration, Amendment 2, item 1), and applies that
reading **more strictly than trial 4 applied it**, in two ways stated here: to theorems that a
prediction names, and per prediction.

- **Overriding rule: a theorem that stays true under the mutation is not caught, even if named.**
  A theorem in the error set catches a mutation only if its statement is false under the
  mutated definition; a theorem whose proof only followed the old definition's shape does not,
  whether or not the text of a prediction names it. This rule overrides the first clause of
  Amendment 2 ("a theorem that the text of a prediction in its Must-fail column names"), which
  trial 4 applied by name.
- Subject to that rule, a mutation whose library does not build is **caught by proof for a
  prediction** only when its error set holds a theorem that the prediction's text names, or a
  library theorem whose statement is about the property that prediction names, quoted in the
  log with its statement. `Candidate.profile_eq` does not count: Amendment 2 names it as its
  example ("a theorem proved by `rfl` whose statement repeats the old definition, such as
  `Candidate.profile_eq`, with no statement about the property the prediction names").
- **Per prediction.** A mutation must be caught for **each** prediction in its column "Serves",
  separately. Trial 4 needed one prediction of a mutant's Must-fail column to fail (trial 4's
  preregistration: the column "Must fail" of the mutation table, line 821, and Amendment 2,
  line 1071, "caught if a prediction in its \"Must fail\" column fails"; its log, lines 1787
  to 1791, counted M6 as caught for P3 and P8 together, by name for P8). This is stricter, not
  looser.
- Otherwise the mutation is recorded as **"not built"** for that prediction, and **does not count
  as caught**.
- **A mutation that builds is judged as registered**, as in trial 4: it is caught for a
  prediction when that prediction fails when the trial's guards and theorems are run against it.

**Why the change from trial 4's application is in this direction.** P8 now names
`selectWith_chosen_supported` (as trial 4's P8 did), and that theorem is in L6's predicted error
set (its proof at E, `Select.lean` line 1822, uses `List.mem_append_right` on the old shape).
Without the overriding rule, the first clause would count L6 as caught for P8 by name, while
the theorem stays true under L6. With it, the verdict is mechanical: not caught for P8.

**Predicted outcome, stated now.** The error sets of L7 and L8 at E were known to the author of
this file before it was written (communicated by another run; no log of that run is committed,
so it is not cited as evidence): L7 stops on `Candidate.profile_eq` and three theorems that stay
true; L8 on `Candidate.profile_eq` and one theorem that stays true. Under the rule above, **L7
and L8 are expected "not built, not caught"**, and therefore, by the verdict rule below, **S is
expected to be refuted as registered** by them, as in trial 4. The trial is still run: it redoes
P1, re-judges the other predictions at E, and the scratch controls below add information. None
of them can change that outcome. For L6 the set is derived by reading the proofs (a theorem
whose proof fails is still added, with `sorryAx`, so its users elaborate; Lake does not build a
module that imports a failing one): {`Candidate.profile_eq`, `excluded_of_no_claim_about`,
`excluded_of_no_own_claim_about`, `selectWith_chosen_supported`}. `excluded_of_no_own_claim_about`,
named by P3(b), is false under L6 (an own requirement is dropped), so L6 is expected caught for
P3; nothing in L6's set is false under L6 and about P4's or P8's property
(`selectWith_chosen_supported`, named by P8, is about the requirements of `p` and stays true), so
by the overriding rule **L6 is expected not caught for P4 and for P8**.

### Rule F: an additional analysis, post hoc, never counted

> **Built after the L7/L8 error sets were seen (post hoc); it can only add information, it
> never turns a not-caught into caught for the verdict.**

Each theorem T in an L mutant's error set is also classified as:

- **B, a proof of a true theorem broke**: T's statement stays true under the mutant definition;
- **F, a false property was detected**: T's statement is false under it, shown by (F2) a trial
  theorem `¬ (T's statement with the mutant definition in place of Candidate.profile)`.

| Mutant | Theorem | Class | Why |
| --- | --- | --- | --- |
| L6 | `Candidate.profile_eq` | F | states `c.profile p = c.own ++ …`; false for `own ≠ []` |
| L6 | `Candidate.excluded_of_no_own_claim_about` | F | false when `own` is dropped, at P3(b)'s case |
| L6 | `Candidate.excluded_of_no_claim_about`, `selectWith_chosen_supported` | B | about the requirements of `p`; still true |
| L7 | `Candidate.profile_eq` | F | own first, as written; false when `p` comes first |
| L7 | `Candidate.excluded_of_no_claim_about`, `Candidate.excluded_of_no_own_claim_about`, `selectWith_chosen_supported` | B | membership statements; true in any order |
| L8 | `Candidate.profile_eq` | F | own as written; false when an own requirement states no subject |
| L8 | `Candidate.excluded_of_no_own_claim_about` | B | its hypothesis `r.subject = some s` makes `retarget` leave `r` unchanged |

**F2 holds trivially.** `Candidate.profile_eq` restates the definition of `Candidate.profile`, so
its statement is false under **every** mutation that changes the profile's value, whatever
property the mutation breaks. Its failure discriminates no property. The F2 theorems are
recorded, but **only the scratch controls W and D below discriminate a property**. Rule F
results are reported in a separate section of the log and of the record, and enter no verdict.

**Trial 4's controls read by this registration.** At C1 there is no `profile_eq`; every theorem
in M7's and M8's error sets is B, so they are not caught by any reading here either. Trial 4
counted **M6 as caught for P3 and P8** (its log, `results/c82823c.log`, lines 1787 to 1791):
for P3 through `excluded_of_no_own_claim_about` (F, as here), and for **P8 through
`selectWith_chosen_supported`**, which this registration classifies **B**. Under this
registration's rules (the overriding rule above), **trial 4's M6 would not be caught for P8**. Trial 4's verdict is not
re-judged here (it is already "refuted as registered"); the point is recorded as a finding about
its control, and it is why this trial adds the countable P8 controls W6-P8 and W8-P8 below.

### Scratch controls that let the library build (W, D)

These run with the library unchanged. They count for the verdict **in addition to** the L
mutations, never in place of them.

**Wrapper definitions.** The trial defines, in its own package, `profileM6`, `profileM7`,
`profileM8`, and
`factsVia (prof) p c : Selection.Facts := { name := c.name, values := c.values, assurance := Assurance.check c.claims (prof p c) }`,
the text of `Candidate.facts` with `c.profile p` replaced by `prof p c`.

**Identity check (fixed now).** `check.sh` extracts the body of each `profileMk` (the text after
`:=` up to the end of the definition, leading and trailing white space removed) and compares it
byte for byte with the replacement of Lk in the table above, with its two leading spaces
removed. A difference makes every control built on that `profileMk` **incomplete**.

**Bridges.**

- **B1 (proof):** `∀ p c, factsVia (fun p c => c.profile p) p c = c.facts p`, by `rfl`.
- **B2 (single cases, with twins):** for every case of P3, P4 and P8 used below, the reasons
  that `selectWith` records for the candidate equal `exclusions q (c.facts p)`, and the decision
  is `refused` exactly when they are not empty.

If B1 does not elaborate, the W controls are **incomplete** (the wrapper is not tied to the
product). If a B2 guard fails, the product does not record what its documentation states for
that case: **S is refuted as registered**, and the W controls are incomplete.

**W controls.** Each evaluates registered expected values of the prediction it serves with
`exclusions q (factsVia profileMk p c)` in place of the product's reasons, through the product's
`Assurance.check` and `exclusions`. It is **caught** when at least one registered expected value
fails under it, and **not caught** when every one still holds.

| # | Serves | Expected to differ (exact sets non-critical; a different set is a finding) |
| --- | --- | --- |
| W6 | P3(b), P3(c), P4 | P3(b) (not excluded), P3(c) about (not excluded), and the P4 cases where `r` is unmet (`ftt`, `fft`, `ftf`, `fff`) |
| W7 | P4 | `fft` gives `[rA', r4]`, `ftf` `[rB, r4]`, `fff` `[rA', rB, r4]`; the other five unchanged |
| W8 | P3(c) | both cases: about is met, bare is unmet; P3(a), P3(b) and P4 unchanged |
| W6-P8 | P8 | see below: fails on P3(b)'s candidate |
| W8-P8 | P8 | see below: fails on P3(c)'s candidate with the claim about its own subject |

**Assumption of the wrapper, stated.** The wrapper changes the profile that the product's
`Assurance.check` sees, not the product's code. It models L6 to L8 only if `selectWith` reads
claims only through `Candidate.facts`. That is the text of `selectWith`'s value (printed by tool
E); B1 ties `Candidate.facts` to `factsVia` for all inputs, and B2 checks the records on the cases
used. That `selectWith` behaves so on other inputs is not tested here.

**The countable control for P8 (C).** P8 states that a candidate that is chosen, or admitted,
satisfies each of its own requirements. Its single-case form, fixed now:
`p8 prof p q c := (exclusions q (factsVia prof p c)).isEmpty → Assurance.check c.claims c.own == .met`,
evaluated by `#guard` (with twins) on these cases, each under `QA`:

| Case | Candidate, profile | Product (`prof = Candidate.profile`) | W6-P8 (`profileM6`) | W8-P8 (`profileM8`) |
| --- | --- | --- | --- | --- |
| P8.a | `x3 [r3] [k3own]`, `p0` (P3(b)) | true (excluded) | **false** (not excluded, `r3` unmet) | true (excluded) |
| P8.b | `x3 [r3c] [k3cAbout]`, `p0` (P3(c) about) | true (excluded) | **false** (not excluded, `r3c` unmet as written) | **false** (not excluded, `r3c` unmet as written) |
| P8.c | `x3 [r3] [k3split]`, `p0` (P3(a)) | true (not excluded, met) | true | true |

The product's values are registered expected values (guards of P8, critical); W6-P8 and W8-P8
are caught when at least one of them fails under the mutant profile. The proof part of P8
(`selectWith_chosen_meets`, `Selection.Admitted.meets` instantiated) is unchanged.

**Discrimination theorems** (proof, in the trial). Let `OwnFirstAsWritten prof := ∀ p c, c.own <+: prof p c`
(`List.IsPrefix`): the own requirements come first in the profile asked, exactly as written,
the property P3(c) and P4 name; and let `OwnMet prof := ∀ p q c, (exclusions q (factsVia prof p c)).isEmpty → Assurance.check c.claims c.own = .met`,
the property P8 names.

- **D0:** `OwnFirstAsWritten (fun p c => c.profile p)`, from `Candidate.profile_eq` at E;
- **D0-P8:** `OwnMet (fun p c => c.profile p)`, from library theorems at E;
- **D6, D7, D8:** `¬ OwnFirstAsWritten profileMk` for k = 6, 7, 8, each by a counterexample;
- **D6-P8, D8-P8:** `¬ OwnMet profileM6` and `¬ OwnMet profileM8`, at cases P8.a and P8.b;
- **F2 theorems** (rule F, not counted): `¬ ∀ p c, profileMk p c = c.own ++ p.map (Selection.retarget c.subject)`
  for k = 6, 7, 8; and, for `excluded_of_no_own_claim_about` under L6, its statement with
  `factsVia profileM6` in place of `c.facts p` is false at `c = x3 [r3] [k3own]`, `r = r3`,
  `s = about "rust" L_split`, **`p = []`**, `q = QA`.

The defined discrimination theorems are exactly D0, D0-P8, D6, D7, D8, D6-P8 and D8-P8. One
that does not elaborate makes its control **incomplete**, not caught.

**What a scratch control is caught by.** W6 and D6 for P3 and P4; W7 and D7 for P4; W8 and D8 for
P3(c); W6-P8, W8-P8, D6-P8 and D8-P8 for P8.

### Extra axiom

At E, a scratch file declares an `axiom` and a theorem that uses it, in a module of S; the
shard comparison of `tests/library/check.sh` must flag it. Trial 4's variant with a theorem
proved by `sorry` is not repeated: it showed at C1 that the same checker (`tests/library/check.sh`
`961fa2bb53cc`, `scripts/check-axioms.py` `1bea7d6e2640`, equal at C1 and E) flags `sorryAx`;
that result is reused for the checker only.

### Instrument controls

Tool E's self-test (above) first; a copy of `StmtDiff.lean` with one byte changed fails the hash
check; the classifier's self-test, committed with the trial code and run before P1: (i) two equal
inputs give no difference; (ii) a changed type line of a listed constant is "listed"; (iii) a
changed line of `…Selection.Candidate.mk._flat_ctor` is "generated"; (iv) a changed line of
`…Selection.Candidate.name` (a projection of an old field) is "not listed"; (v) an added
`…Selection.Candidate.profile.eq_1` is attributed to `Selection.Candidate.profile`.

## Verdict, fixed in advance

Each verdict is this trial's. None changes trial 4's.

- **S (trial 5) holds** only if **both** of these hold:
  - **(a) the library mutations, by the counting rule above:** L6 is caught for **each** of P3, P4
    and P8 separately, L7 is caught for P4, and L8 is caught for P3(c), by the rule of
    [Library mutations at E](#library-mutations-at-e-l6-l7-l8-trial-4s-strict-reading-applied-more-strictly)
    (strict reading, the overriding rule, per prediction), or, for a mutant that builds, as
    registered. This is stricter than trial 4's application, not looser;
  - **(b) the predictions and the scratch controls:** P1, P1b, P2, P3, P4, P5, P7, P8, P10, P40
    and P41(i) hold at E; the blob table and R1 hold; tool E's self-test and the classifier's
    self-test pass; the identity check of every `profileMk` passes; B1 elaborates and B2 holds;
    the guard twins are caught; W6, W7, W8, W6-P8 and W8-P8 are caught; D0, D0-P8, D6, D7, D8,
    D6-P8 and D8-P8 elaborate; the extra axiom is flagged.

  **Refuted as registered** if any part of (a) or (b) is falsified as worded, or a control
  serving it is not caught; a mutant recorded "not built" under (a) is not caught. **Incomplete**
  for rows whose method is not met (tool E or the classifier unfit, a pinned commit missing, an
  identity check failing, B1 or a discrimination theorem that does not elaborate, R1 failing); S
  is then incomplete unless a critical part is refuted. As stated above, (a) is expected to fail
  for L7 and L8 (and for L6 on P4 and P8), so S is expected to be refuted as registered.
- **Rule F** is reported in its own section, labelled post hoc as above, and enters no verdict.
- **Boundary, recorded in any case:** no guard of trial 4 or trial 5 ran against a library built
  with M7 or M8 (L7 or L8), because no such library builds; the W controls run the registered
  guards against the mutant profiles through the unchanged library. They model L6 to L8 only
  under the assumption stated with the W controls: that `selectWith` reads claims only through
  `Candidate.facts`, tied to the wrapper by B1 (for all inputs) and checked by B2 on the cases
  used.
- **Unit 5 mapping holds** if P1b, U1 and U2 hold and tool E's self-test passes. It does **not**
  depend on S's verdict: what unit 5's modules read of `Select` at H2 and H3 is E's blob, which
  differs from the blob of trial 4's C2 and C6a only as P1b states (the theorem
  `Candidate.profile_eq` added, proofs rewritten, `Candidate.profile`'s value unchanged). Then
  trial 4's verdicts "O holds at C2", "O holds at C6a" and "F holds at C6a" are mapped to H2 and
  H3 with the scope below. **Refuted** if P1b, U1 or U2 is falsified; the mapped verdicts then
  do not carry, and a further trial is due for what differs. **Incomplete** as for S.
- **U3** holds or is refuted on its own, and backs only the renamed-same property of
  `Metrics.maxError` and `Metrics.divisions`. **U4**, P6, P9, P41(ii), the exact error sets and
  the exact W difference sets are descriptive: a falsification is a finding.
- A narrower reading formed after a result is labelled post hoc and does not replace a verdict.

## Reuse, with commit and scope

| Reused | From | Scope here | Why valid |
| --- | --- | --- | --- |
| Tool E (`oracle/stmtdiff/`) | trial 4, `5511130` | the instrument only, unchanged | hashes above; its own self-test reruns first |
| Oracle A (`oracle/select_oracle.py`, `SELECT_SPEC.md`, `select_selftest.sh`, `README.md`; SHA-256 `421655827a22…`, `ad07994c9df6…`, `d89ddf201905…`, `8630aae43133…`, as in `SHA256SUMS` above) | trial 4, `5511130`; its runs in log `c82823c.log` at run `3c92aab` | not run again; its agreement with the product on the plain grid at C2 and C6a and the feasible grid at C6a (P16, P19) is reused for unit 5 at H2 and H3 only through P1b, U1 and U2 | U1 and U2 show that no type and no definition text differs in unit 5's modules, and that `Candidate.profile`'s value is unchanged |
| O at C2, O at C6a, F at C6a (P11 to P24, all holding) | trial 4, run `3c92aab` | unit 5 at H2 (O) and H3 (O and F), by P1b, U1 and U2 | as above; `Select` at H2 and H3 differs from C2 and C6a only as P1b states. S's verdict in this trial is not used |
| Trial 2's sources for P2(b) | trial 4's P2(b) list, `13ee239` | P2(b) at E | SHA-256 recomputed by `check.sh` |
| The checker's detection of `sorryAx` | trial 4 at C1 | the extra-axiom control | checker blobs equal at C1 and E |
| Trial 4's S results at C1 (P2 to P10) | trial 4 | **none for the verdict**; context only, through P1b | S is rerun at E |

No new oracle is written. The expected files of this commit are expected values (the
self-test's two lines, the P1 lists, the `git diff` texts), not oracles.

## Reproduction and resources

From a full clone, at the trial commit «PENDING»:

```sh
cd research/realization-offer-trial-2
export RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1
./check.sh integrity     # tool E hashes, self-tests, blobs, R1, the expected text checks
./run.sh                 # every step in the order below; the log goes to results/<commit>.log
```

- **One Lean build at a time** on the machine, `LEAN_NUM_THREADS=1`. The build cache is handled
  as in trial 4: `TRIAL_CACHE_HOME` names a directory whose `.lake` and `std/.lake` hold a
  build cache; the cache moves into each worktree as it is built and is moved back at the end of
  each step (`./check.sh cache-return`); only tool E's self-test holds two builds at once (the
  copy of the root build is deleted afterwards). No run starts while another agent holds that
  cache.
- **Order:** integrity → tool E self-test (main and its scratch change) → classifier self-test →
  `comb main` (twins' records, P41(i) at main) → `comb E` (build, library check, shards, imports,
  trial package, guards and twins, P2, P3 to P10, P40, P41, identity check of `profileMk`, B1, B2, W6, W7, W8,
  W6-P8, W8-P8, D0, D0-P8, D6, D7, D8, D6-P8, D8-P8, the F2 theorems) → P1, P1b (tool E at main, C1, E) → L6, L7, L8 (scratch worktrees of E; error
  sets   quoted with statements; a mutant that builds runs the trial package against it) → rule F
  section → extra axiom at E → U1 (C2, H2) → U2 (C6a, H3) → U3, U4 (E, M51).
- **Diffs** are taken with
  `git -c core.quotePath=false diff --no-color --no-ext-diff --src-prefix=a/ --dst-prefix=b/ -U3 <A> <B> -- <paths>`,
  the command that wrote the files of `expected/` on 2026-12-21.
- **Grids:** only the twins' records (30,720 lines) are run, compiled as in trial 4 (D6, D7);
  no grid of 102,400 cells is run.
- **Versions:** Lean `leanprover/lean4:v4.36.0`; no mathlib; path packages only; `python3 -I`.
- **The log** of the reported run is committed under `results/`, named with the commit it ran
  on, from a clean working tree. A change to any file after this commit is listed as a deviation
  with its time relative to the outputs; a deviation made after an output was seen is post hoc
  and changes no verdict.

## Out of scope

- The verdicts of trials 1 to 4.
- Whether the change should be placed, and the change to unit 4's responsibility and its `scope`:
  kind 5b is a change to the policy approved on its own; this trial is the trial that kind asks
  for, and decides nothing about approval.
- #829, #834, #848 and their combinations; the P32 findings of trial 4.
- Running the grids of oracle A again; the Rust and WGSL context row.
- #851 as a change to unit 4 (U4 only describes it).

## Amendments

### Amendment 1 (2026-12-21, before any run)

Status after this amendment: **the preregistration was committed at
`d495026` (draft pull request #855). Amendment 1 is committed before any trial code of this
directory exists and before any run.** No outcome of this trial has been observed. The text above
is not rewritten, except line 3, which now points here. Line numbers below are those of the file
at `d495026`.

Reason: the review of record found that the overriding rule (lines 419 to 430) needs a theorem's
statement to be false under the mutation but does not say how that is shown, and three smaller
points. Each is fixed here, before any run. Nothing is loosened: without item 1, the pair
L6 and P3 could not be judged mechanically at all, and every other change below states which of
two outcomes applies or gives a reason.

1. **The evidence that a statement is false under a mutation.**
   - **Rule.** For the overriding rule (lines 419 to 430), a theorem T in an L mutant's error set
     has a statement that is "false under the mutation" only when the trial registers, here, a
     **negation theorem**: a theorem of the trial package that proves
     `¬ (T's statement with the mutated definition in place of Candidate.profile)`, which
     elaborates in the unmutated library at E without `sorry`, and whose axioms (by
     `#print axioms`, in the trial's axiom report) are a subset of `propext`,
     `Classical.choice`, `Quot.sound`. A negation theorem that does not elaborate, or depends on
     another axiom, makes its pair **Incomplete** (not decidable), not caught.
   - **Registered now: N6-P3.** The theorem listed at line 569 to 572 as "F2 for
     `excluded_of_no_own_claim_about` under L6" is taken **out of rule F** and becomes this
     registered evidence for the pair L6 and P3, under the name N6-P3, with the inputs fixed
     there: `c = x3 [r3] [k3own]`, `r = r3`, `s = about "rust" L_split`, `p = []`, `q = QA`, and
     `factsVia profileM6` in place of `c.facts p`. Its definition `profileM6` is subject to the
     identity check (line 510, "Identity check (fixed now)").
   - **L6 is caught for P3** exactly when `excluded_of_no_own_claim_about` is in L6's error set,
     quoted with its statement and first error, **and** N6-P3 elaborates as above.
   - **Every (mutation, prediction) pair of the L table (line 410 to 412):**

     | Pair | Negation theorem registered | How it can be caught |
     | --- | --- | --- |
     | L6, P3 | **N6-P3** (`excluded_of_no_own_claim_about`) | by the error set and N6-P3, as above |
     | L6, P4 | none | only if L6 builds and a guard of P4 fails against it |
     | L6, P8 | none (`selectWith_chosen_supported`, named by P8, stays true under L6) | only if L6 builds and a guard or theorem of P8 fails against it |
     | L7, P4 | none (`Candidate.profile_eq` does not count, by Amendment 2's example) | only if L7 builds and a guard of P4 fails against it |
     | L8, P3(c) | none (`Candidate.profile_eq` does not count) | only if L8 builds and a guard of P3(c) fails against it |

     Where no negation theorem is registered, the pair can be caught only by a library that
     builds under the mutation and a guard or theorem of the prediction that then fails. None of
     L6, L7, L8 is expected to build.
   - **Consistency with the text above.** Read the following with this item:
     - Lines 455 to 462 (the expected outcome for L6): "L6 is expected caught for P3" now rests
       on N6-P3, as above; "not caught for P4 and for P8" is unchanged.
     - Lines 464 to 467 (the heading and label of rule F): rule F stays a post hoc analysis that
       enters no verdict, **except** that its theorem for `excluded_of_no_own_claim_about` under
       L6 is no longer part of it: it is N6-P3, registered evidence. The row of line 478 (L6,
       `excluded_of_no_own_claim_about`, class F) is kept in rule F's table as a description;
       its counting is item 1.
     - Lines 484 to 488 ("F2 holds trivially"): this applies to the F2 theorems about
       `Candidate.profile_eq`, which remain in rule F and enter no verdict. It does not apply to
       N6-P3, whose statement is about the property P3 names (an own requirement with a subject
       and no claim about it excludes the candidate), not a restatement of the definition.
     - Lines 569 to 572: the bullet "F2 theorems (rule F, not counted)" now covers only the three
       negations of `Candidate.profile_eq` for k = 6, 7, 8. N6-P3 is listed with the registered
       theorems; the list of line 574 ("exactly D0, D0-P8, D6, D7, D8, D6-P8 and D8-P8") is of
       discrimination theorems and is unchanged; N6-P3 is in addition to it, with the outcome
       stated above (Incomplete if it does not elaborate).
     - Verdict (a), lines 602 to 606: "L6 is caught for P3" is read with this item.
   - **Overall expectation, restated.** L6 is expected caught for P3; L6 for P4 and for P8, L7 for
     P4 and L8 for P3(c) are expected **not caught** (none is expected to build, and no negation
     theorem is registered for them). By verdict (a), **S is still expected to be refuted as
     registered.**

2. **Status.** As at the head of this amendment.

3. **"Does not hold" (lines 276 to 277 and 347), in the sense of line 630.** Where the text
   says that a failure makes the unit 5 mapping (or U3) "not hold":
   - a mismatch found (a text check that differs, a non-auxiliary tool E difference, a shard that
     differs, a build or `tests/library/check.sh` that fails, an `rfl` theorem of U3 that does not
     elaborate because the values differ) makes it **Refuted**;
   - a check that is not run or cannot be decided (a pinned commit missing, tool E's self-test
     failing, a tool unfit) makes it **Incomplete**.
   Where both occur, the stricter outcome, Refuted, applies.

4. **P13 and L6 (line 410).** Trial 4's M6 listed P13 in its column "Must fail". P13 is a
   prediction of tag O (unit 5), outside this trial's scope for S; this trial does not run P13.
   So L6's column "Serves" lists P3, P4 and P8 only. This narrows the predictions L6 serves in
   this trial; it does not count L6 as caught for anything trial 4 asked of M6.

Nothing else above is changed.

## Amendment 2 (before any run)

Two clarifications from the review of record of `a6f7c26`, committed before any trial code or
run. Neither changes a prediction, and the first makes one outcome stricter.

1. **N6-P3 came from rule F.** Its statement and inputs were written in the post hoc section of
   rule F at `d495026` (lines 569 to 572), before any run; Amendment 1 made it registered
   evidence. Rule F was written after the error sets of L7 and L8 were known; the error set of L6
   was derived by reading its proofs.
2. **The pair L6 and P3, stated in full.** It is caught if either holds: (a) L6 does not build,
   `excluded_of_no_own_claim_about` is in its error set, and N6-P3 elaborates as Amendment 1 item 1
   requires; or (b) L6 builds and a guard or theorem of P3 then fails (line 439, unchanged).
   Otherwise it is **not caught**. In particular, when N6-P3 does not elaborate, the pair is
   recorded as **not caught**, not Incomplete. This replaces the outcome "Incomplete" for this
   pair in Amendment 1 item 1; it is the stricter of the two.
