# Evidence monotonicity of the placement evaluator (#711)

Research record, not for merging. Nothing under `scripts/`, `governance/` or `.github/` is
changed by this branch; every collector variant below is a scratch copy under this directory
or is read from a git object.

What these results, the merged fixes and the verification-build work imply for the assurance
architecture (completeness, the expected evidence set, collector and judge, the scope of Lean, a
contract for downstream projects) is in [architecture.md](architecture.md).

## 1. Pre-registration

This section was committed before any measurement was run.

### 1.1 Subject

- The collector `scripts/placement-collect.py` at base `c47bd75` (origin/main).
- The checker `governance/` `lake exe assess` (and `policy-table`), built from the same commit,
  Lean 4.36.0, no mathlib.
- Three collector variants:
  - **B** (base): `scripts/placement-collect.py` at `c47bd75`;
  - **A** (#708): the file at `94345c0`, the head of PR #708 (`fix/axiom-report-fail-closed`);
  - **C** (combined): A plus the one-line manifest fix for #710 (add `and not missing` to the
    condition that emits `common.semantic-assurance`), applied to a scratch copy.

### 1.2 The invariant

Let a *unit* `u`, a *destination* `d` and an *evidence set* `E` be given, where `E` is the
directory `placement-evidence-<experiment>/` (`envelope.json`, `axioms.txt`, `out/*.json`), the
approvals file, and the working tree of the repository at the fixed revision. Let `E'` be
obtained from `E` by one *degradation* (1.3). The invariant has two levels.

**Level R (request, per criterion).** For a criterion `c` the collector's request contains a
(possibly empty) list of evidence items. Define the *effective support* of `c`:

- `absent` if no item is about `c`;
- `invalid` if some item about `c` is not *bound* in the sense of `Request.bound`
  (`governance/Governance/Evaluate.lean`): subject, revision commit and `validated`;
- otherwise the status of the supporting item(s), and `opp` for an opposing item.

The *support order* `≤s` on effective supports is the partial order

```
          proven
         /      \
     tested    assumed          (incomparable)
         \      /
   bottom = { unknown, refuted (opp), absent, invalid }
```

`absent` is read as `unknown`, exactly as `judge` does (`.unknown` gap when there is no valid
evidence). `refuted` (an opposing item) and `invalid` (stale evidence) are at the *bottom of
support*: they carry information, but no support. Consequently:

- `refuted -> unknown/absent` (losing an opposing item) is **not** a level-R violation; it is
  recorded separately as a *loss of opposition* and checked at level A.
- `unknown/absent/refuted/invalid -> tested|assumed|proven`, `tested|assumed -> proven`,
  and `tested <-> assumed` are violations (`E'` is not `≤s E`).

**Level A (assessment, per criterion and gate).** Run `assess` on both requests. Per criterion,
`met` (no gap) is above every gap; the gap reasons (`unknown`, `insufficient`, `refuted`,
`conflicting`, `invalidEvidence`) are all equal at the bottom ("not met"). A level-A
violation is a criterion that is met under `E'` and not met under `E`. The *gate* is the
outcome `eligible`; a gate violation is `eligible` under `E'` and not under `E`. Because the
collector never produces evidence for the judged criteria (mission, ownership, ...), the
outcome is never `eligible` on collector output alone; to make the gate observable, the same
synthetic attestation items (`assumed`, bound, `supports`) for every judged criterion of the
destination are appended to both requests before the gate comparison. Approvals are compared
as the set of approvals the collector accepts: `E'` must accept a subset of what `E` accepts.

A collection failure (`Failure`, exit 2) under `E'` is the weakest result (no request) and
is never a violation; an uncaught exception is recorded as a robustness finding, not as a
violation.

**Monotonicity holds** for a collector variant on the tested domain when no (E, E') pair
gives a level-R or level-A violation.

### 1.3 Degradation operators (single step)

What counts as *a part of a file* for each evidence type:

| evidence | file | parts |
|---|---|---|
| CI envelope | `envelope.json` | the fields `experiment`, `outcome`, `sha` |
| axiom report | `axioms.txt` | a physical line (a wrapped report spans several) |
| claims manifest | `out/manifest.json` | a claim (an element of `claims`); a field of a claim (`claim`, `target`, `status`, `scope`, `evidence`) |
| approvals | the approvals JSON list | a review/comment item; a field of an item |

Operators, each applied once:

1. **delete-file**: remove `envelope.json`, `axioms.txt` or `out/manifest.json`.
2. **corrupt-file**: replace the content by: empty; non-JSON bytes; the first half of the
   bytes (truncation); a JSON value of the wrong shape (`[]`, `{"claims": 1}`, `{}`).
3. **drop-claim**: remove one element of `claims`.
4. **drop-claim-field**: remove one key from one claim.
5. **drop-report-line**: remove one physical line of `axioms.txt`.
6. **drop-envelope-field**: remove one key of `envelope.json`.
7. **change-sha**: set the envelope `sha` to another 40-hex commit.
8. **reorder-report** (a corruption that deletes nothing): swap two report blocks of
   `axioms.txt`. Reported separately from the deleting operators.
9. **approvals**: drop an item; drop one field of an item (`commit_id`, `author_association`,
   `user`, `body`).
10. **repository (working tree, uncommitted)**: delete `Axioms.lean`, the unit package's
    `lake-manifest.json`, a required package's `lakefile.toml`, or a module file.

Not degradations, and out of scope: replacing a value by another well-formed value (forgery;
the content of CI artifacts is trusted as written by the workflow, see the collector's trust
boundaries), and changes committed to the repository (a new revision is a new subject).

### 1.4 Method

A seeded generator (Python standard library only, `random.Random(seed)`) draws evidence sets
over the `collect_checks.py` fixture (alpha requires beta by path; units `alpha/package` for
`evidentc-core` and `model-kernel`, `alpha/core` for `shared-math` and `evidentc-core`),
extended so that `Axioms.lean` prints three theorems:

- envelope: absent, or `outcome` in {success, failure, cancelled}, `sha` the head or another;
- `axioms.txt`: absent, or one report per printed theorem, each on an axiom set drawn from
  {none, propext, the three standard axioms, sorryAx, propext + Lean.ofReduceBool}, written on
  one line or wrapped one axiom per line as Lean prints long lists;
- `out/manifest.json`: absent, or 0–4 claims, `target` in {shared, rust, wesl, absent},
  `status` in the five statuses, `scope` present or absent, `evidence` absent, plain, or
  mentioning an axiom.

For each `E` every single-step `E'` of 1.3 is enumerated; the collector variant's `request`
and `assess` are run on both, for every unit and destination, and compared at levels R and A.
Every violation is recorded with `E`, the operator, the unit, destination and criterion; a
*signature* (operator, file part, criterion, before -> after) groups them, and the smallest
`E` per signature is kept as the minimal reproduction.

### 1.5 Hypotheses and refutation conditions

- **H0 (oracle sanity, negative controls).** (a) The identity operator (`E' = E`) yields 0
  violations on every variant. (b) An injected *strengthening* operator (set one claim's
  status to `proven`, or replace `axioms.txt` by all-clean reports) yields violations on every
  variant. Refuted (and the prototype unusable) if (a) yields any violation or (b) yields none.
- **H1 (base B detects both known defects).** On B the check finds a #686 signature
  (delete/corrupt `axioms.txt` or drop a report line -> `common.semantic-assurance` of
  `alpha/package` stronger) and a #710 signature (delete/corrupt `out/manifest.json` ->
  `common.semantic-assurance` stronger). Refuted if either is absent.
- **H2 (A fixes #686 only).** On A no #686 signature remains and a #710 signature does.
  Refuted otherwise.
- **H3 (C fixes both).** On C neither the #686 nor the #710 signature remains.
- **H4 (predicted further violations, from reading the code before measuring).** On C the
  check still finds, each refuted if not observed:
  - H4a *drop-claim*: dropping a weaker claim raises `common.semantic-assurance` or
    `model.conformance` (the meet runs over fewer claims), and dropping an unscoped claim
    turns `model.claim-scope` from refuted to proven;
  - H4b *drop-claim-field `evidence`*: a proven claim whose evidence mentions an axiom is read
    as unknown; without the field it is read as proven;
  - H4c *drop-claim-field `target`*: a weaker shared claim leaves the meet;
  - H4d *drop-report-line* inside a report wrapped over three or more lines can remove a
    non-allowed axiom while keeping the report parseable;
  - H4e *reorder-report*: the collector zips reports with `#print axioms` lines by position
    while it compares names as a set, so a permutation can attach a clean report to a theorem
    that depends on `sorryAx`;
  - H4f *approvals, drop `commit_id`*: a review on another commit is rejected only when the
    item carries `commit_id`, so dropping it accepts the approval.
- **H5 (Lean).** The per-requirement statement "a request with no more valid meeting support
  and no less opposition and staleness is satisfied only if the original is" is provable in a
  scratch file importing `Governance`, and plain deletion of request items is *not* monotone
  for `assess` (a counterexample exists: removing a stale or opposing item can make a gap met).

What a pass shows: no violation on the drawn sets and operators, under the fixture. It is
*tested*, not *proven*; a miss is possible outside the generator's domain.

## 2. Reproduce

```
export PATH=$HOME/.elan/bin:$PATH
(cd governance && lake build assess policy-table)
research/evidence-monotonicity/run.sh          # N=80, seed 711; about 7 minutes
```

`run.sh` builds the variants in a temporary directory (B and A from git objects, C by the
one-line substitution, D by applying `proposed-fixes.diff` to C), runs `monotonicity.py` and
`repro.py` on each, and checks the Lean sketch. Outputs: `results/{B,A,C,D}.json` (violation
signatures with counts, the smallest reproduction per signature, controls, information),
`results/summary.txt` (sha256 of each variant and the totals), `results/repro.tsv`,
`results/lean.txt`.

Environment of the recorded run: Python 3.13, Lean 4.36.0, base `c47bd75`, PR #708 head
`94345c0`. Two runs with the same seed gave identical totals for B, A and C.

**Correction: what variant C is.** Sections 1.1 and the tables below call C "#708 plus the
one-line fix of #710". C is #708's condition with `and not missing` appended:
`... in required and axioms is not None and not missing`. That combination exists in no pull
request. The fix of #710 as proposed in PR #712 (head `e4ccba8`) is a different condition, on
top of the base rather than of #708:
`status is not None and not missing and (axioms is not None or "modules" not in self.unit)`.
C is therefore a scratch combination of the two ideas, not "the #710 fix". An independent
reviewer re-ran F3–F6 and R1–R3 (section 5) on PR #712's head `e4ccba8` and got the same
results as on C. That re-run is the reviewer's; it is not recorded in `results/`.

**Deviation from the pre-registration.** In the first run the working-tree operators (1.3,
item 10), applied to the first 8 random sets only, met no set on which a strengthening was
possible. Two fixed evidence sets in the shapes of #686 and #710 were then put before the random
ones (`fixed` in `monotonicity.py`); the random sets and all other operators are unchanged. The
comment item of the approvals fixture gained `issue_url` (as the GitHub API returns it) when the
approvals fix of D was written. Variant D, the proposals, was added after the measurement of
B, A and C, and is a proposal, not a pre-registered subject.

## 3. Inventory of evidence inputs

Line numbers are of `scripts/placement-collect.py` at `c47bd75`.

| input | read at | feeds | absence or failure today |
|---|---|---|---|
| `envelope.json` (`experiment`, `outcome`, `sha`) | `Evidence.__init__` 1117–1133 | `common.reproducible` (`reproducible` 1149); `validation` and `revision` of every item that `add` builds without explicit values: semantic assurance, model.conformance, model.claim-scope | absent: no reproducible item, every other item `unverified` (`invalidEvidence`); a missing field or another `sha`: items unbound (`invalidEvidence`). A JSON non-object crashes (R1) |
| `axioms.txt` | `axioms_status` 1163–1212 (read 1178, zip by position 1194) | `common.semantic-assurance` | unreadable or count mismatch: `None`; base B then lets a package unit's shared claims decide (#686) |
| `Axioms.lean` (repository) | `axioms_status` 1168 | the theorem list for the axiom report | absent: `None`, same as above (#686 also through this path) |
| claims manifests `out/*.json` (CI) and other paths (repository) | `manifests` 1214, `manifest_status` 221 (`AXIOM_MENTION` 194) | `common.semantic-assurance` (target `shared`, 1242), `model.conformance` (`rust`, `wesl`, 1258), `model.claim-scope` (all, 1266) | missing or no `claims` list: all claims dropped; with B and A the axiom report then decides (#710). A non-object claim crashes (R2) |
| approvals JSON | `parse_approvals` 1303 (commit check 1330) | the `approvals` of the request (`currentFor` in `assess`); not wired in CI | per item; a dropped `commit_id` accepts a review on another commit (F7) |
| `lakefile.toml`, `lake-manifest.json`, Lean modules (repository) | `read_lake` 348, `check_manifest` 475, `read_imports` 545, `graph` 750; working-tree changes `Repo.__init__` 308, `mark_changed` 328 | `core/std/math.dependency-closure` (through `assess` on the graph, `Evidence.closure` 1276) | unreadable or stale: package incomplete, closure `incomplete` (unknown). Tested by operators 10 on 10 sets, no violation |
| unit files `governance/units/**` | `load_units` 1010, `check_theorems` 1042 | which criteria and theorems are read | any malformation stops the collection (`Failure`) |
| `tested-claims.txt`, `ci.json`, `Cargo.*` (repository) | `read_other_edges` 695 (`read_text` 699 unguarded), `read_cargo` 651 | facts only, no criterion | `tested-claims.txt` deleted from the working tree crashes (R3) |
| `policy-table` next to `assess` | `policy_table` 1083 | which criteria apply | failure stops the collection |

## 4. Results

Pairs (E, E') per variant: 3231 (82 evidence sets, all single-step operators, 4 unit and
destination pairs each, plus working-tree operators on 10 sets). Counts are of (pair, unit,
destination, criterion) violations.

| variant | signatures | level R | level A | gate | identity control | strengthening control | approvals |
|---|---|---|---|---|---|---|---|
| B base | 49 | 226 | 122 | 2 | 0 | 174 | 1 |
| A #708 | 31 | 96 | 79 | 2 | 0 | 174 | 1 |
| C (#708 condition + `and not missing`; in no PR) | 17 | 54 | 44 | 2 | 0 | 166 | 1 |
| D proposal | 9 | 26 | 21 | 2 | 0 | 135 | 0 |

Level-R violations of `common.semantic-assurance` attributed by cause (`axioms_status` is
`None` under E' -> #686; the manifest is missing under E' -> #710): B 130 #686 and 42 #710;
A 0 #686 and 42 #710; C 0 and 0.

Hypotheses:

- **H0** holds: identity 0 violations on every variant; strengthening control 135–174.
- **H1** holds: B shows #686 (delete, every corruption, a dropped report line, and deleting
  `Axioms.lean` in the working tree) and #710 (delete, every corruption of the manifest).
- **H2** holds: A has no #686 signature; #710 remains (42).
- **H3** holds: C has neither.
- **H4a–f** all observed on C. H4b was observed through `model.conformance` in the random
  run and through `common.semantic-assurance` in `repro.py` (F4).
- **H5** holds (section 6).

Status of these results: *tested* on the fixture and the generator's domain; not proven for
the collector.

## 5. Findings

Each row of `results/repro.tsv` is a minimal reproduction: the fixture of `monotonicity.py`,
the evidence set E, the edited files of E', and the criterion's effective support / `assess`
state under each. Rows below are for C, the scratch combination of section 2 (B and A
behave the same except F1, F2).

| id | operator | unit -> destination, criterion | E | E' on C | fixed by D |
|---|---|---|---|---|---|
| F1 (#686) | delete `axioms.txt` | alpha/package -> evidentc-core, semantic-assurance | unknown/insufficient | absent/unknown (B: proven/met) | yes (#708) |
| F2 (#710) | delete `out/manifest.json` | same | tested/insufficient | absent/unknown (A: proven/met) | yes (one line) |
| F3a | drop a weaker shared claim | same | unknown/insufficient | proven/met | no |
| F3b | drop a claim without scope | alpha/package -> model-kernel, model.claim-scope | refuted/refuted | proven/met | no |
| F3c | drop `target` of a weaker shared claim | alpha/package -> evidentc-core, semantic-assurance | unknown/insufficient | proven/met | yes |
| F3d | drop an `assumed` rust claim beside a `tested` one | alpha/package -> model-kernel, **gate** (with the judged criteria attested) | insufficient | **eligible** | no |
| F4 | drop `evidence` of a proven claim that names an axiom | alpha/package -> evidentc-core, semantic-assurance | unknown/insufficient | proven/met | yes |
| F5 | drop the middle line of a report wrapped over three lines (`[propext,` / ` sorryAx,` / ` Quot.sound]`) | alpha/core -> shared-math, semantic-assurance | unknown/insufficient | proven/met | no |
| F6 | swap two report blocks of `axioms.txt` (deletes nothing) | same | unknown/insufficient | proven/met | yes |
| F7 | drop `commit_id` from a review on another commit | approvals | rejected | accepted | yes |
| R1 | `envelope.json` is `[]` | any | — | uncaught `AttributeError` (exit 1, not 2) | yes |
| R2 | a claim that is not an object (`{"claims": [1]}`) | any | — | uncaught `AttributeError` | yes |
| R3 | `tested-claims.txt` deleted from the working tree | collection | — | uncaught `FileNotFoundError` | yes |

R1–R3 are not strengthenings (no report is produced) but break the documented exit-code
contract (2 for a failed collection).

### Realism and severity

None of F3–F6 has been observed to strengthen a result on a real unit today. Each was shown on
the synthetic fixture only. What each would need on a real unit (the trigger lines are an
independent reviewer's reading of the repository; the `Report.lean` and `experiments.yml`
lines were also checked when this section was written):

| id | what it needs on a real unit | severity today |
|---|---|---|
| F1, F2 | an `axioms.txt` or a manifest missing or unreadable in an artifact | real (#686, #710) |
| F3a, F3b | a generator that does not emit a weak claim; the collector cannot tell | latent; needs a declared claim set to close |
| F3c | a manifest claim without `target`; `Evidentc/Report.lean:90` always writes `target`, so only a hand-written generator or tampering | low |
| F3d | the gate flip needs the judged criteria met; here they are synthetic attestations | latent; the per-criterion part is F3a |
| F4 | a proven claim without `evidence`; `Evidentc/Report.lean:92` always writes `evidence`, and no experiment uses `--native` today | low |
| F5 | CI writes `axioms.txt` only after a successful run (`.github/workflows/experiments.yml:392`), and the experiments' check-axioms step rejects `sorryAx`, so E is already proven on a real unit and there is nothing to strengthen | low |
| F6 | as F5, and also a unit whose `theorems` are a strict subset of the `#print axioms` lines | low |
| F7 | `--approvals` is not wired into any workflow | latent |
| R1 | a non-object `envelope.json` | robustness |
| R2 | one malformed manifest aborts the whole report, all units included | robustness, wider than one unit |
| R3 | a tracked `tested-claims.txt` deleted from the working tree | robustness |

Two classes remain on D and cannot be closed inside the collector as it is:

- **F3a, F3b, F3d (drop a claim)**: a manifest has no declared claim set, so a manifest with
  one claim fewer is a well-formed manifest. Every meet runs over fewer claims, and
  `model.claim-scope` loses its refutation.
- **F5 (drop a line inside a wrapped report)**: the remainder is a well-formed report. The
  count check (`#print axioms` lines vs reports) sees theorems, not axioms.

Closing them needs a reference that the deletion cannot also remove: for claims, a declared
claim set (in the unit file, or the `tested-claims.txt` of the experiment for tested claims);
for axioms, the committed shards (as `tests/library` already has) or a digest of `axioms.txt`
recorded where the artifact cannot change it. The collector's own trust boundary says the
artifact's content "is trusted as written by the workflow"; under that boundary F3a/b/d and F5
are out of scope, and the invariant should say so. This is a decision, not a defect fix.

### Fix proposals (not applied)

`proposed-fixes.diff` is a unified diff against C (the scratch combination of section 2, not
any pull request's head). It is not applied
to `scripts/`; `run.sh` applies it to a temporary copy (variant D). Summary:

- F4: a proven claim whose `evidence` is absent, not text, or blank is read as unknown.
- F3c: a claim whose target is missing or unknown stays in the shared meet, and in the model
  meet when that meet exists (it lowers a result, never creates one).
- F6: reports are matched to theorems by the name they print, with duplicates rejected.
- F7: only an item with `issue_url` (an issue comment) may lack `commit_id`; anything else must
  carry the commit it approves.
- R1–R3: a non-object envelope is read as one that names nothing (with a problem); a manifest
  with a non-object claim is read as missing; an unreadable `tested-claims.txt` is a problem.

Checks of D: the property run (table above: only the two reference-less classes remain) and the
existing `governance/checks/collect_checks.py` run against D: exit 0, 104 controls caught, as
for C (section 7).

Not checked for D: real CI manifests (whether every proven claim carries `evidence` and every
claim a known `target`; reading the generators suggests so, e.g. the checks of `conversions`
and `fixed-point` read `c["evidence"]`), and real approvals payloads.

## 6. Lean feasibility

`lean/Monotone.lean` (checked with `cd governance && lake env lean ...`, no mathlib, seconds):

- `Weaker q' q r`: every valid meeting support of `q'` has one in `q`; every valid opposition
  of `q` has one in `q'`; if `q` is not fresh for `r`, neither is `q'`.
- `judge_none_of_weaker`: `Weaker q' q r -> q'.judge r = none -> q.judge r = none`.
- `eligible_of_weaker`: for a well-posed `q`, the same destination, and `Weaker` for every
  requirement, `q'` eligible implies `q` eligible.
- `stale_removal_strengthens`, `opposition_removal_strengthens` (by `decide`): deleting an
  unverified item turns `invalidEvidence` into met, and deleting an opposing item turns
  `conflicting` into met. So `assess` is **not** monotone under deleting request items; it
  treats its request as complete.

All four depend on `propext`, `Classical.choice`, `Quot.sound` only (`results/lean.txt`).
`lean/NegativeControl.lean` repeats the proof without the staleness hypothesis and is
rejected. That shows only that one proof attempt fails, not that the statement is false. The
machine-checked counterexample is `stale_removal_strengthens`, a `decide` proof against the
real `judge`: it is an instance that the statement without staleness would have to cover.

What this does and does not cover. *Proven*: the Lean side is monotone in `Weaker`. *Not
covered*: that the collector maps a degradation of its files to a `Weaker` request; that is
where every defect above lives. A proof for the whole evaluator needs a model of the collector
in Lean: the file-to-claims readers (axiom report parser, manifest reader, envelope reader) as
functions over an abstract evidence type with an information order, the meet over claims, and
the emit conditions of `assurance_and_model`. The emit conditions and meets are small; the
parsers (regexes, JSON) are the costly part, and the reference-less classes (F3a/b/d, F5) would
show up there as unprovable obligations unless the evidence type carries the declared claim set
and the per-theorem axiom sets as data. A cheaper middle step is to keep the property check as
a regression control next to `collect_checks.py` (it is standard library only).

## 7. Limitations

- One fixture (alpha/beta), two units, four destinations; `tests/<suite>` units and library
  units (`tests/library`, where reports are read by name) were not generated. The library
  path does not zip by position, so F6 does not apply there; F5 does by reading.
- The generator's domain is small (3 theorems, at most 4 claims, a fixed set of axiom lists);
  all operators are single-step. No multi-step degradation was tried.
- The gate comparison needs synthetic attestations for the judged criteria; without them the
  outcome is never `eligible` on collector output.
- Approvals were checked on a hand-written list of four items, not on generated ones; dropping a
  whole item cannot add an approval because `parse_approvals` reads items independently (by
  reading the code, not tested).
- Working-tree operators ran on 10 evidence sets only.
- No mutant of `assess` was run (question 3 of #711 for the Lean side); the Lean theorems above
  cover `judge` under `Weaker` instead.
- `collect_checks.py` against C and D: run before the results commit, part 1 (the
  repository) reported two closures `incomplete` on both, because the then-untracked
  `lean/*.lean` files here counted as changed Lean inputs; run again after the commit, both
  exit 0 with 104 controls caught and no failure.
