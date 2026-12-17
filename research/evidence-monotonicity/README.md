# Evidence monotonicity of the placement evaluator (#711)

Research record, not for merging. Nothing under `scripts/`, `governance/` or `.github/` is
changed by this branch; every collector variant below is a scratch copy under this directory
or is read from a git object.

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
