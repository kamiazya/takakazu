# Assurance architecture: what the evidence-monotonicity work implies (#711)

Research section, not for merging and not a decision. It organises what the monotonicity study
(README.md here), the four merged fixes and the related verification-build work say about how the
placement evaluator, and Evidentc output in general, should be assured. Nothing here adopts a new
assurance regime, redesigns CI, or changes any protected file.

Every statement carries one tag:

- **[measured: source]**: observed in a run recorded in that issue, pull request or commit, or
  read from the code at `da3c634` (main after #708, #712, #725 and #727);
- **[Lean: name]**: a theorem that Lean has checked, with its file;
- **[proposed]** or **[inferred]**: a design suggestion, or a conclusion drawn by reading, not run.

## 1. Evidence completeness and monotonicity

### 1.1 The order

- The status order is the one of `Evident.Verification.Assurance.Status`: `proven` is the top,
  `refuted` the bottom, `tested` and `assumed` are incomparable
  [Lean: `tested_assumed_incomparable`, `refuted_le`, `le_proven`,
  `std/Evident/Verification/Assurance.lean`], and `unknown` is below both [measured: code, `ble`] The collector reimplements it in Python
  (`status_le`, `meet` in `scripts/placement-collect.py`). [measured: code at `da3c634`]
- For monotonicity, the study orders *support*, not status: `unknown`, `refuted`, absent and
  invalid evidence form one bottom, because the judge reads each of them as a gap; met is above
  every gap. [measured: README 1.2; `judge` in `governance/Governance/Evaluate.lean`] The
  post-merge brute-force check used the total order proven > tested > assumed > unknown/absent >
  refuted and counted a loss of refutation separately. [measured: #711, post-merge comment] The
  two orders agree on what can change eligibility (met against a gap); they differ in whether
  `tested` and `assumed` are comparable and whether `refuted` sits below `unknown`, which matters
  only for counting, not for the gate. [inferred]

### 1.2 What the four fixes guarantee now

| fix | closes | guarantee, on the tested domain |
|---|---|---|
| #708 (`bbb571d`) | #686 | no `common.semantic-assurance` without a readable axiom report |
| #712 (`99398a3`) | #710 | no `common.semantic-assurance` while a declared manifest is missing or has no `claims` list |
| #725 (`c856c1d`) | #719 | each theorem reads only the report that names it; order and foreign reports cannot change a result (controls only: the defect needs two edits at once, which the single-step brute-force check does not reach) |
| #727 (`da3c634`) | #720 | a `proven` claim without usable `evidence` reads `unknown`; a claim without a target only lowers |

[measured: #711 post-merge comment] Over 24630 axiom-report states (402960 operations) and 577464
manifest states (28558026 comparisons), every raise to `assumed` or higher that the four fixes
targeted went to 0, and `collect_checks.py` went from 104 to 121 caught controls; 12 of the new
controls fail against the collector before the fixes. These are **tested** results on a bounded
state space, not proofs.

### 1.3 The measured remainder

- **#729** (open): deleting one line of `axioms.txt` raises a unit whose home is `tests/library`
  and which declares no `theorems`; 384 cases per operation, and the 46344 propagated
  `unknown -> proven` cases. Not reachable with today's 114 units (all 10 library-suite units
  declare `theorems`), but one new unit file would reach it. [measured: #711, #729]
- **#733** (open): deleting a whole claim raises a result (405338 cases for a claim weaker than
  `proven`; 3720 and 2292 for a `proven` claim without a target or without a scope). The first
  count rose after the fixes (from 284110) because more states read as weaker, not because a new
  path opened; the other two fell (from 19896 and 10164).
  [measured: #711, #733]
- **#732** (open): a refutation is lost without a problem in three paths (axiom report removed
  since #708: 6792 -> 45156 cases; an `out/` manifest removed when CI did not run: 50880 cases;
  a status corrupted: 209358 cases). No gate result strengthens, because the judge reads refuted,
  unknown and absent alike. [measured: #711, #732]
- **#730**, **#721**, **#722** (open) are robustness and wiring defects: a traceback instead of
  exit 2, and an approval without `commit_id`. They do not strengthen a result. [measured: #721,
  #722, #730]
- Not covered by the brute-force check: two-step degradations (the defect #725 fixed needs two
  edits), envelope reading, aggregation across units, and the exit code. [measured: #711]

### 1.4 What "monotone" can and cannot mean without a recorded expected set

- A degradation is only visible to the collector when it leaves a trace: a missing declared file,
  an unparsable file, a count that disagrees with a committed list. A deletion that leaves a
  well-formed input (a claim removed from a manifest, a report line removed where no theorem list
  exists) is indistinguishable from a smaller evidence set that was legitimately produced. [inferred
  from README section 5 and #733]
- So, as long as the expected set is not recorded, the property that can honestly be claimed is:
  *monotone under detectable degradations* (deletion or corruption of a declared file or of a
  part that a committed reference names), *on the tested domain*. It cannot be claimed under
  deletion of parts that nothing names. [proposed]
- Monotonicity of eligibility is weaker than monotonicity of the report: losing a refutation keeps
  the gate monotone but loses the reason of the gap (#732). A contract should say which of the two
  it promises. [proposed]

## 2. Managing the required set of evidence independently

The reference must be one that a deletion in the artifact cannot also remove. What exists today:

- experiment units: `Axioms.lean`'s `#print axioms` lines, committed, are already an independent
  theorem list; this is why experiment units are not in #729. [measured: `axioms_status`]
- module units: their `theorems` lists in `governance/units/`. [measured: code]
- library-suite units: `tests/library/axioms/` holds 88 committed shards, and `tests/library/check.sh`
  compares the reports with them before it writes `axioms.txt`; the collector does not read the
  shards. [measured: `tests/library`, `experiments.yml` comments]
- tested claims: 23 experiments have `tested-claims.txt`, which lists tested claims only.
  [measured: repository]
- no committed list of manifest claim ids exists. [measured: repository]

| option | reuses | closes | cost | tag |
|---|---|---|---|---|
| A. leave `common.semantic-assurance` out when a library-suite unit has no `theorems` (in `axioms_status`) | nothing new | #729 | one condition in a protected file and one control | [proposed] |
| A'. refuse such a unit in `load_units`, as "modules and theorems go together" already does | the existing rule | #729 | one condition; fails the whole collection instead of one criterion | [proposed] |
| B. compare a library-suite `axioms.txt` with the committed shards of the unit's owner | `tests/library/axioms/` | #729, and line deletion for every library unit | an owner-to-shard mapping and reading 88 files | [proposed] |
| C. per-manifest claim ids in the unit file | unit files | #733 fully | duplicated data that must follow every generator change; changes `governance/units/`, which the policy restricts | [proposed] |
| D. CI writes a count and a sha256 of each manifest into `envelope.json` | the envelope | #733 under single-step deletion | a protected workflow change; the reference sits in the same artifact, so a two-file edit is not caught | [proposed] |
| E. use `tested-claims.txt` as a partial reference | existing files | tested claims only | small | [proposed] |
| F. narrow the invariant to the collector's trust boundary ("trusted as written by the workflow") | nothing | records #733 and F5 as out of scope | none | [proposed] |

- **Smallest for #729:** A (one fail-closed condition, no new data). B is the reuse option the
  shards make possible, and the stronger one. [inferred]
- **Smallest for #733:** F costs nothing but closes nothing. Among the options that close it, D
  adds no duplicated management data; C is the only one independent of the artifact. [inferred]
- A Lean pattern already exists for "a missing premise is refused, not dropped":
  `deriveFrom`, which returns `none` when a named premise is absent (a definition, not a separate
  theorem; `std/Evident/Verification/Assurance.lean`). An expected claim set used as its
  `premiseIds` would make a deleted claim a refusal by construction. [measured: code; use proposed]

## 3. Collector and Judge

### 3.1 Responsibilities today

[measured: `scripts/placement-collect.py`, `governance/Governance/Evaluate.lean` at `da3c634`]

| decided by the Python collector | decided by the Lean judge (`assess`) |
|---|---|
| which criteria get an item at all (the emit conditions of `assurance_and_model`) | per requirement: stale, supported, opposed, met, and the gap reason (`judge`) |
| the status of each item: meet over claims, the allowed-axiom set, the `AXIOM_MENTION` heuristic | the outcome by precedence (`outcomeOf`) |
| `validated` or `unverified`, and the revision, from `envelope.json` | structural problems (`structural`) |
| dropping all claims when a manifest is missing | whether an approval is current (`currentFor`) |
| which approvals are accepted (`commit_id`, author association) | |

What the judge must trust about its input [inferred from `judge`]:

- that every item it is not given does not exist (an absent opposing item is no opposition);
- that each status is what the evidence supports (the judge never sees claims, only one item per
  criterion);
- that subject, revision and validation describe the evidence truthfully.

`judge` is not monotone when items are removed from its request. [Lean:
`stale_removal_strengthens`, `opposition_removal_strengthens`, research-only,
`research/evidence-monotonicity/lean/Monotone.lean`]

### 3.2 Where the defects lived

Every defect found in this line of work (#686, #710, #719, #720, #721, #722, #729, #730, #732,
#733) is in the collector. None is in `assess`. [measured: README sections 5 and 6, #711] Each is
either a decision about *what an absence means* or a parse that dropped information.

### 3.3 Proposed split [proposed]

- The collector reports **observations** only: for each declared file, present / absent /
  unreadable with a reason; parsed axiom reports as theorem to axiom set; claims as they are;
  envelope fields; and the **expected sets** read from the repository at the revision (theorems
  from `Axioms.lean`, unit `theorems` or shards; declared manifests; claim ids if option C or D is
  chosen). No meet, no emit condition, no status decision.
- A Lean function `derive : Expected -> Observations -> Request` takes over the emit conditions,
  the meets (with `Status.meet`, not a Python copy) and the "missing means not met" rule. The
  judge stays as it is.
- What this lets Lean verify: the emit conditions and meets (where #686, #710, #720 and #733's
  logic lived), and the end-to-end property of section 4.2. What it does not: parsing (where #719,
  #722 and #730 lived).
- Cost: a new request schema in protected files (`governance/` and the collector), about the
  size of `assurance_and_model` moved into Lean, and a migration of the controls. Not proposed
  for now; it is the shape a later decision could take.

## 4. Scope of formal verification in Lean

### 4.1 Already proven about the judge

- `judge` agrees with its propositional specification, per reason. [Lean: `judge_none_iff`,
  `judge_invalidEvidence_iff`, `judge_unknown_iff`, `judge_refuted_iff`, `judge_conflicting_iff`,
  `judge_insufficient_iff`, `governance/Governance/Spec.lean`]
- Eligibility is characterised, and an unsatisfied or stale requirement blocks it. [Lean:
  `outcome_eligible_iff` (`Spec.lean`), `not_eligible_of_unsatisfied`, `outcome_of_stale`,
  `fresh_of_eligible` (`Properties.lean`)]
- The assessment does not depend on the order of the evidence. [Lean: `assess_reorder`,
  `Properties.lean`]
- An approval is current only for the same revision, policy and an eligible outcome. [Lean:
  `currentFor_iff`, `not_currentFor_of_revision`, `not_currentFor_of_policy`,
  `not_currentFor_of_not_eligible`, `Properties.lean`]
- The meet over claims is never stronger than a premise. [Lean: `meetAll_le`, `combineStatus_le`,
  `no_silent_weakening`, `std/Evident/Verification/Assurance.lean`]
- The judge is monotone in the order `Weaker` (every valid meeting support of the weaker request has one in the stronger, and likewise
  for opposition and staleness, as defined in README section 6). [Lean, research only: `judge_none_of_weaker`, `eligible_of_weaker`,
  `Monotone.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`, README section 6]

### 4.2 What could be stated for collector to judge [proposed, not checked]

With an information order `o' ⊑ o` on observations (a file absent or unreadable is below the file
read; a report or claim removed is below the set that has it) and the expected set `x` fixed:

```lean
-- the request of degraded observations is weaker, or stale, for every requirement
theorem derive_degrades (x : Expected) {o o' : Observations} (h : o' ⊑ o) (r : Requirement) :
    ¬ Fresh (derive x o') r ∨ Weaker (derive x o') (derive x o) r

-- end to end: degraded evidence is never met where the original is not
theorem judge_none_of_degraded (x : Expected) {o o' : Observations} (h : o' ⊑ o)
    (r : Requirement) (hj : (derive x o').judge r = none) : (derive x o).judge r = none
```

- The second follows from the first, `judge_none_of_weaker` and `judge_invalidEvidence_iff`.
  [inferred]
- The disjunct with `¬ Fresh` is needed: a removed refutation should become an `invalidEvidence`
  gap rather than vanish, and `Weaker` alone would forbid that by its opposition clause. This is
  also the shape that gives #732 a reason. [inferred]
- Without `x`, `derive_degrades` is false for claim deletion, the Lean form of #733.
  [inferred from `stale_removal_strengthens` and #733]

### 4.3 What stays outside Lean, and how it is covered

| outside Lean | covered by |
|---|---|
| file I/O, JSON and regex parsing, UTF-8 | `collect_checks.py` controls (121; the 12 added by the four fixes fail on the collector before them) [measured: #711] |
| "a degraded file parses to a lower observation" | the brute-force harness of #711, identity control 0 and strengthening control detected [measured: README H0, #711] |
| the detection power of both | mutation: re-introducing #686 or #710 is detected (README H1); the fixes' controls fail on the old collector (12) [measured] |
| CI writing the artifacts, GitHub API payloads | trust boundary in `docs/placement-policy.md`, Trust boundaries; not tested |
| the Lean kernel and toolchain | trusted |

## 5. An assurance contract for downstream projects [proposed]

For downstream projects that consume Evidentc output. The minimum, each point taken from the
measured work:

1. **Required evidence set, recorded apart from the evidence.** The consumer names, before the
   run, the theorems, claims and vectors it requires, in a place the evidence cannot change. A
   missing required item is a refusal, never a smaller pass (`deriveFrom`'s rule; #729, #733).
2. **Outcome classes, each distinguishable.** passed, mismatch, execution failure (panic or
   timeout), compile failure, evaluator refusal, checker refusal, skipped (#706). Absence is
   never a pass: every required item has a recorded outcome, and a minimum executed count fails
   a vacuous run (#706). How classes map to exit codes must be stated: #731 maps 0 passed, 1
   mismatch, 101 panic, 2 usage or setup error, above 128 signal, and records that exit 2 does
   not separate a compile failure from other setup errors. [measured: #731]
3. **Monotonicity requirement.** Relative to the required set of point 1, deleting or corrupting
   any part of the evidence never yields a stronger result; a lost refutation is reported, not
   silent. This is a requirement [proposed]; today it is tested on a bounded state space, not
   proven (section 1.4). Checked by single-step
   degradation with an identity and a strengthening control, and by a mutation that re-introduces
   a known defect. [measured method: README, #711]
4. **Verification build conditions** named in every record (section 6).
5. **Order.** The `Status` order of `Evident.Verification.Assurance`, with `tested` and
   `assumed` incomparable. [Lean: `not_total`]

## 6. Verification build settings and evidence

- **Harness.** `check-generated.sh harness` builds with `--opt release` and `--overflow-checks
  on` by default; under it the planted `+` and unmasked shift panic in plain, `#[inline]` and
  generic functions, while under a plain release harness only the plain form panics. `rust_build`
  passes `-C overflow-checks=on` explicitly. [measured: #724, rustc 1.97.0] The #716 case keeps
  the plain-function `-O` guard on `rust_build`. [measured: #716, rustc 1.97.0] No experiment uses
  the mode yet (47 hand-built harness lines). [measured: #724]
- **gpu-conformance.** Release with overflow checks gave identical output on unmodified code and
  detected every planted defect that release missed (exit 101); run time within noise, size +2.5
  to 3.3 %. [measured: #723 section 6] Second round: 11 programs, no false positive and no changed
  verdict. [measured: #723 section 11] #731 (open) adds a `verify` profile and names each exit
  class. [measured: #731, x86_64 Linux, rustc 1.97.1, Mesa lavapipe 25.2.8]
- **Toolchain.** The self-tests were measured on rustc 1.97.0; gpu-conformance on 1.97.1.
  `tests/gpu-conformance/Cargo.toml` declares `rust-version = "1.97.1"`, which is a minimum; CI
  pins the toolchain exactly (`RUST_TOOLCHAIN: 1.97.1`, set as `RUSTUP_TOOLCHAIN` in the
  gpu-conformance and experiments workflows), so only a local run relies on the minimum alone.
  [measured: files] The governance judge is built with Lean 4.36.0 (README section 2). [measured: lean-toolchain]
- **Driver.** Two gpu-conformance records from Mesa 26.2.4 differ from 25.2.8, one in its
  agreement counts. [measured: #723 section 11.6]
- **Where the setting reaches.** `CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS` reaches every crate,
  dependencies included, and shares `target/release` with the release build; `-C overflow-checks`
  on a harness reaches that crate only. [measured: #723 section 11.6 for the environment setting;
  inferred for the harness flag]
- **What a record carries today.** The CI envelope holds `experiment` (or `suite`), `outcome` and
  `sha`, no toolchain. 106 of the 114 unit `scope` strings name a Lean version (for example
  "Lean v4.19.0"), none a Rust toolchain version or a driver version (one, `stateful-lifecycle`, names lavapipe), and the judge compares scopes by equality only. [measured: code, `governance/units/`]

**How a record should name its build conditions** [proposed]: the exact toolchain and how it was
selected (pinned file, environment, or minimum); every profile setting that differs from the
product build (`opt-level`, `overflow-checks`, `debug-assertions`) and whether it reaches
dependencies; the output path of the verification binaries; platform and driver identity; and the
outcome classes with their exit codes. As observations first, so that the judge does not yet
decide on them.

## 7. What is worth sharing across projects

Worth extracting [proposed]:

- the support order and the definition of monotonicity, with the "detectable degradation" limit
  of section 1.4;
- the method: single-step degradation operators per evidence type, brute force over a bounded
  space, identity and strengthening controls, a mutation that re-introduces a known defect;
- the principle "expected set apart from the evidence; missing means refused", and its Lean form
  (`deriveFrom`, the theorem shape of section 4.2);
- the outcome classes of #706 with an explicit exit-code mapping;
- the build-conditions block of section 6.

A candidate for a shared verification design, recorded at the maintainer's request [proposed]:
the gpu-conformance verification build of #731 and its outcome classes.

- A named verification profile next to the unchanged release profile: `verify` inherits
  `release` and adds `overflow-checks = true`, for every crate of the build. One variable selects
  `release` for comparison, and each run prints the profile and toolchain it used.
- One exit-code classification shared by every run: 0 passed, 1 mismatch, and every other code an
  execution failure, named (101 panic, 2 usage or setup error, above 128 signal). A main run must
  pass. A negative control must end in a mismatch before its own conditions are checked, so a
  panic never counts as detection.
- What it showed on one host (x86_64 Linux, rustc 1.97.1, Mesa lavapipe 25.2.8)
  [measured: #731]:
  - the same exit codes, printed lines and records under both profiles, with no panic;
  - a cold build of 87 s against 85-86 s;
  - with a planted overflow, five controls fail naming the panic, two of which passed wrongly
    under release.
  - In CI the full gpu-conformance run, WESL mutation testing included, passed under `verify`.

Using it elsewhere means a per-project mapping of each tool's exit codes onto the classes (a
compile failure, for example, is not an exit code of these programs) and a measurement on that
project's own code. Neither is done here.

Stay local [proposed]: the collector's file formats and artifact layout, the unit layout and the
policy's destinations and criteria, the protected-file list, thresholds and counts, and the choice
among options A to F.

Out of scope here: adopting a new assurance regime, a large CI redesign, and implementing anything
in downstream projects.

## 8. Open questions for the maintainer

1. Close #733 with an independent claim list (C or D), or narrow the invariant to the trust
   boundary (F)? If D, is a reference inside the same artifact enough?
2. #729: fail closed in `axioms_status` (A), refuse the unit (A'), or read the shards (B)?
3. #732: should a lost refutation become an `invalidEvidence` gap or a problem, or is the gate's
   monotonicity enough? This is a policy question.
4. Is the observation/derive split of section 3.3 worth a schema change later, given that all
   defects so far were in the collector?
5. Should verification records name build conditions as observations now, and should
   local gpu-conformance runs pin the exact toolchain that CI already pins?

## 9. Limits

- Every monotonicity count is tested on bounded spaces (theorem names A/B/C, at most three report
  lines, single-step operators), not proven for the collector.
- The theorems of section 4.2 are not written or checked; no Lean build was run for this section.
- The `Weaker` theorems are in this research directory, not in `governance/`.
- Build-setting observations hold for one host, toolchain and driver each, as their records say.
- The options of section 2 were not implemented or measured; their costs are read from the code.
