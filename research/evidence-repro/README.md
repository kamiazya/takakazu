# Reproducibility census of the CI placement evidence

Research record for issue #661 (fingerprint-based expiry and reuse of verification
evidence), feeding #181 (evidence dependency graph) and #519 (scoped evidence
invalidation). Report only: it changes no check, workflow or reader.

## Pre-registration (written before any artifact was downloaded)

**Question.** Is the evidence that CI uploads (`placement-evidence-*`, `placement-report`)
reproducible from identical inputs, and does its envelope record the inputs it depends on?
Exact-input reuse (#661) is only sound if both hold, or if the variation and the unrecorded
inputs are known and bounded.

**Hypothesis H1.** Some evidence is not byte-reproducible at the same commit
(push run versus scheduled run).
**Hypothesis H2.** The envelope (`envelope.json`: experiment or suite, outcome, sha) omits
inputs that the evidence depends on (toolchain, runner image, tool versions, check options).

**Refutation.** H1 is refuted if every artifact kind is identical after unzipping at the same
commit. H2 is refuted if every input that the evidence depends on is either recorded in the
envelope or fixed by the sha (committed in the tree and not resolved at run time).

**Criteria.**
1. Per artifact kind: identical bytes after unzip / identical JSON / differs; which fields
   differ; whether a field is read by `scripts/placement-collect.py` (content) or not
   (metadata).
2. Per representative unit: list of inputs the evidence depends on, and for each whether the
   envelope or the sha fixes it.

**Negative controls.**
- N1: two commits whose diff touches a unit's inputs must show a difference in that unit's
  evidence.
- N2: a locally perturbed copy (one field edited) must be reported by the census comparison;
  record separately whether the real reader would notice.
- N3: the comparison of an artifact with itself must report no difference (sanity of the
  differ).

**Not done.** No Lean or cargo build; unavailable (expired) artifacts are recorded as unknown.

## What happened to the plan

The artifact **contents could not be downloaded** in the environment of this study: the
artifact zip endpoint redirects to `productionresultssa11.blob.core.windows.net`, which the
network policy refused (HTTP 403 from the egress proxy). Job logs and step summaries are
served the same way, and the check-run API carries no output for the report job. Step 1 and
the content half of step 2 are therefore **unknown**, not passed. What was done instead:

- a **metadata census** over the REST API (`census.py meta`): 200 runs of the experiments
  workflow on main (197 push, 3 schedule, no re-runs), 12 617 artifacts, none expired, with
  their names, sizes and `digest` (sha256 of the zip that GitHub records);
- a **static reading** of every producer in `.github/workflows/experiments.yml` and of the
  reader `scripts/placement-collect.py` (class `Evidence`);
- **perturbations fed to the real reader** (`census.py reader`): the unchanged class
  `Evidence` run on a synthetic evidence directory for `two-sum/package` with the shapes the
  workflow writes, then on eight perturbed copies.

`census.py fetch` / `compare` / `all` are written and implement the planned content
comparison (unit-keyed, JSON-aware, list-order aware); they are untested against real
artifacts and should be run where the blob host is reachable.

## Results

Assurance words as in the repository: tested = observed here; assumed = read from code, not
executed; unknown = not observed.

### Artifact kind × reproducibility at the same commit

Same-commit pairs found on main: `f21848b` (push 49817633830, schedule 49818079979),
`6b76a42` (push 49627730951, schedule 49669093365), `19c2bae` (push 49302681527, schedule
49368574823). No same-event pair (re-run) exists in the window.

| Artifact kind | Zip digest equal at same sha | Zip size equal at same sha | Content | Fields that vary / why | Significance |
|---|---|---|---|---|---|
| any (all 15 common same-sha artifacts: 7 at f21848b, 6 at 6b76a42, 2 at 19c2bae) | **0 / 15** (tested) | — | — | zip metadata (assumed: entry mtimes); no digest repeats among 12 617 artifacts | GitHub's artifact digest is **not a content fingerprint**; it cannot key reuse |
| `placement-evidence-tests-ir-fuzz`, `-tests-generation` (envelope only) | 0/2 at f21848b | 2/2 | identical by construction if both outcomes were equal (assumed from the producer: `json.dump` of suite, outcome, sha). Both runs concluded `success` (tested, run level only; `meta.json` has no per-job conclusion, and the zip size cannot tell `success` from `failure`, both 7 characters), so equal outcomes are assumed | none — but push ran 8 000 fuzz rounds and schedule 60 000 (`--exhaustive`, workflow lines 777, 1201) | **evidence of different strength is byte-identical**: the option is not recorded |
| `placement-evidence-tests-{library,graph-generators,reference-realization,conformance-harness}` (envelope + manifests/axioms) | 0/4 | 4/4 at f21848b, 3/3 at 6b76a42 (no tests-library there) | unknown; consistent with identical. Chance size agreement between consecutive runs at different commits, per kind (`census.py rates`, `results/rates.json`): library 0.105, conformance-harness 0.13, reference-realization 0.28, graph-generators 0.37, ir-fuzz 0.51, generation 0.52; the product over the six kinds equal in size at f21848b is ≈ 3.8×10⁻⁴, an inference that assumes independence | none expected: no clock or random source found in the generators (text search, not a proof); `reference-realization` is exhaustive on both events | probably reproducible; **unknown** until compared |
| `placement-evidence-check.<n>` (experiments) | — | — | unknown | scheduled runs select only `exhaustive-schedule` experiments, so no same-sha pair exists; the artifact **name is a matrix job index**, so `check.8` is a different experiment set at another commit | reuse must key on the unit directory inside, never on the artifact name |
| `placement-report` | 0/3 | **0/3** (30 496 vs 32 810; 30 598 vs 34 446; 32 524 vs 39 179) | differs (size, tested); cause read from code (assumed): the evidence set depends on the event's selection, recorded only in `scope.txt` | `assessments[].request.evidence`, `problems`, `scope.txt` | content a verifier reads; a report is a function of (sha, **selection**, evidence set, assess binary), not of the sha |

### What the evidence depends on versus what the envelope records

The envelope records exactly `{experiment|suite, outcome, sha}` (workflow lines 384–387,
683–685 and the tests jobs). Representative units:

| Input | two-sum/package | tests/library | tests/ir-fuzz | placement-report | Fixed by the sha? | Recorded in the evidence? |
|---|---|---|---|---|---|---|
| sources, check.sh, generators, Axioms.lean | ✓ | ✓ | ✓ | ✓ (scripts, units, policy) | yes | sha only |
| Lean toolchain (`lean-toolchain`), Lake manifest pins | ✓ | ✓ | ✓ | ✓ (`assess`) | yes (name of a release; immutability of the release assumed) | no (scope text of some units names a Lean version) |
| rustc (`RUST_TOOLCHAIN` 1.97.1), naga-cli, cargo-hack | ✓ | – | ✓ | – | yes (workflow at the sha) | in manifest text, and `tested-claims.py verify` fails the check if the observed version differs |
| **event-dependent options** (`--exhaustive`, `exhaustive-args`) | ✓ (push vs schedule rule) | – | ✓ (8 000 vs 60 000) | selection | **no** (event) | **no** |
| **runner image** (`ubuntu-26.04` is a floating label: kernel, glibc, python3, system packages) | ✓ (python3 oracle, rustc host) | ✓ | ✓ | ✓ | **no** | **no** (host recorded only as `x86_64 Linux` inside manifests) |
| CPU model / features (e.g. FMA path of `f32::mul_add`) | ✓ | – | ✓ | – | no | no |
| restored caches (`.lake/build` via `restore-keys` prefix, mathlib `lake exe cache get` oleans, tool caches) | ✓ | ✓ | ✓ | ✓ | no (content of a cache) | no |
| committed hand-run records (GPU/Mesa lavapipe, timing) | ✓ (`tests/gpu-conformance/records/two-sum.json`) | – | – | – | yes (the record), but its environment is another machine at a past date | in the record, not re-run in CI |
| oracle / policy (`check-axioms.py`, `tested-claims.py`, `governance/` assess, `docs/placement-policy.md`) | ✓ | ✓ | – | ✓ | yes | sha only |

Inputs that can change **without the envelope noticing** (same sha, different evidence
basis): the event and its options, the runner image and everything it supplies (python3,
kernel, CPU), cache contents, and remote content behind immutable-by-assumption names
(Lean releases, rustup channels, crates, mathlib cache). The tested-claims mechanism narrows
this for rustc, naga-cli and the coarse host, at check time only.

### Negative controls

| Control | Result |
|---|---|
| N3 differ against itself | no difference (tested, `results/selftest.json`) |
| N2 differ on perturbed synthetic files (envelope sha, manifest status, axioms line) | each found, at the field (tested); a key-order-only change is reported as bytes-differ with no JSON field, i.e. benign |
| N2 real reader (`results/reader.json`) | envelope sha of another commit → problem reported; envelope naming another experiment → problem reported. Manifest claim proven→refuted, axioms with `sorryAx`, outcome success→failure, a manifest with a claim dropped → the derived statuses change and no problem is reported, **by design**: statuses come from the content, and integrity rests on the sha and the envelope (which, for reuse, means nothing binds manifest or axioms bytes to the envelope; see condition 5). Manifest text naming another rustc → no change and no problem (only `check.sh` checks that text). A missing or malformed axioms.txt is a **defect**, below |
| N1 inputs changed must differ | **not executed** (contents unavailable). The digest proxy cannot serve: it differs at identical content (ir-fuzz above), so it has no specificity. Size differs across the docs-only change f21848b→298993e for most kinds, from the 40-hex sha alone, so size cannot separate "inputs changed" from "sha changed" either |

### Defect found: a missing or malformed axioms.txt fails open (tested)

`scripts/placement-collect.py`, `Evidence.assurance_and_model` (lines 1244–1257): when
`axioms.txt` is missing or unreadable as axiom reports, `axioms_status` returns `None`, the
status stays `None`, the shared claims' `proven` flows in, and for a **package** unit the
guard `axioms is not None or "modules" not in self.unit` lets `common.semantic-assurance` be
emitted as `proven/validated`. A present `axioms.txt` that names `sorryAx` gives `unknown`,
so **missing or malformed evidence scores higher than bad evidence** (the reading is not
monotone). A problem is printed to stderr, but `main` still returns 0 and the problem is not
part of the assess request, which contradicts the report's own statement that each problem
"leaves the facts it concerns unknown" (line ~1448). The existing control
(`governance/checks/collect_checks.py`, lines 973–977) covers only a unit with `modules`
(`alpha/core`), so package units escape it.

Minimal repro, the unchanged reader on synthetic inputs (`two-sum/package`, outcome success,
one shared proven claim): `python3 -I research/evidence-repro/repro_fail_open.py`
(`results/fail-open.txt`):

| axioms.txt | common.semantic-assurance | problem |
|---|---|---|
| good (52 reports, `propext`) | proven/validated | none |
| one report names `sorryAx` | unknown/validated | none |
| missing | **proven/validated** | `no axioms.txt in placement-evidence-two-sum` |
| `nothing\n` (malformed) | **proven/validated** | `axioms.txt has 0 reports for 52 #print axioms lines` |

It should be tracked as its own issue; this study does not change the evaluator.

## Verdict on the hypotheses

- **H1 supported at the artifact level (tested)**: no artifact is byte-identical as uploaded
  at the same commit (0/15 digests); the placement report differs in content size at every
  same-sha pair (3/3). At the level of the unzipped evidence of a unit, **unknown**;
  envelope-only evidence is identical by construction and the other tests-* kinds are
  size-consistent with identity.
- **H2 supported (tested on the producers and the reader; not refuted)**: the envelope
  records three fields; event options, runner image, caches and CPU are dependencies that
  it omits, and the ir-fuzz case shows two runs of different strength producing the same
  evidence.

## Conditions this implies for exact-input reuse (#661)

Stated as conditions on any reuse scheme, not as a design:

1. The reuse key must be a content digest of the unzipped, normalised unit evidence, not
   GitHub's artifact digest and not the artifact name (job index).
2. The key must include the check options actually used (event-derived `--exhaustive`,
   `exhaustive-args`, fuzz rounds); otherwise weaker evidence can stand in for stronger.
3. The key must include the runner image version and the tool versions the check observed
   (the tested-claims record is the natural carrier, but today it is not uploaded), or reuse
   must be restricted to evidence whose dependency on them is argued absent.
4. A report is not reusable by sha: it depends on the selection and on the evidence set.
5. The reader must bind contents to the envelope (e.g. per-file digests in the envelope) if
   artifacts can come from anywhere but the producing job; today only identity fields are
   checked.
6. Before relying on 1, measure content identity on real pairs (the blocked step), including
   a same-event re-run pair, which the window did not contain. That comparison is
   time-limited: the evidence artifacts are retained for 30 days (`retention-days: 30` in
   `.github/workflows/experiments.yml`, lines 421, 800, 894, 995, 1097, 1224; the report 90
   days, line 605; `tests-library` sets none and gets the repository default).
7. A missing or malformed piece of evidence must never read as stronger than a present one
   that is bad; today it can (the defect above).

## Reproduce

```bash
cd research/evidence-repro            # paths below are relative to this directory
python3 -I census.py selftest         # N2/N3 on the differ
python3 -I census.py reader           # perturbations through scripts/placement-collect.py
python3 -I repro_fail_open.py         # the fail-open defect, four outcomes
python3 -I census.py meta 2           # metadata census (writes data/meta.json, ~2.6 MB, ignored)
python3 -I census.py rates            # per-kind chance size agreement, from data/meta.json
python3 -I census.py fetch && python3 -I census.py all   # content census, needs the blob host
```

The scripts find their files from their own path, so they run from any directory; the `cd` only shortens the commands (`python3 -I` keeps the data directory off the import path). Recorded
with gh 2.89.0, Python 3.13.18, at base commit 298993e (reader revision c464a4e = base plus
the pre-registration commit), on 2026-12-16. Runs and artifact ids: `results/meta-summary.json`.
