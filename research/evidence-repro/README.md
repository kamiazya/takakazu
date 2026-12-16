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
