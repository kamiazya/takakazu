# P1-b comprehension test: keys and harness (sealed)

Written 2026-12-22T09:05Z, before any P1-b build. Sealed: its sha256 is committed in `p1/SEALED.md`. This file
is committed in clear only after the six comprehension answers and the UUF counts are recorded.

**How the keys are scored** (deviation P1D4 of `P1-BRANCH.md`):

- Each key is a prediction [hyp].
- The scoring value is what the Lean harness below checks on P0's core. That value is the same for both designs,
  because the adapters compute the same `EContract` (`adapters_agree`).
- A harness item that does not compile voids its question for both designs.
- A harness item that compiles only in its negated form fixes the scoring value as the negation, and the
  prediction is reported as missed.

## Keys

The names and grounds below were re-checked against P0 commit `1e436f8`. The new controls there (`KCONV`,
`KFUN`, `KREF3_C_distinct`, `KF1_C_distinct`) change no key: none of the twelve variations has two records of one
family under one id across conventions or functions.

| # | predicted key | ground in P0 |
|---|---|---|
| 1 | yes | the `k1e` record is over `hFixed`, `within 2`, `[0, 65535]`, the word convention: the same contract as `k3r` |
| 2 | (b) | K5b is refused on the handle row only (`K5b_mutS`): the subject strings already agree |
| 3 | no | K6 second conjunct: the convention is compared as a function; the label does not help |
| 4 | yes | the label `convName` is not a row of `Serves` (`Serves.rows`) |
| 5 | yes | R1 on a narrower range: `exact` implies `within 2`, and `[0, 65535]` lies inside every word |
| 6 | yes | R6 (`R6_C`): `within 0` implies `exact` |
| 7 | yes | `r4E` (a proof on `[0, 65535]`); `proven` serves a `tested` ask |
| 8 | yes | `r5T2` covers `[70000, 80000]`; the refutation `krefR` is at 93624 |
| 9 | no | no single record covers `[0, 93623]`; `Admit` reads one record (`AdmitG` is `∃ e ∈ evs`) |
| 10 | yes | the sampled run under `env:b` serves, because `Kind` is not a status (P0 KSAMP limit) |
| 11 | no | no proof record covers `[65536, 93623]` |
| 12 | yes | `direct_holds` covers `[0, 65535]` ⊆ `[0, 613566756]` |

## Harness

To be placed by the integrator after the builds, as `research/evidence-contracts/EvidenceContracts/P1Keys.lean`.
It imports `EvidenceContracts.Controls` only and is run in P0's full tree.

```lean
import EvidenceContracts.Controls

namespace EvidenceContracts.P1Keys

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

-- E7's evidence, as SPEC.md §5 states it.
def e7a : Evid scale W := runE (ct hFixed (.within 2) 65536 93623 ["env:a"]) idF wfW
def e7b : Evid scale W :=
  runE (ct hFixed (.within 2) 65536 93623 ["env:b"]) idF wfW (k := .sampledRun)
def e7 : List (Evid scale W) := [r4E, e7a, e7b]

-- E12's evidence.
def e12 : Evid scale W :=
  proofE (ct hDirect .exact 0 613566756) idD wfW (direct_holds (Int.le_refl _))

-- Q1
example : Admit [k1e] (ct hFixed (.within 2) 0 65535) .tested := admit_one rfl rfl (by decide +kernel)
-- Q2 (b): the evidence re-recorded for the mixed handle serves E9's requirement
example : Admit [runE (ct hMixed (.within 2) 0 65535) idF wfW] k5br .tested :=
  admit_one rfl rfl (by decide +kernel)
-- Q3
example : ¬ Admit [k6be] k3r .tested := K6_C.2
-- Q4
example : Admit [k6e] (ct hFixed (.within 2) 0 65535 [] flipConvention "word") .tested :=
  admit_one rfl rfl (by decide +kernel)
-- Q5
example : Admit [kf1E] (ct hSplit (.within 2) 0 65535) .proven := admit_one rfl rfl (by decide +kernel)
-- Q6
example : Admit [r6E] r6Req .proven := R6_C
-- Q7
example : Admit r5Evs r5T1 .tested :=
  admit_of (e := r4E) (by simp [r5Evs]) rfl rfl (by decide +kernel)
-- Q8
example : Admit r5Evs (ct hFixed (.within 2) 70000 80000) .tested :=
  admit_of (e := r5T2) (by simp [r5Evs]) rfl rfl (by decide +kernel)
-- Q9
example : ¬ Admit r5Evs (ct hFixed (.within 2) 0 93623) .tested := not_admit_of (by decide +kernel)
-- Q10
example : Admit e7 (ct hFixed (.within 2) 65536 93623 ["env:b"]) .tested :=
  admit_of (e := e7b) (by simp [e7]) rfl rfl (by decide +kernel)
-- Q11
example : ¬ Admit e7 (ct hFixed (.within 2) 65536 93623 ["env:a"]) .proven :=
  not_admit_of (by decide +kernel)
-- Q12
example : Admit [e12] (ct hDirect .exact 0 65535) .proven := admit_one rfl rfl (by decide +kernel)

end EvidenceContracts.P1Keys
```

The proof terms follow the forms that P0's `Controls.lean` uses for the same shapes. A term that fails while the
statement holds is re-proved by any method within the package's rules (no `sorry`, `axiom` or `native_decide`).
This is not a change of key. Only a statement that cannot be proved in either polarity voids its question.
