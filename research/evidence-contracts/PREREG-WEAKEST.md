# Evidence contracts: alternatives to the weakest-record rule (pre-registration)

Research record, written before any definition, fixture or theorem of this study exists. It registers
the rules compared, the properties, the controls, the predicted outcome of every cell, the mutants,
the vacuity criteria and the decision rule. Nothing below has been built or run.

Labels: **[proof]** a Lean theorem whose axioms are printed and checked; **[exh]** exhaustive over a
stated finite set; **[meas]** a measured run; **[code]** a reading of the code; **[hyp]** a hypothesis.
Every prediction below is [hyp] until the run.

## 0. Scope and the author's instruction

The author approved research on alternative rules and asked that the product's decision rule **not**
be changed yet. The author asked in particular to **separate unintended weakening caused by adding
valid evidence from legitimate refusal caused by adding a refutation.** Scheme D (P0, `README-P0.md`
§13) is the adopted direction: never missing a refutation has priority. This study records the
concrete counterexamples in which a correct contract is refused, and ranks candidate rules for a
later decision. It changes no product file, no file of P0, P1-a or P1-B, and no existing theorem.

Out of scope: any product change; record integrity (a record whose label, function or soundness is
false, K8f, K9b); identifier schemes other than D's `cidR`; P1-a's design S except as a cited row.

## 1. The current rule, stated precisely [code]

Product `std/Evident/Verification/Assurance.lean` at `fee578ce` (unchanged in this worktree):

- `Requirement.Serves` (1824–1826): the range of `c` serves `r` iff `r.Supports c`, `good c`, **and
  every claim `d` of the list that `r` reads with `d.sameRange c` meets `good`**. The last conjunct
  is the weakest-record rule. Computable form `Requirement.serves` (1829–1831).
- `Requirement.Refutes` (1720–1721): `r.Reads c ∧ c.status = .refuted ∧ r.elsewhere c = false`, so a
  refuted record applies on any overlap that `Domain.disjoint` does not exclude.
- `Requirement.SatisfiedWith` (1896–1899): some claim serves, no refutation applies (unless the level
  is `refuted`), and every range compared is well-formed. `holdsWith` (1902–1904).
- `good` per reading: `SatisfiedLevel` (2260–2261), `Satisfied` (2311–2312), `SatisfiedAllowing`
  (4122–4124): reaches the level and carries no assumption outside the allowed list.
- `Requirement.not_serves_of_not_good` (1969–1972): a non-good record over the witness's range
  defeats it. `SatisfiedWith.cons_of_other_range` (2079): a record over another range does not.
- `Claim.sameRange` (971): both ranges absent, or `Domain.same`.

So among the records read by one requirement (same id and subject) over the same range, the weakest
decides; a weaker record defeats a stronger one whatever its kind, its allowed names or its contract.

The research wrapper (this package): `Core.lean` `eServesB` (232–233, the witness's own claim serves
by the product's `serves`), `productB` (236–237, the product's allowing check over every claim),
`Admit` (248–249); `Schemes.lean` `cidR` (64: subject, error definition, parameter names) and
`AdmitD` (113–114). Under D, every record of one subject, error definition and parameter list shares
one id, so the product's same-range comparison runs across contracts that differ in accuracy,
convention, function, method and environment.

**Evidence of the effect** (reused, not re-run): KREF3, KF1, KCONV, KFUN refused under D although true
(`README-P0.md` costs table, §13) [proof]; KSR's witness `ksrE` refused at the witness level
(`KSR`) [proof]; P1-a's `Q7_S_false`: an unrefuted sampled pass with a disallowed `param:` token
defeats the witness (`README-P1.md`, D4) [proof]; E6 (an estimate defeats a run) and E7 (a sampled run
on `env:b` defeats an exhaustive run on `env:a`), found independently by both P1-B builders, and the
same mechanism at the harness's Q10 (`README-P1B.md` §5) [proof, in the builder trees].

## 2. Candidate rules

All candidates run on D's records (`toDs`, ids `cidR`), keep `Serves e.contract r` for the witness
(contract implication, `Core.lean` 131), keep the witness's own claim reaching the level and carrying
only allowed names, and keep the well-formed-range clause (a record that cannot be compared is not
skipped). They differ only in what a *second* record can do.

| rule | a non-refuted second record | a refuted second record blocks when |
|---|---|---|
| **W0** current (`AdmitD`) | defeats the witness's range if it is over the same range and not good | product `Refutes` (same `cidR`, overlap) |
| **W1** refutation-only defeat | ignored | product `Refutes` (as W0) |
| **W2** implied refutation | ignored | it is refuted and `r` implies its contract: `ServesM .env r.contract d.contract` (handle, convention, error definition, `r`'s accuracy implies `d`'s, parameters, `d`'s range inside `r`'s; environment ignored) |
| **W2o** implied refutation, overlap | ignored | it is refuted, `r` implies its contract on every row except range and environment, and the ranges overlap (not `Domain.disjoint`) |
| **W5** same-proposition weakest | defeats only if over the same range **and** with the witness's `Key` (`Core.lean` 82–92: subject, label, error definition, accuracy, parameters, range, environment) | product `Refutes` (as W0) |
| W4 (cited only) | P1-a's per-tag ids (design S) | as in P1-a |

Justification. W1 is the smallest change to the product's text (one conjunct dropped) and answers the
author's distinction literally: only a refutation refuses. W2 is scheme D's family read by contract
implication, the candidate `README-P0.md` §13 names for KREF3 and KCONV. W2o is W2 made as cautious
as the product about where a counterexample lies: a refutation over a range that only overlaps the
ask may have its counterexample inside it. W5 keeps the product's stated rationale (records over one
range are records "about the same proposition", 1820–1823) and restores it under `cidR`, where one id
no longer names one proposition. The registered "strongest serving record with refutation precedence"
(W3) is predicted to be W1: `refuted` is the bottom of `Status` (`refuted_le`, 597), so precedence
leaves "some serving record reaches the level and no refutation applies". It is registered as the
theorem `W3_iff_W1`; if that theorem fails, W3 is reported as its own row. W4 is not rebuilt: its
outcomes are P1-a's (`KSR_S_N` admitted, `Q7_S_false`), cited where they exist, "not run" elsewhere.

W2 and W2o compare function-valued fields (handle, convention), so they are `Prop`, decided per
fixture by `rfl` or by the existing inequalities (`flip_ne_word`, `mixed_ne_fixed`), as `Serves` is.
The product's `Claim` carries no contract, so neither is expressible in the product without a new
field; this is counted under simplicity (§7), not as a defect.

## 3. Properties

Each is a theorem over **all** inputs (`evs`, `r`, `lv`, records), stated once per rule.

- **(A) Monotonicity under valid evidence.** For `d` with `d.claim.status ≠ .refuted` and a
  well-formed range: `Adm evs r lv → Adm (d :: evs) r lv`. For W2/W2o the stronger form is also
  stated: the same for any `d` that is not a refutation the rule reads (a refutation of an
  unimplied contract included).
- **(B) Refutation soundness.** For `d` refuted with `ServesM .env r.contract d.contract`:
  `¬ Adm (d :: evs) r lv`, for every `evs` and `lv`. Also with `d` anywhere in the list (by
  permutation).
- **(B+) Overlap caution.** For `d` refuted, `r` implying `d`'s contract on every row but range and
  environment, and ranges overlapping: `¬ Adm (d :: evs) r lv`. This is scheme D's priority made a
  property; it is ranked with B (§7).
- **(C) Safety.** (C1) `Adm evs r .proven → r.Holds` (as `Admit.holds_of_proven`). (C2) No admission
  without a witness: `Adm evs r lv → ∃ e ∈ evs, Serves e.contract r ∧` its claim reaches `lv` and
  carries only `r.env`. (C3) A record read by `r` over an ill-formed range refuses. (C4) Every P0
  misuse control refused under D stays refused: K1–K7, K5b, K6b, KSUP, KID.
- **(D) Conservativity.** `W0 evs r lv → Wk evs r lv`, or a stated exception list with a reason
  per entry. Predicted exception list: empty.
- **(E) Single-record agreement.** `Wk [d] r lv ↔ W0 [d] r lv` (no refuted level exists:
  `level_ne_refuted`).

The two classes the author asked to separate are read off A and B: a refusal that a W0-admission
turns into by adding a record covered by A's hypothesis is **unintended weakening (class U)**; one
covered by B's is **legitimate refusal (class L)**. A refutation of an unimplied contract (KREF3,
KCONV) is **class L′**, and an overlap refutation (N-REFO) is **class L″**.

## 4. Controls and fixtures

Reused (P0 `Controls.lean`, under `toDs`): KREF, KREF2, KREF3, KF1, KCONV, KFUN, KSR, and the C4 list.
Transcribed into the package from their source, with the source cited in each docstring:

- **E6**: `r4E`, `r2E` and an estimate of `within 1` on `[0, 65535]`, ask `within 1` at `tested`
  (builder Y's `E6_outcome`). Ask's truth: observed maximum error 1 [meas, previous study].
- **E7**: `r4E`, an exhaustive run on `env:a` and a sampled run on `env:b`, both `within 2` on
  `[65536, 93623]`, ask at `tested` allowing `env:a` (builder Y's `E7_outcome`). True
  (`fixedWide_realizes`) [proof].
- **Q7D**: P1-a's `Q7_S_false` in D's records: a sampled pass of `within 2` on `[0, 65535]` carrying
  `param:gauss/1000`, beside a run of the same contract; ask allows the run's names. True
  (`fixed_holds`) [proof].

New (each with the truth of its ask proved or cited):

- **N-ENV**: a sampled record on a disallowed environment (`env:b`), alone, for a true contract, ask
  allowing `env:a`. Expected refusal by every rule (no admissible witness): a C2/E control.
- **N-NAR**: a weaker tested record over a narrower range. (i) proof `within 2` on `[0, 65535]` plus a
  tested `within 2` record on `[0, 1000]`, ask `proven` on `[0, 1000]`; (ii) the same with the proof
  over `[0, 1000]` exactly. Shows that W0's defeat depends on the witness's range being equal.
- **N-REFN**: a refutation over a narrower range: `krefR` (at 93624) beside a tested `within 2` record
  on `[0, 93623]`, ask `within 2` on `[0, 93623]` (true). The refutation is elsewhere.
- **N-REFO**: a refutation over an overlapping range: refuted `within 2` on `[93000, 100000]` (genuine,
  contains 93624; proved by `not_holds_at`), beside the witness of N-REFN, same ask (true).
- **N-LBL**: a genuine refutation at 93624 under `wordConvention` with the label `"flip"`, beside
  `krefE`; ask `krefReq` (false, `required_false`). It is the control of mutant W2k (§6).

## 5. Predictions (A = admitted, R = refused; ✓ = correct outcome)

Truth: T true, F false. Class: what W0's refusal is (§3).

| control | truth | class | W0 | W1 | W2 | W2o | W5 | W4 (cited) |
|---|---|---|---|---|---|---|---|---|
| KREF | F | L | R ✓ | R ✓ | R ✓ | R ✓ | R ✓ | R (P1-a) |
| KREF2 | F | L | R ✓ | R ✓ | R ✓ | R ✓ | R ✓ | R (P1-a) |
| N-LBL | F | L | R ✓ | R ✓ | R ✓ | R ✓ | R ✓ | not run |
| KREF3 | T | L′ | R | R | A ✓ | A ✓ | R | not run |
| KCONV | T | L′ | R | R | A ✓ | A ✓ | R | not run |
| N-REFO | T | L″ | R | R | A ✓ | R | R | not run |
| N-REFN | T | — | A ✓ | A ✓ | A ✓ | A ✓ | A ✓ | not run |
| E6 | T [meas] | U | R | A ✓ | A ✓ | A ✓ | R | not run |
| E7 | T | U | R | A ✓ | A ✓ | A ✓ | A ✓ | not run |
| Q7D | T | U | R | A ✓ | A ✓ | A ✓ | A ✓ | R (`Q7_S_false`) |
| KF1 | T | U | R | A ✓ | A ✓ | A ✓ | A ✓ | not run |
| KFUN | T | U | R | A ✓ | A ✓ | A ✓ | R (same `Key`) | not run |
| KSR (admission) | T | — | A ✓ | A ✓ | A ✓ | A ✓ | A ✓ | A (`KSR_S_N`) |
| KSR (witness `ksrE`) | T | U | R | A | A | A | R | A |
| N-NAR (i) | T | — | A ✓ | A ✓ | A ✓ | A ✓ | A ✓ | not run |
| N-NAR (ii) | T | U | R | A ✓ | A ✓ | A ✓ | R | not run |
| N-ENV | T | — | R ✓ | R ✓ | R ✓ | R ✓ | R ✓ | not run |
| C4 list | mostly F | — | R | R | R | R | R | (P1-a) |

Properties, per rule ([proof] when "holds", a counterexample theorem when "fails"):

| property | W0 | W1 | W2 | W2o | W5 |
|---|---|---|---|---|---|
| C1–C4 | holds | holds | holds | holds | holds |
| B | holds | holds | holds | holds | holds |
| B+ | holds | holds | **fails** (N-REFO) | holds | holds |
| A (status ≠ refuted) | **fails** (E6, E7, Q7D, KF1, KFUN) | holds | holds | holds | **fails** (E6, KFUN) |
| A (stronger form) | — | fails (KREF3, KCONV) | holds | fails (N-REFO) | — |
| D | (reflexive) | holds | holds | holds | holds |
| E | (reflexive) | holds | holds | holds | holds |
| `W3_iff_W1` | | holds | | | |

## 6. Refutation conditions, mutants, vacuity

**Refutation.** A cell is refuted when a predicted "holds" has a counterexample (stated and proved
as a theorem), when it cannot be proved in the registered form within the run, or when a predicted
outcome of §5 is the other one. A refuted cell is reported as refuted and not re-scoped; a changed
statement is a new, labelled post-hoc item. A refutation of C or B for any candidate removes it from
the recommendation whatever its other results.

**Mutants**, each one clause away from the candidate it mutates, each with a registered killing control:

| property | mutant | killed by |
|---|---|---|
| C2 | W1 with the witness's `Serves` replaced by `True` (as `AdmitG`) | K1, KSUP admitted |
| C3 | W1 without the well-formed clause | an ill-formed record skipped |
| E, C2 | W1 whose `good` checks the level only, not the allowed names | N-ENV admitted; W0 refuses |
| B | W1 without `Refutes` | KREF admitted |
| B | W2 with the range row requiring equal ranges | KREF admitted (narrower refutation) |
| B | **W2k**: W2o decided on the `Key` (label) instead of the convention function | N-LBL admitted |
| B+ | W2o with W2's range inclusion | N-REFO admitted |
| A | each of W1, W2, W2o with W0's same-range clause restored (must equal W0: `Wk_restored_eq_W0`) | E6 refused |
| D | W1 requiring the witness's range to equal the ask's | N-NAR (i) refused while W0 admits |

**Vacuity.** (1) Every hypothesis of A, B, B+, D and E is instantiated by at least one fixture, by a
named theorem (A: E6 under W1; B: KREF; B+: N-REFO; D: N-NAR (i) and R1–R6; E: N-ENV and K1 as
singletons). (2) A holding property counts only if its mutant row flips. (3) A fails for W0 by a
proved counterexample, so A is not trivially true of every rule. (4) A truth theorem exists for every
T/F entry of §5 except E6's [meas]. (5) No fixture is shared between a candidate's definition and the
oracle that judges it: truth comes from `Holds` and `not_holds_at`, never from a rule.

## 7. Decision rule

Applied in order; a rule is dropped at the first tier it fails, and ties pass to the next tier:

1. **Safety**: C1–C4 all hold.
2. **B**, then **B+** (scheme D's priority: never miss a refutation, including one whose
   counterexample may lie in the overlap).
3. **A** (status ≠ refuted form).
4. **D**, or an exception list with a reason per entry.
5. Fewest correct contracts refused among the §5 T rows (the counterexamples the author asked to
   record). Inserted before simplicity because it is the measure the author named; it never overrides
   tiers 1–4.
6. **Simplicity**: lines of the rule's definition, and whether it is expressible over the product's
   `Claim` as it is (W1 yes; W2, W2o need the contract on the claim).

Predicted outcome: W0 and W5 stop at tier 3, W2 at tier 2 (B+); W1 and W2o reach tier 5, where W2o
refuses fewer correct contracts (N-REFO only, against W1's KREF3, KCONV, N-REFO). **Predicted
recommendation: W2o, with W1 as the product-expressible first step.** The recommendation is research
input for the author; it changes nothing.

## 8. Files

All new; nothing existing is edited.

| file | content |
|---|---|
| `EvidenceContracts/Weakest/Rules.lean` | W0 (as `AdmitD`), W1, W2, W2o, W3, W5; the mutants of §6 |
| `EvidenceContracts/Weakest/Fixtures.lean` | E6, E7, Q7D (transcribed, sources cited), N-ENV, N-NAR, N-REFN, N-REFO, N-LBL, with their truth theorems |
| `EvidenceContracts/Weakest/Props.lean` | A, B, B+, C, D, E per rule, `W3_iff_W1`, `Wk_restored_eq_W0`, the counterexamples |
| `EvidenceContracts/Weakest/Table.lean` | every §5 cell and every mutant kill as a theorem |
| `EvidenceContracts/Weakest/All.lean` | root of the four |
| `weakest/check.sh` | the checks below |
| `weakest/Axioms.lean` | `#print axioms` for every theorem of `Weakest/`, by name |
| `weakest/README.md` | results, written after the run |

`weakest/check.sh`, modelled on `p1a-check.sh`: no `native_decide`, `bv_decide`, declared `axiom`, or
the keyword of an unfinished proof in the new files (the script assembles that word at run time, so
no new file spells it); the product unchanged against `fee578ce`; every parent file (`check.sh`,
`p1a-check.sh`, `Axioms.lean`, `P1Axioms.lean`, `NegAxiom.lean`, `EvidenceContracts/*.lean`,
`EvidenceContracts/P1a/`) unchanged against `1c59aaa2`; `lake build EvidenceContracts.Weakest.All`;
`check-axioms.py` accepts exactly the number of theorems declared in `Weakest/`, and the list in
`weakest/Axioms.lean` equals the declared list. **Negative control**: the script writes, into a
`mktemp -d` directory removed by a `trap`, a file that imports `EvidenceContracts.Weakest.All` and
states `forged_weakest : W2o (toDs [krefE, krefR]) krefReq .tested` closed by the assembled keyword;
it requires the exact line `'forged_weakest' depends on axioms: [... sorryAx ...]` (pattern as in
`p2/check.sh`, the axiom name likewise assembled) and requires `check-axioms.py` to reject it.
`check.sh` and `p1a-check.sh` are not edited and must still pass; the parent's theorem-list check
reads `EvidenceContracts/*.lean` only, and its keyword grep is satisfied by construction.

Heavy jobs follow the theme's rules (one lock, the thread and arena limits). A `maxHeartbeats` option,
if needed, is recorded per theorem as a deviation.

## 9. Limits registered in advance

- Admission at `tested` is evidence-relative: C1 is the only truth guarantee, and it is for `proven`.
- E6's ask rests on a measurement of the previous study, not on a proof.
- W2/W2o's verdict on KCONV relies on the convention function, not its label; under false labels see
  N-LBL and record integrity (out of scope).
- The candidates are compared on D's ids only; under scheme C's free ids B fails for every rule
  (KREF-C), which this study does not re-test.
