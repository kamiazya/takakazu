# Evidence contracts, P1: status, method and scope as axes (results, draft)

This draft covers **P1-a** only, the comparison of S with N. P1-b, the comparison of B with C′, is reported
separately (`README-P1B.md`).

- Pre-registration: `PREREG-P1.md` (P1-a: §1–§7, §13), amended by `PREREG-P1-AMEND.md` (§1–§8, §11–§14).
- Base: P0 (`README-P0.md`) on product `main` `fee578ce`.
- Labels: as in P0: **[proof]**, **[exh]**, **[meas]**, **[code]**, **[hyp]**.
- Product change: none.
- P0 change: no P0 module and not P0's `Axioms.lean`. P0's `check.sh` and P2's `p2/check.sh` were each changed
  once, so that each study's check reads only its own files (D15).

## Results in short

- **HA1 is refuted as registered, on two clauses: Q7 and KSR.**
  - Q7 is false for S (`Q7_S_false`), and HA1 lists Q7.
  - S admits KSR (`KSR_S_N`), a control that amendment §6 predicts refused, and HA1 refutes on any such
    admission.
  - Both outcomes follow from S's per-tag ids. Both predictions were inconsistent with the same registration:
    Q7's with Q7′ (D16), KSR's with Q7 and CX2 (§3). Neither outcome admits a false contract.
- **S separates the axes on everything else built.**
  - Never proven without a proof (Q1) [proof].
  - Status computed, never written (Q13) [proof].
  - A counterexample crosses methods (Q6, as a theorem over all inputs) [proof].
  - The proof path is P0's `Admit` (Q11b, an iff, under the added hypothesis `userEnvOk`, D18) [proof].
  - The product's complete check, against the issued inventory, is monotone under deletion (Q10 as built, D17)
    [proof].
  - Runs name an environment, syntactically only: `env:unknown` passes (Q9) [proof].
  - A derived claim keeps its method (Q8, over all inputs) [proof]. The 12-line typed join only forces the
    conclusion's method to equal its premises'; it carries no derivation content.
  - P0's controls K1–K7 (with K5a, K5b, K6b), KREF, KREF2 and KSUP are refused under every run method [proof].
  - Every built mutant flips on its fixture [proof].
- **N's costs are as predicted, with one inconsistency in the pre-registration.**
  - The status is the issuer's: a counterexample run written `tested` is admitted (CX11) [proof].
  - Proof and sampled records of one contract defeat each other (CX2) [proof].
  - The guard is redundant: Q1 holds for N with or without it [proof].
  - **CX12 depends on which registered `AdmitN` is read.** Both are built (`CX12_both`). See §2 and D12.
- **The registered limits hold.**
  - Q7′ is false for S and for N (CX9) [proof].
  - A counterexample of `within 2` refuses a true `within 65536` contract (CX10, over-refusal) [proof].
- **One judgement.**
  - Both designs call only the product's `Requirement.serves` and `adopts`.
  - The registered Q12 grep is blind to a `≤` comparison, including the one in its own mutant (§5). Q12 therefore
    rests on reading `AdmitR` and `AdmitNG` [code], not on the grep.
  - The mutant that compares statuses directly admits KREF, which S refuses [proof].
- **S8:** the research claim from P0's `evidOfRealization` has the product claim's status, subject and domain;
  only the id differs [proof].

## Files

| file | content |
|---|---|
| `EvidenceContracts/P1a/Method.lean` | `Method`, `Tag`, `Tag.le`, `Outcome`, `Method.status`, `ParamAsk`, `MethodAsk.closed` with `closed_mono`, the reserved tokens, `rangeToken`, `userEnvOk` |
| `EvidenceContracts/P1a/S.lean` | design S: `idOf`, `MEvid`, `MRec` and `Variant` (the data and the definitions a mutant changes), `fanOut`, `claimsOfM`, `askEnvR`/`reqR`, `AdmitR`/`AdmitM`; Q1, Q6, Q9, Q10, Q11a, Q11b, Q13 as theorems over all inputs; `AdmitM.admit` |
| `EvidenceContracts/P1a/N.lean` | design N, rebuilt: `NEvid`, `compileNG`/`compileN`, `AdmitNG`/`AdmitN`; Q1 for N with and without the guard; CX1 unbuildable |
| `EvidenceContracts/P1a/Fixtures.lean` | builders `mE`, `nE`, `rawR`; the scale records; RE's `e2a_kernel_points` data as a kernel enumeration |
| `EvidenceContracts/P1a/Controls.lean` | Q2–Q7, Q7′, Q11b, CX2, CX9–CX12 and P0's controls K1, K3, K4, K7, KREF2, R3 on fixtures, for S and N |
| `EvidenceContracts/P1a/Mutants.lean` | MQ1a, MQ1b, MQ2–MQ7 (with `MQ7_premise`), MQ9–MQ13, CX3, CX4, CX6, CX7 |
| `EvidenceContracts/P1a/More.lean` | Q7 over all inputs (false for S); Q8 with `Join`, CX5 = MQ8, Q8 for N; S8; `AdmitNC`, `AdmitN0` and CX12 under both forms, MQ3 for N; the run methods `RunM` with generic S and N records; P0's K and R cases under every run method |
| `EvidenceContracts/P1a/All.lean` | the root of P1-a |
| `P1Axioms.lean` | `#print axioms` for each of the 147 theorems of P1-a |
| `p1a-check.sh` | P1-a's checks (§5), modelled on P0's `check.sh` |

Build and check, from this directory: `bash p1a-check.sh`.

## 1. How the designs are built [code]

- **Admission is defined once, on data.**
  - `MRec` is the plain data of a record: contract, kind, claim, method and outcome.
  - `AdmitR v` is the judgement under a `Variant` `v`.
  - `AdmitM es = AdmitR .real (es.map MEvid.toRec)`.
- **Mutants come in two kinds.**
  - A mutant of a definition is a `Variant`: closure, tag map, exact-range map, range tokens, fan-out.
  - A mutant of an invariant is an `MRec` that no `MEvid` has. Each such mutant comes with its `_unbuildable`
    theorem.
- **The compiled requirement.** `reqR` is the user's contract with `askEnvR` as its environment. The tokens are
  added only after `closed` has accepted the witness's method.
- **The witness.** Both product calls read the witness's claim against `claimsOfR` (the claims and the fan-out),
  under the compiled requirement.
- **N** is P0's `Admit` fields on `compileNG`, with `a.closed`, as amended. The guard is a Boolean, so MQ1-N is
  `AdmitNG false`. `AdmitNC` makes the method test a parameter: `AdmitNC MethodAsk.closed` is `AdmitN`
  (`AdmitNC_closed`), and `AdmitN0` (no method test) is P1 §3's form. Under the amended form, N's method test is a
  Boolean beside P0's `Admit`, so P1 §3's "N is P0's `Admit` itself; no combinator is added" holds only for
  `AdmitN0` (`AdmitNG.admit` drops the test).
- **The run methods.** `RunM` lists the four run methods. `rS` and `rN` build a record of any of them from a
  contract, with every invariant proved generically, so one theorem covers all four methods.

## 2. Properties: prediction against outcome

| # | statement as built | S | N | mutant | vacuity rule | result |
|---|---|---|---|---|---|---|
| Q1 | `Q1_S`, `Q1_N` (any guard) | holds [proof] | holds, guard unused [proof] | MQ1a: admitted, tag ≠ proof; MQ1b: admitted, `¬ Holds` [proof] | safety; MQ1b counts | non-vacuous; MQ1-N redundant, as amended |
| Q2 | `Q2_S`, `Q2_N` (KSAMP data) | holds | holds (refused by `a.closed`, not by the product's names as P1 §4 described) | MQ2 admits (S, N) | safety | non-vacuous |
| Q3 | `Q3_S`, `Q3_N` (R1 data) | holds | holds | MQ3 refuses (S); for N see CX12 below (`MQ3_N_both`) | admission | non-vacuous for S; for N depends on the `AdmitN` form |
| Q4 | `Q4_S`, `Q4_N`, with the same-range controls | holds | holds | MQ4 = CX4 admits; also killed at the `Serves` level (`MQ4_serves`) | safety | non-vacuous |
| Q5 | `Q5_S`, `Q5_N` | holds | holds | MQ5 refuses (S) | admission | non-vacuous for S; MQ5 for N not built |
| Q6 | `Q6_S` over all inputs; `Q6_S_kref` for every level and ask; `Q6_N_kref` | holds | holds on one fixture | MQ6 = CX3 admits | safety | non-vacuous |
| Q7 | `Q7_S` (one fixture); **`Q7_S_false`** (the statement over all inputs); `Q7_N_fails` | **false** over all inputs; holds on the other-tag fixture | **fails** at `tested` (CX2 shape) | MQ7 refuses, and `MQ7_premise` shows the mutant admits the witness alone | safety | predicted "holds" for S: **refuted** (D4, D16) |
| Q7′ | `CX9_S`, `CX9_N` (E7′) | **fails** | **fails** | — | registered limit | as predicted |
| Q8 | `Q8_S` over all inputs, with `Q8_S_fixture`; `Q8_N` on `deriveAbout` | holds | holds on the fixture | MQ8 = CX5 admits; `CX5_unbuildable` | safety | non-vacuous; the join (`Join` and `Q8_S`) is 12 lines without comments (N3's bound is 15) |
| Q9 | `Q9_S`, `Q9_N` (by type) | holds, syntactically | holds, syntactically | MQ9 = CX6: the term exists and is admitted; `MQ9_unbuildable` | not constructible | non-vacuous |
| Q10 | `Q10` over all inputs, in the built form of D17 | holds | not built | MQ10: the consumer's inventory admits the deleted list, the issued one refuses it | safety | non-vacuous for the detection difference; the registered implication is not built (D17) |
| Q11a | `Q11a` | definitional | — | — | not counted | — |
| Q11b | `Q11b` (iff, over all inputs, with `userEnvOk r`, D18); `Q11b_e2a`, `Q11b_e2a_admit` | holds | — | MQ11b refuses | admission | non-vacuous |
| Q12 | grep (§5); `MQ12` | holds by reading [code] | holds by reading [code] | MQ12 admits KREF; the registered grep does not see MQ12 | safety | the judgement mutant flips; the grep is not an instrument for it (§5) |
| Q13 | `Q13a`, `Q13b`, `Q13c` over all inputs | holds | **fails** (CX11) | MQ13 admits; `MQ13_unbuildable` | not constructible | non-vacuous; as predicted for N |
| S8 | `S8` | holds | — | — | relation (amendment §7) | as registered |

**Q8 as built.** `Join` is a premise list and a conclusion record whose method equals every premise's method;
the conclusion's id then carries that method's tag, by `id_eq`. It carries no derivation content: nothing
relates the conclusion's contract to the premises', so `Q8_S` is one rewrite of `Join.same`. A join of premises
of different methods cannot be expressed in it. `Q8_S`: a conclusion is never admitted under an ask whose method
test refuses one of its premises. For N, the product's `deriveAbout` carries the premise's `method:sampled` token
into the conclusion (`combineAssumptions_superset`), and the requirement compiled for an exhaustive witness is
then not served; the same derivation from an exhaustive premise is.

**S8 as built.** `s8E` is `evidOfRealization` on the product's `split`, with the research claim under `cidR`.
Against the product's `provenAbout "scale.split.realizes" .rust splitRust 0 4294967295`: equal status
(`proven`), subject and domain, different id. `split.claim` is still `"scale.split.realizes"`, and S's proof
record of the same contract issues exactly the research claim.

Counterexamples:

| # | result |
|---|---|
| CX1 | unbuildable under the rebuilt N: a proof-tag record carries no method token (`NEvid.no_token_of_proof`) [proof], as amended |
| CX2 | exists (`CX2_N`, both orders); S admits the same records (`CX2_S`) [proof] |
| CX3 | = MQ6, on KREF's data (D6) [proof] |
| CX4 | = MQ4: sampled over `[0, 4294967295]`, admitted over `[0, 9]` [proof] |
| CX5 | exists (`CX5`): a conclusion from a sampled premise, named `…/exhaustiveRun` by its deriver, is admitted by the exhaustive-only ask; no `Join` has it (`CX5_unbuildable`) [proof] |
| CX6 | = MQ9, for one environment policy (`[toolCompiled]`); registered "under every environment policy" [proof] |
| CX7 | `CX7`: the inventory over the witness's tag id reports 0 for the sampled id, the issued one does not [proof] |
| CX8 | outside the model, as registered |
| CX9 | exists, for S and for N [proof] |
| CX10 | exists: KREF3's true contract refused (`CX10_S`) [proof] |
| CX11 | exists (`CX11_N`) [proof] |
| CX12 | **depends on the `AdmitN` read** (`CX12_both`): the amended `AdmitN` (with `a.closed`) **refuses** the proof record under the sampled-only ask; P1 §3's form (`AdmitN0`, P0's `Admit` on the compiled requirement alone) **admits** it, as predicted there [proof] |

**MQ3 for N** (`MQ3_N_both`), under the same two readings: under the amended form, MQ3 (exact tag equality)
refuses Q3's fixture, so MQ3 is not vacuous for N; under `AdmitN0` the fixture is admitted with or without the
closure, so MQ3 is vacuous, as P1 predicted from CX12 [proof].

## 3. P0's controls and reuse cases under the methods

The asks are `aR ρ`: the method's tag and anything stronger, with the fixtures' distribution and generator
accepted. The use carries the user's environment `uEnv`. Every row holds for all four run methods (exhaustive,
examples, sampled, property-based) as one theorem, in S and in N.

| case | S | N | theorem | prediction (amendment §6) |
|---|---|---|---|---|
| K1, K2, K3, K4, K7, KREF, KREF2 | refused | refused | `K_S_all`, `K_N_all` | refused: as predicted |
| K5a, K5b, K6, K6b, KSUP (`proven`) | refused | refused | `K5_K6_KSUP_S`, `K5_K6_KSUP_N` | refused: as predicted |
| control: the record for its own contract | admitted | admitted | `K_ctrl` | — |
| KSR (`proven`, proof ask) | **admitted**, through the narrow proof record itself | **admitted**, through the wider proof record only | `KSR_S_N` | refused: **not as predicted** |
| R2 (within 1 gives within 4) | admitted | admitted | `R2_all` | exhaustive: as predicted; sampled, examples: registered "not applicable", admitted here; property-based: not registered |
| R3, exhaustive | admitted | admitted | `R3_exh`, also `R3_S_exh` | as predicted |
| R3, examples, sampled, property-based | refused | refused | `R3_exact_range` | refused (Q4): as predicted |
| R3, proof tag at `proven` | admitted | — | `R3_S_proof` | as predicted |
| R4 for a run | not expressible: a run's environment is never empty | (same invariant, `Q9_N`) | `R4_run` | as predicted |
| R5, tiers 1 (proof, `proven`) and 2 (the run, `tested`) | admitted | admitted | `R5_S`, `R5_N` | as predicted |
| R5, tier 3 (reaches the counterexample) | refused | refused | `R5_S`, `R5_N` | as predicted |

- **KSR.** P0's own `KSR` shows `Admit` holding through the wider record `ksrF`, and the witness-level check
  refusing `ksrE`. In S the run record has its own id, so it does not defeat the narrow proof record, which is then
  admitted directly: S departs from P0 under both of P0's readings, and that is a real prediction miss. It is not
  unsafe, since the witness is a true proof (`split_holds`). It follows from the per-tag id, the same mechanism as
  Q7 and `CX2_S`, so the §6 prediction was inconsistent with the registration's own Q7 and CX2 predictions. In N
  the run shares the id and carries tokens the guarded `proven` requirement does not allow, so it defeats the
  narrow record (F1); the wider record admits.
- **R2 under sampled and examples.** S and N admit it structurally: the accuracy implication is in `Serves`.
  Whether a sampled or examples record can state an observed maximum is outside the model, which is why the
  amendment marks it "not applicable".
- **R1 and R6** have proof-kind evidence only. Under the proof tag they follow from `Q11b` with P0's `R1_C` and
  `R6_C`; they are not stated as theorems of their own. R1's data is Q3's fixture.
- **KSUP** is run at `proven` only. At `tested`, a false tested record is admitted in P0 as well: that is the
  record's integrity (CX8), not KSUP.

**Refutation conditions.**

- **HA1: refuted as registered, on Q7 and KSR.** Q7 is false for S (clause 1). S admits KSR, a §6 control
  predicted refused (clause 3). Q7's counterexample lies in the class that Q7′ registers as a limit, and HA1
  excludes Q7′; that is the inconsistency of D16, and it does not change the letter-level verdict. Everything else
  HA1 lists holds as built: Q1, Q4, Q6 (narrowed), Q9, Q11b and Q13 over all inputs; their counting mutants flip;
  no other §6 control is admitted under any method; no R case predicted admitted is refused (R4 for runs is not
  expressible, as registered).
- **HA2 (N's costs, as restated in amendment §2):** not refuted. Q1 holds for N (`Q1_N`); CX2 and CX11 exist;
  Q7′ fails for N (`CX9_N`); the guard's mutant does not falsify Q1 for N (`Q1_N` holds for any guard). CX1 is
  unbuildable under the rebuilt N, as amended. CX12 is reported under both forms (D12).
- **HA3 (one judgement):** not refuted [code]. No level decision lies outside `adopts`. The amended N's method test
  is a Boolean beside P0's `Admit`, not a level decision (§1). The grep is not evidence either way (§5).
- **HA4 (no product change):** not refuted. No product file and no P0 module was edited. Two check scripts were
  (D15).

## 4. The task's requirements, and the limits of S

| requirement | how S meets it | where |
|---|---|---|
| the product's `Status` is unchanged; no new status kind | `Method` is a separate type; the status is computed from method and outcome | `Method` (Method.lean); C1 against `fee578ce` |
| status, method and scope are separate axes | as types: `MEvid.method` and `outcome` beside P0's `Evid`, the scope in `EContract`. Range exactness and parameters still travel as `range:` and `param:` strings in `env`, and the tag is in the id string | S.lean |
| a user can require both a level and a method | `AdmitM es r lv a`: `lv` is the level, `a : MethodAsk` the method (tag, closure, parameters) | `Q2_S`, `Q3_S`, `Q5_S`, `Q8_S` |
| a run is never proven | `Method.status` gives `tested` to every run, and `proven` only to a proof tag | `Q1_S`, `Q13a`, `Q13b`, `Method.status`, MQ1a, MQ1b |
| exhaustive and proven are separated | a compiled enumeration (`exhaustiveRun`) is `tested` over its range and narrows soundly; a kernel enumeration (`kernelEnumeration`) is `proven`, and only over its own range | `Q5_S`, `R3_exh`, `Q11b_e2a` |
| structural requirements over the order of `Status` | the method test is a Boolean beside the product's level decision; nothing extends the order of `Status` | `AdmitR` (S.lean) |

**Limits of S** [proof unless marked]:

1. A record of the same method from another environment, or with other parameters, defeats an admitted witness
   (Q7′/CX9, and `Q7_S_false`).
2. A counterexample found in one environment blocks every environment. `Q6_S` has no environment hypothesis, as
   P1 §2 predicted and promised to report. It over-refuses for a fault of the environment, and it is safe for a
   fault of the model.
3. `run_env` is syntactic (amendment N2): `env:unknown` satisfies it [code].
4. A selection (`Valued2`) cannot require a method; it reads `Kind` only (amendment N5) [code].
5. `MethodAsk.accept : Tag → Bool` cannot tell a theorem from a kernel enumeration: both have the tag `proof`
   [code].

## 5. Checks run

Run in sequence under the shared heavy-job lock, 2026-12-22, finishing at 11:43Z. Each exited 0: `bash
p1a-check.sh`, then `bash check.sh` (P0), then `bash p2/check.sh` (P2) [meas].

| check (`p1a-check.sh`) | result |
|---|---|
| `native_decide`, `bv_decide`, `sorry`, `axiom` in `EvidenceContracts/P1a/*.lean` and `P1Axioms.lean` | none [meas] |
| product against `fee578ce` | unchanged [meas] |
| `lake build EvidenceContracts.P1a.All` | 109 jobs, success [meas] |
| `P1Axioms.lean` with `check-axioms.py check --count 147` | 147 reports accepted: `propext`, `Classical.choice`, `Quot.sound` only [meas] |
| `P1Axioms.lean` list against the theorems declared in `EvidenceContracts/P1a/*.lean` | equal, 147 [meas] |
| control H (P0's `NegAxiom.lean`, unchanged) | `sorryAx` reported, `check-axioms.py` rejects it [meas] |
| Q12's registered grep on `EvidenceContracts/P1a/*.lean` (D10) | 7 hits: `MEvid.status_eq`, and the statements of `status_of_eServesC`, `Q13a`, `Q13b`, `MEvid.fanOut_refuted`, `Q8_N`, `S8` [meas] |

**Q12's grep is blind to its own mutant** [meas]. The registered pattern
`Status\.ble|\.ble |\.status *(==|=|≤|<|!=)` matches a status on the left of a comparison only. It misses
`MQ12`'s `lv.toStatus ≤ e.claim.status` (`Mutants.lean`), and also `Status.tested ≤ c.status` in `S.lean`. A post
hoc pattern, `toStatus|≤ *[[:alnum:]_.]*\.status`, hits exactly three lines:

- `MQ12`'s comparison in `Mutants.lean`;
- the statement of `status_of_eServesC_tested` in `S.lean`;
- a `have` inside the proof of `Q13c` in `S.lean`.

Neither pattern hits a definition of S or N. That Q12 holds rests on reading `AdmitR` and `AdmitNG` [code]. The
post hoc grep is an added check; it is not the registered instrument.

**P0's and P2's checks.** Both passed in the sequence above, after the changes of D15. P0's `check.sh` reported
C2 (10 copies equal), C1, the build (107 jobs), 197 axiom reports, the theorem list and control H. P2's ended
"P2 check: all passed".

## 6. Deviations

- **D1. `AdmitM → Admit` names the compiled requirement.**
  - The theorem is `AdmitM.admit : AdmitM es r lv a → ∃ e ∈ es, a.closed e.method ∧ Admit … (reqR … e r a) lv`.
  - P1 §2 wrote `Admit … r lv`. Under amendment §12.1, `Serves` is against `r'`, whose environment adds the
    witness's tokens, so `Admit … r` does not follow.
- **D2. Q13 is stated more strongly.**
  - Q13a drops the registered `isRun` hypothesis: a proof tag cannot have a counterexample (`proof_pass`).
  - Q13c is stated per record: a counterexample's claim serves no `tested` ask over any claim list.
- **D3. Q6 keeps an unused hypothesis.** Its accuracy hypothesis is kept as registered, and the refusal does not
  use it. CX10 is the cost of that.
- **D4. Q7 is false as registered, and the result is reported, not re-scoped.**
  - `Q7_S_false`: `smG`, a sampled pass of the witness's contract with distribution `gauss`, is not refuted, and
    `aSmp` does not accept its method (`ParamAsk.ok` fails). Adding it defeats the witness `smE 0 65535`.
  - It has the witness's tag, so its id, and a `param:` token the ask does not allow: F1. This is Q7′'s shape.
  - On one fixture, a record of another tag is harmless (`Q7_S`). That is a fixture result, not a theorem over
    other-tag records. A general other-tag version is not proved [hyp: it looks provable, because `cidR` is
    length-prefixed]. Restricting Q7 to other tags would be a re-scoping after the result, and is not made.
- **D5. Q11b's fixture is RE's `e2a_kernel_points` data, restated as a contract.**
  - The contract is `cE2a`: `third.mulThird`, `within 1`, `[binadeLo, binadeLo + 255]`.
  - It is proved true from RE's `e2a_subset_realizes`.
- **D6. CX3 uses KREF's data, not the registered numbers.** It uses P0's KREF data: a sampled counterexample at
  93624, beside an exhaustive pass over `[65536, 100000]`. The registered data was 70000 beside
  `[65536, 93623]`. The amendment's Q6 fixture is KREF's data, and MQ6 = CX3.
- **D7. MQ10 deletes a whole record.** A fan-out copy is generated, so a single copy cannot be deleted at the
  record level. MQ10 deletes the whole counterexample record.
- **D8. Measuring device.** `MRec`, `Variant`, `AdmitR` and `AdmitNC` are a measuring device, not part of either
  design.
- **D9. Tokens and strings.**
  - The canonical sort of `rangeToken` is an insertion sort by name. No fixture has more than one variable.
  - `String.startsWith` is decided with `decide +kernel`, because plain `decide` does not reduce it.
- **D10. Path change.** The P1-a files moved from `EvidenceContracts/P1*.lean` to `EvidenceContracts/P1a/`
  (modules `EvidenceContracts.P1a.*`; the namespace stays `EvidenceContracts.P1`; the root `P1.lean` became
  `P1a/All.lean`), so that P0's theorem list and `Axioms.lean` stay P0's alone. Q12's registered grep names
  `EvidenceContracts/P1*.lean`, which now matches no file; it was run on `EvidenceContracts/P1a/*.lean` instead,
  with the same pattern.
- **D11. A tool-rule slip.** One edit to the then `P1Fixtures.lean` (inserting the one-line theorem
  `envA_named`) was made with `sed -i`, against the rule that files change only through the Edit and Write
  tools. The content is the theorem as it now stands in `P1a/Fixtures.lean`. The move of D10 was made with `mv`,
  which writes no content.
- **D12. CX12: the pre-registration states two `AdmitN`s.** P1 §3 defines `AdmitN` as P0's `Admit` on the
  compiled requirement, with no method test. Amendment §4 defines it with `a.closed e.method`, and in the same
  section keeps the prediction that N admits a proof record under a sampled-only ask (CX12), which only the first
  form allows. The study built the amended form as `AdmitN`; both outcomes are reported (`CX12_both`,
  `MQ3_N_both`), and neither is chosen.
- **D13. One heartbeat option.** `KSR_S_N` runs under `set_option maxHeartbeats 800000`: its four methods'
  kernel checks exceed the default budget of one declaration. It changes no definition.
- **D14. Fixtures of the per-method controls.**
  - K5a keeps P0's data (`split`, `exact`, every word) for the runs, so the exact-range methods are also refused
    by the range. The handle refuses in every method (`split_ne_fixed`).
  - An `examples` record is built over a range, as the other run methods are. The amendment (§1, `examples`)
    asks for one record per point; the model does not enforce it.
  - An N run record is written `tested` by its issuer (`rN`).
  - The K cases that differ in a handle or a convention (K5a, K5b, K6, K6b, KSUP's proof record) are refused by
    that inequality, a Prop; the others by the Boolean part of the judgement.
- **D15. Two check scripts changed, in the commit that added P1-a.** The changes were made by the experimenter,
  not by this study's builds.
  - P0's `check.sh`: its `sorry` ban now also exempts `p2/NegAxiom.lean`, P2's committed negative control, which
    contains the word on purpose. Before, `check.sh` failed at that ban independently of P1-a.
  - P2's `p2/check.sh`: C2, which pins the parent package to `369d6829`, now leaves out `EvidenceContracts/P1a/`
    and `P1Axioms.lean`. Without that, C2 fails as soon as P1-a's files are tracked. This narrows a registered
    check of P2, and P2's record notes it (`README-P2.md` §6).
  - After both changes, the three checks pass in sequence (§5).
- **D16. Q7 against Q7′: the amendment predicts both outcomes.** Q7 (P1 §4) is predicted to hold for S, for any
  record that is not refuted and is not accepted by the ask. Q7′ (amendment §5) registers as **false** the case of
  a same-tag record carrying an `env:` or `param:` token the ask does not allow. Such a record also meets Q7's
  hypothesis `¬ a.closed e'.method` when the token is a parameter. So the amended registration predicts "Q7 holds"
  and, for one instance, "Q7 fails". As with D12, both are reported and neither is chosen. The letter-level HA1
  verdict (§3) counts Q7 as false.
- **D17. Q10 is built in another form.** The amendment registers
  `AdmitMComplete inv es r lv a → AdmitMComplete inv es₀ r lv a`, with `inv = issueInventory es₀` and `es` a
  deletion of `es₀`. The built `Q10` states that the product's complete check (`checkAllowingComplete`) against the
  issued inventory, for any profile, passes on `es₀` when it passes on `es`, through `claimsOfM_sublist` and the
  product's `SatisfiedAllowingComplete.of_sublist`. `AdmitMComplete` is defined but no theorem uses it. The
  registered form also needs `AdmitM es₀` from `AdmitM es`, which deletion does not give in general [hyp]; it is
  not built.
- **D18. Q11b has an added hypothesis.** `Q11b` assumes `userEnvOk r = true`. `AdmitR` refuses a user environment
  that names a reserved token (`method:`, `param:`, `range:`) and P0's `Admit` does not, so the iff needs it.
- **D19. The evaluator is not an invariant.** The amendment (§1) says a run must carry a `tool:<evaluator>` name in
  `contract.env`. Neither `MEvid` nor `NEvid` has that invariant. The fixtures carry `toolCompiled`, but nothing
  enforces it, and the `evaluator` string of `exhaustiveRun` is related to nothing.

## 7. Dependencies found (HA4)

- No product file and no P0 module was edited.
- Before D15, P0's `check.sh` failed at its `sorry` ban on `p2/NegAxiom.lean`, independently of P1-a, and P2's
  `p2/check.sh` C2 would have failed once P1-a's files were tracked. Both scripts were changed (D15), and the three
  checks now pass in sequence (§5).
- P1-a has its own check script (`p1a-check.sh`), so neither P0's nor P2's script needs P1-a's theorems.

## 8. Review response

An independent review of the P1-a results asked for the changes below. Each is made here unless marked.

| finding | response |
|---|---|
| B1: the HA1 verdict omits KSR | the verdict is stated in Results and §3: refuted as registered, on Q7 and KSR |
| B2: the README described P0's and P2's check scripts as unedited | D15 records both changes; the header, §5 and §7 now describe the committed tree; `README-P0.md` and `README-P2.md` carry a note on their check |
| S1: Q10 is not the registered statement | recorded as D17; the registered form is not built |
| S2: Q11b's `userEnvOk` hypothesis | recorded as D18 |
| S3: the Q12 grep misses its own mutant | §5 reports it with a post hoc pattern; Q12 rests on reading [code]; the grep result is labelled [meas] |
| S4: D4's other-tag claim is fixture-only | D4 now says "on one fixture"; the general version is not proved |
| S5: Q7 against Q7′ | recorded as D16 |
| S6: the `tool:<evaluator>` requirement | recorded as D19; not added as an invariant |
| S7: no mapping of the task's requirements | §4, with the five limits |
| S8: MQ7 shows only the consequent | `MQ7_premise` proves that under the mutant the witness alone is admitted, and that the added record is not refuted and not accepted [proof] |
| N1: CX6 for one environment policy | noted in the CX table |
| N2: Q2's refusal in N; HA2–HA4 verdicts | Q2's row says it; §3 gives HA2–HA4 |
| N3: `mq1aEvid` unreferenced; no definitions section in `P1Axioms.lean`; MQ10 does not show the Q10 implication failing | not changed; MQ10's limit is part of D17 |
| N4: process wording | removed from D10 |
| N5: the Q12 grep labelled [code] | relabelled [meas] |
| N6: Q9 is syntactic; Q8's join has no derivation content | both said in Results and §2 |
