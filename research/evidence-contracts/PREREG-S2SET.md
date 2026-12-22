# Pre-registration S2SET: S2's error evidence when the target's meaning is a set

Status: pre-registered, nothing built or run. Written against branch `research/evidence-contracts`
at 42f82929 (study) and the product pinned at fee578ce. Research only; the product and every
existing file of this study stay unchanged.

Labels: [proof] Lean theorem, [exh] exhaustive over a stated finite set by the kernel, [eval]
`#guard`/`decide` on a stated instance, [code] code reading, [hyp] design hypothesis.

## 0. What the question rests on [code]

- **S2 today** (`EvidenceContracts/ValuedS2.lean`, README-P0 §5). `Handle.run : I.ρ → I.σ` is a
  function. `EContract.Holds` says `errorDef = .model` and, on the range, `accuracy.Holds (m (readIn x))
  (readOut (run x))`. Only proof-kind evidence carries `sound`. `metricOf`: proof → `maxErrorProven'`,
  exhaustive run → `maxErrorObserved`, sampled run / estimate → `maxErrorEstimated`. `usable` has four
  rows: equal error definition, equal parameters, use range inside evidence range, `envSub e.env u.env`.
  `ForAsk.proven_sound` gives the bound on every input of the need.
- **P2** (README-P2). `SPlan.check` = `selectFor a q c`, then `provenOk` at a proven request, then
  `emit`. `q`'s hard bounds hold only at the level of the metric each names (a bound on
  `maxErrorObserved` rests on a run, `sT1`). G1 comes only from a proven value
  (`SPlan.check_meets_of_proven`).
- **Product.** `Accuracy` is `exact | within t` with `t : Nat`, absolute; `Realizes` is about a
  function `impl` and includes input coverage (`∀ a, domain a → ∃ x, readIn x = a`), not output
  non-emptiness (`std/Evident/Computation/Realization.lean`).
- **WGSL target** (`Evidentc/Target/Wgsl.lean`, `Evidentc/Target/Binary32.lean`). The semantics is
  stated for every `Binary32Ops` instance; the docstring lists what WGSL allows beyond any single
  instance: `+ - *` and conversion from `u32` may round up or down, different instances of one
  operation may choose differently; division is 2.5 ULP for `|y|` in `[2^-126, 2^126]`, undefined
  outside; a NaN result is any NaN; subnormals may flush; the sign of zero may be ignored;
  reassociation and fusion are allowed. `Evidentc/Assumed/Target.lean`'s `FnDef.Results` is a
  relation (each call returns any result the contract permits). So the target's meaning is a set of
  allowed results per input; a run of one environment realises one member of it.

## 1. Questions

- **Q1.** A proven bound over a set-valued target: must it hold for every allowed result, and does
  S2's tie chain carry that to the ask (`ForAsk.proven_sound` over the relation)?
- **Q2.** An observed maximum from one run on one environment: is it kept a fact about that
  environment's chosen results, unusable as a bound over the relation and for another environment?
- **Q3.** Is an estimate kept neither a proven nor an observed bound?
- **Q4.** For a deterministic target (the relation is the graph of a function), does the new form
  reduce to today's S2 exactly, with no existing theorem weakened?
- **Q5.** Does S2's error definition separate a semantic-value distance from a step / ULP distance,
  and does the 2.5 ULP division bound transfer to a value bound only under a stated range?

## 2. Hypotheses, predictions, refutation conditions

| id | hypothesis | prediction | refuted if |
|---|---|---|---|
| H1 | ∀ over the relation, plus output non-emptiness, keeps S2-2 sound | `RForAsk.proven_sound` proved; the ∃ mutant admits an unsound 0 | the ∀ form cannot be proved through the six ties, or the ∃ mutant is not killed by a fixture |
| H1v | without a non-empty-results row the ∀ is vacuous | an empty relation makes `exact` "hold"; the row refuses it | the empty fixture is admitted with the row present |
| H2 | a run is a fact about its pick only | `RunFact` holds and `RContract.Holds` fails on the same fixture; no path yields `maxErrorProven'` from a run | some function builds proof-kind evidence from a run record, or a run value reaches `maxErrorProven'` |
| H2e | today's env row (`envSub`, an assumption subset) is the wrong row for a run environment on a relational target | under today's `usable`, an env:a observation serves a use allowing `[env:a, env:b]`; the new row refuses it | today's `usable` already refuses it (then H2e is withdrawn and recorded) |
| H3 | an estimate is neither | `metricOf .estimate = maxErrorEstimated`, ≠ both others; the mutant is killed | some estimate value satisfies a bound on `maxErrorProven'` or `maxErrorObserved` |
| H4 | the new form is a conservative extension | `ofFun` lifts give equal `Holds`, `served`, `values`, `candidate`, `profile`, `selectFor`; every existing theorem keeps its statement and the existing `check.sh` count (197) | any lift equation fails for some `Valued2`/`Use`, or an existing file has to change |
| H5 | S2 tags distance kinds but gives meaning only to `.model` (absolute, true value) | ULP-defined proof evidence is unbuildable and unserved for a model use; a toy ULP→absolute transfer holds under a range and fails without it | a ULP contract is buildable as proof evidence, or the transfer holds without a range bound |

Pre-registered decision: H4 is the gate. If the reduction needs any weakening (e.g. the env row of
H2e changes a deterministic case), the new form is rejected as stated and the needed change is
recorded, not patched in place.

## 3. Design to build (research, new subdirectory)

Namespace `EvidenceContracts.S2Set`. All definitions are new; nothing existing is redefined.

- `RHandle I`: `subject`, `allowed : I.ρ → I.σ → Prop`, `det : Option (I.ρ → I.σ)` with
  `det_spec : ∀ f, det = some f → ∀ x y, allowed x y ↔ y = f x`. A relational target has `det = none`.
- `RHandle.ofFun (h : Handle I)`: `allowed x y := y = h.run x`, `det := some h.run`.
- `RContract`: `EContract` with `RHandle`; `RContract.Holds`: `errorDef = .model ∧ ∀ x, Within range
  (conv.args x) → ∀ y, allowed x y → accuracy.Holds (m (readIn x)) (readOut y)`.
- `RContract.Nonempty`: `∀ x, Within range (conv.args x) → ∃ y, allowed x y` (the row H1v needs).
- `REvid`: `Evid`'s invariants, with `sound : kind = .proof → Holds ∧ Nonempty`, and for a run kind
  `runEnv : String`, `pick : I.ρ → I.σ`, `pick_allowed` on the range. `RunFact e`: the recorded
  accuracy holds of `pick` on the range (the record's truth stays a hypothesis, as K8f).
- `RUse`: `Use` plus `deployEnv : Option String`. `usableR` = `usable` rows plus: a run value is served
  iff `det ≠ none` (today's behaviour) or `runEnv = deployEnv`. Proof values ignore `deployEnv`.
- `RValued`, `RSelAsk` (with `deployEnv`), `RForAsk`, `selectForR`, as `Valued2`/`SelAsk`/`ForAsk`/
  `selectFor`, over `usableR`; `metricOf` and `valueFor` reused unchanged.
- Lifts: `Valued2.toR`, `Use.toR` (`deployEnv := none`), `SelAsk.toR`, `ForAsk.toR`.

## 4. Lean properties to state (named)

Soundness over the relation (Q1) [proof]:
- `RContract.holds_all`: `Holds → Within → allowed x y → accuracy.Holds …` (unfolding, used below).
- `RValued.tie`, `RForAsk.tie`: S2-1 over `usableR`.
- `RValued.proven_sound`, `RForAsk.proven_sound`: a `(maxErrorProven', n)` value gives `within n` for
  every input of the need and every allowed result.
- `RForAsk.nonempty`: a proven value implies every input of the need has an allowed result.

Observed and estimated (Q2, Q3) [proof]:
- `run_metric_ne_proven`: `metricOf k = maxErrorProven' → k = .proof` (restates `kind_of_metric` over
  `REvid`).
- `runFact_not_holds`: on `bothRel`, `RunFact` of the floor pick with `.exact` holds and
  `(cBoth .exact).Holds` fails.
- `served_run_env`: on a relational handle, a served run value has `runEnv = deployEnv`.
- `estimate_neither`: an estimate's value is under `maxErrorEstimated` and is never a value under
  `maxErrorProven'` or `maxErrorObserved` of the candidate.

Reduction (Q4) [proof]:
- `ofFun_holds_iff`: `(c.toR).Holds ↔ c.Holds` (non-emptiness is automatic for a function:
  `ofFun_nonempty`).
- `ofFun_usable`, `ofFun_served`, `ofFun_values`, `ofFun_candidate`, `ofFun_profile`,
  `ofFun_selectFor`: equalities against today's definitions, for every `Valued2`, `Use`, `SelAsk`.
- `ofFun_proven_sound`: `ForAsk.proven_sound` recovered as an instance of `RForAsk.proven_sound`
  (checks that nothing is lost in the direction new → old).
- `ofFun_E6`, `ofFun_K8_ask`, `ofFun_KENV`: the lifted fixtures give today's `E6_values`,
  `K8_ask` and `KENV_S2` results [eval by `decide +kernel`].

Error definition (Q5):
- `ulpDef_not_holds` [proof]: an `EContract` whose `errorDef` has `distance := .ulp _` has no `Holds`,
  so no proof-kind evidence for it (read of `EContract.Holds`).
- `ulpDef_not_served` [proof]: such evidence is not served to a `.model` use.
- `ulp_to_abs_on_range` [exh]: on the toy format of `RealizationEvidence/Accuracy.lean`, within `k`
  ULP of the true value on a range whose largest spacing is `s` implies absolute within `k·s`.
- `ulp_to_abs_needs_range` [exh]: for each absolute `t` in a stated finite set, some input of the
  full toy format is within `k` ULP and not within `t`.
- The existing `steps_not_ulp` is cited, not re-proved: steps and ULP are different contracts.

## 5. Negative controls (each a theorem)

| id | control | expected |
|---|---|---|
| N1 | `downRun`: env:a run of `bothRel` picking floor, recorded exact (observed 0), asked under `bound maxErrorProven' 0` | `selectForR` excludes it as `missing maxErrorProven'` |
| N2 | the same record asked under `bound maxErrorObserved 0` with `deployEnv := some "env:b"` | value list empty; excluded as `missing maxErrorObserved` |
| N2s | the same record under today's `usable` with `env := ["env:a", "env:b"]` (H2e) | served (recorded as a finding of today's row) |
| N3 | `emptyRel` (no allowed result) with proof-kind exact evidence | unbuildable: `¬ (cEmpty .exact).Nonempty` |
| N4 | `bothRel` with proof-kind exact evidence | unbuildable: `¬ (cBoth .exact).Holds`; `within 1` is buildable |
| N5 | estimate of tolerance 0 under `bound maxErrorObserved 0` and `bound maxErrorProven' 0` | excluded under both |
| N6 | function target: `fixedV2.toR`, `directV2.toR`, `envV2.toR` | old and new agree (`ofFun_E6`, `ofFun_K8_ask`, `ofFun_KENV`) |
| N7 | ULP-defined proof evidence for `fixedImpl` under a `.model` use | not served; unbuildable as proof |

## 6. Mutants each property must kill

| mutant | change | killed by |
|---|---|---|
| M1 `HoldsSome` | `∀ y, allowed x y →` replaced by `∃ y, allowed x y ∧` | N4: exact evidence buildable, admitted at `maxErrorProven' 0`, while the ceil result has error 1 (`M1_unsound`) |
| M2 `noNonempty` | `sound` drops `Nonempty` | N3: exact evidence on `emptyRel` admitted at 0 (`M2_vacuous`) |
| M3 `runAsProof` | `metricOfM .exhaustiveRun = maxErrorProven'` | N1 admitted at 0; `RForAsk.proven_sound` fails on the ceil result (`M3_unsound`) |
| M4 `envSubRow` | run row is today's `envSub` instead of equality | N2s shape under `usableR`: env:a value served to an env:b deployment (`M4_crossEnv`) |
| M5 `envAlways` | run row requires `runEnv = deployEnv` even when `det ≠ none` | `ofFun_values` fails on `envV2.toR` (`M5_not_conservative`) |
| M6 `estAsObserved` | `metricOfM .estimate = maxErrorObserved` | N5 admitted under `maxErrorObserved 0` (`M6_estimate`) |
| M7 `edAny` | `usableR` drops the error-definition row | N7 served (`M7_ulp_served`) |
| M8 `rangeFree` | `ulp_to_abs` stated without the spacing hypothesis | `ulp_to_abs_needs_range` refutes it [exh] |

Each mutant is a definition beside the real one plus one theorem showing the control flips, as in
`K8_under_mutant`. A mutant that no control flips is reported as a gap, not removed.

## 7. What counts as vacuous

- A ∀ over the relation on an input with no allowed result (guarded by `Nonempty`, M2).
- A proven value whose range admits no input of the need (reused tie `intervalsSub`; a fixture with an
  empty need is not counted as evidence of H1).
- A `selectForR` result `[]` under a `q` with no hard bound (README-P2 §1.3: no values to tie); such
  fixtures are not counted for H1–H3.
- A `RunFact` whose pick is not in the relation on the range (`pick_allowed` is a field).
- A lift equation proved only on fixtures: H4 needs the universal `ofFun_*` theorems; the fixtures
  (N6) are a second, concrete check, not the evidence.
- A mutant theorem whose statement does not mention the real definition's result alongside.

## 8. Fixtures

- `bothRel : RHandle W`: on each word, `allowed x y` iff `readOut y = 7·x/10` or `= ⌈7·x/10⌉` (round
  either way), `det := none`. Range `[0, 65535]`, parameters `["x"]`, `.model`.
- `cBoth acc`: its contract; `bothProof1`: proof-kind `within 1`.
- `downRun` (env:a, pick `scale` floor, recorded exact) and `upRun` (env:b, pick ceil, recorded
  `within 1`). The records' truth over 65536 inputs is not run; it is a hypothesis as for K8f.
- `emptyRel`: `allowed := fun _ _ => False`.
- `bothEst`: estimate of tolerance 0.
- Function lifts of existing fixtures: `fixedV2`, `directV2`, `envV2`, `askFull`, `askDirect`
  (imported, not copied).
- Toy-format points for Q5 from `RealizationEvidence/Accuracy.lean` (imported).

## 9. Files to be added

New subdirectory `research/evidence-contracts/s2set/`, a Lake package requiring `..` by path, as `p2/`:

- `lakefile.toml`, `lean-toolchain` (equal to the parent's), `lake-manifest.json` (tool-generated).
- `S2Set.lean`; `S2Set/Core.lean` (§3), `S2Set/Sound.lean` (Q1–Q3), `S2Set/Reduce.lean` (Q4),
  `S2Set/ErrorDef.lean` (Q5), `S2Set/Controls.lean` (§5, §6).
- `Axioms.lean`: `#print axioms` for every theorem; list equality with the declared theorems as in
  the parent `check.sh`.
- `check.sh`: no `native_decide`/`bv_decide`/`sorry`/`axiom` in `s2set/`; product unchanged against
  fee578ce; the parent's files unchanged against 42f82929; build; axiom check with its own count;
  the axiom negative control.

Constraint found while planning [code]: the parent `check.sh` greps the whole study directory for
`sorry` and exempts only `./NegAxiom.lean` and `./p2/NegAxiom.lean`. A committed
`s2set/NegAxiom.lean` would break the parent check, which this study must not edit. So the negative
control is written by `s2set/check.sh` into a temporary file outside the tree at run time, checked,
and deleted. The parent `check.sh` is then run once, unchanged, and must still pass with its count
197 [eval]; that is part of H4.

No existing file of the study and no product file is changed; no dependency is added.

## 10. Not studied

- Whether the research relation equals the product's WGSL meaning: the product states it for every
  `Binary32Ops` instance and per-call in `FnDef.Results`; per-operation choice within one instance,
  reassociation and fusion are not modelled here. The link is [hyp].
- Binary32 itself: no float fixture. The 2.5 ULP division bound is stated as [hyp] only: a value
  bound needs both the divisor condition `|y| ∈ [2^-126, 2^126]` and a range on the quotient that
  bounds its ULP; neither is proved here. Q5's transfer is studied on the toy format only [exh].
- NaN, infinities, flushing, signed zero: the fixtures are over `Nat` words; `.model` has
  `.finiteOnly` specials.
- Sampled runs (their maximum is a lower bound; unchanged from S2).
- The truth of run records (K8f, K9b stay limits), and runs over 65536 inputs.
- P2 routes (`SPlan`) over `RForAsk`, G1–G4 for a relational target: `SPlan` is untouched, and a
  lift of it is a follow-up.
- Changing the product's `Selection.Candidate` (it still records no use, `S3_probe_raw`), or the
  product's `Quality.Metric` (an environment-indexed metric name is not introduced).

## 11. What would be reported

Per hypothesis: proved / refuted / not built, with the theorem names, the mutant table filled with
"killed by" results, the axiom list, the parent check's result unchanged, and each claim labelled.
"Structure checked", "compiled" and "executed" are kept apart.
