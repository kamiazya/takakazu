# When evidence applies, given where execution ran: results

Research only. **The product is unchanged**: nothing outside `research/` differs from `fee578ce`,
and L0–L3, the carry rule, `Blind` and `Known L1`/`Known L2` exist only in `location/`.
Registration: `PREREG-LOCATION.md` (commit `5ad2386c`) as amended by `PREREG-LOCATION-AMEND.md`,
including its "Re-review response" section, pinned at commit `b92b3577`. Code: the Lake package
`location/` (library `Location`, namespace `EvidenceContracts.Location`), which requires
`weakest/` by path and through it the parent package, and reuses their modules unchanged.

Labels: **[proof]** a universal theorem of `Location`, checked by Lean with the standard axioms
only; **[eval]** a theorem about named finite fixtures, closed by kernel evaluation
(`decide +kernel`) — checked, but only about those fixtures; **[code]** a property of the code as
written (a definition, a count); **[hyp]** not established here; **[meas]** a measurement. No
claim here is [meas]: nothing was executed on a GPU or a CPU. The "runs" are records whose truth
the toy semantics `exec`, `meaning` and `execT` decide. "Compiled" below means elaborated and
kernel-checked by Lean; no generated code was executed.

## Results in short

- All 32 Q1 cells, 9 Q2 carry cells, 15 Q3 (a) cells and 15 Q3 (b) cells come out as predicted
  (with the amendment's SILENTREQ prediction R for L1–L3) [eval]. Every mutant (13) is killed by its
  control [eval]. Every registered universal theorem is proved, in its registered form or with the truthfulness premises deviation 10 lists [proof].
- **Q1.** L0 (a summary location, today's environment row) is unsound for measured values:
  `L0_unsound_any_summary` holds for **every** summary function `sum : Run → Loc` [proof]. L1, L2
  (proved dependency set) and L3 (proved transfer) are sound (`app1_sound`, `app2_sound`,
  `app3_sound`) [proof], and form a chain L1 ⇒ L2 ⇒ L3, strict on NONDEP and TRANSFER. A proof of
  scope `all` applies everywhere under every rule (P-ALL, `proofAll_app`). The registered decision
  order picks **L3, whose defaults (no transfer, every stage depended on) are L1**, as predicted.
- **Q1-req.** No rule that reads only the request's summary can tell SILENTREQ (false) from its
  true twin, so any such rule that admits the twin admits SILENTREQ (`summaryOnly_twin`, by definition) [proof].
  L1–L3 refuse SILENTREQ because they need the request's per-stage record [eval].
- **Q2.** byte ⇒ norm ⇒ sem (sem under parsing success), each strict [proof, eval]. Proofs carry
  along all three; runs along byte, along norm only under the named assumption
  `tool:order-invariant`, and along sem never under the registered rule [proof, eval]. A
  per-function digest is none of the three [eval].
- **Q3 (a).** Every rule as built (W0, W5, W1, W2o, W2) is location-blind for refutations:
  replacing a refuted record's environment names never changes the verdict, for every list,
  contract and level (`refuted_env_irrelevant_*`) [proof]. W5 needed no hypothesis beyond the
  registered statement. W0 lets a weaker non-refuted record under another location defeat a
  witness (WKLOCP, WKLOCT) [eval].
- **Q3 (b).** `Known L1` misses RNONDEP, a refutation that provably transfers, so it stops at tier 1.
  `Known L2` blocks every refutation that provably transfers (`Bloc_KnownL2`) [proof]. The pick
  between `Blind` (W2o as built) and `Known L2` depends on the author's reading, as predicted.
- **Q4.** On the two stated fixtures, a location-bound value passes the hard step and is excluded at
  the assurance step, with the exact list registered (`KENV_loc`, `KENV_carried`) [eval].
- No registered prediction was refuted.
- `location/check.sh` passes its steps 1–7 and runs `../weakest/check.sh` (which runs the parent's
  four checks); all pass.

## Q1: rule × control [eval]

A = admitted, R = refused; ✓ = the outcome the truth warrants, ✗ = wrong. Every outcome is the
theorem `cell1_<ctl>_<L>`, and equals the registered prediction (PREREG §5.1, amendment §1–§2).
Truth comes from `exec` (`truth1_<ctl>`), never from a rule.

| control | truth | L0 | L1 | L2 | L3 |
|---|---|---|---|---|---|
| NSILENT | F | A ✗ | R ✓ | R ✓ | R ✓ |
| SILENTREQ | F | A ✗ | R ✓ | R ✓ | R ✓ |
| SILENTREQPS | F | A ✗ | R ✓ | R ✓ | R ✓ |
| NONDEP | T | A ✓ | R | A ✓ | A ✓ |
| TRANSFER | T | A ✓ | R | R | A ✓ |
| PROOFALL (9 requests) | T at all 9 | A | A | A | A |
| PROOFONE | F | A ✗ | R ✓ | R ✓ | R ✓ |
| SUMDIFF | T | R | A ✓ | A ✓ | A ✓ |

`truth1_SAMPLED`: the sampled record is a true lower bound while its ask is false; it is used only
by `kill_Msampled`.

Fixture facts [eval], as registered: `maxErr_table` (0 when (s1, s2) = (C, G), 1 when (G, G), 4
when s2 = C), `dep_fixture` (`DependsOnly [s1, s2]` holds; `[s1]` and `[s2]` fail),
`transfer_fixture` (GCG → GGG holds with δ = 1, fails with δ = 0), `proofAll_fixture`.

## Q1: properties [proof]

| hypothesis | theorem(s) | outcome |
|---|---|---|
| H1a L0 unsound | `L0_unsound_any_summary` (pigeonhole over three runs with `maxErr` 0, 1, 4) | holds, every `sum` |
| H1b L1–L3 sound | `app1_sound`, `app2_sound`, `app3_sound` (per path; `dep_maxErr`) | holds, given `Dep`/`Tr` and the truthfulness premises `q.WF` and `e.True` (deviation 10) |
| H1c chain | `chain_L1_L2`, `L2_univ_iff_L1`, `chain_L2_L3`; `strict_L1_L2` (NONDEP), `strict_L2_L3` (TRANSFER) | holds |
| incomparability | `L0_not_imp_L1` (NSILENT), `L1_not_imp_L0` (SUMDIFF) | holds |
| H1d P-ALL | `proofAll_app`, `proofAll_sound` | holds |
| H1e scope explicit | `kill_Mscope` | holds |
| H1-req | `summaryOnly_twin`, `kill_MreqConst`, SILENTREQ/SILENTREQPS cells | holds |
| H4 (fixtures only) | `KENV_loc`, `NSILENT_today`, `envSub_not_L1` [eval] | holds |

`chain_L1_L2`, `chain_L2_L3` and `proofAll_app` hold by definition (amendment N1): the evidence for
the properties they name is the mutant kills below and the counterexamples.

## Q2: subject identity

Relations, over texts as lists of lines (amendment §12):

| result | theorem | label |
|---|---|---|
| byte ⇒ norm | `byte_imp_norm` | [proof] |
| norm ⇒ sem, given `meaning t` succeeds | `norm_imp_sem` (via `meaning_perm`: `meaning` is invariant under permutation of lines) | [proof] |
| strict: REORDER (A, A′) is norm, not byte | `strict_byte_norm` | [eval] |
| strict: REWRITE (A, B) is sem, not norm | `strict_norm_sem` | [eval] |
| LIB (A, C): equal `main` digests, none of the three relations | `digest_not_subject` | [eval] |
| link to bytes: `print t = print t' ↔ t = t'` for nonempty texts without newlines in lines | `print_inj` (helper; re-review N-a) | [proof] |

Carry table (`carry_<kind>_<rel>`, each with its backing theorem):

| evidence | byte | norm | sem |
|---|---|---|---|
| proof | yes (`proof_carry_byte`) [proof] | yes (`proof_carry_norm`) [proof] | yes (`proof_carry_sem`) [proof] |
| exhaustive run | yes (`run_carry_byte`) [proof] | with `tool:order-invariant` (`run_carry_norm` [proof]; needed: `run_norm_needs_assumption` [eval]) | no (`run_sem_fails` [eval]; sound only under `Faithful`: `run_carry_sem_faithful` [proof]) |
| sampled run | yes [proof] | with `tool:order-invariant` (`smp_norm_needs_assumption` [eval], reverse direction) | no (`smp_sem_fails` [eval], reverse direction) |

`carry_both` [proof]: a run carried along byte and applied under a proved dependency set gives a
true bound. `execT` violates both named assumptions (`not_orderInv`, `not_faithful`) [eval]; this
shows only that the carry needs them, not that a real toolchain behaves so.

## Q3: refutations

### (a) The rules as built, on encoded records [eval]

| control | truth | W0 | W5 | W1 | W2o | W2 |
|---|---|---|---|---|---|---|
| RENC (refutation recorded under `locNames GCG`) | F (`truth3_RENC`) | R | R | R | R | R |
| WKLOCP (weaker record under `locNames GGG`, ask proven) | T (`truth3_WKLOC`) | R | A | A | A | A |
| WKLOCT (same, ask tested) | T | R | A | A | A | A |

All 15 as predicted. `refuted_env_irrelevant_<W0, W5, W1, W2o, W2>` [proof]: for a refuted record
`d` at any position of a list (the list is a permutation of `d :: evs`), and `withEnv d env` (the
same record with environment names `env` in its contract and its claim's assumptions), each rule's
verdict is the same on both lists, for every `env`, contract and level. For W5 a changed key can
stop `Def5` from reading `d`; `Ref0` then blocks, because `d` covers the ask's range and the ask's
range is well formed (`WR`), through the helper `far_false_of_sup` (re-review N-c). As the
registration's threats note, this confirms the encoding: under it the rules cannot see a location.

### (b) Location-aware rules [eval, proof]

B = blocks, — = does not block.

| control | genuine | ask | Blind | Known L1 | Known L2 |
|---|---|---|---|---|---|
| RSAME | yes | F | B ✓ | B ✓ | B ✓ |
| RNONDEP | yes | F | B ✓ | — ✗ | B ✓ |
| RDEP | yes | T | B (true ask refused) | — ✓ | — ✓ |
| RALL | yes | F | B ✓ | B ✓ | B ✓ |
| RSUMMARY | yes | F | B ✓ | B ✓ | B ✓ |

**Known L1 against Known L2.** Both block on a scope-`all` request and on a refutation without a
per-stage record (`Bindep_Known` [proof]). They differ on a refutation recorded at another
assignment:

- `Known L1` blocks only when the assignments are equal. It misses RNONDEP, whose counterexample
  provably applies at the request's assignment (`Bloc_KnownL1_fails` [eval]).
- `Known L2` blocks whenever the assignments agree on the proved dependency set, and every request
  so blocked is false (`Bloc_KnownL2`, from `refute_transfer` [proof]). It does not block RDEP, a
  refutation that differs on a depended-on stage and whose ask is true.
- `Known L1` blocks ⇒ `Known L2` blocks ⇒ `Blind` blocks (`chain_KnownL1_KnownL2`,
  `chain_KnownL2_Blind`, by definition), strict on RNONDEP and RDEP (`strict_KnownL1_KnownL2`,
  `strict_KnownL2_Blind`).
- With every stage depended on, `Known L2` is `Known L1` (`KnownL2_univ_iff_KnownL1` [proof]). So
  B-loc is a property of a rule together with the dependency knowledge it uses (amendment §10).

## Mutants [eval]

| mutant | killed by | theorem |
|---|---|---|
| `ML2decl` | SILENTREQPS admitted while false; `[s1]` is not a dependency set | `kill_ML2decl` |
| `ML3decl` | NSILENT admitted at bound 0; δ = 0 is false | `kill_ML3decl` |
| `Msampled` | SAMPLED admitted while false | `kill_Msampled` |
| `Mscope` | PROOFONE admitted under L1–L3 while false | `kill_Mscope` |
| `MproofGate` | PROOFALL refused at `qC` (CCC, requested cpu), a true ask | `kill_MproofGate` |
| `MreqConst` | SILENTREQ admitted while false | `kill_MreqConst` |
| `MdupFirst` | DUP: normEq, both parse, meanings differ at 0 and 2 (agree at 1) | `kill_MdupFirst` |
| `MnormStmt` | STMT: normEq under the mutant, meanings differ at 0 | `kill_MnormStmt` |
| `Mdigest` | LIB: a proof that A is exact carried to C, which is not | `kill_Mdigest` |
| `MrunSem` | SEMRUN, and SEMRUN-R for sampled runs | `kill_MrunSem` |
| `MrunNorm` | REORDEREXEC, and REORDEREXEC-R for sampled runs | `kill_MrunNorm` |
| `MnoScope` | over the 8 deployments, blocks RALL only at GGC and CGC | `kill_MnoScope` |
| `MsummarySkip` | RSUMMARY not blocked while false | `kill_MsummarySkip` |

`Known L1` plays the mutant of B-loc (`Bloc_KnownL1_fails`). Post hoc [proof]:
`norm_imp_sem_fails_dupFirst` states the universal form of `kill_MdupFirst`: under `MdupFirst`,
"norm ⇒ sem" is false.

## The chain

| chain | theorems | strictness |
|---|---|---|
| L1 ⇒ L2 ⇒ L3 (admissions) | `chain_L1_L2`, `chain_L2_L3` | NONDEP, TRANSFER |
| L2 with all stages = L1 | `L2_univ_iff_L1` | — |
| byte ⇒ norm ⇒ sem | `byte_imp_norm`, `norm_imp_sem` | REORDER, REWRITE |
| Known L1 ⇒ Known L2 ⇒ Blind (blocks) | `chain_KnownL1_KnownL2`, `chain_KnownL2_Blind` | RNONDEP, RDEP |
| W0 ⇒ W5 ⇒ W1 ⇒ W2o ⇒ W2 | WEAKEST's chain theorems, used for the Q3 (a) cells | — |

## Decision orders applied

**Q1** (tiers 1–3 drop, tier 4 ranks, tier 5 breaks ties):

| tier | L0 | L1 | L2 | L3 |
|---|---|---|---|---|
| 1. soundness (NSILENT, SILENTREQPS, PROOFONE refused) | **stop** | pass | pass | pass |
| 2. P-ALL | — | pass | pass | pass |
| 3. partial fallback detected, per-stage records on both sides | — | pass | pass | pass |
| 4. proved subset of refusals | — | ranked 3rd | ranked 2nd | **L3** |

Tier 5 is not reached. Pick: **L3, whose defaults are L1**, as predicted. Whether a transferred
value (`value + δ`) keeps the metric `maxErrorObserved` is left to the author: it is a sound hard
bound (`app3_sound`) and changes what the name means.

**Q3:**

| tier | Blind | Known L1 | Known L2 |
|---|---|---|---|
| 1. B-loc against `D₀ = [s1, s2]` | pass | **stop** (`Bloc_KnownL1_fails`) | pass (`Bloc_KnownL2`) |
| 2. B-indep | pass | — | pass (`Bindep_Known`) |
| 3. the author's reading | open | — | open |

Sensitivity to the reading of "never miss a refutation":

| reading | pick | cost |
|---|---|---|
| a refutation whose counterexample *could* apply at the request's location | `Blind` (W2o as built; nothing new needed) | RDEP's true ask is refused |
| a refutation whose counterexample is *known* to apply (it transfers by a proved dependency) | `Known L2` | per-stage records on refutations and requests, and dependency proofs |

Were tier 3 skipped, tier 4 (fewest true asks refused) would pick `Known L2` (RDEP); that is
stated for information, not as the decision.

## Vacuity [eval]

- `inst_L2`: NONDEP is admitted by L2 with `D ≠` all stages.
- `inst_L3`: TRANSFER is admitted by L3 with δ = 1 > 0 and refused by L2.
- `inst_proofAll`: PROOFALL's bound is attained (`maxErr GGC = 4 = acc`).
- `inst_refute_transfer`: RNONDEP instantiates `refute_transfer` with σ_r = CGG ≠ σ_u = GGG.
- Every universal property has a mutant row that flips (table above). The selection-level
  predictions are exact lists. Truth comes from `exec`, `meaning` or `execT`, never from a rule.

## Checks

`location/check.sh`, run from `location/` (Lean 4.36.0, no Mathlib):

1. Bans in the 6 Lean files of `location/`: no `native_decide`, `bv_decide`, line-leading `axiom`,
   or the word for an unfinished proof (assembled at run time). Passed.
2. Everything outside `research/` unchanged against `fee578ce`. Passed.
3. Unchanged against `5ad2386c`: `PREREG-LOCATION.md`; the parent's Lean inputs and its
   `check.sh`, `p1a-check.sh`, `p2/check.sh`, `s2set/check.sh`; `weakest/`'s modules, Lake files and
   `check.sh`. The Lean inputs also against `bf5df529`, as registered. The amendment against
   `b92b3577`. Passed.
4. No untracked file among those inputs or in `location/`. Passed at the committed tree (see deviation 6).
5. `lake build`: no product module compiled, product `.olean` hashes unchanged. Passed.
6. `check-axioms.py`: 240 reports accepted, axioms within `propext`, `Classical.choice`,
   `Quot.sound` (156 registered, 1 registered by the re-review, 82 helper lemmas, 1 post hoc). The
   registered section of `Axioms.lean` equals the 156 names enumerated in the script, the re-review
   section is `summaryOnly_twin`, and the whole list equals the theorems declared. Passed.
7. Negative control in a temporary directory: `forged_location : Req.True nsilentReq` closed by
   the unfinished-proof keyword is reported as depending on its axiom and rejected. Passed.
8. `../weakest/check.sh`, once: its own steps (256 reports) and the parent's `check.sh` (197),
   `p1a-check.sh` (147), `p2/check.sh` (107) and `s2set/check.sh` (169). All passed.

These checks establish that the stated theorems are proved. The [eval] theorems are statements
about the finite fixtures named; the [proof] theorems are universal over the model, not over real
hardware or toolchains.

## Deviations

1. **`summaryOnly_twin`.** The re-review registers it "in place of" a statement that had no name in
   the amendment's list, so no name is removed and the registered names are 156 + 1. The check
   enumerates the 156 and checks the one separately.
2. **Scope constructor.** `at σ` is written `only σ`: `at` is a Lean keyword.
3. **Theorem count.** `--count` is 240, not 156: helper lemmas are theorems too, as in WEAKEST.
4. **Normal forms of the fixtures.** `List.mergeSort` is defined by well-founded recursion and does
   not reduce in the kernel, so the fixtures' normal forms (`normS_*`) are computed by rewriting
   with its equation lemmas, not by `decide`. They are still theorems.
5. **`carry_both`** is stated over any text-indexed plan family `ex2 : Text → Assign → Nat → Nat`
   with a dependency hypothesis on the carried text, since the Q1 semantics `exec` has no text.
6. **Step 4** first checked the inputs only, not `location/` itself, because the package was not
   committed when the builder ran it. After the commit (`c8c7e085`) it was extended to
   `location/`, as registered, and the whole check passed again on the committed tree.
7. **Fuel.** The helper `evalF_isSome` (whether evaluation succeeds does not depend on x) is proved,
   so `meaning`'s default value is never read. The amendment's statement that fuel runs out exactly
   when the call graph from `main` is cyclic is **not proved** [hyp].
8. **Invariance statements.** `refuted_env_irrelevant_*` are stated with the refuted record at any
   position up to permutation, and the changed record as `withEnv d env`. This is the registered
   claim in a concrete form; no hypothesis was added.
9. **Step 3** pins the Lean inputs against both `5ad2386c` and `bf5df529`, and also pins the
   parent checks and `weakest/check.sh`, which step 8 runs.
10. **Truthfulness premises not in the registration.** `Bloc_KnownL2` assumes `r.WF`: the
    refutation's recorded stages are the stages it ran on. `app1_sound`, `app2_sound`,
    `app3_sound` assume `q.WF` (the request's per-stage record is its run) and `e.True` (the
    record states a true measurement). These say that the records are honest; the registration
    left them implicit. `carry_both`'s restatement (deviation 5) carries the same premises.
11. **One file edited outside the editor during development.** The builder once rewrote part of
    `Location/Stage.lean` with a stream edit while developing it; every later edit used the editor.
    The committed file is what the check builds, so the results do not depend on how it was edited.

## Author decisions

- The reading of "never miss a refutation" for a refutation recorded under another location
  (Q3, tier 3): `Blind` or `Known L2`.
- Whether a transferred value (L3) keeps `maxErrorObserved` or gets a name of its own.
- Whether a per-stage location record enters the product, and where: claim assumptions, as encoded
  here, or a field of its own; and whether KENV-S2 is lifted, without which no location-bound
  measured value is selected (H4).
- Whether the evidence subject of emitted text is the byte text or the normalised text: safe for
  proofs, and for runs only under `tool:order-invariant`.
- Who proves dependency sets and transfer bounds, and whether a request's per-stage record must be
  known before a value is applied.
- **Under the per-stage rules a summary-only request is always refused** by measured records and
  by proofs of one assignment: L1–L3 read only per-stage records (by definition [code]). Only a
  scope-`all` proof still applies to it (`proofAll_app`). Whether that cost is accepted is the
  author's decision.

## Out of scope

- The location inside a soundness result (what a proof says about where it holds, beyond its
  explicit scope).
- Whole-library and dependency correspondence; these are studied elsewhere in the project.
- Q5 (whether a run value can become a bound for a relational target) is cited from S2SET, not
  proved here.
- Binary32 and accuracy tables, NaN, infinities, flushing, signed zero; sampled runs beyond their
  lower-bound reading; P2 routes over location-aware asks; toolchain or driver identity beyond
  today's environment names.
- The truth of the two [hyp] readings of the WGSL specification (declaration order, duplicate
  names), and the link from `exec`, `meaning`, `execT` to real code.

This is research only. The product is unchanged.
