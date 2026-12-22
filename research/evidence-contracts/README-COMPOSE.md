# Guarantees of a composed computation, and claims of a composite candidate: results

Research only. **The product is unchanged**: nothing outside `research/` differs from `fee578ce`,
and the issuing rule, the refutation rules and the plan rule exist only in `compose/`.
Registration: `PREREG-COMPOSE.md` (commit `27345373`) as amended by `PREREG-COMPOSE-AMEND.md`,
including its "Re-review response" section, pinned at commit `54e6a122`. Code: the Lake package
`compose/` (library `Compose`, namespace `EvidenceContracts.Compose`), which requires `location/`
by path and through it `weakest/` and the parent package, and reuses their modules unchanged.

Labels: **[proof]** a universal theorem of `Compose`, checked by Lean with the standard axioms
only; **[eval]** a theorem about named finite fixtures, closed by kernel evaluation
(`decide +kernel`): checked, but only about those fixtures; **[exh]** the same, over a stated
finite set (the 8 assignments, a range); **[code]** a property of the code as written; **[hyp]**
not established here. Nothing here is a measurement: no GPU or CPU run was made. The "runs" are
records whose truth the stage functions decide. "Compiled" means elaborated and kernel-checked by
Lean; no generated code was executed.

The amendment proposes the word **composite candidate** for a candidate built from parts (and
**composite claim** for its claim), to keep it apart from a candidate derived from one
realization. This file uses those words; the choice stays the author's.

## Results in short

- **Q1.** Proven bounds compose under a proven sensitivity premise of `g`'s model, over the
  pullback of `g`'s range and the sensitivity set through `f`'s bound: `comp_sound` (Lipschitz,
  `e_g + L·e_f`), `comp_sound_mono` (monotone, pointwise `e_g + ω`), `cover_of_bound`,
  `pull_sound`, `plan_comp_sound` (n stages), `issuePP_sound` [proof]. Without a sensitivity
  premise no bound function exists (`no_bound_without_sensitivity`) [proof]. COMPOK's bound 4 is
  attained [eval]. All 8 Q1 cells and 8 truths as predicted, all 7 Q1 mutants killed [eval].
- **Q2.** Per-stage measurements compose into an upper bound only under the named assumption
  `tool:separable`, matching per-stage conditions and coverage of the measured range
  (`measComp_sound_under` [proof]); each is needed (`sep_needed`, `cond_needed`,
  `runcover_needed` [eval]). A composed value is not the observed maximum (CANCEL: 6 against 0)
  and a sampled part gives no bound (SAMPF: 1 against 4) [eval].
- **Q3.** No composite claim is observed (`observed_never_derived`), and none is stronger than
  either part (`kind_no_promotion`) [proof]. Only proof ∘ proof under a proven premise is proven.
  The 16 kind cells and 4 sensitivity cells come out as predicted [eval]. The product's
  `deriveAbout` gives the predicted status table, and cannot read a downstream premise stated
  over the intermediate variable (`unknown`) [eval].
- **Q4.** `Transport` blocks every part refutation that reaches the request, given `f`'s bound
  (`transport_blocks_reaching` [proof]); `OverlapX` misses GREF-IN; `Transport` ⇒ `Blind`, strict
  on FREF-OUT and GREF-OUT. A whole refutation implies that some premise is false and names none
  (`whole_ref_some_premise` [proof], `whole_ref_not_attributable` [eval]). The product is `Blind`.
- **Q5.** Relational stages compose (`rel_comp_sound`, `plan_rel_sound` [proof]); the plan rule is
  sound (`planIssue_sound` [proof]); on LOCATION's plan the bound table is 1, 0, 6, 4 and is loose
  exactly at (s1, s2) = (G, C) [exh]. The upstream location decides the downstream range [exh].
- **Refuted or not matched, stated plainly:**
  1. **The registered rule fails the amendment's tier 1.** §3.2 names `tool:separable` whenever
     a run kind is a part, the sampled kind included. On SAMPF the registered `issue` issues an
     estimated claim carrying `tool:separable` that is false while `Separable` holds
     (`registered_fails_tier1_SAMPF`, post hoc [eval]). So does every cell with a sampled part,
     and E ∘ O: 9 of the 16 cells. The predicted pick for Q1/Q3 ("the registered `issue`", every
     rival stopping at tier 1) is **refuted**: the registered rule stops at tier 1 too.
  2. **`MsmpAsObs` is not killed, and cannot be.** It issues the same claim as the registered rule
     on every input, not only on SAMPF: `issue` reads a part's kind only through `KD` (proven only
     for proof ∘ proof) and `isRun`, and neither changes when sampled is read as exhaustive [code].
     No control could kill it; it is a defect of the registered mutant list, present from the
     registration. 19 of the 20 mutants are killed.
  3. **STAGECOND's condition set** is `{GGG, CGG}`, not the registered `{GGG}`: the two-stage rule
     reads `s1` and `s2` only (deviation 8). The value 1 and the truth are as predicted.
  4. The amendment's information-only remark that `Mwide`'s union "also admits (C, G)" is false:
     the union admits (G, G), (G, C) and (C, C) only (`kill_Mwide`).
- `compose/check.sh` passes every step at the committed tree (`8e6ae80c`), and
  `../location/check.sh` and the five checks it runs all pass (deviation 1 records step 4 before the
  commit).

## Q1: the issuing rule on each control [eval]

`issue mf mg pf pg sn` refuses when the premise is declared or absent, or a scope is empty;
otherwise it issues value `e_g + L·e_f` (Lipschitz) or `e_g + max ω` over the range (monotone),
range `pull X_f mf e_f (Y_g ∩ S)`, conditions `pf.cond ∩ pg.cond`, metric `KD`, and
`tool:separable` when a run kind is a part. Each row is `cell1_<ctl>` (prediction) and
`truth1_<ctl>` (outcome from the stage functions). `[a, b]` is a range of naturals.

| control | prediction | outcome of `issue` | truth | |
|---|---|---|---|---|
| COMPOK | proven 4, `[0, 15]`, all | proven 4, `[0, 15]`, all 8 | maxima 4, 3, 1, 0 at (G,G), (G,C), (C,G), (C,C); 4 at x = 1 | ✓ |
| STEP, `L = 1` declared | refused | refused | error 100 at x = 9 | ✓ |
| STEP, `L = 100` proven | proven 100 | proven 100, `[0, 15]` | maximum 100, attained | ✓ |
| RANGE | proven 3 over `[0, 13]` | proven 3 over `[0, 13]` | true on `[0, 13]`; 53 at x = 15 | ✓ |
| LIPRANGE | proven 3 over `[0, 13]` | proven 3 over `[0, 13]` | true on `[0, 13]`; 53 at x = 15 | ✓ |
| SCOPEX | refused (empty pullback) | refused | 23 at x = 9 (gpu); max 23 at gpu, 20 at cpu | ✓ |
| NONMONO, monotone declared | refused | refused; `MonoOn mgn [0, 15]` false | 95 at x = 10 | ✓ |
| MONO, monotone proven | proven 15 | proven 15, `[0, 15]` | maximum 15, attained | ✓ |
| SCOPECOND | proven 3, (G, C) | proven 3, `[0, 15]`, `{GGC, CGC}` | 3 at (G, C); 4 at (G, G) | ✓ |

Fixture facts [eval/exh], as registered: `compok_attained`, `step_not_lip1`, `step_lip100`,
`range_pull_fixture` (`[0, 13]`, nonempty, strictly inside `[0, 15]`), `scopex_pull_empty`,
`mono_fixture` (`MonoOn mq [0, 8]`, `max ω = 15`).

## Q1: properties [proof]

| hypothesis | theorem(s) | outcome |
|---|---|---|
| H1a Lipschitz composition | `comp_sound` (restated from the error-budget branch's `comp_budget`, on `Nat`) | holds, with exactly the registered premises |
| H1b monotone composition | `comp_sound_mono`; `lip_imp_modulus` (helper) | holds |
| H1c pullback from `f`'s bound | `cover_of_bound`, `pull_sound` | holds; needs `f`'s bound, not `fI` |
| H1d no bound without sensitivity | `no_bound_without_sensitivity`: for every `B`, a step of height `B 1 0 + 1` | holds |
| H1e plans | `plan_comp_sound` (generalises the error-budget branch's two-stage rule to n stages) | holds, per-stage premises only |
| H1f attained | `compok_attained` [eval] | 4 at x = 1 |
| issuing | `issuePP_sound`: parts' bounds at their conditions, a proven premise ⇒ the claim holds at every condition and input | holds |

## Q2: measured parts [eval, proof]

| control | composed | truth | theorem | outcome |
|---|---|---|---|---|
| STAGECOND (s1 exh 1 at gpu over `[0, 63]`, s2 exh 0 at gpu over `[0, 45]`, L = 1) | 1, `{GGG, CGG}`, `tool:separable` | `maxErr GGC = 4`; 1 at GGG and CGG | `cond_needed`, `truth2_STAGECOND` | value as predicted; condition set: deviation 8 |
| FUSE (`execF GGG 10 = exec GGG 10 + 2`) | 1 | error 2 at x = 10; `Separable` false | `sep_needed`, `truth2_FUSE` | ✓ |
| RUNCOVER (`g` exh 0 over `[0, 7]`) | 3 over `[0, 13]` | 53 at x = 15 | `runcover_needed`, `truth2_RUNCOVER` | ✓ |
| CANCEL (`f` exh 1, `g` exh 3 over `[1, 8]`) | 6 over `[2, 15]` | exhaustive maximum 0 | `cancel_not_observed`, `truth2_CANCEL` | ✓ |
| SAMPF (`f` sampled 0 at even x) | 1 | COMPOK's maximum 4 | `sampled_not_bound`, `truth2_SAMPF` | ✓ (and see refutation 1) |
| inst_measComp (`execC = exec`) | 1 at GGG | `maxErr GGG = 1`, tight | `inst_measComp` | ✓ |

`measComp_sound_under` [proof] (H2a): under `Separable`, per-stage bounds at the parts' own
conditions (a proof gives them at every condition of its set, a true exhaustive record at its one
location, `exh_premise_s1/_s2`), and a proven premise, the issued value bounds the executed
composite. H2b's falsification condition (re-review) is not met: on STAGECOND and RUNCOVER the
real claims hold, and on FUSE the assumption fails. FUSE shows only that the theorem needs
`Separable`, not that a real toolchain fuses [hyp]. Read literally, the condition is met on SAMPF:
the registered rule issues a separable claim there because it tags sampled parts as runs. That is
the same phenomenon as refutation 1, not a separate result about H2b's controls.

## Q3: the kind table [eval]

COMPOK's stages at their four kinds each (P proof, O exhaustive, S sampled at even points, E
estimate of tolerance 0); `L = 3` proven on `[0, 8]`; range `[0, 15]` in every cell. Each cell is
`cell3_<kf>_<kg>`: metric, value, assumption, and whether the claim holds of the composite (whose
maximum at (G, G) is 4). "sep" means sound under `tool:separable` (`measComp_sound_under`).

| f \ g | proof | exhaustive | sampled | estimate |
|---|---|---|---|---|
| **proof** | **proven** 4, —; holds (yes) | estimated 4, sep; holds | estimated 3, sep; false | estimated 3, —; false |
| **exhaustive** | estimated 4, sep; holds | estimated 4, sep; holds | estimated 3, sep; false | estimated 3, sep; false |
| **sampled** | estimated 1, sep; false | estimated 1, sep; false | estimated 0, sep; false | estimated 0, sep; false |
| **estimate** | estimated 1, —; false | estimated 1, sep; false | estimated 0, sep; false | estimated 0, —; false |

Metrics and soundness verdicts match the registered table and the amendment's values in all 16
cells. "sep" in a false cell marks refutation 1: the claim carries `tool:separable` and is false
while `Separable` holds.

Sensitivity cells (both parts proofs): `cell3_sens_proven` (proven 4), `cell3_sens_declared`
(refused; `MLdecl` makes it proven 4), `cell3_sens_measured` (STEP, observed ratio 0 over the pairs
(0, 1), (1, 2), (6, 7): estimated 0, no assumption, false at x = 9), `cell3_sens_absent` (refused).

Properties [proof]: `observed_never_derived` (H3a), `kind_no_promotion` (the re-review's
registered form; `kind_monotone` is a helper), `scope_inter_sound` (H3c; "[proof], by
definition"). `truth3_parts` [eval]: the exhaustive parts are true, SAMPF and SAMPG are true lower
bounds, COMPOK's maximum is 4.

**Product comparison** [eval]. `prodStatus_table`: `deriveAbout` with both premises over `x` gives
proven for P ∘ P, `unknown` wherever an estimate is a part, and `tested` elsewhere, as predicted. So
the product agrees with `KD` on P ∘ P and on estimates, and says `tested` on the sampled cells,
where no bound exists. `prod_range_intermediate`: with `g`'s claim over `y`, the conclusion over `x`
is exactly `unknown`; `prod_range_pulled`: restated over `x`, `proven`.

## Q4: refutations [eval, proof]

B = blocks, — = does not block; ✓ = the outcome the truth warrants. Parts: exhaustive records at
`tested`, value 1 each, issued value 4. Every cell is `cell4_<ctl>_<rule>`.

| control | genuine | request truth | Blind | OverlapX | Transport |
|---|---|---|---|---|---|
| FREF-IN (`f` at 3) | yes, error 5 | F (15 at x = 3) | B ✓ | B ✓ | B ✓ |
| FREF-OUT (`f` at 12) | yes, error 5 | T (`[0, 7]`, max 4) | B (true refused) | — ✓ | — ✓ |
| GREF-IN (`g` at 5) | yes, error 10 | F (10 at x = 10) | B ✓ | — ✗ | B ✓ (img `[4, 8]`) |
| GREF-OUT (`g` at 6) | yes, error 10 | T (img `[0, 4]`, max 4) | B (true refused) | B (true refused) | — ✓ |

All 12 as predicted. `prod_part_refuted`: the product's `deriveFromAbout` gives `refuted` in all
four, which is `Blind`. WHOLE: both parts true, the fused composite gives 9 at x = 1 (error 9 > 4);
every real rule admits both part asks and `MblameParts` refuses them (`cell4_WHOLE_f/_g`,
`truth4_WHOLE`). Encoded subject check: `cell4enc_WHOLE_<W0, W5, W1, W2o, W2>` admit the part ask
under all five rules, as predicted; this checks only that scheme D's ids separate the subjects.

## Q5: plans and relational stages [exh, eval]

LOCATION's plan as stage records (amendment §2.2; `plan_records_true`: maxima 0, 0, 1, 0, 0, 4, 5):

| (s1, s2) | `plan_bound_table` | `plan_allowed_table` | loose? (`plan_loose_GC`) | `cell5_issue_table` (s2 = `{P44}`) |
|---|---|---|---|---|
| (G, G) | 1 | 1 | no | refused |
| (C, G) | 0 | 0 | no | refused |
| (G, C) | 6 (P45 only: 5 + 1) | 4 | **yes** | refused (ball `[43, 45]` at x = 63) |
| (C, C) | 4 (min of P44, P45) | 4 | no | 4 |

The same at every s0. `range_depends_upstream`: s1's image over `[0, 63]` is `[0, 45]` at gpu and
`[0, 44]` at cpu. `inst_plan`: at GGC all three stages are used (0, 1, 5 with L = 1); the plan issues
6 and `maxErr GGC = 4`. CHOICE (`choice_fixture`, `truth5_CHOICE`): worst allowed composite error 4,
the two recorded runs reach 3, and the composed bound 4 is attained. OWNLOC (`truth5_OWNLOC`): error
44 at GGC, x = 63; maximum 4 at GCC and CCC. All as predicted.

## Mutants [eval]

| mutant | control | result | theorem |
|---|---|---|---|
| `Mnaive` (no sensitivity) | COMPOK | proven 2, actual 4 | `kill_Mnaive` (restates `comp_naive_fails`) |
| `MLdecl` (declared L used) | STEP | proven 1, actual 100 | `kill_MLdecl` |
| `Mimage` (Y at the exact image) | RANGE | `[0, 15]`, 53 at 15 | `kill_Mimage` |
| `MlipImage` (S at the exact image) | LIPRANGE | `[0, 15]`, 53 at 15 | `kill_MlipImage` (restates `comp_needs_range_of_approx`) |
| `MnaiveRange` (`X ∩ Y` as numbers) | SCOPEX | `[8, 15]`, 23 at 9 | `kill_MnaiveRange` |
| `Mendpoint` (monotone not required) | NONMONO | 2 over `[10, 11]`, actual 95 | `kill_Mendpoint` |
| `Mwide` (union of conditions) | SCOPECOND | admits (G, G), error 4 > 3 | `kill_Mwide` |
| `MsepDrop` (no `tool:separable`) | FUSE | unconditional 1, false | `kill_MsepDrop` |
| `Mcond` (conditions dropped) | STAGECOND | sep claim at all 8, false at GGC | `kill_Mcond` |
| `MrunImage` (`Mimage` on run parts) | RUNCOVER | sep claim over `[0, 15]`, false at 15 | `kill_MrunImage` |
| `Mobs` (O ∘ O labelled observed) | CANCEL | "observed 6", maximum 0 | `kill_Mobs` |
| `MsmpAsObs` (sampled read as exhaustive) | SAMPF | **not killed**: same claim as the registered rule on every input | `kill_MsmpAsObs` |
| `MobsKeep` (meet keeps observed) | CANCEL, `f` a proof | "observed 6", maximum 0 | `kill_MobsKeep` |
| `MkindMax` (stronger part's metric) | P ∘ ESTG | proven 3, truth 4 | `kill_MkindMax` |
| `MpartIgnored` | FREF-IN | admitted, false | `kill_MpartIgnored` |
| `Mnumeric` (= `OverlapX`) | GREF-IN | admitted, false | `kill_Mnumeric` |
| `MblameParts` | WHOLE | true part asks refused | `kill_MblameParts` |
| `MownLoc` (exact image whatever s1) | OWNLOC; plan with `{P44}` | 5 at GGC, error 44; on the unmodified plan 5 is true but the premise at y = 45 is false | `kill_MownLoc` |
| `MrelSome` (some allowed result) | CHOICE | 0, worst 4 | `kill_MrelSome` |
| `MrelPick` (one pick per stage) | CHOICE | 3, worst 4 | `kill_MrelPick` |

Every universal property but `chain_Transport_Blind`, `stageScope_inter` and `scope_inter_sound`
(by definition) has a mutant that flips it (amendment §6). `kind_no_promotion` is flipped by
`MkindMax`; `observed_never_derived` by `MobsKeep`.

## Decision orders applied

**Q1 and Q3** (amendment §5's tier 1):

| tier | registered `issue` | Q1/Q2/Q3 mutants |
|---|---|---|
| 1. every issued claim sound under its metric and named assumptions | **stop**: SAMPF and 8 other cells carry `tool:separable` and are false while `Separable` holds | 13 of the 14 stop; `MsmpAsObs` is the registered rule on SAMPF and stops with it |
| 2. no promotion, none observed | pass (`kind_no_promotion`, `observed_never_derived`) | — |
| 3. no vacuous claim | pass (`assemble` refuses empty scopes) | — |

**The predicted pick is refuted**: no rule built passes tier 1. Tiers 2 and 3 hold for the
registered rule; tier 4 is not reached. Restricting `tool:separable` to cells whose run parts are
exhaustive would pass tier 1 on these fixtures, but that changes the registered rule and is not
done here: it is an author decision.

**Q4:** tier 1 stops `OverlapX` (GREF-IN); tier 2 stops `MblameParts` (WHOLE); tier 3 is the
author's reading, as predicted:

| reading of "a part refutation applies" | pick | cost |
|---|---|---|
| any refuted record under a premise key (the product's `deriveFromAbout`) | `Blind` | FREF-OUT and GREF-OUT, true, refused |
| a refutation reachable from the request through `f`'s bound | `Transport` | `f`'s bound needed when issuing |

**Q2 and Q5** are not ranked; every cell is backed by a theorem, a theorem under its named
assumption, or a counterexample.

## Vacuity [eval]

- `inst_plan`: three stages used at GGC, two nonzero per-stage values; 6 issued, `maxErr GGC = 4`.
- `inst_transport`: in GREF-IN the image `[4, 8]` is disjoint from `[10, 15]`.
- `inst_scope`: SCOPECOND's intersection has 2 assignments; each part's set has 4.
- COMPOK's bound is attained; RANGE's pullback is nonempty and strictly smaller than `X_f`.
- No fixture counted for H1–H5 has an empty range except SCOPEX. Truth comes from the stage
  functions, `exec`, `execF` or `execW`, never from a rule. Product predictions are exact statuses.

## Checks

`compose/check.sh`, run from `compose/` (Lean 4.36.0, no Mathlib):

1. Bans in the 7 Lean files of `compose/`: no `native_decide`, `bv_decide`, line-leading `axiom`,
   or the word for an unfinished proof (assembled at run time). Passed.
2. Everything outside `research/` unchanged against `fee578ce`. Passed.
3. Unchanged against `f62a7b44` and `27345373`: the parent's Lean inputs and its `check.sh`,
   `p1a-check.sh`, `p2/check.sh`, `s2set/check.sh`; `weakest/`'s and `location/`'s modules, Lake
   files, `Axioms.lean` and `check.sh`. `PREREG-COMPOSE.md` against `27345373`; the amendment
   against `54e6a122`. Passed.
4. No untracked file among those inputs, the registration files, or in `compose/`. Passed at the
   committed tree (deviation 1).
5. `lake build`: no product module compiled, product `.olean` hashes unchanged. Passed.
6. `check-axioms.py`: 153 reports accepted, axioms within `propext`, `Classical.choice`,
   `Quot.sound` (133 registered including 20 mutant kills, 19 helper lemmas, 1 post hoc). The
   registered section of `Axioms.lean` equals the 133 names enumerated in the script, and the whole
   list equals the theorems declared. Passed.
7. Negative control in a temporary directory: `forged_compose`, a bound of 2 on COMPOK at
   (gpu, gpu), closed by the unfinished-proof keyword, is reported as depending on its axiom and
   rejected. Passed.
8. `../location/check.sh`, once: its own steps (240 reports), `../weakest/check.sh` (256), and the
   parent's `check.sh` (197), `p1a-check.sh` (147), `p2/check.sh` (107), `s2set/check.sh` (169).
   All passed.

These checks establish that the stated theorems are proved. The [eval] and [exh] theorems are
about the named finite fixtures; the [proof] theorems are universal over the toy model on `Nat`,
not over real hardware, toolchains or lowered code [hyp].

## Deviations

1. **Step 4 before the commit.** `compose/` was untracked when the check was first run, so step 4
   failed; the script records a failure, runs the remaining steps and exits nonzero. After the
   commit (`8e6ae80c`) the whole check was re-run and every step passed.
2. **File layout.** The definitions of §3.2 (`Part`, `Sens`, `DClaim`, `issue`) are in
   `Compose/Stage.lean`, not `Issue.lean`, because the Q1 cells read them. `Issue.lean` holds the
   Q3 cells and the product comparison. A `compose/.gitignore` (`.lake/`) was added, as `location/`
   has one.
3. **Field names.** A refutation's point `at` is the field `pt` (`at` is a Lean keyword).
4. **Cells state a view.** A condition set is a function, so a claim has no decidable equality.
   Each cell states `DClaim.view` (metric, value, range, the condition set listed over the 8
   assignments, assumptions); a refusal is stated as `isNone`.
5. **What a proven premise carries** is a premise of the soundness theorems
   (`sn.kind = .proven` and `sn.Valid mg`), not a field of `Sens`. Likewise a plan stage's
   soundness is one field `StageSpec.sound` over all its records, not a field per record.
6. **Proof routes.** `planIssue_sound` is proved by its own induction (`planIssue_aux`), with the
   same per-stage step as `plan_comp_sound`, not derived from it. `plan_comp_sound` is derived from
   `plan_rel_sound` with singleton relations; its coverage premise is written
   `Cover (p.map CSpec.toR) X id 0`.
7. **Statements the registration left open**, fixed at build time: `pull_sound` (an input of `X`
   whose ball lies in `Y`); `no_bound_without_sensitivity` includes the coverage premise;
   `whole_ref_not_attributable` is "every blame function names a true part on ATTR-F or ATTR-G",
   with the two controls' facts; part asks in WHOLE are `partAdmit` (a refutation of that part
   inside its range; `Blind`: anywhere).
8. **STAGECOND's condition set.** The registered two-stage `issue` reads two parts, so STAGECOND,
   FUSE and `inst_measComp` take `f` = s1 and `g` = s2. The s0 record (value 0, true) is not read,
   and the condition set is `{GGG, CGG}`, not `{GGG}`. Stage s0 changes no value on `R`, and
   `maxErr CGG = 1`, so the claim holds at both. This is a mismatch with the registered
   prediction, not a change of the rule.
9. **`MrunImage`** is `Mimage` applied to run parts: the same function under the registered name.
10. **Fixture details the registration did not give:** the measured premise's sampled pairs (0, 1),
    (1, 2), (6, 7); estimate parts take the gpu cylinder of their stage; sensitivity sets `[0, 15]`
    for SCOPEX and CANCEL and `[0, 63]` for STAGECOND; Q4's parts are exhaustive records at gpu;
    the encoded whole record is a refuted record about `split` over `[0, 65535]`.
11. **Step 3** pins the Lean inputs against both `f62a7b44` (registered) and `27345373`, and also
    pins `location/`'s files and the parent checks that step 8 runs.
12. **Theorem count.** `--count` is 153: helper lemmas are theorems too, as in LOCATION.
13. No file was edited outside the editor; `lake-manifest.json` is generated by Lake.
14. **An existing file was edited.** The registration says no existing file is edited. In the
    commit that added this study, one line of `README-LOCATION.md`'s out-of-scope section was
    reworded ("these belong to other lanes" became "these are studied elsewhere in the project"),
    so that a public document names no internal organisation. Its meaning is unchanged, and no
    file any check reads was touched.
15. **Two rule details not in the registration.** `issueFor` also checks `d.value ≤ q.bound`, and
    `MownLoc` applies radius 0 to every stage. On this plan the results are the same as without
    them.
16. **How some theorems hold.** `cell4_WHOLE_f` and `cell4_WHOLE_g` hold by definition: `partAdmit`
    does not take the whole refutation as an argument. `kill_MrelSome` and `kill_MrelPick` are
    stated over the bound arithmetic, not as the mutant rule's output. `plan_rel_sound` is not
    applied to the location study's relational plan; `plan_allowed_table` computes those bounds
    directly.

## Author decisions

- The vocabulary: **"composite candidate"** (proposed by the amendment) or "assembled candidate"
  for a candidate built from parts, beside a candidate derived from one realization; and whether
  such a candidate's own requirement names the composite claim or every part claim.
- **Who transports ranges**: the generator, restating `g`'s claim over the composite's inputs
  (`prod_range_pulled`), or the product's derivation, gaining a range transport (today
  `deriveAbout` compares variables by name: `prod_range_intermediate`).
- **`Blind` or `Transport`** for part refutations (Q4, tier 3).
- **Sensitivity as its own claim**, with an id and a status a requirement reads, or a proof
  obligation inside the derivation.
- **A metric for separable compositions**: whether the three sound "sep" cells (P ∘ O, O ∘ P,
  O ∘ O) get a metric of their own ("a tested upper bound under `tool:separable`") or stay
  estimated. Bound up with it: which cells may name `tool:separable` at all. As registered, every
  cell with a run part names it, and the sampled cells then fail tier 1 (refutation 1).

## Out of scope

- The location inside a soundness result, such as a plan theorem quantified over locations: owned
  elsewhere in the project. Here a location is a recorded fact, and σ only indexes fixture
  implementations (amendment §10).
- Correspondence between a whole generated library, or its dependencies, and the evidence for its
  functions: studied elsewhere in the project.
- Numerics: rounding of real formats, ULPs, relative error, NaN, infinities, flushing, signed zero;
  input-dependent error inside a part's claim; P2 routes and selection over composite asks;
  transfers (L3) along a plan; the link from the toy stages to lowered code [hyp].

This is research only. The product is unchanged.
