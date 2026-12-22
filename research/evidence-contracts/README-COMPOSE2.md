# A composite rule that tells sampled from exhaustive runs: results

Research only. **The product is unchanged**: nothing outside `research/` differs from `fee578ce`,
and the rule `issue2`, its rivals and its mutants exist only in `compose2/`. Registration:
`PREREG-COMPOSE2.md` (commit `d8f2263c`) with its "Review response" section, pinned at commit
`22c8c788`; no other amendment. Code: the Lake package `compose2/` (library `Compose2`, namespace
`EvidenceContracts.Compose2`), which requires `compose/` by path and through it `location/`,
`weakest/` and the parent package, and reuses their modules unchanged. COMPOSE (`compose/`,
`README-COMPOSE.md`) is pinned at `79262564`; its results stand as recorded and are not re-read.

Labels: **[proof]** a universal theorem of `Compose2`, checked by Lean with the standard axioms
only; **[eval]** a theorem about named finite fixtures, closed by kernel evaluation
(`decide +kernel`): checked, but only about those fixtures; **[exh]** the same over a stated
finite set; **[code]** a property of the code as written; **[hyp]** not established here. Nothing
here is a measurement: no GPU or CPU run was made, and no generated code was executed. "Built"
means elaborated and kernel-checked by Lean.

## Results in short

- **Q1.** `issue2` passes tier 1 on all 16 kind cells, on COMPOSE's 18 earlier inputs (17
  theorems) and on the new fixture CANCELS [eval]. Universally, a claim of `issue2` that reads
  `bound` or `boundSep` bounds the executed composite, given part truth by kind, a valid premise
  and `Separable` (`issue2_sound_by_kind` [proof]); no `BoundOn` premise is asked of a sampled
  part. Exactly proof and exhaustive parts chain, under a proven premise
  (`issue2_reading_table` [proof]): a separable estimate is issued exactly when the premise is
  proven, both parts are proof or exhaustive and one is exhaustive (P∘O, O∘P, O∘O).
- **Q2.** The replacement mutant `MsmpAsExh2` reads the distinction: it differs from `issue2` on
  SAMPF (`msmp2_differs` [eval]), equals it wherever no part is sampled
  (`msmp2_agrees_off_sampled` [proof]), and is killed at tier 1 (`kill2_MsmpAsExh` [eval]).
  COMPOSE's `MsmpAsObs` equals COMPOSE's `issue` on every input (`msmpAsObs_equiv_issue`
  [proof]), confirming as a theorem the [code] reading of `README-COMPOSE.md` refutation 2.
- **Q3.** COMPOSE's universal results that do not mention `issue` carry over by import; the six
  that do are restated over `issue2` with the same premises and conclusions [proof]. Admission
  equals COMPOSE's on every claim that reads a bound (`admitQ2_eq_on_bound` [proof]) and admits
  nothing against a claim that asserts nothing (`admit_nothing_refused` [proof]); COMPOSE's 12
  Q4 cells are unchanged (`cell4_carry` [eval]).
- **Q4.** `RlowerOnly` stops at tier 1 (P∘S, CANCELS), `RuntagExh` stops at tier 1 (12 cells, the
  measured premise, SAMPF), `RexhAsSmp` passes tiers 1–3 and stops at tier 4 (three separable
  bounds lost), and `RsampRefused` ties with `issue2` through tier 4 [eval, proof]. Tier 5
  reports figures only; the tie goes to the author.
- **All 18 mutants are killed**: 16 at tier 1, `MexhAsSmp2` and `MadmitAny2` by the property each
  flips [eval].
- **Refuted or not matched:** no registered prediction was refuted; every registered theorem
  states the predicted value and builds. As the registration says (§11), the predictions were
  computed before the build from COMPOSE's definitions, so a match tests the arithmetic and the
  universal theorems, not a discovery.
- **Errors found in `README-COMPOSE.md`'s prose** (reported, not edited): CANCEL's issued range
  is `[4, 15]`, not `[2, 15]`; the remark that restricting `tool:separable` to exhaustive run
  parts "would pass tier 1" is false; refutation 1's list of the 9 failing cells names 8.
- `compose2/check.sh` passes every step at the committed tree (`2147e8d6`) and exits 0;
  `../compose/check.sh`, run once by step 8, passes, with everything it runs (deviation 1 records
  the run before the commit).

## The reading and the rule

`reading2 d` reads a claim from its metric and assumption list alone: a proven metric asserts a
bound; an observed metric is read as observed; otherwise `est:no-bound` means nothing is asserted,
`est:lower` a lower bound, `tool:separable` a bound under `Separable`, and no tag an
unconditional bound. `tier1B` checks the issued claim on one input under that reading, against
the executed composite (`holdsB`, `sepB`, `lowerB`, `obsB`). `issue2` is COMPOSE's `issue` with
the assumption list replaced by `dAssm2`: COMPOSE's `dAssm` when the premise is proven and both
parts are proof or exhaustive, `[est:no-bound]` otherwise (`issue2_eq`, [proof] by definition).
Gate, range, conditions, value and metric are COMPOSE's components.

## Q1: the 16 kind cells under `reading2` [eval]

COMPOSE's common stages at four kinds each (P proof, O exhaustive, S sampled at even points, E
estimate); `L = 3` proven on `[0, 8]`; range `[0, 15]` in every cell; composite `comp cfI cgI`,
model `cM`, maxima 4, 3, 1, 0 at (s1, s2) = (G, G), (G, C), (C, G), (C, C). Condition sets: all
8; S1G `{GGG, GGC, CGG, CGC}`; S2G `{GGG, GCG, CGG, CCG}`; GG `{GGG, CGG}`. Each cell is
`cell2_<kf>_<kg>`: the view of the issued claim (metric, value, conditions, assumption), its
reading, and `tier1B`.

| f \ g | proof | exhaustive | sampled | estimate |
|---|---|---|---|---|
| **proof** | proven 4, all, `[]`: bound, holds | estimated 4, S2G, sep: boundSep, holds | estimated 3, S2G, no-bound: nothing | estimated 3, S2G, no-bound: nothing |
| **exhaustive** | estimated 4, S1G, sep: boundSep, holds | estimated 4, GG, sep: boundSep, holds | estimated 3, GG, no-bound: nothing | estimated 3, GG, no-bound: nothing |
| **sampled** | estimated 1, S1G, no-bound: nothing | estimated 1, GG, no-bound: nothing | estimated 0, GG, no-bound: nothing | estimated 0, GG, no-bound: nothing |
| **estimate** | estimated 1, S1G, no-bound: nothing | estimated 1, GG, no-bound: nothing | estimated 0, GG, no-bound: nothing | estimated 0, GG, no-bound: nothing |

All 16 as predicted; `tier1B` is true in all 16. The four bound cells hold with value 4, the
composite's maximum at GGG (`inst_sep_attained`), so they are tight. Against COMPOSE's recorded
table the assumption changes in 12 cells (9 from `tool:separable`, 3 from `[]`); metric, value,
range and conditions are COMPOSE's in all 16 (by `issue2_eq`). Every `nothing` claim has a
nonempty range and condition set, so passing there is not passing by refusal.

## Q1: universal properties [proof]

| hypothesis | theorem | outcome |
|---|---|---|
| — | `issue2_eq` ([proof], by definition): `issue2` is `issue` with the assumptions replaced | holds |
| — | `issue2_agrees_bound` ([proof], by definition): under a proven premise with both parts proof or exhaustive, `issue2 = issue` | holds |
| K3 which kinds chain | `issue2_reading_table`: for an issued claim, `bound` ⇔ P∘P under a proven premise; `boundSep` ⇔ proven premise, both parts proof or exhaustive, one exhaustive; `nothing` ⇔ otherwise; never `lower` or `observed` | holds, exactly the stated conditions |
| K4 tier 1 universally | `issue2_sound_by_kind`: `PartTrue` for both parts, `sn.Valid mg`, a `bound` or `boundSep` reading and `Separable` ⇒ the claim bounds the executed composite at every condition and input | holds with exactly these premises (proved through `issue2_agrees_bound` and COMPOSE's `measComp_sound_under`) |
| K5 tiers 2 and 3 | `kind_no_promotion2`, `observed_never_derived2`, `scope_inter_sound2` ([proof], by definition) | hold |

`PartTrue` is COMPOSE §3.2's truth of a part as a definition: a proof bounds its stage at every
condition of its set, an exhaustive record states the maximum there (`ExhTrue`), a sampled record
states the maximum over some subset of its range (a lower bound), an estimate asserts nothing.

## Q1: COMPOSE's earlier fixtures under `issue2` [eval]

Each theorem states `issue2`'s view (as an equation with `issue`'s where they agree, or `isNone`
for both) and `tier1B` = true, against the executed composite and model of COMPOSE's truth
theorem for that control.

| theorem | input | `issue2` | reading; `tier1B` | equal to `issue`? |
|---|---|---|---|---|
| `fix2_COMPOK` | `pfP`, `pgP`, `snP` | proven 4, `[0, 15]`, all, `[]` | bound; T | yes |
| `fix2_STEP` | `L = 1` declared; `L = 100` proven | refused; proven 100, `[0, 15]`, all | —; bound, T | yes, both |
| `fix2_RANGE` | `pgR` | proven 3, `[0, 13]`, all | bound; T | yes |
| `fix2_LIPRANGE` | `gr`, `pgL`, `snL` | proven 3, `[0, 13]`, all | bound; T | yes |
| `fix2_SCOPEX` | `pgX`, `snX` | refused | —; T | yes |
| `fix2_NONMONO` | monotone declared | refused | —; T | yes |
| `fix2_MONO` | monotone proven | proven 15, `[0, 15]`, all | bound; T | yes |
| `fix2_SCOPECOND` | `pfC`, `pgC` | proven 3, `[0, 15]`, `{GGC, CGC}` | bound; T | yes |
| `sens2_proven` | `snP` | proven 4 | bound; T | yes |
| `sens2_declared` | `L = 3` declared | refused | —; T | yes |
| `sens2_measured` | STEP, `L = 0` measured | estimated 0, `[0, 15]`, all, **no-bound** | nothing; T (as a bound it is false: error 100 at x = 9) | **no**: `issue` gives `[]` |
| `sens2_absent` | `L = 3` absent | refused | —; T | yes |
| `fix2_STAGECOND` | `pfSC`, `pgSC`, `snSC`; `exec` | estimated 1, `[0, 63]`, `{GGG, CGG}`, sep | boundSep; T (`Separable` holds, claim holds) | yes |
| `fix2_FUSE` | the same with `execF` | the same claim | boundSep; T (`Separable` fails) | yes |
| `fix2_RUNCOVER` | `pfRC`, `pgRC` | estimated 3, `[0, 13]`, GG, sep | boundSep; T | yes |
| `fix2_CANCEL` | `pfCA`, `pgCA`, `snCA` | estimated 6, **`[4, 15]`**, GG, sep | boundSep; T (6 ≥ 0) | yes |
| `fix2_SAMPF` | `pfSF`, `pgP`, `snP` | estimated 1, `[0, 15]`, S1G, **no-bound** | nothing; T | **no**: `issue` gives sep |
| `fix2_CANCELS` | `pfCAS`, `pgCA`, `snCA` | estimated 6, `[4, 15]`, GG, no-bound | nothing; T | new fixture |

All as predicted: equal views on 16 of the 18 earlier inputs; on SAMPF and the measured premise the
view differs only in the tag. CANCELS is CANCEL with `f` sampled at even x (value 1).
`truth_CANCELS`: the sampled value 1 is the maximum over the even points and equals the maximum
over `[0, 15]`; `g`'s record (3 over `[1, 8]`) is true; the composite is exact, maximum 0 over the
issued range and over `[0, 15]`. `inst_fuse_conditional`: on FUSE, `sepB` and `holdsB` are both
false, so tier 1 passes only through the `Separable` branch.

## Q3: what carries over [proof, eval]

**Carried unchanged by import, not re-registered** (they do not mention `issue`; `compose/` is
pinned and its check is run): `comp_sound`, `comp_sound_mono`, `cover_of_bound`, `pull_sound`,
`no_bound_without_sensitivity`, `plan_comp_sound`, `rel_comp_sound`, `plan_rel_sound`,
`planIssue_sound`, `stageScope_inter`, `transport_blocks_reaching`, `chain_Transport_Blind`, and
every [eval] result of COMPOSE that does not call `issue`.

**Restated over `issue2`, same premises and conclusions** [proof], each proved by
`issue2_issue` (an `issue2` claim is an `issue` claim with the assumptions replaced) and the
COMPOSE theorem:

| restated | COMPOSE original | outcome |
|---|---|---|
| `issuePP2_sound` | `issuePP_sound` | holds unchanged |
| `measComp2_sound_under` | `measComp_sound_under` | holds unchanged |
| `observed_never_derived2` | `observed_never_derived` | holds unchanged |
| `kind_no_promotion2` | `kind_no_promotion` | holds unchanged |
| `scope_inter_sound2` | `scope_inter_sound` | holds unchanged ([proof], by definition) |
| `whole_ref_some_premise2` | `whole_ref_some_premise` | holds unchanged |

No restatement needed a new premise (C1 holds). Admission: `admitQ2_eq_on_bound` and
`admit_nothing_refused` ([proof], by definition) hold; `cell4_carry`: on FREF-IN, FREF-OUT,
GREF-IN, GREF-OUT × `Blind`, `OverlapX`, `Transport`, `admitQ2` equals `admitQ`: false, false,
false; false, true, true; false, true, false; false, false, true (C2 holds). COMPOSE's Q4 order
and picks are not reopened. COMPOSE's Q5 plan rule does not call `issue` and was not re-run.

## Mutants [eval]

Each `kill2_*` theorem states the output of `issue2` (or `admitQ2`) and the mutant's on the same
input, and they differ; `check.sh` checks that each statement names both.

| mutant | change | control | `issue2` there | mutant there | killed by |
|---|---|---|---|---|---|
| `Mnaive2` | value `e_g + e_f` | COMPOK | proven 4; T | proven 2; F (4) | tier 1 |
| `MLdecl2` | declared `L` read as proven | STEP, `L = 1` | refused | proven 1; F (100) | tier 1 |
| `Mimage2` | `Y` at the exact image | RANGE | proven 3, `[0, 13]` | `[0, 15]`; F at 15 | tier 1 |
| `MlipImage2` | `S` at the exact image | LIPRANGE | proven 3, `[0, 13]` | `[0, 15]`; F at 15 | tier 1 |
| `MnaiveRange2` | `X ∩ Y` as numbers | SCOPEX | refused | proven 3 over `[8, 15]`; F | tier 1 |
| `Mendpoint2` | monotone premise not required | NONMONO | refused | proven 2 over `[10, 11]`; F | tier 1 |
| `Mwide2` | union of conditions | SCOPECOND | proven 3, `{GGC, CGC}`; T | six assignments incl. GGG; F | tier 1 |
| `MsepDrop2` | `tool:separable` dropped | FUSE | boundSep 1; T | estimated 1, `[]`: bound; F | tier 1 |
| `Mcond2` | conditions dropped | STAGECOND | boundSep 1, GG; T | boundSep 1, all; `Separable` holds; F at GGC | tier 1 |
| `MrunImage2` | `Mimage2` on run parts | RUNCOVER | boundSep 3, `[0, 13]`; T | `[0, 15]`; F at 15 | tier 1 |
| `Mobs2` | O∘O labelled observed | CANCEL | boundSep 6; T | observed 6; F (maximum 0) | tier 1 |
| `MobsKeep2` | meet keeping observed | CANCEL, `f` = `pfCAP` | boundSep 6, S2G; T | observed 6; F (0) | tier 1 |
| `MkindMax2` | the stronger part's metric | P∘E | no-bound 3: nothing; T | proven 3: bound; F (4) | tier 1 |
| `MsmpAsExh2` | sampled read as exhaustive | SAMPF | no-bound 1: nothing | boundSep 1, S1G, `Separable` holds; F | tier 1 |
| `MexhAsSmp2` | exhaustive read as sampled | STAGECOND; P∘O, O∘P, O∘O | boundSep 1, holds; boundSep 4, holds | no-bound: nothing; T | flips `issue2_reading_table` (⇐) and tier 4 (`rexhAsSmp_loses_tier4`'s cells) |
| `MestAsExh2` | estimate read as exhaustive | O∘E | no-bound 3; T | boundSep 3; F (4) | tier 1 |
| `MsensAny2` | measured premise tagged as if proven | STEP, `L = 0` measured | no-bound 0; T | estimated 0, `[]`: bound; F (100) | tier 1 |
| `MadmitAny2` | admission ignores the tag | SAMPF, request `⟨[0, 15], 1⟩` | `admitQ2` = false | admitted; request false (4 at x = 1) | flips `admit_nothing_refused` |

18 of 18 killed, as predicted (M1, M2). On the 16 cells (post hoc `mutant_cells` [eval], checking
what the registration stated as information): `MsmpAsExh2` differs from `issue2` exactly on P∘S,
O∘S, S∘P, S∘O, S∘S and fails tier 1 on those five; `MestAsExh2` exactly on P∘E, O∘E, E∘P, E∘O,
E∘E, failing those five; `MexhAsSmp2` exactly on P∘O, O∘P, O∘O, failing none.

## Rivals and decision order

Each rival is `issue2` with one decision changed: `RlowerOnly` tags `est:lower` where the premise
is proven, no part is an estimate and some part is sampled; `RsampRefused` refuses when either
part is sampled; `RuntagExh` drops `est:no-bound`; `RexhAsSmp` reads exhaustive parts as sampled
(the function `MexhAsSmp2`, registered as a rival by the review response). Tier 1 on the 16 cells,
rows f = P, O, S, E, columns g = P, O, S, E (T = `tier1B` true):

| rule | P row | O row | S row | E row | theorem |
|---|---|---|---|---|---|
| `issue2` | T T T T | T T T T | T T T T | T T T T | `cell2_*` |
| `RlowerOnly` | T T **F** T | T T T T | T T T T | T T T T | `rival_lower_table` |
| `RsampRefused` | T T T T | T T T T | T T T T | T T T T | `rival_refused_table` (refuses the 7 sampled cells) |
| `RuntagExh` | T T **F F** | T T **F F** | **F F F F** | **F F F F** | `rival_untag_table` |
| `RexhAsSmp` | T T T T | T T T T | T T T T | T T T T | `rexhAsSmp_tier1` |

`RlowerOnly` fails at P∘S ("at least 3" at S2G; the maximum is 1 at GCG and CCG) and on CANCELS
("at least 6"; the maximum is 0, `rival_lower_CANCELS`): a lower bound does not compose even from
a true and tight sampled part. `RuntagExh` also fails on the measured premise and SAMPF and holds
on CANCELS (6 ≥ 0) (`rival_untag_sens`). `RsampRefused` issues `issue2`'s claim on every earlier
fixture except SAMPF and CANCELS, which it refuses, with `tier1B` true throughout
(`rival_refused_fixtures`). `rivals_tier23` [proof]: every claim of the four rivals has `KD`'s
metric, is not observed, is no stronger than either part and has a nonempty range and condition
set.

| tier | `issue2` | `RlowerOnly` | `RsampRefused` | `RuntagExh` | `RexhAsSmp` |
|---|---|---|---|---|---|
| 1 | pass | **stop**: P∘S, CANCELS | pass | **stop**: 12 cells, measured premise, SAMPF | pass (16 cells) |
| 2 | pass | — | pass | — | pass |
| 3 | pass | — | pass | — | pass |
| 4: true composites refused on RANGE, LIPRANGE, SCOPECOND, P∘O, O∘P, O∘O | 0 | — | 0 | — | **3** (no bound on P∘O, O∘P, O∘O): stop |
| 5: `Part` fields read [code] | 4 | — | 4 | — | — |
| 5: `if` expressions in the definitions the rule adds, COMPOSE's `dAssm` included [code] | 2 (`dAssm2`, `dAssm`) | — | 3 (its own, then `issue2`'s 2) | — | — |

`tier4_table`: on RANGE, LIPRANGE and SCOPECOND all five rules issue the same proven claim, true;
on the three separable cells `issue2`, `RlowerOnly`, `RsampRefused` and `RuntagExh` issue the same
true `boundSep` claim. `rexhAsSmp_loses_tier4`: there `RexhAsSmp` issues `est:no-bound` claims.

**Outcome, as predicted (R1, R2, R3 hold): `issue2` and `RsampRefused` tie through tier 4.** They
differ only where a part is sampled (the 7 cells, SAMPF, CANCELS), where neither asserts a bound.
Tier 5 does not rank (review response 2): both rules read all four `Part` fields (kind, value,
range, conditions); counted as above, `RsampRefused` has one more `if`. These figures are reported,
not used to decide. The counting rule for the second figure was fixed at build time (deviation 12).
The tie goes to the author.

## Vacuity [eval]

- `inst_sep_attained`: in P∘O, O∘P and O∘O the issued 4 is the composite's maximum at GGG, and
  GGG is in each condition set.
- `inst_fuse_conditional`: the conditional reading is load-bearing on FUSE.
- The 16 cells contain all three readings `issue2` produces (bound 1, boundSep 3, nothing 12);
  every rival but `RsampRefused` and `RexhAsSmp` fails `tier1B` on some registered input, and so
  do 16 of the 18 mutants.
- SAMPF, SAMPG and CANCELS are true lower bounds (`truth3_parts`, cited; `truth_CANCELS`). Truth
  comes from the stage functions and `comp`, `exec`, `execF`, never from a rule.

## Checks

`compose2/check.sh`, run from `compose2/` (Lean 4.36.0, no Mathlib), at the committed tree
(`2147e8d6`):

1. Bans in the 6 Lean files of `compose2/`: no `native_decide`, `bv_decide`, line-leading
   `axiom`, or the word for an unfinished proof (assembled at run time). Passed.
2. Everything outside `research/` unchanged against `fee578ce`. Passed.
3. Unchanged against `79262564`: every file of `compose/`, the inputs `compose/check.sh` pins (the
   parent's Lean inputs and its `check.sh`, `p1a-check.sh`, `p2/check.sh`, `s2set/check.sh`;
   `weakest/`'s and `location/`'s modules, Lake files, `Axioms.lean` and `check.sh`),
   `PREREG-COMPOSE.md`, `PREREG-COMPOSE-AMEND.md`, `README-COMPOSE.md`. `PREREG-COMPOSE2.md`
   unchanged against `22c8c788`, and its text at `d8f2263c` a prefix of it. Passed.
4. No untracked file among those inputs, the registration files, or in `compose2/`. Passed
   (deviation 1).
5. `lake build`: no product module compiled, product `.olean` hashes unchanged. Passed.
6. `check-axioms.py`: 94 reports accepted, axioms within `propext`, `Classical.choice`,
   `Quot.sound` (81 registered including 18 mutant kills, 12 helper lemmas, 1 post hoc). The
   registered section of `Axioms.lean` equals the 81 names enumerated in the script, and the whole
   list equals the theorems declared. Non-equivalence guard: every `kill2_*` statement names
   `issue2` or `admitQ2` and the mutant. Passed.
7. Negative control in a temporary directory: `forged_compose2` (SAMPF's `issue2` claim read as a
   bound, which is false), closed by the unfinished-proof keyword, is reported as depending on its
   axiom and rejected. Passed.
8. `../compose/check.sh`, once: its own steps (153 reports, 133 registered names), and
   `../location/check.sh` with everything it runs. All passed.

The script exits 0. Of the 81 registered theorems, 15 are [proof] and
66 [eval]. These checks establish that the stated theorems are proved; the [eval] theorems are
about the named finite fixtures, and the [proof] theorems are universal over the toy model on
`Nat`, not over real hardware, toolchains or lowered code [hyp].

## Deviations

1. **Step 4 before the commit.** `compose2/` is untracked when the check runs before the commit,
   so step 4 fails; the script records it, runs every later step, and exits nonzero. After the commit
   (`2147e8d6`) the whole check was re-run and every step passed; the results above are that run.
2. **Registration pin.** §10 step 3 pins `PREREG-COMPOSE2.md` "against the commit that adds it,
   and an amendment against its own commit". The review response was appended to the same file at
   `22c8c788`, so the file is pinned against `22c8c788`, and the check also requires its
   `d8f2263c` text to be a prefix of it.
3. **`RexhAsSmp` is `MexhAsSmp2`** under the rival's name, so one function is both a mutant and a
   rival, as the review response describes. `kill2_MexhAsSmp` and
   `rexhAsSmp_loses_tier4` therefore state the same fact twice; they are not independent evidence.
   The tier-4 count itself is relative to `issue2`'s output: a rule is counted as refusing where it
   answers `est:no-bound` and `issue2` issues a true bound, so `issue2` scores 0 by construction.
   With these candidates the conclusion is the same, but a rule issuing a true bound where `issue2`
   does not would not be credited.
4. **Extended statements.** `tier4_table` covers the review response's six inputs: all five rules
   on the three proof inputs, the four other candidates on the separable cells; `RexhAsSmp`'s
   separable cells are `rexhAsSmp_loses_tier4`. `rivals_tier23` covers `RexhAsSmp` as well as the
   three rivals of §9. `kill2_MexhAsSmp` states both the reading flip on STAGECOND and the three
   separable cells.
5. **Form of `rivals_tier23`**, left open: a predicate `Tier23` (the metric is `dMetric KD`'s, not
   observed, no stronger than either part; nonempty range and condition set) for every issued
   claim of each rival.
6. **How a kill states the difference.** Every kill theorem states both outputs; the difference is
   between two distinct stated values (or a refusal and a claim), with an explicit `≠` only in
   `kill2_Mnaive` and `msmp2_differs`. The check's guard reads the names, not the difference.
7. **Rule details the registration did not give.** `MsensAny2` rewrites only a measured premise
   to proven, and only for the tag (`measAsProven`; written as a plain function because a
   `Sens.`-prefixed name in this namespace is not found by dot notation). `MadmitAny2`'s control
   uses `Transport` and no refutation (request `qSF`). The relabelling mutants share `relabelK`.
   `RlowerOnly`'s tag is decided by `dAssmLower`.
8. **Helper definitions not in the registration:** `readingOf`, `metricK`, `assmK`, `Rule`,
   `fParts`, `gParts`, `grid`, `t1grid`, `diffGrid`, `noneGrid`, `q4cells`, `rules5`, `Tier23`,
   `r415`, `qSF`.
9. **Theorem count.** `--count` is 94: the 12 helper lemmas are theorems too.
10. **One post-hoc theorem**, `mutant_cells`, written after the registered theorems built. It
    checks the §5.4 statements the registration made as information only; it is not registered.
11. **Coverage of `RexhAsSmp`'s tier 1**: the 16 cells, as registered, and STAGECOND through
    `kill2_MexhAsSmp`; not the other earlier fixtures.
12. **Tier-5 counting rule**, fixed at build: `Part` fields read anywhere in the rule's
    definition, and `if` expressions in the definitions the rule adds over COMPOSE's shared
    components (`gate`, `assemble`, `dRange`, `dCond`, `dValue`, `dMetric`, `KD`), with COMPOSE's
    `dAssm` counted because the tag depends on it. [code] `RsampRefused`'s three `if` expressions
    include `issue2`'s two, so the difference is one.
13. No file was edited outside the editor; `compose2/lake-manifest.json` is generated by Lake.
    Lean reports deprecation warnings for `if_pos`/`if_neg` in two proofs; they do not affect the
    result.

## Author decisions

- **Adopt `issue2` or `RsampRefused`** (the tie through tier 4): does a composite candidate with a
  sampled part get a claim that asserts no bound, or no claim? Tier 5's figures (4 fields each; 2
  against 3 `if` expressions) are reported, not used to decide.
- **How "asserts nothing" is encoded**: the `est:no-bound` assumption string, a field of the
  claim, or a metric of its own; and whether the three separable cells get a metric of their own.
- **Whether admission reads the reading** (`issueFor2`), so that no request is admitted against a
  claim that asserts nothing; COMPOSE's `issueFor` does not (`kill2_MadmitAny`).
- **Whether a measured sensitivity premise** is ever accepted for a bound (here never).
- **The tier-4 comparison set** now holds the separable cells (review response 1), so the order
  itself stops `RexhAsSmp`; whether to keep it so is the author's.
- **The tag names** `est:no-bound` and `est:lower`, as vocabulary.

## Errors found in `README-COMPOSE.md`'s prose

Reported here; `README-COMPOSE.md` is not edited, and no COMPOSE theorem depends on these.

1. **CANCEL's issued range.** Its Q2 table gives `[2, 15]`; it is `[4, 15]` (`fix2_CANCEL`,
   which states the view and equals `issue`'s): at x = 2 and 3 the ball `[0, 2]` leaves `[1, 8]`.
2. **The restriction remark.** Its decision-order section says that restricting `tool:separable`
   to cells whose run parts are exhaustive "would pass tier 1 on these fixtures". It does not.
   Under `reading2` the closest registered rule, `RuntagExh`, fails. It is not
   the same rule: on O∘E and E∘O it tags `[]` where the remark's literal restriction keeps the sep
   tag, and the literal restriction is false there under either reading. `RuntagExh` fails on 12 cells (`rival_untag_table` [eval]). Under
   COMPOSE's own reading it fails on 9 cells: the restriction changes only the tags, so the claims
   keep the values and scopes of COMPOSE's cells, which are false on P∘S, O∘S, O∘E, S∘P, S∘O,
   S∘S, S∘E, E∘O and E∘S (`cell3_*` [eval], cited) on a composite that is separable by
   construction; untagged, the seven claims with a sampled part read as unconditional bounds, and
   O∘E and E∘O keep the tag. The last step is [code]: COMPOSE's reading is not a Lean function.
   (The review response calls these "the 9 cells with a sampled part"; 7 of them have one.)
3. **Refutation 1's cell list.** It says the failing cells are "every cell with a sampled part,
   and E ∘ O: 9 of the 16 cells". That names 8; O∘E (`cell3_O_E`: `tool:separable`, false) is
   the ninth.

## Out of scope

As registered (§13): any reinterpretation of COMPOSE's results; plans whose stages carry run
records; lower bounds for composites beyond the counterexamples (P∘S, CANCELS); the location
inside a soundness result and the correspondence between a generated library and its evidence,
both studied elsewhere in the project; numerics, input-dependent error inside a part's claim,
selection over composite asks, transfers along a plan; the link from the toy stages to lowered
code [hyp].

This is research only. The product is unchanged.
