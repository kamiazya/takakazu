# Composite condition sets computed from per-stage execution records: results

Research only. **The product is unchanged**: nothing outside `research/` differs from `fee578ce`,
and `condsOf`, `issueB`, `admitQB`, the rivals and the mutants exist only in `bridge/`.
Registration: `PREREG-BRIDGE.md`, its body added at commit `f306b366` and its "Review response"
section added at `5d97c570` and completed at `1ca8eda4`; the file is pinned at `1ca8eda4`, and its
`f306b366` text is required to be a prefix of it. Where the review response and the body differ,
the review response is followed (115 registered names, `adm_chain_L1_L2` restricted to `TBlind`,
`Known1` and `Known2`, `knownCond_not_monotone` in Q3, B3 split by level, §7 as this study's own
decision order, transfers for exhaustive pieces only, five universals without a flipping input).
Code: the Lake package `bridge/` (library `Bridge`, namespace `EvidenceContracts.Bridge`), which
requires `compose2/` by path and through it `compose/`, `location/`, `weakest/` and the parent
package, and reuses their modules unchanged. LOCATION, COMPOSE and COMPOSE2 are pinned at
`1bb40919`; their results stand as recorded and are not re-read.

Labels: **[proof]** a universal theorem of `Bridge`, checked by Lean with the standard axioms
only; **[eval]** a theorem about named finite fixtures, closed by kernel evaluation
(`decide +kernel`): checked, but only about those fixtures; **[exh]** the same over a stated
finite set; **[code]** a property of the code as written; **[hyp]** not established here. Nothing
here is a measurement: no GPU or CPU run was made, and no generated code was executed. "Built"
means elaborated and kernel-checked by Lean; "structure checked" means the script's checks of
names and statements.

## Results in short

- **Q1.** A part's condition set can be computed from its execution record (`condsOf`). With
  complete records whose declared sets are the cylinders the records give, the computed composite
  at L2 `[s]` **is** COMPOSE2's composite of the declared parts (`bridge_eq_compose` [proof]). L1
  computes a strictly smaller set, L3 a strictly larger one (a union of claims, each with its own
  value). Where the per-stage record is missing or carries normalised identity only, nothing is
  issued, while the declared set issues a false claim; read at L0, the summary gives the declared
  set and the claim over it is false (`cx_missing`, `cx_summary`, `cx_norm` [eval]).
- **Q2.** L1, L2 and L3 pass tier 1 on all 18 of their grid cells; L0 fails on SILENTG and MISSG
  (`cellB_*` [eval]). Universally, L1–L3 are sound under true records, proved level data, a valid
  premise, a bound reading and `Separable` (`bridge_sound` [proof]), and L0 is unsound for every
  summary function (`L0_unsound_any_summary2` [proof]).
- **Q3.** For soundness the refutation's own record is not needed: `TBlind` (COMPOSE's
  `Transport` as built) admits no false request on the seven controls. To admit true requests it
  is: `Known2` admits ROUT and GROUT only by reading the refutation's per-stage record, the
  request's and the refuted stage's dependency set. A refutation observed outside the claim's
  conditions is not irrelevant by that fact (ROUTAG refutes the request); `KnownCond`, which uses
  the claim's conditions, admits ROUTAG's false request, and it is not monotone in the level
  (`knownCond_not_monotone` [eval]).
- **Q4.** `RtrustDecl`, `Runion` and `RenvOnly` stop at tier 1; L1, L2 and L3 pass tiers 1–3; tier
  4 ranks L3 first (30 admissions), L2 second (22), L1 third (6), with proved inclusions. **Pick:
  L3**, no tie; tier 5 reports figures only.
- **All 10 mutants are killed** on their registered controls [eval].
- **Refuted:** no registered prediction of the build was refuted; every registered theorem states
  the predicted value and builds. One prediction of the body was refuted by the review before the
  build: `adm_chain_L1_L2` for "any rule" is false for `KnownCond`; the counterexample is
  registered and now checked (`knownCond_not_monotone`). As the registration says (§11), the
  predicted values were computed before the build from the definitions, so a match tests the
  arithmetic and the universal theorems, not a discovery.
- `bridge/check.sh` passes every step except step 4, which fails because `bridge/` is not yet
  committed (deviation 1); the script then exits nonzero, as designed. `../compose2/check.sh`, run
  once by step 8, passes with everything it runs.

## The model

A recorded part (`RPart`) is COMPOSE's `Part` without its condition set, with the record of the
run behind it (`XRec`: the environment summary, the per-stage assignment or `none`, the identity of
the executed stage text against the subject or `none`), a proof's explicit scope, and the declared
set, which only `declPart` and the rival `RtrustDecl` read. `piecesB s L p` yields, at a level:
nothing unless the identity passes LOCATION's carry table as a gate (`gateId`: proofs along every
relation, runs along bytes only); a proof's piece over its scope's set; at L0 the cylinder of the
summary; above L0 nothing without a per-stage record ρ, and otherwise `{ρ}` (L1), agreement with ρ
on `D` (L2), or L2's piece plus one piece per usable transfer of the part's stage, at value
`v + δ` over the transfer's destination (L3, exhaustive pieces only). `condsOf` is the union of the
pieces' sets; `issueB` is COMPOSE2's `issue2` on every pair of pieces. Record truth (`RecTrue`)
and the proved level data (`LvlOK`: nothing at L0, `s ∈ D` at L2, `s ∈ D` and the transfers'
bounds at L3) are stated as premises, not assumed.

Grid levels: L2 `D = [s]`; L3 `D = [s]` with `T_f = T_g = [(cpu, gpu, 1)]`, proved on the parts'
ranges and false with δ = 0 (`transfer_fixture2` [exh]). Truth of every composite is `comp cfI cgI`
against `cM` (maxima 4, 3, 1, 0 at (s1, s2) = (G, G), (G, C), (C, G), (C, C); COMPOSE's
`truth1_COMPOK`, cited). Every grid record is true of its run under `sumReq` (`truthB_*` [eval]);
NORMG's record is true of `tA'`, which is normEq to the subject `tA`, not byte-equal, and runs
differently at gpu (`gT tA .gpu 1 ≠ gT tA' .gpu 1`). Condition sets, over
`GGG, GGC, GCG, GCC, CGG, CGC, CCG, CCC` (s0, s1, s2): S1G `{GGG, GGC, CGG, CGC}`, S1C
`{GCG, GCC, CCG, CCC}`, S2G `{GGG, GCG, CGG, CCG}`, S2C `{GGC, GCC, CGC, CCC}`, GG `{GGG, CGG}`.

## Q1: computed against declared sets

| hypothesis | prediction | outcome |
|---|---|---|
| B1 complete records give COMPOSE's intersection | `bridge_eq_compose` [proof] under the registered premises | **holds** with exactly these premises (`CompleteRec`: gate passed; a proof declares its scope's set; a run has `stages = some ρ` and declares `cyl s (ρ.at s)`) |
| B2 single-piece levels intersect | `issueB_cond_inter` ([proof], by definition) at L0–L2; `issueB_cond_sub` [proof] at every level | both **hold** |
| B3 (split by level) | missing / normalised: computed ∅, declared S2G with a false claim; summarised: L2 S2C ≠ S2G, L0 = S2G with a false claim | **holds**, all halves (`cx_*`) |
| B8 the gate needs the identity record | `pieces_gate` ([proof], by definition), `missing_refused` ([proof], by definition) | both **hold** |

The counterexamples [eval]:

| record | `condsOf` | declared | composite of declared parts | computed composite |
|---|---|---|---|---|
| complete (`gOr`, BOTHGPU) | GG at L2 | GG | 4 @ GG, holds | 4 @ GG, holds (`cellB_BOTHGPU_L2`, `bridge_eq_compose`) |
| missing (`gMiss`, `cx_missing`) | ∅ at L2 | S2G | 3 @ S2G, **false** (4 at GGG, CGG) | none |
| summarised (`gSil`, `cx_summary`) | L0: S2G; L2: S2C | S2G | 3 @ S2G, **false** | L0: 3 @ S2G, **false**; L2: 3 @ S2C, holds |
| normalised only (`gNorm`, `cx_norm`) | ∅ (`carryRule .exhaustiveRun .norm ≠ .yes`) | S2G | 3 @ S2G, **false** | none |

## Q2: the grid [eval]

Each `cellB_<FIX>_<L>` states the views of `issueB cmf cmg Lf Lg rf rg snP` in its order and
`tierB`. Every claim has metric `maxErrorEstimated`, range `[0, 15]` and assumptions
`[tool:separable]`, so it reads `boundSep`; the composite is `comp cfI cgI`, so `Separable` holds
and tier 1 is `holdsB`. "v @ X" is a claim of value v over X; T/F is `tierB`.

| fixture (f, g) | L0 | L1 | L2 | L3 |
|---|---|---|---|---|
| BOTHGPU (`fOr`, `gOr`) | 4 @ GG; T | 4 @ `{GGG}`; T | 4 @ GG; T | 4 @ GG; T |
| SILENTG (`pfR`, `gSil`) | 3 @ S2G; **F** | 3 @ `{GGC}`; T | 3 @ S2C; T | 3 @ S2C, 4 @ S2G; T |
| MISSG (`pfR`, `gMiss`) | 3 @ S2G; **F** | none; T | none; T | none; T |
| PARTIAL (`fOr`, `gPart`) | 4 @ GG; T | none; T | none; T | none; T |
| NORMG (`pfR`, `gNorm`) | none; T | none; T | none; T | none; T |
| TRANSF (`fTr`, `pgR`) | 1 @ S1C; T | 1 @ `{CCC}`; T | 1 @ S1C; T | 1 @ S1C, 4 @ S1G; T |

All 24 cells as predicted (B7 holds). L0 fails where the summary says gpu and s2 ran at cpu: the
cpu value 0 is applied at gpu, where the stage's error is 1 (maximum 4 at GGG and CGG against
value 3). L0 is right on PARTIAL, where L1–L3 issue nothing: requiring per-stage records on both
parts refuses a true composite when one record was not kept. NORMG issues nothing at any level.

| hypothesis | prediction | outcome |
|---|---|---|
| B4 L1–L3 are sound | `toPart_bound_L1/L2/L3`, `bridge_sound` [proof] with `RecTrue`, `LvlOK`, `sn.Valid mg`, a `bound`/`boundSep` reading, `Separable` | **hold** with exactly these premises; `sum` is arbitrary; the L3 transferred piece's bound comes from `TrOK` and `dist_triangle` |
| B5 L0 is unsound for every summary | `L0_unsound_any_summary2` [proof] | **holds**: from the run ⟨gpu, GCG⟩ with its per-stage record kept, value 0; if `sum` gives gpu, `f` (`cfI`) fails at GGG; if cpu, the mirror `g` (`ggI`) fails at CCC |
| B6 the levels form a chain | `condsOf_chain_L1_L2`, `condsOf_chain_L2_L3`, `L2_all_iff_L1` [proof]; `adm_chain_*` [proof]; `strict_adm` [eval] | **hold** (the two `condsOf` chains and `adm_chain_L2_L3` without the premise `s ∈ D`, deviation 4) |
| B7 the grid | the 24 cells above | **holds** |

## Q3: refutations with a location record [eval]

The claim is BOTHGPU at L2: one claim, 4 @ GG over `[0, 15]`, `vf = vg = 1`. Each control is one
refutation (bound 1) and one request with `stages = some GGG`, run ⟨gpu, GGG⟩, bound 4, range
`[0, 15]` (GROUT: `[10, 15]`). Each cell is `cellR_<CTL>_<rule>`: `admitQB ρ cmf 1 1 dsQ3 [r] q`.
A = admitted, R = refused; ✓ = what the truth warrants (`truthR_*`: each refutation genuine at its
observed location, each request's truth from its control's composite).

| control | refutation (part, point, observed at) | inside GG? | request | TBlind | Known1 | Known2 | KnownCond |
|---|---|---|---|---|---|---|---|
| RIN | f, 3, GGG (`fBadG`, error 5) | yes | F (15 at x = 3) | R ✓ | R ✓ | R ✓ | R ✓ |
| RNONDEP | f, 3, CGG (`fBadG`) | yes | F | R ✓ | **A ✗** | R ✓ | R ✓ |
| ROUT | f, 3, GCG (`fBadC`) | no | T (max 4) | R (true refused) | A ✓ | A ✓ | A ✓ |
| ROUTAG | f, 3, GGC (`fBadG`) | no | F | R ✓ | **A ✗** | R ✓ | **A ✗** |
| GROUT | g, 5, GGC (`gBadC`, error 10) | no | T (max 4 on `[10, 15]`) | R (true refused) | A ✓ | A ✓ | A ✓ |
| RSUMF | f, 3, no record (ran GGG) | — | F | R ✓ | R ✓ | R ✓ | R ✓ |
| RSUMT | f, 3, no record (ran GCG) | — | T | R (true refused) | R (true refused) | R (true refused) | R (true refused) |

All 28 cells as predicted (R1 holds). `req_summary_refused`: RIN's request without a per-stage
record, with no refutation, is refused under all four rules. `knownCond_not_monotone` (review
response B1): with RNONDEP's refutation, under the L1 claim (`{GGG}`) `KnownCond` admits the
false request at GGG, under the L2 claim (GG) it refuses it; `Known2` refuses it under both.

| hypothesis | theorem | outcome |
|---|---|---|
| R2 | `refute_elsewhere_uninformative` [proof]: replacing a stage's implementation at a location the request does not run leaves the composite at the request unchanged | **holds** |
| R3 | `summaryOnly_twin_ref` ([proof], by definition): equal `ref`, equal summary, no record ⇒ the same verdict from every rule, for every request and claim | **holds** |
| R4 | `admitQB_needs_req_stages`, `admitQB_in_cond` ([proof], by definition), `req_summary_refused` [eval], `admitQB_sound` [proof] | all **hold** |
| — | `known2_blocks_agreeing` ([proof], by definition), `known2_skip_disagree` [proof], `chain_known1_known2`, `chain_known2_tblind` ([proof], by definition) | all **hold** |

Q3's order (LOCATION's): tier 1 (B-loc) stops `Known1` (RNONDEP, ROUTAG) and `KnownCond`
(ROUTAG); tier 2 (B-indep) is passed by `TBlind` and `Known2`; tier 3 is the author's reading of
"a part refutation applies". For information only, not as the decision: true requests refused on
the seven controls, `TBlind` 3 (ROUT, GROUT, RSUMT), `Known2` 1 (RSUMT).

## Mutants [eval]

Each `killB_*` theorem states the registered output (`issueB` at the stated level, or `admitQB`)
and the mutant's on the same input; they differ, and the mutant's output fails `tierB` or admits a
false request. `check.sh` reads each kill statement and requires it to name `issueB` or `admitQB`,
the mutant, and a `tierB … = false` or `reqTrueB … = false`. The last column is the property the
registration says each mutant flips; that the mutant violates it is a [code] reading, shown on the
control, not a separate theorem.

| mutant | change | distinguishing input | registered there | mutant there | flips |
|---|---|---|---|---|---|
| `MdeclD` | L2 with `D = []` | L2, SILENTG | 3 @ S2C; T | 3 @ all; **F** at GGG | `toPart_bound_L2` (`s ∈ D`), `bridge_sound` |
| `MsumAsStages` | missing per-stage record → summary cylinder | L2, MISSG | none | 3 @ S2G; **F** | `missing_refused` |
| `MnormAsByte` | gate accepts `norm` for runs | L2, NORMG | none | 3 @ S2G; **F** | `pieces_gate`, `bridge_sound` |
| `MsemAsByte` | gate accepts `sem` for runs | L2, (`pfR`, `gSem`) | none | 3 @ S2G; **F** | `pieces_gate` |
| `MnoIdent` | missing identity read as byte | L2, (`pfR`, `gNoId`) | none | 3 @ S2G; **F** | `pieces_gate` |
| `MtransferRaw` | transferred piece keeps `v` | L3, SILENTG | 3 @ S2C, 4 @ S2G; T | 3 @ S2C, 3 @ S2G; **F** at GGG | `toPart_bound_L3` |
| `MoneSide` | `f`'s computed set for both parts | L2, SILENTG | 3 @ S2C; T | 3 @ all; **F** | `issueB_cond_sub` |
| `MadmitNoCond` | admission without `d.cond σu` | SILENTG's L2 claim, request `[0, 15]`, bound 3, GGG | R | A; request **false** (4) | `admitQB_in_cond` |
| `MreqSummary` | request without record read at `Assign.const requested` | TRANSF's L2 claim (1 @ S1C), RQSIL: bound 1, run ⟨cpu, CGC⟩, no record | R | A (CCC ∈ S1C); request **false** (3 at CGC) | `admitQB_needs_req_stages` |
| `MknownNoneSkip` | `Known2` skips a refutation without a record | `Known2`, RSUMF | R | A; request **false** | `known2_blocks_agreeing` |

10 of 10 killed, each by its own control (M1 holds). `gSem` and `gNoId` are used only here; their
records are true of their runs (post hoc `truth_kill_fixtures`).

## Universals without a flipping input

No registered mutant violates these five, and no other input is registered that would; this is a
gap, not covered by another theorem: `toPart_bound_L1`, `proofAll_pieces`, `admitQB_sound`,
`rivals_tier2` and `refute_elsewhere_uninformative` (ROUTAG violates its premise rather than
flipping it, review response N2). The other universals take their evidence as registered (§6): the
mutant kills, the three counterexamples (`bridge_eq_compose`), the L0 cells of SILENTG and MISSG
(`L0_unsound_any_summary2`), `strict_adm` and `inst_L2_wider` (the chains, `L2_all_iff_L1`), and
the `Known1` cells of RNONDEP and ROUTAG (`known2_skip_disagree`, `chain_*`). As in LOCATION's
amendment N1, a property marked "by definition" takes its evidence from those, not from the
theorem.

## Rivals and decision order (§7, this study's own order)

Each rival keeps `issue2` and changes one decision: `RtrustDecl` uses the declared sets
(`declPart`); `Runion` replaces both L2 pieces' sets by `condsOf f ∪ condsOf g`; `RenvOnly` is
`issueB` at L0. Tier 1 on the six fixtures (`rival_decl_table`, `rival_union_table` [eval];
`RenvOnly`'s row is the L0 column above):

| candidate | BOTHGPU | SILENTG | MISSG | PARTIAL | NORMG | TRANSF |
|---|---|---|---|---|---|---|
| L1, L2, L3 | T | T | T | T | T | T |
| `RenvOnly` | T | **F** | **F** | T | T | T |
| `RtrustDecl` | T (4 @ GG) | **F** (3 @ S2G) | **F** (3 @ S2G) | T (4 @ GG) | **F** (3 @ S2G) | T (1 @ S1C) |
| `Runion` | T (4 @ six assignments) | **F** (3 @ all) | T (none) | T (none) | T (none) | **F** (1 @ all) |

Request grid: every assignment, bounds 1, 3, 4, range `[0, 15]`, the assignment as the request's
record, run ⟨gpu, σ⟩, no refutation; 18 of its 24 requests are true (`tier4_admits` [eval]):

| candidate | admitted per fixture | total | false admissions |
|---|---|---|---|
| L1 | 1, 2, 0, 0, 0, 3 | 6 | none |
| L2 | 2, 8, 0, 0, 0, 12 | 22 | none |
| L3 | 2, 12, 0, 0, 0, 16 | 30 | none |
| `RenvOnly` | 2, 8, 8, 2, 0, 12 | 32 | SILENTG, MISSG: (GGG, 3), (CGG, 3) |
| `RtrustDecl` | 2, 8, 8, 2, 8, 12 | 40 | SILENTG, MISSG, NORMG: (GGG, 3), (CGG, 3) |
| `Runion` | 6, 16, 0, 0, 0, 24 | 46 | SILENTG: (GGG, 3), (CGG, 3); TRANSF: (GGG, 1), (GGG, 3), (GGC, 1), (CGG, 1), (CGG, 3), (CGC, 1) |

| tier | L1 | L2 | L3 | `RenvOnly` | `RtrustDecl` | `Runion` |
|---|---|---|---|---|---|---|
| 1 soundness of claims and admissions | pass | pass | pass | **stop**: SILENTG, MISSG | **stop**: SILENTG, MISSG, NORMG | **stop**: SILENTG, TRANSF |
| 2 no promotion, none observed (`rivals_tier2` [proof]) | pass | pass | pass | — | — | — |
| 3 records on both parts (`missing_refused`, `pieces_gate`, `tier3_missing`) | pass | pass | pass | — | — | — |
| 4 proved inclusion, then fewest true requests refused | 3rd (6) | 2nd (22) | **1st** (30) | — | — | — |
| 5 record fields read [code], figures only | `kind`, `value`, `range`, `ident`, `scope`, `stages` | the same and `D` | the same, `D` and `T` | — | — | — |
| 5 branches of `piecesB` reached on the six fixtures [code], figures only | 4: gate refusal, proof, missing record, L1 | 4: the same with L2 for L1 | 4 with L3 for L1, plus the transfer branch (it yields a piece on SILENTG and TRANSF) | — | — | — |

Tier 4's inclusions are proved: `adm_chain_L1_L2` for `TBlind`, `Known1`, `Known2` and every
request and refutation list; `adm_chain_L2_L3` for every rule, `KnownCond` included (the L2
composite's claims are among L3's). Both strict (`strict_adm`): L2 admits the true (CGG, 4) on
BOTHGPU and L1 does not; L3 admits the true (GGG, 4) on SILENTG and on TRANSF and L2 does not.
`tier3_missing`: on MISSG, PARTIAL and NORMG, L1–L3 issue nothing, `RtrustDecl` issues on all
three, `RenvOnly` on MISSG and PARTIAL. `rivals_tier2` covers the three rivals and `issueB` at
every level: every claim is an output of `issue2` on parts of the recorded kinds, so it is not
observed and is no stronger than either part.

**Outcome, as predicted (D1 holds): L3**, whose default without transfers is L2 and, with every
stage depended on, L1 (`L2_all_iff_L1`). No tie; tier 5 was not needed and is reported only. The
pick rests on the transfers of the grid, which a part record must carry and someone must prove.

## Vacuity [eval]

- `inst_transfer`: SILENTG at L3 uses a transfer with δ = 1; its second claim, 4 @ S2G, is tight
  (maximum 4 at GGG); L2 refuses the true request (GGG, 4), L3 admits it.
- `inst_L2_wider`: on BOTHGPU, L2's set has two assignments and L1's one; both hold; the value 4
  is attained at CGG, which L2 adds.
- `inst_refute_elsewhere`: ROUT's refutation is genuine (error 5 at cpu, x = 3), observed at
  GCG ∉ GG; the request at GGG is true and `Known2` admits it.
- Every grid record is true of its run; every false cell is false against `comp cfI cgI`, never
  against a rule; each rival and each mutant fails on a registered input, so `tierB` is not
  trivially true. Three cells that should fail were stated as theorems in a scratch file outside
  the tree and rejected by `decide` (SILENTG L0 passing tier 1; SILENTG L2 with value 2; `Known1`
  refusing RNONDEP).

## Checks

`bridge/check.sh`, run from `bridge/` (Lean 4.36.0, no Mathlib), on the tree of `1ca8eda4` with
`bridge/` and this file added and not committed:

1. Bans in the 6 Lean files of `bridge/`: no `native_decide`, `bv_decide`, line-leading `axiom`,
   or the word for an unfinished proof (assembled at run time). Passed.
2. Everything outside `research/` unchanged against `fee578ce`. Passed.
3. Unchanged against `1bb40919`: every file of `compose2/`, `compose/`, `location/`, `weakest/`;
   the parent's Lean inputs and its `check.sh`, `p1a-check.sh`, `p2/check.sh`, `s2set/check.sh`;
   `PREREG-LOCATION.md`, `PREREG-LOCATION-AMEND.md`, `README-LOCATION.md`, `PREREG-COMPOSE.md`,
   `PREREG-COMPOSE-AMEND.md`, `README-COMPOSE.md`, `PREREG-COMPOSE2.md`, `README-COMPOSE2.md`.
   `PREREG-BRIDGE.md` unchanged against `1ca8eda4`, its `f306b366` text a prefix of it, and its
   review response section present. Passed.
4. No untracked file among those inputs, the registration, or in `bridge/`. **Failed**: the 11
   files of `bridge/` are untracked (deviation 1). Recorded; the later steps ran.
5. `lake build`: no product module compiled, product `.olean` hashes unchanged; no research module
   of the earlier studies rebuilt. Passed.
6. `check-axioms.py`: 148 reports accepted, axioms within `propext`, `Classical.choice`,
   `Quot.sound` (115 registered including 10 mutant kills, 32 helper lemmas, 1 post hoc). The
   registered section of `Axioms.lean` equals the 115 names enumerated in the script, and the
   whole list equals the theorems declared. Kill guard: every `killB_*` statement names `issueB`
   or `admitQB`, the mutant, and the mutant's failure. Passed.
7. Negative control in a temporary directory: `forged_bridge` (SILENTG's L0 composite passes
   `tierB`, which is false), closed by the unfinished-proof keyword, is reported as depending on
   its axiom and rejected. Passed.
8. `../compose2/check.sh`, once: 94 reports, 81 registered names, and `../compose/check.sh` with
   everything it runs. All passed.

The script exits 1, at step 4 only. Of the 115 registered theorems, 26 are [proof] (ten of them
by definition) and 89 [eval] or [exh]. These checks establish that the stated theorems are
proved; the [eval] theorems are about the named finite fixtures, and the [proof] theorems are
universal over the toy model on `Nat`, not over real hardware, toolchains or lowered code [hyp].

## Deviations

1. **Step 4 before the commit.** `bridge/` is untracked when the check runs before the commit, so
   step 4 fails; the script records it, runs every later step, and exits nonzero. The results
   above are that run. Not re-run after a commit.
2. **A forced rename.** The registration names `RPart`'s record field `rec`. A structure field
   `rec` clashes with the recursor Lean declares for every structure ("constant has already been
   declared"), checked on a one-line structure, so the field is `record`. No change of meaning.
3. **An added import.** §3 says that importing `Compose2` brings `Location`. It brings
   `Location.Stage` only; `Text`, `Rel`, `carryRule`, the texts and `strict_byte_norm` are in
   `Location.Subject`, which `Bridge.Records` imports explicitly (a module of the pinned
   `location/` package, unchanged).
4. **Premises dropped from three chain theorems** (stronger statements, each implying the
   registered one): `condsOf_chain_L1_L2` holds for every `D`, without `s ∈ D`;
   `adm_chain_L1_L2` (for `TBlind`, `Known1`, `Known2`) and `adm_chain_L2_L3` hold for every `D`,
   and `adm_chain_L2_L3` for every rule, `KnownCond` included. Both admission chains are stated
   with both parts at the same level, for every request, refutation list, `vf` and `vg`.
5. **Registration pin.** §10 step 3 pins `PREREG-BRIDGE.md` "against the commit that adds it".
   The review response was appended to the same file (`5d97c570`, completed at `1ca8eda4`), so
   the file is pinned against `1ca8eda4` and its `f306b366` text is required to be a prefix.
6. **Forms of statements the registration left open.** B1's premise is the definition
   `CompleteRec`. `issueB_cond_inter` states "L0, L1 or L2" as `∀ D T, L ≠ .L3 D T`.
   `L0_unsound_any_summary2` names the part's stage, implementation, model, kind, value 0, its
   summary `sum ⟨gpu, GCG⟩` and kept record `some GCG`, and gives the piece and the failing
   assignment. `known2_skip_disagree` names the refuted stage as the single element of `depOf`.
   `rivals_tier2` uses the predicate `Tier2`. `truthR_*` state genuineness as the error at the
   observed location (5, or 10 for GROUT) against bound 1. `bridge_sound` and `admitQB_sound`
   name the implementations `fImpl` and `gImpl`, because `fT` and `gT` are also the grid's
   definitions.
7. **Extended statements.** `transfer_fixture2` also states that neither transfer holds with
   δ = 0; `rivals_tier2` also covers `issueB` at every level and states the parts' kinds;
   `knownCond_not_monotone` also states `Known2`'s verdicts and the request's falsity;
   `strict_adm` also states the requests' truth; `cx_*` state each half of B3 and the declared
   composites' truth.
8. **Details the registration did not give.** Every refutation's summary is gpu (no rule reads
   it); the request grid is admitted under `TBlind` with no refutation (the rule is then
   irrelevant); `MadmitNoCond`'s and `MreqSummary`'s controls use `Known2` with no refutation and
   the parts' values as `vf`, `vg`; `MnoIdent` reads `none` as `some .byte`; `MknownNoneSkip`
   answers "does not block" for `Known2` and a refutation without a record; the gate and value
   mutants are one parametrised copy of `piecesB` (`piecesM`, with `piecesM gateId true =
   piecesB`, `piecesM_eq`).
9. **Helper definitions not in the registration:** `CompleteRec`, `fT`, `fL0`, `gL0`, `Tf`, `Tg`,
   `lf2`, `lg2`, `lf3`, `lg3`, the condition lists `cS1C`, `cS2C`, `cSix` (S1G, S2G and GG are
   COMPOSE's `cS1G`, `cS2G`, `cGG`), `dsQ3`, `fBadG`, `fBadC`, `gBadC`, the seven `r*` refutations,
   `qQ3`, `qGROUT`, `qNoCond`, `qRQSIL`, `reqTrueB`, `issueWith`, `piecesM`, `piecesSum`,
   `gateNorm`, `gateSem`, `gateNoId`, `issueForNoCond`, `blocksNoneSkip`, `Cand`, `fixtures`,
   `candB`, `tierRow`, `viewRow`, `reqGrid`, `admitted`, `admRow`, `falseRow`, `Tier2`.
10. **Theorem count.** `--count` is 148: the 32 helper lemmas are theorems too.
    `toPart_bound_L1/L2/L3` are instances of one helper, `toPart_bound`, for every level that
    `LvlOK` admits.
11. **One post-hoc theorem**, `truth_kill_fixtures` (the kill-only records `gSem` and `gNoId` are
    true of their runs), written after the registered theorems built; not registered.
12. **Tier-5 figures** were counted at build [code]: record fields read anywhere by a candidate's
    pieces, and the branches of `piecesB` its level reaches on the six fixtures.
13. **Files.** No existing file was changed. `bridge/lake-manifest.json` is generated by Lake.
    Lean reports deprecation warnings for `if_pos`/`if_neg`; they do not affect the result.
    Build logs and one name listing were written into a temporary directory outside the tree by
    shell redirection, against the working rule for this study; no file of the tree was.

## Author decisions

- **Computed or declared condition sets**: whether a part record in the product carries a
  per-stage execution record from which its set is computed (`condsOf`), or keeps a declared set;
  if declared, whether it must be checked against the record (`bridge_eq_compose`'s premise).
  `RtrustDecl`'s failures are on fixtures where record and declaration disagree; this says nothing
  about COMPOSE's fixtures, where declarations were true by construction.
- **L2 or L3 for composites**: whether transfers enter composite claims; if so, who proves them,
  and what a transferred exhaustive value is called (here it keeps `exhaustiveRun` and is a bound,
  no longer the maximum).
- **Per-stage records on both parts and on the request**: under L1–L3 PARTIAL's true composite is
  refused, and so is a request without a per-stage record. Whether that cost is accepted.
- **Identity in composites**: whether a run part may carry along normalised identity under
  `tool:order-invariant`, and how a composite claim would name it (`MnormAsByte` shows the
  unconditional cost).
- **The reading of a part refutation** (Q3, tier 3): `TBlind` or `Known2`.
- **Admission against the claim's conditions**: whether `issueFor2` gains `issueForB`'s check
  (`MadmitNoCond` shows what omitting it costs).

## Out of scope

As registered (§13): any reinterpretation of LOCATION's, COMPOSE's or COMPOSE2's results; the
location inside a soundness result of the product (σ indexes fixture implementations only); plans
of more than two stages; proof parts of one location beyond their definition; estimate parts and
transfers of sampled parts; conditional carries along normalised identity and semantic identity
for runs; numerics; selection over composite asks; the link from the toy stages to lowered code
[hyp].

This is research only. The product and the earlier studies are unchanged.
