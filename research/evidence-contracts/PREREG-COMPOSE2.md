# Pre-registration COMPOSE2: a composite rule that tells sampled from exhaustive runs

Status: pre-registered. Nothing has been built or run. Written against branch
`research/evidence-contracts` at 79262564, where the composed-guarantee study (COMPOSE) is
complete: `compose/` and `README-COMPOSE.md`, registered by `PREREG-COMPOSE.md` (27345373) and
`PREREG-COMPOSE-AMEND.md` with its re-review response (54e6a122). Research only. The product,
COMPOSE and every existing file stay unchanged. This file is frozen at the commit that adds it; a
change after review goes to an amendment file, as for the earlier studies.

Labels: **[proof]** a universal Lean theorem whose axioms are printed and checked; **[eval]**
`decide +kernel` on named fixtures; **[exh]** the same over a stated finite set; **[code]** a
reading of the code; **[hyp]** a design hypothesis. Every prediction below is [hyp] until the
run. The predicted values were recomputed during the design by a throwaway script that
re-implements COMPOSE's definitions and fixtures from the Lean source; it is not part of the
study, and its numbers stay [hyp] until the kernel checks them. "Structure checked", "compiled"
and "executed" are kept apart in the results; nothing here executes generated code or measures
hardware.

## 0. Scope, and what this study does not do

**COMPOSE's results stand as recorded.** This study does not re-read, re-score or re-label any
COMPOSE theorem, table, verdict or refutation. In particular:

- refutation 1 of `README-COMPOSE.md` (the registered `issue` fails the amended tier 1 on 9 of
  the 16 kind cells, so the predicted pick was refuted; post hoc `registered_fails_tier1_SAMPF`)
  stands;
- refutation 2 (`MsmpAsObs` is output-equivalent to the registered rule, a defect of the
  registered mutant list, 19 of 20 mutants killed) stands;
- the claim reading COMPOSE used is not applied to the new rule, and the new reading (§3.1) is
  **not** applied to COMPOSE's `issue`. Applied to `issue`, it would give verdicts that differ
  from COMPOSE's on cells such as P∘E, which would be a reinterpretation. `issue` is therefore
  not a rival here (§7).

**In scope.** A follow-up rule `issue2` that distinguishes sampled from exhaustive run parts; a
replacement for `MsmpAsObs` that actually reads that distinction; which of COMPOSE's universal
results carry over to `issue2` unchanged and which need restating; and rivals of `issue2`,
ranked with COMPOSE's decision order.

## 1. What this study rests on [code], at 79262564

- `compose/Compose/Stage.lean`: `Part`, `Sens`, `DClaim`, `View`, `assemble`, `dRange`, `dCond`,
  `dValue`, `dMetric`, `KD`, `dAssm`, `isRun`, `gate`, `issue`, `issue_some`, `issuePP_sound`,
  `comp`, `holdsB`, `maxAt`, the Q1 fixtures (`cmf`, `cfI`, `cmg`, `cgI`, `cM`, `pfP`, `pgP`,
  `snP`, …) and the Q1 mutants.
- `compose/Compose/Measure.lean`: `Separable`, `sepB`, `separable_iff`, `ExhTrue`, `exh_bound`,
  `measComp_sound_under`, the Q2 fixtures (`m1`, `m2`, `pfSC`, `pgSC`, `snSC`, `execF`, `pfRC`,
  `pgRC`, `fc`, `gc`, `r18`, `pfCA`, `pgCA`, `snCA`, `evens16`, `pfSF`) and Q2 mutants.
- `compose/Compose/Issue.lean`: the part records `fO`, `fE`, `gO`, `gS`, `gE`, `mrank`,
  `kindRank`, `observed_never_derived`, `kind_no_promotion`, `scope_inter_sound`, `MobsKeep`,
  `MkindMax`, `pfCAP`.
- `compose/Compose/Refute.lean`: `issueFor`, `admitQ`, `blocks`, `Reaches`, the Q4 controls,
  `reqB`, `transport_blocks_reaching`, `chain_Transport_Blind`, `whole_ref_some_premise`.
- `compose/Compose/Plan.lean`: the plan rule (`planIssue`), which reads proof records only and
  does not call `issue`.

Two facts of the code that this study turns on:

- `issue` reads a part's kind only through `KD` (proven only for proof ∘ proof) and `isRun`
  (true for both run kinds). That is why the registered rule tags sampled parts with
  `tool:separable`, and why `MsmpAsObs` cannot differ from it [code; `README-COMPOSE.md`
  refutations 1 and 2]. §5.2 registers the equivalence as a theorem, confirming the recorded
  [code] reading; it does not change it.
- `issueFor` (the admission of a request) reads only a claim's range and value, never its
  metric or assumptions [code]. COMPOSE's Q4 used exhaustive parts only, so this never mattered
  there. It matters for `issue2` (§3.5).

A side observation, recorded before the build: `README-COMPOSE.md`'s Q2 table gives CANCEL's
issued range as `[2, 15]`. Recomputed from the fixture (`pull R16 cmf 1 (rinter r18 R16)`, with
`r18 = [1, 8]`), it is `[4, 15]`: at x = 2 and 3 the ball `[0, 2]` leaves `[1, 8]`. No COMPOSE
theorem states that range, so no COMPOSE result depends on it. `fix2_CANCEL` states `[4, 15]`. If
the kernel confirms it, README-COMPOSE2 reports it as a slip in the prose of the results file,
and `README-COMPOSE.md` stays as recorded.

## 2. Questions

- **Q1.** Does a corrected rule `issue2`, which lets only proof and exhaustive parts chain into a
  bound and tags every other composite as giving no bound, pass every tier of COMPOSE's order on
  all 16 kind cells and on COMPOSE's earlier fixtures? Which kinds may chain into a separable
  estimate, and under which premises?
- **Q2.** Is there a replacement for `MsmpAsObs` that reads the sampled/exhaustive distinction,
  provably differs from `issue2` on some input, and is killed?
- **Q3.** Which of COMPOSE's universal results carry over to `issue2` unchanged, which need
  restating, and does any restatement need a new premise?
- **Q4.** Do rivals of `issue2` ("a sampled part gives a lower bound only", "a sampled part is
  refused", "tag only `tool:separable`, nothing else") pass COMPOSE's decision order?

## 3. The model to build (new package `compose2/`)

`compose2/` requires `compose/` by path and imports `Compose`. It defines only what is new, in
namespace `EvidenceContracts.Compose2`, with `EvidenceContracts.Compose` opened. Definitions that
mirror a COMPOSE definition carry the suffix `2`, so no short name is ambiguous.

### 3.1 The claim reading (tier 1, made a function of the claim)

COMPOSE's tier 1 (amendment §5, re-review response) read an estimated claim with no assumption
in two ways: as asserting nothing (P∘E) and, when built from run parts, as an unconditional
bound (`MsepDrop`). Which one applied depended on the inputs, not on the claim. COMPOSE2 makes
the reading a function of the claim alone, by one new tag:

```
def noBound  : String := "est:no-bound"   -- the claim asserts no bound
def lowerTag : String := "est:lower"      -- used only by the rival RlowerOnly

inductive Reading | bound | boundSep | lower | observed | nothing

def reading2 (d : DClaim) : Reading :=
  if d.metric = mProven then .bound            -- a proven metric always asserts a bound
  else if d.metric = mObserved then .observed
  else if noBound ∈ d.assumptions then .nothing
  else if lowerTag ∈ d.assumptions then .lower
  else if toolSep ∈ d.assumptions then .boundSep
  else .bound                                 -- the re-review reading, now for every claim
```

The tier-1 check, decidable, over an executed composite `ex`, the stage implementations `fI`,
`gI` (for `sepB`) and the composite model `m`:

```
def lowerB ex m d := allAssign.all fun σ => !d.cond σ || decide (d.value ≤ maxAt ex m d.range σ)
def obsB   ex m d := allAssign.all fun σ => !d.cond σ || d.value == maxAt ex m d.range σ

def tier1B (ex) (fI gI) (m) : Option DClaim → Bool
  | none   => true
  | some d => match reading2 d with
    | .bound    => holdsB ex m d
    | .boundSep => !sepB ex fI gI d || holdsB ex m d
    | .lower    => lowerB ex m d
    | .observed => obsB ex m d
    | .nothing  => true
```

`tier1B` is a statement about one input. The universal form of tier 1 for `issue2` is
`issue2_sound_by_kind` (§3.3).

### 3.2 The corrected rule

```
def boundKind : Kind → Bool
  | .proof => true | .exhaustiveRun => true | _ => false

def dAssm2 (pf pg : Part) (sn : Sens) : List String :=
  if sn.kind = .proven ∧ boundKind pf.kind ∧ boundKind pg.kind then dAssm pf pg else [noBound]

def issue2 (mf mg) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric KD pf pg sn) (dAssm2 pf pg sn)
```

So `issue2` is `issue` with only the assumption list replaced. Gate, range, conditions, value and
metric are COMPOSE's components, imported. The premise it encodes:

- **Only exhaustive and proof parts chain into a bound.** A sampled run states a lower bound on
  its stage's maximum (COMPOSE §3.2) and so supplies no `BoundOn` premise; an estimate supplies
  nothing.
- **A separable estimate** (`tool:separable`) is issued exactly for P∘O, O∘P and O∘O under a
  proven sensitivity premise. It is an upper bound only under `Separable`, the per-stage
  conditions (intersection) and coverage of the measured range (the pullback), the three
  premises of `measComp_sound_under`.
- **P∘P under a proven premise** stays proven, with no assumption.
- **Every other issued composite** (a sampled or estimate part, or a measured premise) is
  estimated and tagged `est:no-bound`: a claim with scope and a number that asserts no bound.
  Declared and absent premises stay refused (`gate`).

### 3.3 Part truth by kind

```
def PartTrue (impl : Loc → Nat → Nat) (m : Nat → Nat) (s : Stage) (p : Part) : Prop :=
  match p.kind with
  | .proof         => ∀ σ, p.cond σ = true → BoundOn (impl (σ.at s)) m p.range p.value
  | .exhaustiveRun => ∀ σ, p.cond σ = true → ExhTrue impl m (σ.at s) p.range p.value
  | .sampledRun    => ∀ σ, p.cond σ = true → ∃ P : Rng, (∀ x ∈ P, x ∈ p.range) ∧
                        p.value = lmax (P.map fun x => dist (impl (σ.at s) x) (m x))
  | .estimate      => True
```

This is COMPOSE §3.2's "truth of a part", stated as a definition. A sampled part's truth gives
a lower bound on its stage's maximum and no upper bound.

### 3.4 A new fixture: CANCELS

CANCEL (COMPOSE §5.2) with `f` sampled at even x instead of exhaustive:
`pfCAS : Part := ⟨.sampledRun, 1, R16, cyl .s1 .gpu⟩`, with `pgCA`, `snCA` and the stages `fc`,
`gc` of CANCEL unchanged. `fc` is exactly 1 above `x/2` everywhere, so the sampled value 1 is
true (the maximum over the even points), and here it also equals the exhaustive maximum. The
composite `gc ∘ fc` is exact: its maximum is 0. CANCELS exists to test the lower-bound rival with
a part that is a true, tight lower bound.

### 3.5 Admission

COMPOSE's `issueFor` admits a request against any issued claim by range and value. Against an
`issue2` claim that asserts nothing, that would admit a request on no evidence. COMPOSE2 defines

```
def issueFor2 (o : Option DClaim) (q : DReq) : Bool :=
  match o with
  | some d => (reading2 d == .bound || reading2 d == .boundSep) && issueFor (some d) q
  | none   => false

def admitQ2 ρ mf mg pf pg sn refs q :=
  issueFor2 (issue2 mf mg pf pg sn) q && refs.all fun r => !blocks ρ mf pf.value pg.value q r
```

The refutation side (`blocks`, `Blind`, `OverlapX`, `Transport`) is imported unchanged.

## 4. Hypotheses, predictions, refutation conditions

| id | hypothesis | prediction | refuted if |
|---|---|---|---|
| K1 | `issue2` passes tier 1 on all 16 kind cells | `cell2_<kf>_<kg>` [eval], the table of §5.1: 4 cells assert a true bound (P∘P proven; P∘O, O∘P, O∘O under `tool:separable`), 12 assert nothing | any cell's view differs from §5.1, or `tier1B` is false on one |
| K2 | `issue2` passes tier 1 on COMPOSE's earlier fixtures, and agrees with `issue` wherever no part is sampled or an estimate and the premise is not measured | `fix2_*`, `sens2_*` [eval], §5.2: equal views on 16 of 18 inputs; on SAMPF and the measured-premise cell the view differs only in the tag | a view or verdict differs from §5.2 |
| K3 | the kinds that chain are exactly proof and exhaustive, under a proven premise | `issue2_reading_table` [proof] (§6) | a reading arises outside the stated condition |
| K4 | tier 1 holds universally for `issue2` | `issue2_sound_by_kind` [proof]: with `PartTrue` for both parts, `sn.Valid mg` and `Separable`, a claim that reads `bound` or `boundSep` bounds the executed composite at every condition and input | it needs a premise beyond these |
| K5 | tiers 2 and 3 hold for `issue2` | `kind_no_promotion2`, `observed_never_derived2`, `scope_inter_sound2` [proof] | any fails |
| M1 | the replacement mutant reads the distinction and is not output-equivalent | `msmp2_differs` [eval] (SAMPF), `msmp2_agrees_off_sampled` [proof], `kill2_MsmpAsExh` [eval] | the two outputs agree on SAMPF, or the mutant is not killed |
| M2 | every mutant is killed | 18 `kill2_*` theorems (§5.4): 16 at tier 1, `MexhAsSmp2` and `MadmitAny2` by the property each flips | a mutant survives both |
| C1 | COMPOSE's universal results that do not mention `issue` carry over by import, and those that do need only to be restated over `issue2`, with the same premises | §5.5 | a restatement needs a new premise, or fails |
| C2 | COMPOSE's Q4 cells are unchanged | `cell4_carry` [eval]: `admitQ2` equals `admitQ` on all 12 cells | a cell differs |
| C3 | admission must read the tag | `admit_nothing_refused` [proof]; `kill2_MadmitAny` [eval] (SAMPF) | `MadmitAny2` admits no false request |
| R1 | "a sampled part gives a lower bound" stops at tier 1 | `rival_lower_table` (fails at P∘S), `rival_lower_CANCELS` [eval] | it passes tier 1 on all 16 cells and on CANCELS |
| R2 | "tag only `tool:separable`" stops at tier 1 | `rival_untag_table` (fails on 12 cells), `rival_untag_sens` [eval] | it passes tier 1 |
| R3 | "a sampled part is refused" passes tiers 1–3 and ties with `issue2` at tiers 4 and 5 | `rival_refused_table`, `rival_refused_fixtures`, `rivals_tier23`, `tier4_table` | it fails a tier, or tier 4 or 5 separates it from `issue2` |

Pre-registered decision, as in COMPOSE §4: K1, K4 and K5 are the gates of Q1. If `issue2` fails
a tier on any registered input, or a universal theorem needs a premise beyond the registered
ones, `issue2` is reported as refuted as stated, with the failing input or the needed premise,
and it is not patched in place.

## 5. Predicted values

Throughout: COMPOSE's common stages, `snP` (`L = 3` proven on `[0, 8]`), composite `comp cfI
cgI`, model `cM`, whose maxima are 4, 3, 1, 0 at (s1, s2) = (G, G), (G, C), (C, G), (C, C)
(`truth1_COMPOK`, cited). Condition sets: **all** (8 assignments); **S1G** `{GGG, GGC, CGG, CGC}`;
**S2G** `{GGG, GCG, CGG, CCG}`; **GG** `{GGG, CGG}`.

### 5.1 The 16 kind cells (`cell2_<kf>_<kg>`)

Parts as in COMPOSE: `f` ∈ {`pfP`, `fO`, `pfSF`, `fE`}, `g` ∈ {`pgP`, `gO`, `gS`, `gE`}. Range
`[0, 15]` in every cell. Each theorem states `(issue2 cmf cmg pf pg snP).map DClaim.view` and
`tier1B (comp cfI cgI) cfI cgI cM (issue2 …) = true`. Values are COMPOSE's (`dValue` is
unchanged); only the assumption differs from COMPOSE's table.

| f \ g | proof | exhaustive | sampled | estimate |
|---|---|---|---|---|
| **proof** | proven 4, all, `[]`: bound, holds | estimated 4, S2G, sep: boundSep, holds | estimated 3, S2G, no-bound: nothing | estimated 3, S2G, no-bound: nothing |
| **exhaustive** | estimated 4, S1G, sep: boundSep, holds | estimated 4, GG, sep: boundSep, holds | estimated 3, GG, no-bound: nothing | estimated 3, GG, no-bound: nothing |
| **sampled** | estimated 1, S1G, no-bound: nothing | estimated 1, GG, no-bound: nothing | estimated 0, GG, no-bound: nothing | estimated 0, GG, no-bound: nothing |
| **estimate** | estimated 1, S1G, no-bound: nothing | estimated 1, GG, no-bound: nothing | estimated 0, GG, no-bound: nothing | estimated 0, GG, no-bound: nothing |

`tier1B` is true in all 16. The four bound cells hold with value 4, attained at GGG
(`inst_sep_attained`). Against COMPOSE's recorded table, the assumption changes in 12 cells (9
from `tool:separable` and 3 from `[]` to `est:no-bound`); metric, value, range and conditions are
identical in all 16 (by `issue2_eq`).

### 5.2 COMPOSE's earlier fixtures under `issue2`

Each `fix2_<ctl>` and `sens2_<s>` states `issue2`'s view (as an equation with `issue`'s view
where they agree, or `isNone` for both) and `tier1B` = true, with the executed composite and
model COMPOSE's truth theorem for that control uses.

| theorem | input | `issue2` | reading; `tier1B` | equal to `issue`? |
|---|---|---|---|---|
| `fix2_COMPOK` | `pfP`, `pgP`, `snP` | proven 4, `[0, 15]`, all, `[]` | bound; T | yes |
| `fix2_STEP` | `pgS`, `L = 1` declared; and `L = 100` proven | refused; proven 100, `[0, 15]`, all | —; bound, T | yes, both |
| `fix2_RANGE` | `pgR` | proven 3, `[0, 13]`, all | bound; T | yes |
| `fix2_LIPRANGE` | `gr` as model, `pgL`, `snL` | proven 3, `[0, 13]`, all | bound; T | yes |
| `fix2_SCOPEX` | `pgX`, `snX` | refused (empty pullback) | —; T | yes |
| `fix2_NONMONO` | `pfN`, `pgN`, monotone declared | refused | —; T | yes |
| `fix2_MONO` | `pgQ`, monotone proven | proven 15, `[0, 15]`, all | bound; T | yes |
| `fix2_SCOPECOND` | `pfC`, `pgC` | proven 3, `[0, 15]`, `{GGC, CGC}` | bound; T | yes |
| `sens2_proven` | `pfP`, `pgP`, `snP` | proven 4 | bound; T | yes |
| `sens2_declared` | `L = 3` declared | refused | —; T | yes |
| `sens2_measured` | STEP, `pgS`, `L = 0` measured | estimated 0, `[0, 15]`, all, **no-bound** | nothing; T (the claim is false as a bound: error 100 at x = 9) | **no**: `issue` gives `[]` |
| `sens2_absent` | `L = 3` absent | refused | —; T | yes |
| `fix2_STAGECOND` | `pfSC`, `pgSC`, `snSC`; `exec`, `f1`, `f2`, `model` | estimated 1, `[0, 63]`, GG, sep | boundSep; T (`Separable` holds, claim holds) | yes |
| `fix2_FUSE` | the same with `execF` | the same claim | boundSep; T (`Separable` fails) | yes |
| `fix2_RUNCOVER` | `pfRC`, `pgRC`, `snP`; `gr` | estimated 3, `[0, 13]`, GG, sep | boundSep; T | yes |
| `fix2_CANCEL` | `pfCA`, `pgCA`, `snCA`; `fc`, `gc` | estimated 6, **`[4, 15]`**, GG, sep | boundSep; T (6 ≥ 0) | yes |
| `fix2_SAMPF` | `pfSF`, `pgP`, `snP` | estimated 1, `[0, 15]`, S1G, **no-bound** | nothing; T | **no**: `issue` gives sep |
| `fix2_CANCELS` | `pfCAS`, `pgCA`, `snCA` | estimated 6, `[4, 15]`, GG, no-bound | nothing; T | — (new fixture) |

`truth_CANCELS` [eval]: the sampled value 1 is the maximum of `dist (fc x) (cmf x)` over the even
points of `[0, 15]`, and equals the maximum over `[0, 15]`; `ExhTrue (fun _ => gc) cmg .gpu r18 3`;
the composite's maximum at GGG is 0 over the issued range and over `[0, 15]`.

Q5's plan rule does not call `issue` and is not re-run. COMPOSE's Q4 input (`pf4`, `pg4`, `snP`)
is O∘O, where `issue2` = `issue`: `cell4_carry` (§5.5).

### 5.3 The rivals (§7) on the same inputs

Each rival is `issue2` with one decision changed.

- **`RlowerOnly`** ("a sampled part gives a lower bound only"): where the premise is proven, no
  part is an estimate and some part is sampled, the claim is tagged `est:lower` instead of
  `est:no-bound`: "the composite's maximum error over the range, at every condition of the set,
  is at least the value". Elsewhere it is `issue2`.
- **`RsampRefused`** ("a sampled part is refused"): `none` when either part is sampled;
  otherwise `issue2`.
- **`RuntagExh`** ("tag only `tool:separable`"): `issue2` with `est:no-bound` removed, so the
  claims `issue2` tags as asserting nothing carry `[]`. This is the restriction that
  `README-COMPOSE.md` describes (`tool:separable` only where the run parts are exhaustive),
  read under §3.1.

| input | `RlowerOnly` | `RsampRefused` | `RuntagExh` |
|---|---|---|---|
| P∘S | lower 3; **F**: the maximum is 1 at GCG and CCG (s1 = C) | refused; T | bound 3; **F** |
| O∘S | lower 3; T (max 4 at GGG, CGG) | refused; T | bound 3; **F** |
| S∘P | lower 1; T (3 and 4) | refused; T | bound 1; **F** |
| S∘O | lower 1; T | refused; T | bound 1; **F** |
| S∘S | lower 0; T | refused; T | bound 0; **F** |
| S∘E, E∘S | no-bound (an estimate part); T | refused; T | bound 0; **F** |
| P∘E, O∘E, E∘P, E∘O, E∘E | no-bound; T | no-bound; T | bound 3, 3, 1, 1, 0; **F** |
| P∘P, P∘O, O∘P, O∘O | = `issue2`; T | = `issue2`; T | = `issue2`; T |
| measured premise (STEP) | no-bound; T | = `issue2`; T | bound 0; **F** (error 100 at x = 9) |
| SAMPF | lower 1; T | refused; T | bound 1; **F** |
| CANCELS | lower 6; **F** (maximum 0) | refused; T | bound 6; T (6 ≥ 0) |
| every other earlier fixture | = `issue2` | = `issue2` | = `issue2` |

So, on the 16 cells: `RlowerOnly` fails tier 1 once (P∘S), `RuntagExh` 12 times, `RsampRefused`
never, refusing the 7 cells with a sampled part. CANCELS shows that a lower bound does not
compose even from a true and tight sampled part: the composite can be exact (`truth_CANCELS`).

### 5.4 Mutants, and what each flips

COMPOSE's 13 mutants of `issue`'s components (all but `MsmpAsObs` and the Q4/Q5 ones) are
rebased on `issue2`: the same component replaced, with `dAssm2 pf pg sn` in place of
`dAssm pf pg`. `MLdecl2` and `Mendpoint2` are `issue2` on the rewritten premise; `MrunImage2` is
`Mimage2`; `MsepDrop2` uses `(dAssm2 pf pg sn).erase toolSep`. Five mutants are new. **Each
`kill2_*` theorem states both `issue2`'s (or `admitQ2`'s) output and the mutant's on the same
input, and they differ**, so an output-equivalent mutant cannot be registered as killed; `check.sh`
step 6 checks that every kill theorem names both.

| mutant | change | control | `issue2` there | mutant there | flips |
|---|---|---|---|---|---|
| `Mnaive2` | value `e_g + e_f` | COMPOK | proven 4; T | proven 2; F (4) | `issuePP2_sound`, `issue2_sound_by_kind` |
| `MLdecl2` | declared `L` read as proven | STEP, `L = 1` | refused | proven 1; F (100) | `issuePP2_sound`, `issue2_sound_by_kind` |
| `Mimage2` | `Y` at the exact image | RANGE | proven 3, `[0, 13]`; T | `[0, 15]`; F at 15 (53) | `issuePP2_sound` |
| `MlipImage2` | `S` at the exact image | LIPRANGE | proven 3, `[0, 13]`; T | `[0, 15]`; F at 15 | `issuePP2_sound` |
| `MnaiveRange2` | `X ∩ Y` as numbers | SCOPEX | refused | proven 3 over `[8, 15]`; F (23) | `issuePP2_sound` |
| `Mendpoint2` | monotone premise not required | NONMONO | refused | proven 2 over `[10, 11]`; F (95) | `issuePP2_sound` |
| `Mwide2` | union of conditions | SCOPECOND | proven 3, `{GGC, CGC}`; T | admits GGG; F (4) | `scope_inter_sound2` |
| `MsepDrop2` | `tool:separable` dropped | FUSE | boundSep 1; T (`Separable` fails) | estimated 1, `[]`: bound; F (2 at x = 10) | `issue2_reading_table`, `measComp2_sound_under` |
| `Mcond2` | conditions dropped | STAGECOND | boundSep 1, GG; T | boundSep 1, all; F at GGC (4) | `measComp2_sound_under`, `scope_inter_sound2` |
| `MrunImage2` | `Mimage2` on run parts | RUNCOVER | boundSep 3, `[0, 13]`; T | `[0, 15]`; F at 15 | `measComp2_sound_under` |
| `Mobs2` | O∘O labelled observed | CANCEL | boundSep 6; T | observed 6; F (maximum 0) | `observed_never_derived2` |
| `MobsKeep2` | `KD` as the meet keeping observed | CANCEL, `f` = `pfCAP` | boundSep 6, S2G; T | observed 6; F (0) | `observed_never_derived2` |
| `MkindMax2` | the stronger part's metric | P∘E (`gE`) | no-bound 3: nothing; T | proven 3: bound; F (4) | `kind_no_promotion2` |
| **`MsmpAsExh2`** (replaces `MsmpAsObs`) | a sampled part read as exhaustive **before** `issue2` | SAMPF | no-bound 1: nothing; T | boundSep 1, S1G; F while `Separable` holds | `issue2_reading_table` (⇒), `issue2_sound_by_kind` |
| `MexhAsSmp2` | an exhaustive part read as sampled | STAGECOND | boundSep 1; T, true | no-bound: nothing; T | `issue2_reading_table` (⇐) |
| `MestAsExh2` | an estimate read as exhaustive | O∘E (`fO`, `gE`) | no-bound 3; T | boundSep 3; F (4) | `issue2_reading_table`, `issue2_sound_by_kind` |
| `MsensAny2` | a measured premise tagged as if proven | STEP, `L = 0` measured | no-bound 0; T | estimated 0, `[]`: bound; F (100) | `issue2_reading_table`, `issue2_sound_by_kind` |
| `MadmitAny2` | admission against `issue2` without reading the tag (COMPOSE's `issueFor`) | SAMPF, request `⟨[0, 15], 1⟩` | `admitQ2` = false | admitted; the request is false (4 at x = 1) | `admit_nothing_refused` |

On the 16 cells (information, stated in the kill theorems' docstrings, not separately
registered): `MsmpAsExh2` differs from `issue2` exactly on P∘S, O∘S, S∘P, S∘O, S∘S and fails tier
1 on all five; `MestAsExh2` exactly on P∘E, O∘E, E∘P, E∘O, E∘E, failing all five; `MexhAsSmp2`
exactly on P∘O, O∘P, O∘O, failing none. `MexhAsSmp2` and `MadmitAny2` are the two mutants that
COMPOSE's tier 1 does not stop: the first loses three true bounds, the second admits on a claim
that asserts nothing. Each is killed by the property it flips (WEAKEST §6 (2), as in COMPOSE).

**Q2's obligations for the replacement.**

- `msmp2_differs` [eval]: `(MsmpAsExh2 cmf cmg pfSF pgP snP).map DClaim.view ≠
  (issue2 cmf cmg pfSF pgP snP).map DClaim.view`; the two views are stated.
- `msmp2_agrees_off_sampled` [proof]: if neither part is sampled, `MsmpAsExh2 mf mg pf pg sn =
  issue2 mf mg pf pg sn` (relabelling is the identity). With `msmp2_differs`, this fixes where
  the mutant differs: only where a sampled part is present.
- `msmpAsObs_equiv_issue` [proof]: COMPOSE's `MsmpAsObs` equals COMPOSE's `issue` on every input.
  This confirms, as a theorem, the [code] reading recorded in `README-COMPOSE.md` refutation 2;
  it changes no COMPOSE result. If it fails to prove, that is reported here, and COMPOSE's record
  stands.

### 5.5 Q3: what carries over

**Carried unchanged by import, not re-registered** (they do not mention `issue`; `check.sh` pins
`compose/` and runs its check): `comp_sound`, `comp_sound_mono`, `cover_of_bound`, `pull_sound`,
`no_bound_without_sensitivity`, `plan_comp_sound`, `rel_comp_sound`, `plan_rel_sound`,
`planIssue_sound`, `stageScope_inter`, `transport_blocks_reaching`, `chain_Transport_Blind` (12),
and every [eval] result that does not call `issue` (the product comparison, Q4's truths and
encoded subject check, Q5's tables).

**Restated over `issue2`, same premises, same conclusions** [proof], each proved through
`issue2_eq` and the COMPOSE theorem:

| restated | COMPOSE original | prediction |
|---|---|---|
| `issuePP2_sound` | `issuePP_sound` | holds unchanged |
| `measComp2_sound_under` | `measComp_sound_under` | holds unchanged |
| `observed_never_derived2` | `observed_never_derived` | holds unchanged (metric is `KD`'s) |
| `kind_no_promotion2` | `kind_no_promotion` | holds unchanged |
| `scope_inter_sound2` | `scope_inter_sound` | holds unchanged ([proof], by definition) |
| `whole_ref_some_premise2` | `whole_ref_some_premise` | holds unchanged |

No restatement needs a new premise, because `issue2` changes only the assumption list, and none
of these theorems reads it. What is new is not a restatement but the reading: tier 1 for
`issue2` is `issue2_sound_by_kind`, which asks only for part truth by kind, a valid premise and
`Separable`, and so needs no `BoundOn` premise for a sampled part (none exists).

**Admission and Transport.** `admitQ2_eq_on_bound` [proof]: when `issue2`'s claim reads `bound`
or `boundSep`, `admitQ2 = admitQ` for every rule, refutation list and request (`issueFor` reads
range and value, which `issue2` shares with `issue`). `admit_nothing_refused` [proof]: when it
reads `nothing`, `admitQ2` admits no request. `cell4_carry` [eval]: on the 12 Q4 cells (FREF-IN,
FREF-OUT, GREF-IN, GREF-OUT × `Blind`, `OverlapX`, `Transport`), `admitQ2` gives COMPOSE's values:
false, false, false; false, true, true; false, true, false; false, false, true. COMPOSE's Q4 order
and its picks are therefore not reopened.

## 6. Universal properties of `issue2` [proof]

- `issue2_eq` ([proof], by definition): `issue2 mf mg pf pg sn = (issue mf mg pf pg sn).map
  fun d => { d with assumptions := dAssm2 pf pg sn }`.
- `issue2_agrees_bound`: if `sn.kind = .proven` and both parts are `boundKind`, `issue2 = issue`.
- `issue2_reading_table`: if `issue2 mf mg pf pg sn = some d`, then
  - `reading2 d = .bound ↔ pf.kind = .proof ∧ pg.kind = .proof ∧ sn.kind = .proven`;
  - `reading2 d = .boundSep ↔ sn.kind = .proven ∧ boundKind pf.kind ∧ boundKind pg.kind ∧
    (pf.kind = .exhaustiveRun ∨ pg.kind = .exhaustiveRun)`;
  - `reading2 d = .nothing ↔ ¬ (sn.kind = .proven ∧ boundKind pf.kind ∧ boundKind pg.kind)`;
  - `reading2 d ≠ .lower ∧ reading2 d ≠ .observed`.
  This is Q1's answer to "which kinds may chain into a separable estimate".
- `issue2_sound_by_kind`: if `issue2 mf mg pf pg sn = some d`, `PartTrue fI mf .s1 pf`,
  `PartTrue gI mg .s2 pg`, `sn.Valid mg`, `reading2 d = .bound ∨ reading2 d = .boundSep`, and
  `Separable execC fI gI d`, then `∀ σ, d.cond σ = true → ∀ x ∈ d.range, dist (execC σ x)
  (mg (mf x)) ≤ d.value`. (For a proof ∘ proof claim, `Separable` is what COMPOSE calls
  definitional for proofs; it is kept as a premise so one statement covers both readings.)

Flipping mutants (WEAKEST §6 (2)): §5.4's last column. `issue2_eq` and `scope_inter_sound2` follow
from the definitions and are reported "[proof], by definition" (LOCATION amendment N1), as in
COMPOSE.

## 7. Decision orders

**Q1/Q3, and Q4's rivals: COMPOSE's order, unchanged** (§7 as amended by §5 and the re-review
response). Tiers 1–3 drop a rule, tier 4 ranks, tier 5 breaks ties.

1. Soundness of every issued claim under its metric and the assumptions it names, now read by
   `reading2` (§3.1): on every registered input `tier1B` is true. A mutant drops here when it
   issues a claim that fails `tier1B`.
2. No promotion and none observed (`kind_no_promotion2`, `observed_never_derived2`, and
   `rivals_tier23` for the rivals).
3. No vacuous claim: an empty range or condition set is refused (`assemble`).
4. Fewest true composites refused, compared on RANGE, LIPRANGE and SCOPECOND, as in COMPOSE.
5. Simplicity: the record fields and proofs the rule needs.

Candidates: `issue2`, `RlowerOnly`, `RsampRefused`, `RuntagExh`. COMPOSE's `issue` is not a
candidate (§0).

Predictions:

| tier | `issue2` | `RlowerOnly` | `RsampRefused` | `RuntagExh` |
|---|---|---|---|---|
| 1 | pass (16 cells, 18 earlier inputs, CANCELS) | **stop**: P∘S, CANCELS | pass | **stop**: 12 cells, the measured premise, SAMPF |
| 2 | pass | — | pass | — |
| 3 | pass | — | pass | — |
| 4 | 0 refused on RANGE, LIPRANGE, SCOPECOND (`tier4_table`) | — | 0 refused | — |
| 5 | the same fields (`kind`) and the same proofs | — | the same | — |

**Predicted outcome: a tie between `issue2` and `RsampRefused`** at tier 5. They differ only on
the 7 cells with a sampled part (and SAMPF, CANCELS), where `issue2` issues a claim that asserts
nothing and `RsampRefused` issues none; neither asserts a bound there, and tier 4's registered
set does not contain such a cell. The tie is reported as a tie; no tie-break is added after the
build. If the build shows that one rule needs a field or a proof the other does not, tier 5
decides, and that is reported. Which of the two to adopt is an author decision (§12).

A note recorded before the build, not a change of the order: tier 4's set has only proof
parts, so it cannot see a rule that loses the separable bounds. `MexhAsSmp2` passes tiers 1–3 and
ties at 4; it is killed by flipping `issue2_reading_table`, not by the order. Whether tier 4's
set should include the sep cells is an author question.

**Q4 of COMPOSE (refutations):** not re-ranked; `cell4_carry` shows its cells unchanged.

## 8. Vacuity

- `inst_sep_attained` [eval]: in P∘O, O∘P and O∘O the issued value 4 equals the composite's
  maximum at GGG, so the separable claims are tight, not trivially true.
- `inst_fuse_conditional` [eval]: on FUSE `tier1B` passes for `issue2` only through the
  `Separable` branch: `sepB execF f1 f2 d = false` and `holdsB execF model d = false`. The
  conditional reading is load-bearing.
- The 16 cells contain all three readings `issue2` produces (bound 1, boundSep 3, nothing 12),
  and every rival other than `RsampRefused` fails `tier1B` on some registered input, so `tier1B`
  is not trivially true.
- Every `nothing` claim is issued with a nonempty range and condition set (in its cell theorem),
  so passing tier 1 there is not passing by refusal. SAMPF, SAMPG and CANCELS are true lower
  bounds (`truth3_parts`, cited; `truth_CANCELS`).
- Truth comes from the stage functions, `exec`, `execF` or `comp`, never from a rule.

## 9. Registered theorem names and count: 79

| family | names | count |
|---|---|---|
| Q1 universal | `issue2_eq`, `issue2_agrees_bound`, `issue2_reading_table`, `issue2_sound_by_kind` | 4 |
| Q1 cells | `cell2_<kf>_<kg>`, kf, kg ∈ {P, O, S, E} | 16 |
| Q1 earlier fixtures | `fix2_<COMPOK, STEP, RANGE, LIPRANGE, SCOPEX, NONMONO, MONO, SCOPECOND>` (8); `sens2_<proven, declared, measured, absent>` (4); `fix2_<STAGECOND, FUSE, RUNCOVER, CANCEL, SAMPF>` (5); `fix2_CANCELS`, `truth_CANCELS` (2) | 19 |
| Q2 replacement | `msmp2_differs`, `msmp2_agrees_off_sampled`, `msmpAsObs_equiv_issue` | 3 |
| Q3 carry-over | `issuePP2_sound`, `measComp2_sound_under`, `observed_never_derived2`, `kind_no_promotion2`, `scope_inter_sound2`, `whole_ref_some_premise2`, `admitQ2_eq_on_bound`, `admit_nothing_refused`, `cell4_carry` | 9 |
| mutant kills | `kill2_<Mnaive, MLdecl, Mimage, MlipImage, MnaiveRange, Mendpoint, Mwide, MsepDrop, Mcond, MrunImage, Mobs, MobsKeep, MkindMax, MsmpAsExh, MexhAsSmp, MestAsExh, MsensAny, MadmitAny>` | 18 |
| Q4 rivals | `rival_lower_table`, `rival_lower_CANCELS`, `rival_refused_table`, `rival_refused_fixtures`, `rival_untag_table`, `rival_untag_sens`, `rivals_tier23`, `tier4_table` | 8 |
| vacuity | `inst_sep_attained`, `inst_fuse_conditional` | 2 |

**Total: 4 + 16 + 19 + 3 + 9 + 18 + 8 + 2 = 79.** Of these, 15 are [proof]: the 4 Q1
universals, `msmp2_agrees_off_sampled` and `msmpAsObs_equiv_issue`, the 6 restatements of §5.5
with `admitQ2_eq_on_bound` and `admit_nothing_refused`, and `rivals_tier23`. The other 64 are
[eval]. 18 mutants, each with one `kill2_` theorem. A missing or extra registered name is a reported deviation. Helper lemmas and post-hoc
theorems are listed apart in `Axioms.lean`, not counted.

The table-statements: `rival_lower_table`, `rival_refused_table` and `rival_untag_table` each
state the list of the 16 `tier1B` values (rows P, O, S, E; columns P, O, S, E), and
`rival_refused_table` also the list of the 7 refused cells. `tier4_table` states that on RANGE,
LIPRANGE and SCOPECOND all four candidates issue the same proven claim, true. `rivals_tier23`
states that each rival's issued claim has `KD`'s metric and comes from `assemble` (hence tiers 2
and 3 by the restated theorems).

## 10. Files and checks

All new; no existing file is edited.

| file | content |
|---|---|
| `compose2/lakefile.toml` | package `evidence-contracts-compose2`, `defaultTargets = ["Compose2"]`, requires `evidence-contracts-compose` at `../compose` (which brings `location`, `weakest` and the parent transitively) |
| `compose2/lean-toolchain` | equal to `compose/`'s (`leanprover/lean4:v4.36.0`) |
| `compose2/lake-manifest.json` | tool-generated |
| `compose2/.gitignore` | `.lake/` |
| `compose2/Compose2.lean` | the root |
| `compose2/Compose2/Rule.lean` | §3: `reading2`, `tier1B`, `issue2`, `PartTrue`, `issueFor2`, `admitQ2`; §6; §5.5's restatements |
| `compose2/Compose2/Cells.lean` | §5.1, §5.2, CANCELS, `cell4_carry`, vacuity |
| `compose2/Compose2/Mutants.lean` | §5.4 and Q2's obligations |
| `compose2/Compose2/Rivals.lean` | §5.3, §7 |
| `compose2/Axioms.lean` | `#print axioms` for every theorem, in the sections Registered / Helpers / Post hoc |
| `compose2/check.sh` | below |
| `README-COMPOSE2.md` | results, written after the run, at the study root |

`compose2/check.sh`, modelled on `compose/check.sh` (`root=../../..`), in order:

1. Bans in the Lean files of `compose2/`: `native_decide`, `bv_decide`, a line-leading `axiom`,
   and the keyword for an unfinished proof (assembled at run time, so no file spells it).
2. Everything outside `research/` unchanged against fee578ce.
3. Pins against 79262564: every file of `compose/` (modules, root, Lake files, toolchain,
   `Axioms.lean`, `check.sh`), the inputs `compose/check.sh` pins (the parent's Lean inputs and
   checks, `weakest/`'s and `location/`'s modules, Lake files, `Axioms.lean` and `check.sh`),
   `PREREG-COMPOSE.md`, `PREREG-COMPOSE-AMEND.md` and `README-COMPOSE.md`. `PREREG-COMPOSE2.md`
   against the commit that adds it, and an amendment, if any, against its own commit;
   `README-COMPOSE2.md` records both.
4. No untracked file among these inputs, the registration files, or in `compose2/`. A failure is
   recorded, the remaining steps run, and the script exits nonzero.
5. `lake build`, compiling no product module, with the product `.olean` hashes unchanged. A
   rebuild of `compose/`'s, `location/`'s or `weakest/`'s research modules is allowed and
   reported.
6. `check-axioms.py check --count <total>`, axioms within `propext`, `Classical.choice`,
   `Quot.sound`. The 79 registered names, enumerated in the script, are all declared and equal
   `Axioms.lean`'s Registered section; the listed theorems equal the declared ones; 18 names
   start with `kill2_`. **Non-equivalence guard:** each `kill2_` theorem's statement names
   `issue2` (or `admitQ2`) and the mutant it kills, read from the source by the script.
7. Negative control on a temporary file outside the tree: `forged_compose2 : (issue2 cmf cmg
   pfSF pgP snP).map (holdsB (comp cfI cgI) cM) = some true` (false: it is `some false`), closed
   by the assembled keyword. The exact `depends on axioms` line with the assembled axiom name is
   required, and `check-axioms.py` must reject it.
8. `../compose/check.sh`, once, unchanged; it runs `../location/check.sh` and everything below
   it. Its result is reported, and a failure fails this check.

Heavy jobs one at a time, under the lock and the thread and arena limits; no Mathlib. A
`maxHeartbeats` option, if needed, is recorded per theorem as a deviation.

## 11. Threats

- **The reading is a choice.** `reading2` reads an untagged estimated claim as an unconditional
  bound (the re-review response's reading, made general) and needs an explicit tag for "asserts
  nothing". The opposite default (untagged asserts nothing, a tag for a bound) would let
  `MsepDrop2` survive tier 1, as COMPOSE's pre-registration did before its amendment. The choice
  is stated here before the build and is not tuned to the results. A product encoding of the tag
  (a field, an assumption string, or a metric) is not studied.
- **`issue2` is close to the answer COMPOSE's results suggest.** The fixtures are COMPOSE's,
  unchanged, plus CANCELS, which was designed before the build for the lower-bound rival.
  Predictions for every cell are stated here, so a match is a test of the arithmetic and the
  universal theorems, not a discovery.
- **Toy semantics**, as in COMPOSE §11: stages on `Nat`, `dist` truncating at 0; the link to
  lowered code at a real location is [hyp]; nothing is [meas].
- **`Separable` is unobservable**, as in COMPOSE.
- **Lake.** A path dependency on `compose/` brings three more packages transitively. If that
  fails, direct requires are added and recorded as a deviation.
- **Name clashes.** Opening both namespaces could make short names ambiguous; the `2` suffix
  avoids it. A rename forced by the elaborator is a deviation, not a change of meaning.

## 12. Author questions

- **Adopt `issue2` or `RsampRefused`** (the predicted tie): does a composite candidate with a
  sampled part get a claim that asserts no bound, or no claim?
- **How "asserts nothing" is encoded**: the `est:no-bound` tag (an assumption string), a field of
  the claim, or a metric of its own. Relatedly, whether the three sep cells get a metric of their
  own (carried from COMPOSE's author decisions).
- **Whether admission reads the reading** (`issueFor2`), so that a request is never admitted
  against a claim that asserts nothing. COMPOSE's `issueFor` does not.
- **Whether a measured sensitivity premise** is ever accepted for a bound (here never).
- **Whether tier 4's comparison set** should include the sep cells, so that the order itself, not
  only a property flip, stops a rule that drops true separable bounds (`MexhAsSmp2`).
- **The tag names** `est:no-bound` and `est:lower`, as vocabulary.

## 13. Out of scope

- Any reinterpretation of COMPOSE's results (§0).
- Plans whose stages carry run records: the plan rule reads proof records only, so chaining runs
  over more than two stages is not studied.
- Lower bounds for composites in general, beyond the counterexamples (P∘S, CANCELS).
- The location inside a soundness result; correspondence between a whole generated library and
  the evidence for its functions; both are studied elsewhere in the project.
- Numerics (rounding of real formats, ULPs, relative error, NaN, infinities, signed zero),
  input-dependent error inside a part's claim, selection over composite asks, transfers along a
  plan, and any product change.

## 14. What would be reported

For each hypothesis of §4: proved, refuted or not built, with the theorem names. The filled
tables of §5, the mutant table with its kill results and the property each flips, the decision
table of §7, the axiom list, the registered count against 79, and the result of
`../compose/check.sh`. Every claim is labelled.

## Review response (registered before any build)

The independent review found no blocking item. Three corrections and three nits, all registered
before anything is built:

1. **A degraded rule could tie with `issue2`.** The rule "read exhaustive parts as sampled" (no bound
   except P∘P) passes tiers 1–3. The tier-4 comparison set held only proof cells, so it tied
   there too. Two changes:
   - The tier-4 comparison set now also contains the three separable cells P∘O, O∘P and O∘O.
     On those cells, a rule that answers `est:no-bound` where `issue2` issues a true bound counts
     as having refused a claim it could have issued, just as an outright refusal does.
   - `RexhAsSmp` is registered as a rival, with two theorems:
     - `rexhAsSmp_tier1`: it passes tier 1 on all 16 cells.
     - `rexhAsSmp_loses_tier4`: on P∘O, O∘P and O∘O it issues no bound where `issue2` issues a
       true bound.

   Predicted: `RexhAsSmp` stops at tier 4. `RsampRefused` still issues the same bounds as `issue2`
   on these cells, so the predicted tie between those two stands. `MexhAsSmp2` stays a mutant,
   but its kill no longer rests on the definition of `issue2` alone: it is killed by
   `rexhAsSmp_loses_tier4`'s cells.
2. **Tier 5 does not rank.** What tier 5 would count was not fixed in advance, so it now reports
   two figures only: the number of `Part` fields each rule reads, and the number of branches in
   its definition. A tie left after tier 4 goes to the author. The predicted outcome of Q1/Q4 is
   therefore "`issue2` and `RsampRefused` tie through tier 4; the author decides".
3. **README-COMPOSE's remark on restricting `tool:separable` to exhaustive cells.** That remark says
   the restriction passes tier 1. It is reported here as an error in that file's prose, as with
   the CANCEL range:
   - Under COMPOSE's own reading (an untagged claim built from run parts is an unconditional
     bound), the untagged-exhaustive rule is false on the 9 cells with a sampled part.
   - Under `reading2` it is false on 12 cells.

   So the conclusion does not depend on adopting `reading2`. README-COMPOSE is not edited.

Nits:
- `admit_nothing_refused` and `issue2_agrees_bound` are marked "[proof], by definition".
- `issueFor2` admits a request against a separable claim without carrying `tool:separable` over to
  the request. A requester that needs the assumption to be visible reads it from the claim.
- K2's "18 inputs" are 17 theorems, because STEP covers two inputs.

**Registered count: 81** (rivals 8 → 10; the other families are unchanged), with 18 mutants. This
section is pinned at the commit that adds it.
