# Pre-registration LOCATION: when evidence applies, given where execution ran

Status: pre-registered. Nothing has been built or run. Written against branch
`research/evidence-contracts` at bf5df529 (study) and the product pinned at fee578ce (everything
outside `research/` is unchanged against fee578ce in this worktree [code]). Research only. The
product and every existing file of this study stay unchanged. This file is frozen at the commit
that adds it; a change after review goes to an amendment file, as for S2SET and WEAKEST.

Labels: **[proof]** a Lean theorem whose axioms are printed and checked; **[exh]** exhaustive over
a stated finite set, by the kernel; **[eval]** `decide +kernel` on a stated instance; **[code]** a
reading of the code; **[hyp]** a design hypothesis. Every prediction below is [hyp] until the run.
"Structure checked", "compiled" and "executed" are kept apart in the results, as in README-S2SET.

## 0. Scope

**In scope.** The conditions under which a piece of evidence applies to a request, given where
the execution ran: which stage of a plan ran at which location, and which emitted text was run.
The study compares applicability rules and states which kind of evidence may be carried along
which identity relation.

**Out of scope, and owned elsewhere.**

- Making the execution location part of a soundness result (a realization or plan theorem that
  quantifies over locations). Another lane owns that. Here a location is a recorded fact, and
  the study only asks when a record about one location may be read for another.
- Correspondence between a whole generated library, or its dependencies, and the evidence for
  its functions. Another lane owns that. Finding 2 (§1.4) enters only as a negative control: a
  per-function digest is not one of this study's identity relations.
- Any product change, record integrity (a record whose label or value is false, K8f, K9b),
  identifier schemes other than scheme D's `cidR`, and the binary32 semantics itself.

## 1. What the questions rest on

### 1.1 Product [code], at fee578ce

- A `Realization` has one `site : κ` ("where the implementation runs",
  `std/Evident/Computation/Realization.lean` 117–124). A `Need` admits sites (`sites`) and `Fit`
  checks the site row (159–160). The module names no target and leaves "checking the choice
  against claims and an environment" to the consumer (30–33).
- The compiler's `Plan` holds one `chosen` realization with one site (`Evidentc/Realization/
  Plan.lean` 239–245, `Site := Backend.Target`, which is `rust | wgsl`). The product has no plan
  of several stages and no per-stage site.
- A selection candidate's `subject` is computed by the path that builds candidates as "the
  compute site, and the printed text of the code generated for the candidate"
  (`Evidentc/Realization/Select.lean` 469–475). So for one realization, the site and the bytes
  of the emitted text already enter evidence identity. Nothing says how a subject is formed when
  stages run at different sites, or which relation between two texts counts as "the same code".
- A `Claim` has no location field. What a claim rests on is the list `assumptions`, read through
  `Claim.carried` (`std/Evident/Verification/Assurance.lean` 954–963, 1011–1012).
  `Requirement.Refutes` reads id, subject, status and range, and no assumption (1716–1721).
- The WGSL semantics is an idealization (`Evidentc/Target/Wgsl.lean` 277–306). Correctly
  rounded operations may round up or down, and "different instances of one conversion may
  choose differently". Reassociation and fusion are allowed (325–328). `u32(x)` clamps to
  `[0, 4294967040]`, unlike Rust's `x as u32` (340–342). "A generator records this as an assumed
  claim with its scope" (353). The printer is not proven to produce text that parses to the
  same AST (369–370). In `Evidentc/Assumed/Target.lean`, each call returns any permitted
  result, "each call independently" (13).

### 1.2 This study [code]

- `EContract.env` and `Evid.env_eq` put a contract's environment names into the claim's
  assumptions (`EvidenceContracts/Core.lean` 199). S2's `usable` reads them with `envSub`, an
  inclusion of name lists (`Core.lean` 115, `ValuedS2.lean` 40–42). That is today's KENV row:
  **L0** below.
- **KENV-S2** (product limit, `ValuedS2.lean` 411–417): a value whose claim names an environment
  is excluded at selection even when the use allows that environment.
- Scheme D's id `cidR` is subject, error definition and parameter names (`Schemes.lean` 64). It
  has no environment. So records of one contract under different environments share one id, and
  the product compares them as records "about the same proposition".
- S2SET: a run value of a relational target is served only to a deployment with the same
  environment (`envMatch`, `deployRow`, `s2set/S2Set/Core.lean` 137–145). The observed value is
  then the largest error over recorded runs, a lower bound and never a bound (README-S2SET, Q2,
  N8, because choice is per call). No relational run value is selected (`N9_kenv`, KENV-S2).
- WEAKEST: a refutation whose record names another environment blocks under every rule
  (N-REFENV, `cell_NREFENV_*` [proof]). The registered decision order picks W2o; the pick
  depends on how the author's priority is read (README-WEAKEST, sensitivity table).

### 1.3 Mapping to the product [hyp]

This study's locations `gpu` and `cpu` stand for the product sites `wgsl` and `rust`. A "stage"
is one realization of a staged plan, which a downstream project assembles. The product has no
such plan (§1.1). The research stage functions below are toy functions on `Nat`, not lowered
code.

### 1.4 Findings registered as the starting point (design review, research stage)

1. When only some stages of a plan move from GPU to CPU, neither the public types nor the summary
   of where code ran show it. So measured evidence that is bound to an environment needs a
   per-stage location record.
2. A guarantee for one function is not a guarantee for the generated library. Adding a module line
   and an unlisted file changed values while the function body stayed unchanged. Per-function
   digests are supporting evidence only.
3. A WGSL linker emits functions in an order that varies by run, with the same set of lines.
   Evidence-subject identity has to distinguish byte match, match after normalisation, and
   semantic match.

These are reports from the review. They are not re-measured here. The model takes (1) and (3) as
the shape of its fixtures, and (2) as one negative control.

## 2. Questions

- **Q1 (location applicability).** A measured value was recorded under one per-stage location
  assignment. When does it apply to a request whose run used another assignment: all-GPU, mixed,
  all-CPU, or a stage moved silently? Define the location record and the applicability relation.
  Compare:
  - **L0**: environment only (today's KENV row, a summary location);
  - **L1**: per-stage exact match;
  - **L2**: per-stage match on the stages the measured quantity depends on, with a proved
    dependency set;
  - **L3**: L2 plus a declared conservative transfer, a proved bound carried across a change of
    assignment.
  Proven evidence whose statement holds at every assignment must stay usable everywhere. That is
  property **P-ALL**.
- **Q1-req (forced by finding 1, request side).** Is a per-stage record needed on the request's
  side too, or does a summary of the request's run suffice?
- **Q2 (subject identity).** There are three relations between emitted texts: byte, normalised and
  semantic. Which kind of evidence (proof, exhaustive run, sampled run) may be carried along which
  relation?
- **Q3 (refutation and weakest record).** A refutation recorded under a different location: does it
  still block? Answer for each of W0, W5, W1, W2o and W2 as built, and for two location-aware
  research rules. Also: does a non-refuted weaker record under another location defeat a witness
  under W0?
- **Q4 (forced by KENV-S2).** Can any location-bound measured value reach the product's selection?
- **Q5 (forced by S2SET's per-call choice).** For a relational target, does any L or any subject
  relation turn a run value into a bound? Predicted no. The answer is cited from S2SET (Q2, N8),
  and no new theorem is registered for it. L1–L3 decide only which recorded facts concern the
  same configuration.

## 3. The model to build (research, new package `location/`)

Namespace `EvidenceContracts.Location`. Every definition is new, and nothing existing is
redefined. L1–L3 are compared with today's environment row held fixed: they replace nothing in
it and add a per-stage part.

### 3.1 Stages and location records (Q1)

- `Loc := gpu | cpu`, `Stage := s0 | s1 | s2`, and `Assign := ⟨s0 s1 s2 : Loc⟩` (deriving
  `DecidableEq`), with `Assign.at : Assign → Stage → Loc` and `allAssign` (the 8 assignments).
  It is written `GCG` for `⟨gpu, cpu, gpu⟩`, and so on.
- `Run := ⟨requested : Loc, actual : Assign⟩`. A **silent fallback** is `actual ≠` the constant
  assignment `requested`.
- `LocRec := summary (l : Loc) | perStage (σ : Assign)`. A record of where code ran.
- L0 takes the summary as a parameter `sum : Run → Loc`. The fixtures use `sum r := r.requested`,
  the shape of finding 1. `L0_unsound_any_summary` (§4) states the result for every summary
  function of the assignment, so the choice of summary is not load-bearing.
- `exec : Assign → Nat → Nat` is the plan's research semantics under an assignment, the
  composition of the stage functions lowered for their locations. Its link to executed code is
  [hyp] (§1.3). `err σ x := dist (exec σ x) (m x)` and `maxErr σ := max over x ∈ R of err σ x`
  over a range `R`.
- `MRec := ⟨kind : Kind, loc : LocRec, value : Nat⟩` (the parent's `Kind`). It is true when:
  - for exhaustive kind, `value = maxErr` of the run's actual assignment;
  - for sampled kind, `value ≤` that maximum (a lower bound, as in S2);
  - the location record is that of the run: `perStage actual`, or `summary (sum run)`.
- `PRec := ⟨scope : all | at σ, acc : Nat⟩`, a proof. `sound`: `scope = all → ∀ σ, maxErr σ ≤ acc`,
  and `scope = at σ → maxErr σ ≤ acc` (a field, as `Evid.sound`). The scope is explicit.
  Location-independence is never inferred from an empty environment list.
- `Req := ⟨run : Run, rec : LocRec, bound : Nat⟩`, a request. `rec` is what the request's side
  knows of its run. `Req.True := maxErr run.actual ≤ bound`.
- `Dep := ⟨D : List Stage, ok : DependsOnly D⟩`, where `DependsOnly D := ∀ σ σ', agree D σ σ' →
  ∀ x ∈ R, exec σ x = exec σ' x`. The dependency is **pointwise**, which Q3 needs, and it implies
  equal `maxErr` (`dep_maxErr`).
- `Tr := ⟨σ, σ', δ, ok : ∀ x ∈ R, dist (exec σ x) (exec σ' x) ≤ δ⟩`, a proved transfer.
- Applicability of a record `r` to a request `q` (`Bool`), with the value it then gives:
  - `app0 sum`: `r.loc = summary l ∧ q.rec = summary l` (or the request's `sum`); value `r.value`;
  - `app1`: `r.loc = perStage σ ∧ q.rec = perStage σ`; value `r.value`;
  - `app2 (d : Dep)`: `r.loc = perStage σ ∧ q.rec = perStage σ' ∧ agree d.D σ σ'`; value `r.value`;
  - `app3 d (T : List Tr)`: `app2 d`, or `r.loc = perStage σ`, `q.rec = perStage σ'` and some
    `t ∈ T` from σ to σ', for exhaustive kind only; value `r.value + t.δ`.
  A record whose `loc` is a summary is applicable under L1–L3 only through a request whose `rec`
  is the same summary read as the constant assignment. That reading is Q1-req's mutant, not the
  registered rule. Under the registered L1–L3, a summary-only record is not applicable.
- Admission at the observed level, `AdmitL L recs q`: some exhaustive record of `recs` is
  applicable under `L` with value `≤ q.bound`. Proofs are admitted at their own level: a
  scope-`all` proof always applies, and a scope-`at σ` proof applies as an exhaustive record at σ
  would.

### 3.2 Fixture semantics (registered now, not retuned)

The range is `R = [0, 63]` and the model is `m x = 7x/10` (floor, the shape of `scale`).

| stage | gpu | cpu | on R |
|---|---|---|---|
| s0 | `min x 100` | `min x 120` | equal: differs only outside R (the clamp shape of §1.1) |
| s1 | `(7x + 9)/10` (ceiling) | `7x/10` (floor) | differs |
| s2 | `y` | `min y 40` | differs |

Predicted `maxErr` (`maxErr_table` [exh], all 8 assignments): it is 0 when (s1, s2) = (C, G), 1
when (G, G), and 4 when s2 = C. Predicted dependency (`dep_fixture` [exh]): `DependsOnly [s1, s2]`
holds, while `DependsOnly [s1]` and `DependsOnly [s2]` fail. Predicted transfer
(`transfer_fixture` [exh]): the transfer from `GCG` to `GGG` holds with δ = 1 and fails with δ = 0.
If any of these differs at the run, the fixture is not changed. Every cell is recomputed and
reported against §5.

### 3.3 Emitted texts (Q2)

- A toy text format: one function per line, `name=stmt;stmt;…`, with statements `inc`, `dbl`,
  `half` and `call:f` on an accumulator. `main` is the entry. `meaning : String → Option (Nat → Nat)`
  parses the text and fails on an unknown statement or on **duplicate names**, as WGSL rejects a
  redeclaration [hyp: WGSL specification, not read here]. Calls are evaluated with fuel.
- The relations:
  - `byteEq s s' := s = s'`;
  - `normEq s s' := normS s = normS s'`, where `normS` sorts the lines (top-level functions) and
    rejoins them;
  - `semEq s s' := meaning s = some f ∧ meaning s' = some f' ∧ ∀ x ∈ R, f x = f' x` ([exh] on R).
  Why the normalisation is sound: module-scope declaration order has no meaning in WGSL [hyp:
  specification, not read here], and finding 3 says the linker varies only that order.
- `digest s name` is the line of `name`, a per-function digest.
- `execT : String → Nat → Nat` is the toolchain's executed function, an opaque fixture. It is
  separate from `meaning`. Two named assumptions relate the two:
  - `OrderInv execT := ∀ s s', normEq s s' → execT s = execT s'`, named `tool:order-invariant`;
  - `Faithful execT := ∀ s f, meaning s = some f → execT s = f`, named `tool:faithful`.
  Neither is established. `Faithful` is the one the product calls an idealization (§1.1).
- The carry rule `carryRule : Kind → Rel → Verdict`, with `Verdict := yes | withAssumption n | no`.
  Proofs are about `meaning`, and run records are about `execT`.

### 3.4 Refutations (Q3)

- **(a) Encoded, through WEAKEST's rules as built.** A location record is encoded into contract
  environment names: `locNames σ := ["loc:s0=…", "loc:s1=…", "loc:s2=…"]`. The records are the
  parent's `Evid` over `hFixed` (`runE`, `ct`), and the rules are `W0, W5, W1, W2o, W2` of
  `weakest/Weakest/Rules.lean`, unchanged, over `toDs`.
- **(b) Location-aware, in the toy of §3.1.**
  - The refutation record is `RRec := ⟨loc : LocRec, run : Run, x : Nat, b : Nat⟩`. It is genuine
    when `err run.actual x > b`.
  - The request is `RReq := ⟨scope : all | at σ, bound⟩`.
  - A refutation is about an implied contract when `bound ≤ b` and `x ∈ R` (the toy image of
    `ImplO`).
  - The rules, by what blocks:
    - `Blind`: any refutation about an implied contract blocks. Location is ignored. This is the
      toy image of W1, W2o and W2, justified by (a).
    - `Known L`: `Blind` and (the request has scope `all`, or the refutation's `loc` is not
      per-stage, or `appL` holds between its assignment and the request's). It is built for
      `L ∈ {L1, L2}`.

## 4. Hypotheses, predictions, refutation conditions

| id | hypothesis | prediction | refuted if |
|---|---|---|---|
| H1a | L0 is unsound for measured values | NSILENT is admitted under L0 while its ask is false. `L0_unsound_any_summary`: for every `sum : Run → Loc` there is a true record and a false ask that L0 admits (pigeonhole: `maxErr` takes 3 values over 2 summaries) | L0 refuses NSILENT, or some summary function admits no such pair |
| H1b | L1, L2 (proved `Dep`) and L3 (proved `Tr`, exhaustive kind) are sound | `app1_sound`, `app2_sound`, `app3_sound` [proof]: a true applicable record with value `≤ bound` gives `Req.True` | any of the three cannot be proved in this form, or a cell of §5 marked ✓ comes out ✗ |
| H1c | the rules form a chain | `chain_L1_L2`, `L2_univ_iff_L1` (D = all stages), `chain_L2_L3` [proof]; strict on NONDEP and TRANSFER | a link fails, or a strictness witness is not admitted by the larger rule |
| H1d | P-ALL | `proofAll_app`: a scope-`all` proof applies under L0–L3 to every request. `proofAll_sound`: its bound holds at every assignment | a scope-`all` proof is refused at some assignment by a registered rule |
| H1e | scope must be explicit | under `Mscope` ("proof kind ⇒ everywhere", today's S2 behaviour for a proof with no environment), PROOFONE is admitted while false | PROOFONE is refused under `Mscope`, or admitted under a registered rule |
| H1-req | a per-stage record is needed on both sides | with only a summary on the request's side, every rule admits SILENTREQ while false; with the request's per-stage record, L1–L3 refuse it (SILENTREQPS) | some rule refuses SILENTREQ while reading only the request's summary, or L1–L3 admit SILENTREQPS |
| H2a | byte ⇒ norm ⇒ sem (with parsing success) | `byte_imp_norm`, `norm_imp_sem` [proof]; strict on REORDER and REWRITE | `norm_imp_sem` fails universally, or holds under `MdupFirst` |
| H2b | proofs carry along all three relations | `proof_carry_byte`, `_norm`, `_sem` [proof] | any of them fails |
| H2c | runs carry along byte; along norm only under `tool:order-invariant`, named in the carried claim; along sem never under the registered rule | `run_carry_byte`, `run_carry_norm`, `run_carry_sem_faithful` [proof]; `run_norm_needs_assumption`, `run_sem_fails` [eval] | a run carried along sem is sound without `Faithful`, or along norm without `OrderInv` |
| H2d | a per-function digest is none of the three | `digest_not_subject` [eval] on LIB; `Mdigest` killed | LIB's texts are related by one of the three |
| H3a | every rule as built is location-blind for refutations | `refuted_env_irrelevant_W1/W2o/W2` [proof]: replacing a refuted record's environment names leaves the verdict unchanged; RENC refused by all five rules | the verdict changes for some `evs`, or a rule admits RENC |
| H3b | W0 lets a weaker non-refuted record under another location defeat a witness | WKLOCP and WKLOCT refused by W0, admitted by W5, W1, W2o and W2 | another pattern |
| H3c | exact location match is anti-conservative for refutations | `Known L1` misses RNONDEP, whose counterexample provably transfers (`Bloc_KnownL1_fails`); `Known L2` blocks every such refutation (`refute_transfer`, `Bloc_KnownL2`) | `Known L1` blocks RNONDEP, or `Bloc_KnownL2` fails |
| H3d | scope-`all` requests are blocked by any refutation under any location | `Bindep_Known` [proof]; `MnoScope` killed on RALL | a location-aware rule admits RALL |
| H4 | KENV-S2 excludes every location-bound value | `KENV_loc`, `KENV_carried` [eval], exact lists `[.unmetAssurance [q]]` with `q` the record's `tested` requirement over the use's range (the shape of `N9_kenv`) | a location-bound value passes the assurance step |

Pre-registered decision: H1b and H3c are the gates of their questions. If a soundness theorem of
H1b needs a hypothesis beyond the proved `Dep` or `Tr`, that rule is reported as unsound as
stated, and the needed hypothesis is recorded. The rule is not patched in place.

## 5. Controls and predicted cells

### 5.1 Q1 (A = admitted, R = refused; ✓ = the outcome the truth warrants, ✗ = wrong)

Every record is exhaustive unless stated. `D = [s1, s2]` (proved) and `T = [GCG → GGG, δ = 1]`
(proved).

| control | record (run, loc, value) | request (run, rec, bound) | truth | L0 | L1 | L2 | L3 |
|---|---|---|---|---|---|---|---|
| NSILENT (measured under a silent partial fallback) | req gpu, actual GCG, value 0 | req gpu, GGG per-stage, 0 | F | A ✗ | R ✓ | R ✓ | R ✓ (0+1 > 0) |
| SILENTREQ (silent fallback in the request's run, summary only) | req gpu, GGG, 1 | req gpu, actual GGC, rec summary gpu, 1 | F | A ✗ | A ✗ | A ✗ | A ✗ |
| SILENTREQPS (same, per-stage on both sides) | req gpu, GGG, 1 | GGC per-stage, 1 | F | A ✗ | R ✓ | R ✓ | R ✓ |
| NONDEP (s0 moved; not depended on in R) | req gpu, GGG, 1 | actual CGG per-stage, 1 | T | A ✓ | R | A ✓ | A ✓ |
| TRANSFER | req gpu, GCG, 0 | GGG per-stage, 1 | T | A ✓ | R | R | A ✓ |
| PROOFALL (positive: a proof carried everywhere) | proof, scope all, acc 4 | each of the 8 assignments, bound 4 | T at all 8 | A | A | A | A |
| PROOFONE (a proof of one assignment only) | proof, scope at GCG, acc 0, env name "gpu" | req gpu, GGG, 0 | F | A ✗ | R ✓ | R ✓ | R ✓ (0+1 > 0) |
| SUMDIFF (complete silent fallback) | req gpu, actual CCC, 4 | req cpu, CCC per-stage, 4 | T | R | A ✓ | A ✓ | A ✓ |
| SAMPLED (mutant control only) | sampled at x ∈ {0, 10, 20, 30} on GGG, value 0 (true lower bound) | GGG, 0 | F | — | — | — | — |

Predicted readings:

- L0 fails soundness: NSILENT, SILENTREQPS and PROOFONE. SILENTREQ is failed by every rule, so
  that row is a requirement on the request's record (H1-req), not a rule choice.
- L1 ⊂ L2 ⊂ L3 in admissions (NONDEP, TRANSFER).
- L0 and L1 are incomparable (NSILENT, SUMDIFF).

### 5.2 Q2

The texts, with `m₂ x = 2x + 2` on R:

- `A = "main=call:h;dbl\nh=inc"`
- `A′ = "h=inc\nmain=call:h;dbl"` (A with its functions reordered)
- `B = "main=inc;dbl"`
- `C = "main=call:h;dbl\nh=dbl"` (A with the helper changed)
- `S₁ = "main=inc;dbl"`, `S₂ = "main=dbl;inc"`
- `D₁ = "h=inc\nh=dbl\nmain=call:h"`, `D₂ = "h=dbl\nh=inc\nmain=call:h"`

`execT` equals `meaning` except at `(A′, 3)` and `(B, 5)`, where it returns `meaning + 1`. This
fixture only witnesses that the carry *needs* its assumption: that a real toolchain behaves this
way is not claimed. The per-instance choices and the reassociation of §1.1 show that the product
does not exclude it [code].

| control | relation | expected |
|---|---|---|
| REORDER (finding 3) | A, A′ | normEq, not byteEq (`strict_byte_norm`) |
| REWRITE | A, B | semEq, not normEq (`strict_norm_sem`) |
| STMT | S₁, S₂ | not normEq. Under `MnormStmt` (statements sorted too) normEq, while their meanings differ at 0 |
| DUP | D₁, D₂ | normEq. `meaning` rejects both, so `norm_imp_sem`'s hypothesis is not met. Under `MdupFirst` (first definition wins) both parse, and they differ at 1 |
| LIB (finding 2) | A, C | `digest · "main"` equal; not byte, not norm, not sem (differ at 0) |
| REORDEREXEC | exhaustive run of A, observed 0 (true), carried to A′ | actual error of `execT A′` is 1. `¬ OrderInv execT` |
| SEMRUN | exhaustive run of A, observed 0, carried to B | actual error of `execT B` is 1. `¬ Faithful execT` |

Registered carry table (the cells `carry_<kind>_<rel>`):

| evidence | byte | norm | sem |
|---|---|---|---|
| proof (including a kernel-exhaustive check over `meaning`) | yes | yes | yes |
| exhaustive run | yes | withAssumption `tool:order-invariant` | no |
| sampled run (stays `maxErrorEstimated`, a lower bound) | yes | withAssumption `tool:order-invariant` | no |

The counterexample for the wrong direction (`MrunSem`, a measurement carried along semantic match
only) is SEMRUN: an observed 0 carried to a text whose run has error 1. A run carried along norm
names the assumption, so its claim carries it, and KENV-S2 excludes it at selection (`KENV_carried`).
`carry_both` [proof]: a run carried along byte and applied under L2 is sound (the two conditions
compose).

### 5.3 Q3 (a): the rules as built, on encoded records

| control | base | added `d` | ask, level | truth | W0 | W5 | W1 | W2o | W2 |
|---|---|---|---|---|---|---|---|---|---|
| RENC | `[krefE]` | refutation at 93624, `within 2`, env `locNames GCG` | `krefReq`, tested | F (`required_false`) | R | R | R | R | R |
| WKLOCP | `[r4E]` | `runE (ct hFixed (.within 2) 0 65535 (locNames GGG))`, tested | `ct hFixed (.within 2) 0 65535`, proven | T (`fixed_holds`) | R | A | A | A | A |
| WKLOCT | `[r4E]` | the same | the same, tested, allowing `[]` | T | R | A | A | A | A |

RENC restates N-REFENV with location names, and its outcome is predicted from it. In WKLOCP, W0's
`Def0` reads `d` (same `cidR`, same range) and `d` is not `proven`. In WKLOCT, `d` carries names the
ask does not allow. W5 admits both because `Key` contains the environment. Both are class U
(WEAKEST amendment §3).

### 5.4 Q3 (b): location-aware refutation rules (B = blocks)

| control | refutation (loc, run's actual, x, b) | request | genuine | truth | Blind | Known L1 | Known L2 |
|---|---|---|---|---|---|---|---|
| RSAME | per-stage GGG, x = 1, b = 0 | at GGG, 0 | yes (err 1) | F | B ✓ | B ✓ | B ✓ |
| RNONDEP | per-stage CGG, x = 1, b = 0 | at GGG, 0 | yes | F | B ✓ | — ✗ | B ✓ |
| RDEP | per-stage GGC, x = 63, b = 1 | at GGG, 1 | yes (err 4) | T | B (true ask refused) | — ✓ | — ✓ |
| RALL | per-stage GGC, x = 63, b = 1 | scope all, 1 | yes | F | B ✓ | B ✓ | B ✓ |
| RSUMMARY | summary gpu, actual CCC, x = 63, b = 3 | at CCC (requested cpu), 3 | yes (err 4) | F | B ✓ | B ✓ | B ✓ |

The predicted answer to "does a refutation recorded under a different location still block?":

- W0, W5, W1, W2o, W2 (as built): yes, always (H3a).
- `Known L1`: no whenever the assignments differ. It misses RNONDEP, so it is unsafe.
- `Known L2`: no only when the assignments differ on a stage of the proved dependency set. Yes
  otherwise, and always for a scope-`all` request or a summary-only refutation.

Whether RDEP's refusal under the blind rules is legitimate depends on the author's priority
(§7, Q3).

## 6. Properties (named) and mutants

Q1 [proof]:

- `app1_sound`, `app2_sound`, `app3_sound`, `dep_maxErr`
- `proofAll_app`, `proofAll_sound`
- `chain_L1_L2`, `L2_univ_iff_L1`, `chain_L2_L3`
- `L0_unsound_any_summary`

Q2 [proof]:

- `byte_imp_norm`, `norm_imp_sem`
- `proof_carry_byte`, `proof_carry_norm`, `proof_carry_sem`
- `run_carry_byte`, `run_carry_norm`, `run_carry_sem_faithful`
- `carry_both`

Q3 [proof]:

- `refuted_env_irrelevant_W1`, `_W2o`, `_W2`
- `refute_transfer`: `DependsOnly D`, `agree D σ_r σ_u`, a genuine refutation at σ_r with
  `bound ≤ b` ⇒ the request at σ_u is false
- `Bloc_KnownL2`, `Bindep_Known`
- `chain_KnownL1_KnownL2`, `chain_KnownL2_Blind` (each "blocks ⇒ blocks")

Mutants. Each is a definition beside the real one, with one `kill_` theorem stating the mutant's
result next to the real result, as in S2SET and WEAKEST. A mutant that no control flips is
reported as a gap, not removed.

| mutant | change | of | killed by |
|---|---|---|---|
| `ML2decl` | dependency set `[s1]` declared without `ok` | L2 | SILENTREQPS admitted while false (the real `Dep [s1]` is unprovable: `dep_fixture`) |
| `ML3decl` | transfer `GCG → GGG, δ = 0` declared without `ok` | L3 | NSILENT admitted at bound 0 |
| `Msampled` | a sampled record admitted at the observed level | L1 | SAMPLED admitted while false |
| `Mscope` | every proof treated as scope `all` (today's S2 reading of an environment-free proof) | L1–L3 | PROOFONE admitted while false |
| `MproofGate` | scope-`all` proofs gated by L0's summary | P-ALL | PROOFALL refused at CCC (requested cpu), a true ask |
| `MdupFirst` | `meaning` takes the first of duplicate names | `norm_imp_sem` | DUP: normEq, both parse, meanings differ |
| `MnormStmt` | `normS` also sorts statements within a function | the normalisation | STMT: normEq, meanings differ |
| `Mdigest` | any evidence carried along `digest · "main"` equality | Q2 rule | LIB: a proof that A is exact is carried to C, which is not |
| `MrunSem` | runs carried along semEq | Q2 rule | SEMRUN |
| `MrunNorm` | runs carried along normEq without naming the assumption | Q2 rule | REORDEREXEC |
| `MnoScope` | `Known L2` without the scope-`all` clause, reading the request at GGG | B-indep | RALL not blocked while false |
| `MsummarySkip` | a summary-only refutation compared by summary | `Known L2` | RSUMMARY not blocked while false |

`Known L1` itself plays the mutant of B-loc: it is `Known L2` with exact match, and RNONDEP kills
it (`Bloc_KnownL1_fails`). The theorems of H3a describe the rules as built and have no mutant;
RENC instantiates them.

## 7. Decision orders

**Q1.** Applied in order; a rule is dropped at the first tier it fails:

1. soundness for measured values (`app*_sound`; NSILENT, SILENTREQPS and PROOFONE refused);
2. P-ALL;
3. a partial fallback is detected on either side, given per-stage records on both sides;
4. a proved subset of refusals (the chain);
5. simplicity: the record fields and proofs a rule needs.

Predicted: L0 stops at tier 1. Tier 4 ranks L3 over L2 over L1. With an empty transfer table L3
equals L2, and with `D` = all stages L2 equals L1. **Predicted recommendation: one rule, L3, whose
defaults (no transfer, every stage depended on) are L1.** Whether a transferred value
(`value + δ`) may stay under `maxErrorObserved` is the author's decision (§10). It is safe for a
hard bound (`app3_sound`) and changes what the metric name means.

**Q2.** Every cell of the carry table must be backed by its soundness theorem (`yes`), by a
soundness theorem under the named assumption (`withAssumption`), or by a counterexample (`no`).
Nothing is ranked.

**Q3.** Applied in order:

1. B-loc: never miss a refutation that provably applies (`refute_transfer`);
2. B-indep;
3. the author's reading of the priority (below);
4. the fewest true asks refused (RDEP);
5. simplicity: the blind rules need nothing new, while `Known L2` needs per-stage records on
   refutations and requests, and dependency proofs.

Predicted: `Known L1` stops at tier 1. The pick between `Blind` (W2o as built) and `Known L2`
depends on the reading:

| reading of "never miss a refutation" | predicted pick |
|---|---|
| a refutation whose counterexample *could* apply at the request's location | `Blind` (W2o as built): RDEP refused |
| a refutation whose counterexample is *known* to apply (it transfers by a proved dependency) | `Known L2`: RDEP admitted |

## 8. Vacuity

- `inst_L2`: NONDEP is admitted by L2 with `D` ≠ all stages.
- `inst_L3`: TRANSFER uses δ = 1 > 0.
- `inst_proofAll`: PROOFALL's bound is attained at GGC (`maxErr = 4 = acc`).
- `inst_refute_transfer`: RNONDEP instantiates `refute_transfer` with σ_r ≠ σ_u.

No fixture counted for H1–H3 has an empty range, a request without a bound, or a summary-only
record except where the summary is the subject (SILENTREQ, RSUMMARY). Every selection-level
prediction (H4) is an exact list, so that a KENV-S2 exclusion alone cannot satisfy it. Truth comes
from `exec`, `meaning` or `execT`, never from a rule (WEAKEST §6 (5)). A universal property counts
only if its mutant row flips.

## 9. Registered theorem names and count: 150

| family | names | count |
|---|---|---|
| Q1 universal | `app1_sound`, `app2_sound`, `app3_sound`, `dep_maxErr`, `proofAll_app`, `proofAll_sound`, `chain_L1_L2`, `L2_univ_iff_L1`, `chain_L2_L3`, `L0_unsound_any_summary` | 10 |
| Q1 fixture facts | `maxErr_table`, `dep_fixture`, `transfer_fixture`, `proofAll_fixture` | 4 |
| Q1 cells | `cell1_<ctl>_<L>`, ctl ∈ {NSILENT, SILENTREQ, SILENTREQPS, NONDEP, TRANSFER, PROOFALL, PROOFONE, SUMDIFF}, L ∈ {L0, L1, L2, L3} | 32 |
| Q1 truths | `truth1_<ctl>` for the 8 controls, and `truth1_SAMPLED` (record true, ask truth as in §5.1) | 9 |
| Q1 strictness | `strict_L1_L2`, `strict_L2_L3`, `L0_not_imp_L1`, `L1_not_imp_L0` | 4 |
| Q1/Q4 today's types | `envSub_not_L1` (a partial name list and a union use both pass `envSub`), `KENV_loc`, `NSILENT_today` (today's `usable` serves the summary record) | 3 |
| Q1 kills | `kill_ML2decl`, `kill_ML3decl`, `kill_Msampled`, `kill_Mscope`, `kill_MproofGate` | 5 |
| Q2 universal | `byte_imp_norm`, `norm_imp_sem`, `proof_carry_byte`, `proof_carry_norm`, `proof_carry_sem`, `run_carry_byte`, `run_carry_norm`, `run_carry_sem_faithful`, `carry_both` | 9 |
| Q2 strictness and counterexamples | `strict_byte_norm`, `strict_norm_sem`, `run_norm_needs_assumption`, `run_sem_fails`, `digest_not_subject` | 5 |
| Q2 cells | `carry_<k>_<rel>`, k ∈ {proof, exh, smp}, rel ∈ {byte, norm, sem} | 9 |
| Q2 kills | `kill_MdupFirst`, `kill_MnormStmt`, `kill_Mdigest`, `kill_MrunSem`, `kill_MrunNorm` | 5 |
| Q2/Q4 | `KENV_carried` | 1 |
| Q3 (a) | `refuted_env_irrelevant_W1`, `_W2o`, `_W2`; `cell3_<RENC, WKLOCP, WKLOCT>_<W0, W5, W1, W2o, W2>` (15); `truth3_RENC`, `truth3_WKLOC` | 20 |
| Q3 (b) cells | `cell3_<RSAME, RNONDEP, RDEP, RALL, RSUMMARY>_<Blind, KnownL1, KnownL2>` | 15 |
| Q3 (b) truths | `truth3_<ctl>` for the 5 (genuineness of the refutation and truth of the ask) | 5 |
| Q3 (b) properties | `refute_transfer`, `Bloc_KnownL2`, `Bloc_KnownL1_fails`, `Bindep_Known`, `chain_KnownL1_KnownL2`, `chain_KnownL2_Blind`, `strict_KnownL1_KnownL2`, `strict_KnownL2_Blind` | 8 |
| Q3 kills | `kill_MnoScope`, `kill_MsummarySkip` | 2 |
| vacuity | `inst_L2`, `inst_L3`, `inst_proofAll`, `inst_refute_transfer` | 4 |

Total: Q1 10 + 4 + 32 + 9 + 4 + 3 + 5 = 67. Q2 9 + 5 + 9 + 5 + 1 = 29. Q3 20 + 15 + 5 + 8 + 2 = 50.
Vacuity 4. **Total 67 + 29 + 50 + 4 = 150.** A missing or extra registered name is a reported
deviation. Helper lemmas and post-hoc theorems are listed apart in `Axioms.lean`, as in WEAKEST.

## 10. Files and checks

All new; no existing file is edited.

| file | content |
|---|---|
| `location/lakefile.toml` | package `evidence-contracts-location`, `defaultTargets = ["Location"]`, requires `evidence-contracts-weakest` at `../weakest` (which brings the parent package transitively) |
| `location/lean-toolchain` | equal to the parent's |
| `location/lake-manifest.json` | tool-generated |
| `location/Location.lean` | the root |
| `location/Location/Stage.lean` | §3.1, §3.2, the Q1 fixtures |
| `location/Location/Apply.lean` | Q1 and Q4 theorems, Q1 mutants |
| `location/Location/Subject.lean` | §3.3, Q2 theorems and mutants, `KENV_carried` |
| `location/Location/Refute.lean` | §3.4, Q3 theorems and mutants, vacuity |
| `location/Axioms.lean` | `#print axioms` for every theorem, in the sections Registered / Helpers / Post hoc |
| `location/check.sh` | below |
| `README-LOCATION.md` | results, written after the run, at the study root |

`location/check.sh`, modelled on `weakest/check.sh` (with `root=../../..`), in order:

1. Bans in `location/`: `native_decide`, `bv_decide`, a line-leading `axiom`, and the keyword for
   an unfinished proof. The keyword is assembled at run time, so no file of this study spells it,
   and the parent's recursive grep stays clean.
2. The product (everything outside `research/`) is unchanged against fee578ce.
3. Pins:
   - this study's Lean inputs are unchanged against bf5df529: the parent's `EvidenceContracts/`,
     `RealizationEvidence/`, top-level `*.lean`, `lakefile.toml`, `lake-manifest.json` and
     `lean-toolchain`; and `weakest/Weakest/`, `weakest/*.lean` and weakest's Lake files;
   - `PREREG-LOCATION.md` (and an amendment, if one is added) is unchanged against the commit that
     adds it, which `README-LOCATION.md` records.
   Documents of other studies are not compared.
4. No untracked file among these inputs or in `location/`.
5. `lake build`, compiling no product module, with the product `.olean` hashes unchanged.
6. `check-axioms.py check --count <total>`. The 150 registered names, enumerated in the script, all
   declared and listed in `Axioms.lean`'s Registered section. The listed theorems equal the
   declared ones. No declaration form the lists do not read.
7. Negative control: a temporary file outside the tree (`mktemp -d`, removed by a `trap`) states
   `forged_location : Req.True nsilentReq`, closed by the assembled keyword. The script requires the
   exact `'forged_location' depends on axioms: [… sorryAx …]` line, with the axiom name assembled
   too, and requires `check-axioms.py` to reject it.
8. `../check.sh`, `../p1a-check.sh`, `../p2/check.sh`, `../s2set/check.sh` and
   `../weakest/check.sh` are run once each, unchanged. Each is reported, and any failure fails
   this check.

Heavy jobs follow the theme's rules (one lock, the thread and arena limits). A `maxHeartbeats`
option, if needed, is recorded per theorem as a deviation.

## 11. Threats

- **Toy semantics.** `exec`, `meaning` and `execT` are fixtures. Every universal theorem is about
  the model. The link to WGSL or Rust code at a real location is [hyp]. Nothing in this study is
  [meas]: no GPU or CPU run is made, and the "measurements" are records whose truth the model
  decides.
- **Fixture choice.** The fixtures could be tuned to the predictions. Mitigation: they are fixed in
  §3.2 and §5 before the build, and the run does not change them.
- **The summary of where code ran.** Finding 1 comes from a review of a downstream project.
  `sum = requested` is a modelling choice. `L0_unsound_any_summary` covers every summary function,
  but only for this fixture's `maxErr`.
- **Dependency proofs are pointwise over R.** They are relative to the range: s0 matters outside
  R. A request over a wider range needs a new `Dep`. Reading a dependency proved for one range at
  another is not modelled.
- **Per-call choice.** For a relational target, no rule here makes a run value a bound (Q5,
  S2SET). The positive results of H1b are for a deterministic `exec`.
- **Normalisation soundness rests on two [hyp] readings** of the WGSL specification (declaration
  order, duplicate names), which this study does not read.
- **The encoding of locations as environment names (§3.4 (a))** makes the rules as built
  location-blind by construction for refutations. H3a then confirms the encoding, not a deep
  property. A separate location field on `Claim` is not modelled.
- **Lake.** Importing the parent's modules transitively through `weakest` may fail. If it does,
  a direct `require` of `evidence-contracts` at `..` is added and recorded as a deviation.
- **Core library.** If the core lemmas for `List.mergeSort` (a permutation) are not available in
  the pinned toolchain, a local insertion sort with its permutation lemma is written. If
  `norm_imp_sem` still cannot be proved universally, H2a is reported as not built. Fixture
  instances are not counted as evidence for it.

## 12. What stays the author's decision

- The reading of "never miss a refutation" for a refutation recorded under another location
  (§7, Q3).
- Whether a transferred value (L3) keeps the metric `maxErrorObserved` or gets a name of its own.
- Whether a per-stage location record enters the product, and where: claim assumptions, as
  encoded here, or a field of its own. Also whether KENV-S2 is lifted, without which no
  location-bound measured value is selected (H4).
- Whether the evidence subject of emitted WGSL is the byte text or the normalised text. Predicted
  safe for proofs; for runs only under `tool:order-invariant`.
- Who proves dependency sets and transfer bounds (the generator, the consumer), and whether a
  request's per-stage record must be known before a value is applied or may be checked after the
  run (H1-req).

## 13. Not studied

- The location inside a soundness result, and whole-library or dependency correspondence (§0).
- Binary32 and the WGSL accuracy table. NaN, infinities, flushing, signed zero.
- Sampled runs beyond their lower-bound reading. Estimates (unchanged from S2).
- P2 routes (`SPlan`) over location-aware asks.
- Toolchain or driver identity beyond today's environment names. The per-stage record is
  conjoined with them, not substituted for them.

## 14. What would be reported

For each hypothesis: proved, refuted or not built, with the theorem names. Also the filled cell
tables of §5, the mutant table with its kill results, the axiom list, the registered count against
150, and the parent checks' results. Every claim is labelled.
