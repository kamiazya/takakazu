# Amendment to PREREG-LOCATION, registered before any build

Status: registered after the independent review of `PREREG-LOCATION.md`, and before anything is
built or run. The pre-registration is committed at 5ad2386c and frozen; this amendment does not
edit it. Where the two differ, this amendment wins. The review's verdict was "accept after
fixes", with 3 blocking findings (B1–B3), 9 should-fix (S1–S9) and 3 nits (N1–N3). Each finding is
answered below by its id. Labels are those of the pre-registration. Every prediction is still
**[hyp]**.

## 1. B1: L0's reading, explicit records, and the summary of a proof

**The record carries both parts.** The pre-registration's `MRec.loc : LocRec` cannot hold what
NSILENT needs: a summary for L0 and a per-stage assignment for L1–L3. It is replaced by two fields:

- `MRec := ⟨kind : Kind, summary : Loc, stages : Option Assign, value : Nat⟩`
- `PRec := ⟨scope : all | at σ, summary : Loc, acc : Nat⟩`
- `Req := ⟨run : Run, stages : Option Assign, bound : Nat⟩`

`summary` is what today's records state: an environment name, as in KENV. `stages` is the
per-stage record, or `none` when it was not kept. A record of a run `ρ` is true when all three
hold:

- its `summary = sum ρ`;
- `stages ∈ {none, some ρ.actual}`;
- its value is true as in the pre-registration's §3.1: equal to `maxErr ρ.actual` for exhaustive
  kind, at most it for sampled kind.

A request's `stages` is likewise `none` or `some run.actual`. `LocRec` is withdrawn.

**L0 reads the request's run through `sum`.** For a measured record, `app0 sum r q := r.summary =
sum q.run`. For a proof, a scope-`all` proof always applies, and a scope-`at σ` proof applies when
`p.summary = sum q.run`. L1–L3 read only `r.stages` and `q.stages`, and a `none` on either side
makes them inapplicable. In the fixtures, `sum ρ := ρ.requested`.

**Every control as explicit lists.** Records are written `⟨kind, summary, stages, value⟩`, with
the run they record in brackets. Requests are written `⟨⟨requested, actual⟩, stages, bound⟩`.

| control | `recs` | request `q` | truth | L0 | L1 | L2 | L3 |
|---|---|---|---|---|---|---|---|
| NSILENT | `[⟨exh, gpu, some GCG, 0⟩]` (run ⟨gpu, GCG⟩) | `⟨⟨gpu, GGG⟩, some GGG, 0⟩` | F | A ✗ | R ✓ | R ✓ | R ✓ |
| SILENTREQ | `[⟨exh, gpu, some GGG, 1⟩]` (run ⟨gpu, GGG⟩) | `⟨⟨gpu, GGC⟩, none, 1⟩` | F | A ✗ | **R ✓** | **R ✓** | **R ✓** |
| SILENTREQPS | the same | `⟨⟨gpu, GGC⟩, some GGC, 1⟩` | F | A ✗ | R ✓ | R ✓ | R ✓ |
| NONDEP | `[⟨exh, gpu, some GGG, 1⟩]` (run ⟨gpu, GGG⟩) | `⟨⟨gpu, CGG⟩, some CGG, 1⟩` | T | A ✓ | R | A ✓ | A ✓ |
| TRANSFER | `[⟨exh, gpu, some GCG, 0⟩]` (run ⟨gpu, GCG⟩) | `⟨⟨gpu, GGG⟩, some GGG, 1⟩` | T | A ✓ | R | R | A ✓ |
| PROOFALL | `[⟨all, gpu, 4⟩]` | `⟨⟨gpu, σ⟩, some σ, 4⟩` for each of the 8 σ, and `qC := ⟨⟨cpu, CCC⟩, some CCC, 4⟩` | T at all 9 | A | A | A | A |
| PROOFONE | `[⟨at GCG, gpu, 0⟩]` | `⟨⟨gpu, GGG⟩, some GGG, 0⟩` | F | A ✗ | R ✓ | R ✓ | R ✓ |
| SUMDIFF | `[⟨exh, gpu, some CCC, 4⟩]` (run ⟨gpu, CCC⟩) | `⟨⟨cpu, CCC⟩, some CCC, 4⟩` | T | R | A ✓ | A ✓ | A ✓ |
| SAMPLED | `[⟨smp, gpu, some GGG, 0⟩]` (run ⟨gpu, GGG⟩, samples x ∈ {0, 10, 20, 30}) | `⟨⟨gpu, GGG⟩, some GGG, 0⟩` | F | mutant control only | | | |

`D = [s1, s2]` and `T = [⟨GCG, GGG, 1⟩]`, both with their proofs, as registered. Every cell other
than SILENTREQ's L1–L3 cells keeps its registered prediction. The PROOFALL cells now cover 9
requests. `MproofGate`'s kill uses `qC`: `summary gpu ≠ sum qC.run = cpu`.

## 2. B2: SILENTREQ, decided R

**Decision.** Under the registered `app1`–`app3`, SILENTREQ is predicted **R** in L1, L2 and L3.
This is the pre-registration's own definition: a request without a per-stage record makes L1–L3
inapplicable. The table of `PREREG-LOCATION.md` §5.1 said "A ✗" there, and that is withdrawn.

**The other reading is registered as a mutant, not as a rule.** The other reading treats a
summary-only request as the constant assignment of its summary. It is registered as
**`MreqConst`**: L1 with `q.stages.getD (const (sum q.run))`. It is not registered as a rule,
for two reasons:

- It is L0 in disguise. It reads nothing the request's summary does not already say, so it
  inherits L0's failure.
- A rule is registered here only when it is intended to be sound.

`kill_MreqConst` is new. Under `MreqConst`, SILENTREQ is admitted (const gpu = GGG = the record's
stages) while the ask is false. The real L1 refuses it.

**H1-req, restated.** No rule that reads only the request's summary is sound: L0 and `MreqConst`
both admit SILENTREQ while it is false. L1–L3 refuse it because they need the request's per-stage
record. That refusal has a cost: every summary-only request is refused under L1–L3, whatever its
truth. H1-req is refuted if `MreqConst` refuses SILENTREQ, or if L1–L3 admit it.

## 3. B3: DUP's differing points

Under `MdupFirst`, D₁ means x + 1 and D₂ means 2x. They agree at x = 1 (both 2) and differ at x = 0
(1 against 0) and at x = 2 (3 against 4). The pre-registration's "differ at 1" is withdrawn.
`kill_MdupFirst` states the witness x = 0, and the difference at x = 2 as well. No other
registered theorem names a point of DUP.

## 4. S1: sampled records in the reverse direction

REORDEREXEC and SEMRUN carry an observed 0 from A. As lower bounds, 0 stays true for A′ and B, so
they do not refute the `no` and `withAssumption` cells for sampled runs. The reverse direction is
registered:

| control | record | carried to | expected |
|---|---|---|---|
| REORDEREXEC-R | sampled run of `A′` at x = 3, value 1 (a true lower bound: `execT A′ 3` has error 1) | A, along normEq | false as a lower bound: `execT A = m₂` on R, so A's maximum error is 0 |
| SEMRUN-R | sampled run of `B` at x = 5, value 1 (true) | A, along semEq | false as a lower bound |

Two new theorems: `smp_norm_needs_assumption` and `smp_sem_fails` [eval]. The mutants
`MrunNorm` and `MrunSem` now apply to every run kind. Each `kill_` theorem states both flips: the
exhaustive one in the forward direction, and the sampled one in the reverse direction. The cells
`carry_smp_norm` (`withAssumption`) and `carry_smp_sem` (`no`) are backed by these two. The
exhaustive run also fails in the reverse direction (observed maximum 1 carried to A, whose maximum
is 0). That fact is folded into the same two theorems, and it adds no name.

## 5. S2: invariance for W0 and W5

Two theorems are added: `refuted_env_irrelevant_W0` and `refuted_env_irrelevant_W5`.

Predicted reasons:

- A refuted record is never a witness, and it never meets `G` at a level.
- Product `Refutes` and `WR` read no assumption, and `cidR` has no environment.
- For W5, changing `d`'s environment can change whether `d.key = e.key`. If it does, `Def5` stops
  reading `d`, but `Ref0` still blocks, because `d` then has `e`'s range, which covers the ask's.

If W5's invariance needs a hypothesis beyond the registered statement (for example a non-empty or
well-formed ask range), the theorem is reported as refuted in its registered form, and the needed
hypothesis is recorded. It is not re-scoped.

## 6. S3: H4 restricted to its fixtures

H4 is restated: **on the two stated fixtures**, a location-bound value passes the hard step and is
excluded at the assurance step. "Every" is withdrawn; there is no universal claim.

The fixtures, over the parent's `hFixed`, `ct`, `runE`, `idF`, `wfW`, `useOf`, `bound` and
`tied_one`:

- `locE := runE (ct hFixed (.within 1) 0 65535 (locNames GGG)) idF wfW`, with
  `locV2 := ⟨"fixedLoc", hFixed, wordConvention, [locE], tied_one rfl rfl⟩` and
  `u := useOf 0 65535 (locNames GGG)`. **`KENV_loc`**: `(locV2.toCandidate u rfl).values =
  [(maxErrorObserved, 1)]`, and the selection under `bound maxErrorObserved 1` is
  `[.unmetAssurance [⟨locE.claim.id, .tested, some fixedSubject, some (rangeOf ["x"] [⟨0, 65535⟩])⟩]]`.
  That is the profile entry `Valued2.profile` gives, written as a requirement.
- `carE` is the same with environment `["tool:order-invariant"]`, and **`KENV_carried`** states the
  same two facts for it.
- **`NSILENT_today`**: `sumE := runE (ct hFixed .exact 0 65535 ["loc:gpu"]) idF wfW` gives
  `usable (useOf 0 65535 ["loc:gpu"]) sumE = true`. `usable` takes no assignment argument, so this
  shows only that today's row reads names, which is L0's input. It says nothing about
  `fixedImpl`'s truth.
- **`envSub_not_L1`**: `envSub ["loc:s0=gpu"] (locNames GGC) = true` (a partial record passes), and
  `envSub (locNames GGG) (locNames GGG ++ locNames GGC) = true` (a union use cannot say which
  assignment ran).

## 7. S4: the summary of a refutation and of a request

`RRec := ⟨summary : Loc, stages : Option Assign, run : Run, x : Nat, b : Nat⟩` and
`RReq := ⟨scope : all | at σ, summary : Loc, bound : Nat⟩`. A refutation is genuine when
`err run.actual x > b`. `Known L` reads `stages`: a refutation with `none` blocks under the
registered rules. `MsummarySkip` lets a summary-only refutation block only when
`r.summary = q.summary`.

The controls, explicitly:

| control | refutation | request |
|---|---|---|
| RSAME | `⟨gpu, some GGG, ⟨gpu, GGG⟩, 1, 0⟩` | `⟨at GGG, gpu, 0⟩` |
| RNONDEP | `⟨gpu, some CGG, ⟨gpu, CGG⟩, 1, 0⟩` | `⟨at GGG, gpu, 0⟩` |
| RDEP | `⟨gpu, some GGC, ⟨gpu, GGC⟩, 63, 1⟩` | `⟨at GGG, gpu, 1⟩` |
| RALL | `⟨gpu, some GGC, ⟨gpu, GGC⟩, 63, 1⟩` | `⟨all, gpu, 1⟩` |
| RSUMMARY | `⟨gpu, none, ⟨gpu, CCC⟩, 63, 3⟩` | `⟨at CCC, cpu, 3⟩` |

The predicted cells of the pre-registration's §5.4 are unchanged.

## 8. S5: Mscope and PROOFONE's environment

`Mscope` is restated as a pure mutant: every proof is treated as scope `all`, whatever its
summary. Its claimed link to "today's S2 reading of an environment-free proof" is withdrawn,
because PROOFONE carries the summary `gpu`. The correct link is this: today's S2 serves a proof to
every use that allows its environment names, and it has no scope. So on PROOFONE it behaves as
**L0** (`cell1_PROOFONE_L0` = A ✗), not as `Mscope`. Both admit PROOFONE while it is false, for
different reasons. `kill_Mscope` is unchanged: the mutant gives A in L1–L3, and the real rules
give R.

## 9. S6: L3's value

Under L3 a record can apply by several paths: `app2`, and each `t ∈ T` from its stages to the
request's. Each path gives a proved upper bound: `r.value` for `app2`, `r.value + t.δ` for a
transfer.

- Admission is `∃` a path whose value is at most `bound`.
- The computable value is the **least** value over the applicable paths, and `none` when no path
  applies.
- Taking the least is sound, because every path is sound (`app3_sound` is stated per path).
- With `app2` applicable, the least is `r.value`.

The equivalence of the `∃` form and the least form is a helper lemma and is not registered. On the
registered fixtures `T` has one entry, so at most two paths exist.

## 10. S7: B-loc is relative to the proved dependency set

`refute_transfer` and `Bloc_KnownL2` are stated for a given `Dep` with its proof. With
`D` = all stages, `DependsOnly` holds trivially, and `Known L2` equals `Known L1`. This is the new
theorem **`KnownL2_univ_iff_KnownL1`**. So B-loc is not a property of a rule alone. It is a
property of a rule together with the dependency knowledge it uses.

The tier is restated: **B-loc (tier 1 of Q3) is judged against the finest proved dependency set
the fixture supplies, `D₀ = [s1, s2]`.** A rule that uses a coarser proved set misses refutations
that `D₀` shows to apply. `Known L1` is `Known L2` with the coarsest set, and RNONDEP shows the
miss.

The same holds on the positive side: L2 with all stages is L1 (`L2_univ_iff_L1`). A coarser set
refuses more true asks there, and is still sound.

## 11. S8: tier 4 ranks, it does not drop

In the Q1 decision order, tiers 1–3 drop a rule. Tier 4 does not: among the rules that survive
tiers 1–3, it prefers the one whose refusals are a proved subset of another's, by the chain. Tier
5 breaks only ties that tier 4 leaves. This is WEAKEST's tier 5 as amended. In Q3, tiers 1 and 2
drop, tier 3 is the author's reading, and tiers 4 and 5 rank.

## 12. S9: the text model, String lemmas and fuel

**Risk.** `norm_imp_sem` over `String` needs `splitOn` and `intercalate` lemmas, such as "splitting
a join of lines that contain no newline gives the lines back". The `List` lemmas exist (the
reviewer found `List.mergeSort_perm` in the pinned toolchain), but the `String` ones may not.

**Decision, made now.** The model's emitted text is a list of lines, `Text := List String`.
- `byteEq t t' := t = t'`.
- `normS t := t.mergeSort (· ≤ ·)` and `normEq t t' := normS t = normS t'`.
- `meaning : Text → Option (Nat → Nat)`, and `digest t name` is the line of `name`.
- `print t := "\n".intercalate t` is used only to state the link to bytes. That link is:
  `print t = print t' ↔ t = t'` when no line contains a newline. It is attempted as a helper
  lemma. If it is not proved, it is reported as [hyp], and every Q2 result is stated about line
  lists.

The fixtures of the pre-registration's §5.2 become their line lists, e.g. `A = ["main=call:h;dbl",
"h=inc"]`.

**Fuel.** Evaluation runs with a call-depth fuel of `t.length + 1`. `meaning t = none` in each of
these cases:
- a line does not parse;
- a statement is unknown;
- a name repeats;
- `main` is missing;
- evaluation at x = 0 exhausts the fuel. This happens exactly when the call graph from `main` is
  cyclic.

Otherwise `meaning t = some f` with `f x := (eval x).getD 0`. The helper lemma "`eval x = none ↔
eval 0 = none`" (call depth does not depend on x) makes the `getD` default unreachable. The default
0 is never read as a value. If that lemma is not proved, `meaning` is defined to be `none` unless
`eval x` succeeds for every x ∈ R ([exh] on R), and that is recorded as a deviation.

## 13. Nits

- **N1.** `chain_L1_L2`, `chain_L2_L3`, `chain_KnownL1_KnownL2`, `chain_KnownL2_Blind`,
  `Bloc_KnownL2`, `Bindep_Known` and `proofAll_app` follow from the definitions. They stay
  registered, because they pin the definitions, and are reported as "[proof], by definition". The
  evidence for the properties they name is the mutant kills (`ML2decl`, `ML3decl`, `Mscope`,
  `MproofGate`, `MnoScope`, `MsummarySkip`, `MreqConst`) and the counterexamples.
- **N2.** The pre-registration's §3.1 "every summary function of the assignment" is corrected to
  "every `sum : Run → Loc`", as in H1a. Proof plan: the three runs `⟨gpu, GCG⟩`, `⟨gpu, GGG⟩` and
  `⟨gpu, GGC⟩` have `maxErr` 0, 1 and 4, and two of them share a summary under any `sum`.
- **N3.** `MnoScope` reads a scope-`all` request at a deployment `σ_dep`, which is now a parameter.
  `kill_MnoScope` quantifies over all 8 choices. It predicts that the mutant blocks RALL only at
  the two assignments that agree with GGC on `[s1, s2]` (GGC, CGC), and fails to block at the other
  six, while RALL is false. The choice of GGG is withdrawn.

## 14. Checks, amended

Step 3 of `location/check.sh` pins:
- `PREREG-LOCATION.md` against 5ad2386c;
- this amendment against the commit that adds it, which `README-LOCATION.md` records;
- the Lean inputs against bf5df529, as registered.

Step 6 counts the registered names below.

## 15. Registered theorem names and count: 156

Changes against the pre-registration's 150:

- Q1: `kill_MreqConst` (+1).
- Q2: `smp_norm_needs_assumption`, `smp_sem_fails` (+2).
- Q3: `refuted_env_irrelevant_W0`, `refuted_env_irrelevant_W5`, `KnownL2_univ_iff_KnownL1` (+3).
- No name is removed. The SILENTREQ cells keep their names with the predictions of §2.

| family | names | count |
|---|---|---|
| Q1 universal | `app1_sound`, `app2_sound`, `app3_sound`, `dep_maxErr`, `proofAll_app`, `proofAll_sound`, `chain_L1_L2`, `L2_univ_iff_L1`, `chain_L2_L3`, `L0_unsound_any_summary` | 10 |
| Q1 fixture facts | `maxErr_table`, `dep_fixture`, `transfer_fixture`, `proofAll_fixture` | 4 |
| Q1 cells | `cell1_<ctl>_<L>`, ctl ∈ {NSILENT, SILENTREQ, SILENTREQPS, NONDEP, TRANSFER, PROOFALL, PROOFONE, SUMDIFF}, L ∈ {L0, L1, L2, L3} | 32 |
| Q1 truths | `truth1_<ctl>` for the 8, `truth1_SAMPLED` | 9 |
| Q1 strictness | `strict_L1_L2`, `strict_L2_L3`, `L0_not_imp_L1`, `L1_not_imp_L0` | 4 |
| Q1/Q4 today's types | `envSub_not_L1`, `KENV_loc`, `NSILENT_today` | 3 |
| Q1 kills | `kill_ML2decl`, `kill_ML3decl`, `kill_Msampled`, `kill_Mscope`, `kill_MproofGate`, `kill_MreqConst` | 6 |
| Q2 universal | `byte_imp_norm`, `norm_imp_sem`, `proof_carry_byte`, `proof_carry_norm`, `proof_carry_sem`, `run_carry_byte`, `run_carry_norm`, `run_carry_sem_faithful`, `carry_both` | 9 |
| Q2 strictness and counterexamples | `strict_byte_norm`, `strict_norm_sem`, `run_norm_needs_assumption`, `run_sem_fails`, `smp_norm_needs_assumption`, `smp_sem_fails`, `digest_not_subject` | 7 |
| Q2 cells | `carry_<k>_<rel>`, k ∈ {proof, exh, smp}, rel ∈ {byte, norm, sem} | 9 |
| Q2 kills | `kill_MdupFirst`, `kill_MnormStmt`, `kill_Mdigest`, `kill_MrunSem`, `kill_MrunNorm` | 5 |
| Q2/Q4 | `KENV_carried` | 1 |
| Q3 (a) | `refuted_env_irrelevant_<W0, W5, W1, W2o, W2>` (5); `cell3_<RENC, WKLOCP, WKLOCT>_<W0, W5, W1, W2o, W2>` (15); `truth3_RENC`, `truth3_WKLOC` (2) | 22 |
| Q3 (b) cells | `cell3_<RSAME, RNONDEP, RDEP, RALL, RSUMMARY>_<Blind, KnownL1, KnownL2>` | 15 |
| Q3 (b) truths | `truth3_<ctl>` for the 5 | 5 |
| Q3 (b) properties | `refute_transfer`, `Bloc_KnownL2`, `Bloc_KnownL1_fails`, `Bindep_Known`, `chain_KnownL1_KnownL2`, `chain_KnownL2_Blind`, `strict_KnownL1_KnownL2`, `strict_KnownL2_Blind`, `KnownL2_univ_iff_KnownL1` | 9 |
| Q3 kills | `kill_MnoScope`, `kill_MsummarySkip` | 2 |
| vacuity | `inst_L2`, `inst_L3`, `inst_proofAll`, `inst_refute_transfer` | 4 |

Totals:

- Q1: 10 + 4 + 32 + 9 + 4 + 3 + 6 = 68
- Q2: 9 + 7 + 9 + 5 + 1 = 31
- Q3: 22 + 15 + 5 + 9 + 2 = 53
- vacuity: 4

**Total: 68 + 31 + 53 + 4 = 156.** A missing or extra registered name is a reported deviation.

The decision orders are unchanged except for §10 (B-loc is judged against `D₀`) and §11 (tier 4
ranks). The predicted recommendations stand:

- Q1: L3, whose defaults are L1.
- Q3: `Known L1` stops at tier 1, and the pick between `Blind` (W2o as built) and `Known L2` is left
  to the author's reading.

## Re-review response (registered before any build)

The re-review accepted this amendment; all blocking findings are resolved. Three corrections:

- **N-a (§12).** The helper "if no line contains a newline, `print t = print t' ↔ t = t'`" is false:
  `print [] = "" = print [""]`. It is registered with the hypotheses `t ≠ []` and `t' ≠ []`, which is
  also what core's `splitOn_intercalate` assumes. Every text in the fixtures is nonempty.
- **N-b (§2).** "A rule that reads only the request's summary cannot be sound" is false, since a rule
  that admits nothing is sound. Replaced by: a rule that reads only the request's summary cannot tell
  SILENTREQ from its true twin `⟨⟨gpu, GGG⟩, none, 1⟩`, so any such rule that admits the twin admits
  SILENTREQ. Registered as `summaryOnly_twin` in place of the earlier statement; the count is
  unchanged.
- **N-c (§5).** The W5 invariance rests on WR's well-formedness (`wellFormedOpt r.domain`), which
  every rule includes. It needs a non-intersection lemma in the direction "ask ⊆ d", the reverse of
  the existing `not_far_of_sub`; registered as a helper (helpers are not counted).

The registered count stays 156 (Q1 68, Q2 31, Q3 53, vacuity 4). This amendment is pinned at the
commit that adds this section.
