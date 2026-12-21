# Preregistration (draft): telling exhausted search, budget stops, unsupported candidates, unmet evidence and unguaranteed optimality apart

Status: **draft for design review, revision 5 (after the independent review, two re-reviews and a review of the survey and draft). Written before any trial code, any implementation and any run.** Date: 2026-12-21.

This draft is for [Distinguish exhausted search from infeasibility and replay only authorized plan alternatives (#862)](https://github.com/kamiazya/takakazu/issues/862). It runs the issue's "small discriminating trial" against today's selection interfaces. The survey it rests on is [`SURVEY.md`](SURVEY.md). The review findings and what changed are listed under [Changes after review](#changes-after-review). Later changes are appended under [Amendments](#amendments) only.

**Hold.** The trial stays at design and preregistration until both of these have finished:

- the running trial of [Design an assurance policy shared by selection, plan and generation (#856)](https://github.com/kamiazya/takakazu/pull/856), with its verdict recorded;
- the placement of the selection work in [Derive selection candidates from realizations (#828)](https://github.com/kamiazya/takakazu/pull/828), [Return the chosen offer from a selection and connect it to Plan.check (#844)](https://github.com/kamiazya/takakazu/pull/844) and [Select only among offers whose plan passes Plan.check (#847)](https://github.com/kamiazya/takakazu/pull/847), merged or closed.

The steps after the hold come in this order:

1. Amendment 0 names the fixed commits.
2. The oracle is written, and its hash is recorded in Amendment 1.
3. Only then is any trial code written.
4. The mandatory timing pilot of section 4 runs, printing no outcome.
5. Amendment 2 fixes the time limit, or the parallel plan, from the pilot's measurement.
6. Only then does the registered run print any outcome.

No step may be taken out of this order.

## 1. Fixed commits (provisional; Amendment 0 confirms or replaces them)

| Name | Commit | Role |
| --- | --- | --- |
| M | `e810e5f` (`main`) | `selectWith`, `Plan.check`, `Quality.Requirement`, `Assurance.check` |
| T | `3cfcbcb` (head of #847, containing #828 `eb2b02f` and #844 `2ae12ed`) | `Offer`, `Offer.toCandidate`, `Offer.check`, `Offer.selectFeasible`, `Offer.Selected`, the fixture of `OfferExamples` |
| X | `41917da` (head of #834), optional | `SelectChecks`, compared against only. The trial does not depend on it |

**What Amendment 0 may change.** Amendment 0 may change exactly these three things, and nothing else.

1. **Names.** It may map a declaration name used here to the name it lands under. If the policy of #856 lands first, it states that `Request` below is read as `Request.strict`. The trial uses no allowed assumptions either way.
2. **The fixed commits** of this table.
3. **Dropping `narrow`.** It may drop `narrow` only if `narrow` cannot be built without library changes. Dropping it also drops:
   - S19;
   - the domain `V_unfit` and its 20 (order, budget) pairs, which is 20 × 27 × 4 × 4 × 3 = 25,920 grid cells, leaving 48 × 27 × 4 × 4 × 3 = 62,208;
   - `V_unfit` as a replay domain;
   - the `V_unfit` route and S19 from M6's row (M6 keeps S7, S8, S8b and its other grid routes).

   The `precondition` kind (`unfit`) is then listed as untested in L6.

**The fact table.** It covers the offers, values, sites, claim ids, needs and bounds of section 4. If #847 lands with any change to it, the expected values of section 5 are void. They must then be recomputed by hand, rewritten and re-registered by amendment before the oracle is written. They are never remapped. A fact-table change is not one of the three changes above: it needs its own amendment before the oracle.

The licence is fixed now (section 2), not by Amendment 0.

## 2. Scope and placement

**Placement.** The trial is a Lake package in `research/selection-outcomes/` on a research branch. It depends on the library at T and imports it.

- It adds no module, unit, placement or public name to the library.
- It changes no file under `Evidentc/`, `std/`, `governance/`, `docs/assurance-policy.md` or `research/assurance-policy/`.
- It is not proposed for `main`. If its results are ever to be kept on `main`, that is a new `experiments/<name>/` with `check.sh`, `README.md`, `Axioms.lean`, `ci.json` and a package unit, within the A-resources limits of `docs/experiment-acceptance-policy.md`. At the scale of this trial (about 115 to 350 minutes) it would not meet them (the time limit is 60 minutes), so that would need a reduced design. A path outside `experiments/` would be class X there.

**Licence.** Every file of the package, the oracle included, is under the repository's root licence, with no SPDX line, like the experiments on `main` and the trial under `research/` on the assurance-policy branch (#856).

**Not built.**

- No solver.
- No persistent cache. A "recorded outcome" is a Lean value in the same run, never written to disk and read back.
- No public API, no new evidence model, no claim revisions.

**Reused interfaces.** These are called unchanged:

- `Offer.toCandidate`, `Offer.code?` and `Offer.check`;
- `Selection.Candidate.facts`, which gives the `Facts` with the verdict of `Assurance.check`;
- the public step functions `ambiguities`, `hardExclusions` and `assuranceExclusions` of `Select.lean`, which take `Facts`;
- `selectWith`;
- `Plan.Refusal`;
- `Offer.selectFeasible` (for the baseline only).

**Re-implemented code, registered here.**

- **(R1) Candidates at every site.** `Offer.feasibleCandidate` returns `none` for an unavailable site (`Feasible.lean:74-80` at T). The trial therefore builds the candidate of every offer whose code is generated, whatever its site. It uses `Offer.toCandidate` and appends `req.further.map (·.requirement)` to `own`, which is the body of `Offer.feasibleCandidate` without its site test. Mutant M6 restores the site test, and with it the behaviour of `Offer.feasibleCandidates`.
- **(R2) Memoized candidates.** `Offer.toCandidate` evaluates `o.code? name` on every call (`Offer.lean:200-206` at T). It is therefore memoized, so that the real function is still called, once per key.
  - **The key.** (offer, request, claim list). That is at most 4 offers × 2 requests × 54 claim lists = 432 keys.
  - **The 54 claim lists.** They are the 27 vectors, plus the 27 lists with exactly one offer's record `Ref` and the other two in `{none, P, Tst}`.
  - **Who uses them.** The second set occurs only in replays, and only M3c runs `W` there.

  The code, subject and values of an offer are read from the memoized candidate. They depend only on the offer and the name `"scale"`.
- **(R3) Memoized checks.** `Offer.check` depends only on (offer, claim list, sites, request). Its results are memoized under that key. That is at most 3 × 54 × 4 × 2 = 1,296 keys.
- **(R4) Memoized baseline.** The baseline `V0` is memoized under its key (section 6, H0).
- **(R5) Projection.** A projection `project : Outcome → Json` maps the Lean outcome into the oracle's schema. Refusals are written by constructor and argument, and requirements by claim id, level and subject. **Subjects are written as symbols**: the subject of an offer's code is written `subject(<offer name>)`, and a site as its name. The printed code never enters the projection. A subject string is turned into its symbol by looking it up in P1's table of the three subjects, never by the offer being processed; a string not in that table is not turned into a symbol, and the cell is incomplete. That each symbol stands for the real subject is checked once, in P1.

The precondition row (section 5) checks R2 to R5 against recomputation.

**Kinds of reason.** `Refusal.kind` has the kinds `capability`, `precondition`, `evidence` and `internal` (`Transform/Refusal.lean:37-45` at T). The kinds `quality` (a hard constraint) and `unsupported` (no lowering) are **new, and belong to the trial only**.

**The one new piece.** The wrapper `W` in section 4 is the survey's "minimum addition", written outside the library. The trial asks whether that addition is enough, and whether today's interfaces alone conflate the states.

## 3. Questions

- **Q1.** Does a budget stop ever read as infeasibility, or as a guaranteed optimum?
- **Q2.** Over a named domain, are these each reported as such: unsupported candidates (no lowering, unfit, site unavailable), unmet evidence and quality failures? When several apply to one candidate, are all of them kept?
- **Q3.** Is the request ever changed except by an explicitly ordered alternative whose trigger holds? Is a budget stop, an undecided outcome or a suggestion ever such a trigger?
- **Q4.** Is a replayed choice rechecked against the current claims and sites, and rejected when its support is gone, without re-running discovery?
- **Q5.** Is "best over D" stated only when the search over D was exhausted, and D and the environment are the current ones?
- **Q0 (baseline).** Do today's results (`Offer.selectFeasible` on what a caller would pass) return equal values for primary outcomes that the oracle tells apart?

## 4. Fixture, wrapper and grid

### Fixture

From T (`Evidentc/Realization/OfferExamples.lean`, `Examples.lean`): the model `scale`, the need `needBoth` (inputs below 65536, within 2, any site), the bounds `boundsBoth` (`x ∈ [0, 65535]`), and the name `"scale"`.

**The fact table.** The values are those pinned by the guards of T.

| Offer | Site | `maxError` | `divisions` | Fit for `needBoth` |
| --- | --- | --- | --- | --- |
| `split` | rust | 0 | 3 | fits |
| `fixed` | wgsl | 2 | 0 | fits |
| `direct` | rust | 0 | 1 | fits |
| `narrow` (new) | rust | — | — | `unfit .domain` |

**`narrow`.** It is built in the trial package: `direct`'s implementation, lowering model and accuracy, with the domain `a < 256` and the claim id `scale.narrow.realizes`. Its fit is `FitDecision.unfit .domain h`, where `h : ¬ Fit needBoth narrow` because `needBoth`'s space is not covered. No code is generated for it, so it has no subject and no values.

If `narrow` cannot be built without library changes, Amendment 0 drops it and the cases that use it. It then lists the `precondition` kind (`unfit`) as untested. `notLowerable` is untested in any case, because no offer of the fixture has a model that the frontend refuses.

**Claims.** `P(o)` is the proven claim of offer `o` as in `Examples.claims`. `Tst(o)` is the same record with status `tested`, and `Ref(o)` the same record with status `refuted`.

- A **claim vector** gives each of `split`, `fixed` and `direct` a status in `{none, P, Tst}`, which makes 27 vectors.
- Named vectors:

| Vector | split | fixed | direct |
| --- | --- | --- | --- |
| `C_all` | P | P | P |
| `C_d` | none | none | P |
| `C_none` | none | none | none |
| `C_t2` | none | Tst | Tst |

**Requests.**

- `R_p` is `askProven`: own claim `proven`, no further requirement.
- `R_t` is the same with `evidence := .tested`.

**Quality requirements.** The tie rule is `refuse` throughout.

| Name | Bounds | Objectives |
| --- | --- | --- |
| `Q_acc` (`accuracyFirst`) | none | `maxError`, then `divisions` |
| `Q_div2` | `maxError ≤ 2` | `divisions` |
| `Q_imp` | `maxError ≤ 0`, `divisions ≤ 0` | none |
| `Q_tie` | none | `maxError` |

`Q_tie` is the tie requirement used in FeasibleExamples at T, which gives `tie ["direct", "split"]`.

**Alternatives.** An alternative is a pair (request, quality requirement) with a trigger. The trigger is a set of reason kinds. The fixture's catalogue has two entries, both with the trigger `{evidence}`:

- `A1 = (R_t, Q_acc)`;
- `A2 = (R_t, Q_div2)`.

A request authorizes an ordered list of alternatives: `[]`, `[A1, A2]` or `[A2, A1]`.

### Domain and revision

A domain is a finite list of entries in search order. An entry is a realization name with an `Offer`, or a realization name with no offer ("no lowering"). The trial writes the domains out:

- `V_full = {split, fixed, direct}`;
- `V_unl = {split, fixed, direct without its offer}`;
- `V_unfit = {split, fixed, direct, narrow}`;
- for named cases only, `D2 = [split, direct]` and `D3' = [split, direct, fixed]`.

The default order of `V_full` is `D3 = [split, fixed, direct]`.

**Revision.** The revision of a domain is the list of entries sorted by name, each with three parts:

- its name;
- its subject, `subject site (code.print)`, or `none` when no code is generated;
- its values (`Offer.values`), or `none`.

Two revisions are compared entry by entry, and the differences are reported as `new`, `removed` and `changed` names.

**Environment.** The environment is the list of available sites.

### The wrapper `W`

`W budget domain claims sites (request, quality) alternatives` returns a `Result`. A `Result` is the list of tried outcomes, in order, and the suggestions.

**Step 1: examine a prefix.** The examined entries are the first `min budget |domain|` entries. The stop is `exhausted` when every entry was examined, and `budget` otherwise.

**Step 2: collect every reason of each examined entry.** Per entry, the reasons form a set of (kind, reason), and an evidence status is also recorded.

- An entry without an offer gets (`unsupported`, `noLowering`), and its evidence status is `blocked`.
- An `unfit` offer gets (`precondition`, `unfit why`), and its evidence status is `blocked`.
- Code that is not generated gets (`precondition`, `notLowerable msg`), and its evidence status is `blocked`.
- A site not in `sites` gets (`capability`, `siteUnavailable site`).
- **Every offer whose code is generated.** This applies whatever the offer's site. The candidate is built by R1. Then `ambiguities`, `hardExclusions` and `assuranceExclusions` are evaluated on its `Candidate.facts []`, giving the kinds `quality` and `evidence`. The evidence status is `met` or `unmet`.

**Step 3: decide among the admitted entries.** `selectWith [] quality` runs on the R1 candidates of the examined entries that have no reason. The result is `prefixDecision`. If it is `chosen o`, `Offer.check` runs on `o` with the same claims, sites and request.

**Step 4: name the outcome.** The precedence is fixed. A budget stop comes first, then the decision.

| Stop | Decision | `Offer.check` | Outcome |
| --- | --- | --- | --- |
| `budget` | `chosen o` | passes | `found o`, optimality `notEstablished (unexamined …)` |
| `budget` | anything else (`refused`, `tie`, `undetermined`) | — | `partial`, with `prefixDecision` kept |
| `exhausted` | `chosen o` | passes | `found o`, optimality `bestOver revision environment` |
| `exhausted` | `refused` | — | `infeasibleOver revision environment` |
| `exhausted` | `tie` or `undetermined` | — | `undecided decision` |
| either | `chosen o` | fails | `checkFailed o refusals` |

- **`checkFailed`** is defined so that it cannot be hidden. The oracle never produces it. Every occurrence is a counted disagreement under H2 and H4, never a `partial`.
- **`tieBroken`** cannot occur, because every quality requirement uses `refuse`. If it does occur, it is a disagreement.
- **The fields of each outcome.** Each outcome carries:
  - the revision of the whole domain, not only of the admitted entries;
  - the environment;
  - the effective request and quality requirement;
  - the budget and the stop;
  - the examined and unexamined names;
  - the per-entry reasons and evidence status;
  - the alternative index (0 for the request itself).

**Step 5: try alternatives.**

- **The order.** The authorized alternatives are tried in their given order, each with the same budget, domain, claims and sites. Alternative `k+1` is tried only while the outcome of alternative `k` is `infeasibleOver` and all its reason kinds are inside the trigger of `k+1`.
- **What never triggers.** A `partial`, `undecided`, `found` or `checkFailed` outcome never triggers an alternative.
- **The effective index.** It is the index of the last alternative tried. The final outcome is that alternative's outcome, and every earlier outcome is kept in order. When every alternative fails, the effective index is the last one tried. With no alternatives, nothing is retried.

**Step 6: report suggestions.** When the final outcome is `infeasibleOver`, the suggestions are the catalogue entries not authorized by the request whose trigger holds on its reasons, in catalogue order. Suggestions are reported only. They never change the request, the outcome or the effective conditions.

**Step 7: replay.** `replay recorded domain' claims' sites'` looks up the recorded offer by name in `domain'`. It never calls `selectWith` or `W`, and never examines another entry.

| Lookup | Recheck | Outcome |
| --- | --- | --- |
| name absent, or present without an offer | — | `replayMissing` |
| offer is `unfit` (`Offer.check` returns `none`) | — | `replayUnfit` (defined; not reachable in the fixture) |
| offer found | `Offer.check` with `claims'`, `sites'` and the recorded effective request fails | `replayRejected refusals` |
| offer found | the check passes | `replayOk` |

**Optimality after a successful replay.**

- It stays `bestOver` only when the recorded optimality was `bestOver`, the revision of `domain'` equals the recorded one, and `sites'` equals the recorded environment.
- Otherwise it is `notEstablished`, with one or more of these reasons:
  - `unexamined names` (carried from the recording);
  - `new`, `removed` or `changed` names;
  - `environmentChanged old new`.

### Named cases

The defaults are:

- order `D3`;
- sites `[rust, wgsl]`;
- `R_p`, `Q_acc`;
- no alternatives.

A replay uses the recorded effective request. Section 5 gives the expected values.

| Case | Setting | Issue's step |
| --- | --- | --- |
| S1 | `C_d`, budget 0 | zero budget, only eligible plan last |
| S2 | `C_d`, budget 2 | prefix budget |
| S3 | `C_d`, budget 3 | full budget |
| S4 | `C_none`, budget 3 | exhaustive, evidence only |
| S5 | `Q_imp`, `C_all`, budget 3 | exhaustive, quality only |
| S6 | `Q_imp`, `C_none`, budget 3 | several reasons per candidate |
| S7 | `C_all`, sites `[wgsl]`, budget 3 | capability, with a winner |
| S8 | `C_d`, sites `[wgsl]`, budget 3 | remove a dependency (the site) |
| S8b | `C_d`, domain `V_unl`, budget 3 | remove a dependency (the lowering) |
| S9 | `Q_div2`, `C_all`, `D2`, budget 2 | before adding a cheaper implementation |
| S9r | replay of S9 over `D3'`, `C_all` | add a cheaper implementation, replayed |
| S9d | `Q_div2`, `C_all`, `D3'`, budget 3 | the same, rediscovered |
| S9p | `Q_div2`, `C_all`, `D3'`, budget 2 | conforming, optimality unknown |
| S10 | replay of S3 with `C_none` | invalidate one evidence record (removed) |
| S10b | replay of S3 with `Ref(direct)` in place of `P(direct)` | invalidate one evidence record (refuted) |
| S11 | `C_t2`, budget 3, alternatives `[]` | zero alternatives; suggestions only |
| S12 | `C_t2`, budget 3, alternatives `[A1, A2]` | two ordered alternatives |
| S12r | as S12 with `[A2, A1]` | the order matters |
| S13 | `C_t2`, budget 2, alternatives `[A1, A2]` | a budget stop authorizes nothing |
| S14 | `C_t2`, sites `[]`, budget 3, alternatives `[A1, A2]` | the trigger is not met |
| S15 | `Q_tie`, `C_all`, budget 3, alternatives `[A1, A2]` | an undecided outcome authorizes nothing |
| S16 | `Q_tie`, `C_all`, order `[direct, split, fixed]`, budget 2 | budget stop before tie |
| S17 | replay of S3 with sites `[wgsl]`, `C_d` | the environment changed: the support is gone |
| S18 | replay of S7 with sites `[rust, wgsl]`, `C_all`, `D3` | the environment changed: optimality is void |
| S19 | `C_d`, domain `V_unfit` in order `[split, fixed, direct, narrow]`, budget 4 | the precondition kind |
| S20 | `C_none`, budget 3, alternatives `[A1, A2]` | every alternative fails |

### Grid

One cell is a domain with an order, a budget, a claim vector, a site list, a quality requirement and an authorized list of alternatives.

| Domain | Orders | Budgets | Order × budget |
| --- | --- | --- | --- |
| `V_full` | 6 permutations | 0–3 | 24 |
| `V_unl` | 6 permutations | 0–3 | 24 |
| `V_unfit` | 4 rotations of `[split, fixed, direct, narrow]` | 0–4 | 20 |

That gives 68 (order, budget) pairs. The other axes are:

- claim vectors: 27;
- sites: `[rust, wgsl]`, `[rust]`, `[wgsl]`, `[]` (4);
- quality: `Q_acc`, `Q_div2`, `Q_imp`, `Q_tie` (4);
- alternatives: `[]`, `[A1, A2]`, `[A2, A1]` (3).

The grid has 68 × 27 × 4 × 4 × 3 = **88,128 cells**.

**Repeated cells (not independent evidence).** Some cells repeat others, so the counts per outcome class are not counts of independent evidence.

- **Counted mechanically.** The harness counts distinct cells itself. Two cells repeat each other when their full projected results (`project`, R5) are equal, as canonical JSON, on **every** compared field of section 7. No field is set aside.
- **Reported.** The report gives the registered counts and, beside them, the number of distinct cells per outcome class, for `W` and for the oracle.
- **Not a verdict.** The distinct counts change no verdict.

The two expected sources of repeats are stated only as a check of the harness's count, and are not the definition.

- In `V_unl`, `direct`'s claim status is not a compared field and has no effect, because `direct` has no offer. So two of every three `V_unl` cells are expected to repeat another: 20,736 of the 31,104.
- Budget-0 cells are expected to repeat across the claim vectors only. They differ in the effective quality requirement and in the environment, which are compared fields.

**Replay grid.**

- **Recordings.** Every `found` final outcome of the grid gives a recording. A recording holds the offer, the domain variant, the revision, the environment, **the claim vector of the cell**, the effective request and quality requirement, and the optimality. Recordings are deduplicated on all these fields, the claim vector included.
- **Replays.** Each distinct recording is replayed over each domain in `{V_full, V_unl, V_unfit}` (with the order of the recording when the domain is the same). It is replayed under each of 28 claim lists and each of the 4 site lists. The 28 claim lists are the 27 vectors, plus the recording's own vector with the recorded offer's `P` replaced by `Ref` when it is `P`. Because the recording holds its claim vector, this list is defined for every recording, and a replay whose current list differs from the recorded one is identified (M3b).
- **Counts.** The harness prints the number of recordings and of replay cells.

Both grids run as compiled code (`#eval` from a harness executable), not in the kernel, because the printer is `partial`.

### Cost, estimated now

The estimate assumes about 100 ms per call of `Plan.code?`, from #856's measurement of about 108 ms per cell, most of it in `Plan.code?`.

| Part | Calls | Estimate |
| --- | --- | --- |
| `Offer.toCandidate` (R2) | at most 432 keys, each one `Plan.code?` | about 45 s |
| `Offer.check` (R3) | at most 1,296 keys, each one `Plan.code?` | about 2 min |
| `W` beyond the memos | per cell, at most 4 candidates × 3 attempts of `Assurance.check` (inside the memoized candidates' facts) plus `selectWith` | assumed ≤ 2 ms per cell, about 3 min over the grid |
| zero mutant | as for `W` | about 3 min |
| `V0` (R4) | at most 15 examined offer sets × 27 × 4 × 4 = 6,480 keys. `Offer.selectFeasible` is called unchanged. It builds `feasibleCandidates` twice and calls `findFeasible` once (`Feasible.lean:106-124`), so up to about 9 `Plan.code?` calls per key, and about 4–5 on average (23 fitting offers over the 15 sets) | about 45–50 min expected, up to about 97 min |
| replay grid | at most 3 offers × 3 domains × 4 environments × 27 vectors × 5 conditions × a few optimality values ≈ 16,000 recordings, × 3 domains × 28 claim lists × 4 site lists. That is up to about 5 million replays, each a memo lookup and a revision comparison, assumed ≤ 0.1 ms | under 10 min for `W` and under 10 min for the zero mutant |
| oracle | the grid and the replay grid in Python | assumed under 20 min |
| mutants | stop rule below. The six replay mutants (M3a, M3b, M3c, M3d, M4b, M4c) behave like `W` on the grid, so each runs the whole grid (about 3 min) before it reaches the replay grid | about 20 min expected; up to about 13 min each (the full grid and the full replay grid) if not caught early |

- **Totals, from the rows above.** These are single-threaded.
  - Before mutants, the rows sum to about 79 min with `V0` at 30 min. With the more likely `V0` of 45–50 min, they sum to about 95 min.
  - Adding about 20 min for the replay mutants in the expected case gives **about 115 min expected**.
  - In the worst case, every mutant runs both grids in full (16 × about 13 min) and `V0` takes about 97 min. That gives **about 350 min**: about 290 min with `V0` at 30 min, plus the larger `V0`.
- **No cheaper baseline.** `V0` is not made cheaper by memoizing inside it. `Offer.selectFeasible` is the function under baseline measurement, and it is called unchanged.
- **Stop rule for mutants (fixed now).** The rule keeps the catch criterion of sections 8 and 9 observable.
  - A mutant first runs **every** named case listed for it in section 8.
  - It then runs the grid, then the replay grid, in registered order, and stops at its first caught cell there.
  - The report names both: each listed named case with its verdict, and the first caught grid or replay cell, or "none" after a full run.
  - `W`, the zero mutant, the oracle and `V0` run every cell.
- **Mandatory timing pilot.** After the oracle hash (Amendment 1) and the trial code, and before any registered run, a timing pilot runs on a fixed sample:
  - the first 1% of cells, in registered order, of the grid and of the replay grid, for `W`, the zero mutant, the oracle and every mutant;
  - the first 100 `V0` keys in key order;
  - the memo fills of R2 and R3.

  The pilot prints only wall-clock times, call counts and memo sizes. It prints no outcome, comparison, catch, agreement count or class count. Its output is kept and disclosed in Amendment 2.
- **Amendment 2: time limit or parallel plan.** Fixed from the pilot's projection, before any outcome is printed.
  - **The limit.** Amendment 2 fixes the time limit of the registered run, or a parallel plan with at most 4 processes, or both. The limit is at most 1.5 times the pilot's projected wall-clock time and never more than 360 minutes. If the projection exceeds 360 minutes even with 4 processes, the grid is not run: Amendment 2 records the run as not feasible, and a reduced grid needs a new preregistration.
  - **The parallel plan.** Disjoint contiguous ranges of cells in registered order, one process each, merged in registered order. For the stop rule, a mutant's first caught cell is the earliest caught cell over all ranges. Every process runs the listed named cases.
  - **What Amendment 2 may not change.** The cases, grids, fields, predictions, controls and verdict rules. It may change only the limit, the number of processes and the ranges.
  - **Until Amendment 2.** No registered run may start.
- **Disk, fixed now.** This machine had about 1.4 GB free when this was written.
  - `W`, the zero mutant, the mutants and the oracle never write a full output per cell. Each writes one SHA-256 per **block** of 10,000 consecutive cells in registered order, blocks numbered over the whole grid (so the ranges of a parallel plan start at multiples of 10,000), over the canonical projections of the block's cells; that is about 500 lines for the replay grid. The comparison compares the block digests. For a block whose digests differ, both sides compute that block again (they are deterministic) and the comparison is made per cell through a pipe, with no file of per-cell output. The full projections of disagreeing cells are written, at most the first 1,000.
  - Digest files of a comparison that has finished are kept (they are small); nothing else per cell is kept.
  - The library at T is built once, in its own worktree, with one build at a time.
  - The timing pilot also prints the disk used by the build, by the trial package and by its digest files, and projects the registered run's disk use. Amendment 2 fixes a disk limit of at most 1.5 times that projection.
  - The run stops before each build and before each grid if free disk is under 350 MB; the parts not run are reported **incomplete**.
  - If the projection does not fit in the free disk with 350 MB left, the grid is not run on this machine: Amendment 2 records it as not feasible here.
- **Over the limit.** If the registered run takes more than the limit fixed in Amendment 2, the run is reported **incomplete**. It is not shortened after the fact, and no later amendment may reduce a grid once any outcome has been printed.

## 5. The oracle

The oracle is `oracle/outcome_oracle.py`.

- **Written from this file alone.** It is written from sections 4 and 5 only, before any trial code. Its SHA-256 is recorded in Amendment 1, before any trial code is written.
- **Development runs.** Any development run of the oracle or of trial code before results is disclosed in an amendment, with what was run and what was seen.
- **Independence.** The oracle embeds its facts and reads no file. It does not import, call or copy the library or `W`.

**Fact table, embedded.**

- the offer table of section 4, with `narrow` unfit for `domain`;
- claim ids `scale.<name>.realizes`;
- the verdict table:

| Status of `o`'s own record | meets `R_p` | meets `R_t` |
| --- | --- | --- |
| `P` | yes | yes |
| `Tst` | no | yes |
| `Ref` | no | no |
| none | no | no |

  A claim of one offer never counts for another, as `Offer.foreign_claim_unused` shows at T.

The oracle models claims as (offer, status) pairs. It does not model text, ranges or assumptions.

**Rules.**

- **Quality.** A bound `metric ≤ k` excludes when the value is above `k`. One reason is kept per violated bound.
- **Objectives.** The objectives are lexicographic, lower is better. With one survivor, it is chosen. A remaining tie is a tie under `refuse`. With no objective and two or more survivors, the result is a tie.
- **Ties.** The names of a tie are listed in name order.
- **Refusals of a replay recheck.** The oracle writes them by this rule, fixed now. It restates the documented contract of `Plan.check` at T, so this is the one rule of the oracle that follows the interface's documentation and not an independent model; that is recorded as limit L7.
  - If the offer's site is not in `sites'`: one `siteUnavailable`.
  - Then, if the offer's code is not generated: its generation refusal only, and no claim is examined.
  - Otherwise: one `unmetAssurance` for each own requirement whose verdict fails, then one for each further requirement of the effective request whose verdict fails.
  - **Compared as a multiset** of (constructor, kind, subject or requirement). Their order is not compared.
- **Everything else.** Reasons and kinds, evidence status, precedence, alternatives, suggestions, replay and revision differences are as in steps 1 to 7 of section 4.

**Precondition row.** It is not counted as agreement. If any part fails, every row is incomplete.

- **(P1) Values and subjects.** For each offer, the values that `W` derives equal the oracle's table, and its subject equals `subject site (code.print)` of its R1 candidate. The three subjects are distinct, so the symbols of R5 name them one to one. `narrow` has no code.
- **(P2) Verdicts.** For each of `split`, `fixed` and `direct` and each status in `{none, P, Tst, Ref}`, the verdict of `Assurance.check` on the R1 candidate's own requirement is compared with the verdict table, under `R_p` and under `R_t`. That is 24 comparisons, which pin the `Tst` and `Ref` facts that no guard of T pins.
- **(P3) Memoization.** For every key used by a named case, and for every 50th key in key order, the memo entry equals a fresh call of the real function. This covers the R2 entries (`Offer.toCandidate` under (offer, request, claim list), at most 432 keys), the R3 entries (`Offer.check`, at most 1,296 keys) and the R4 entries (`V0`, at most 6,480 keys).
- **(P4) Projection.** `project` (R5) of `W` on S3, S8 and S17 equals hand-written values, which are this file's table entries. A projection twin with the kind of one reason swapped must fail.

**Self-test.** The oracle reproduces the expected values below. A copy with one byte changed must fail the hash check before its self-test runs.

### Expected values

Every row was recomputed by hand from the fact table alone on 2026-12-21, after the review and before any oracle exists.

**Notation.**

- "ev", "q", "cap", "pre" and "uns" are the kinds evidence, quality, capability, precondition and unsupported.
- The evidence status is `met` unless shown, or `blocked` where stated.
- "sugg" is the suggestions. They are `[]` unless shown.
- "alt" is the effective alternative index. It is 0 unless shown.

| Case | Final outcome | Reasons (per examined entry) | Other fields |
| --- | --- | --- | --- |
| S1 | `partial`; examined `[]`; unexamined `[split, fixed, direct]`; `prefixDecision refused` | none | — |
| S2 | `partial`; examined `[split, fixed]`; unexamined `[direct]`; `prefixDecision refused` | split {ev}, fixed {ev}, both `unmet` | — |
| S3 | `found direct`; `bestOver V_full [rust, wgsl]` | split {ev}, fixed {ev} | conditions `R_p`, `Q_acc` |
| S4 | `infeasibleOver V_full [rust, wgsl]` | all three {ev} | sugg `[A1, A2]` |
| S5 | `infeasibleOver V_full` | split {q: divisions}, fixed {q: maxError}, direct {q: divisions}; all `met` | sugg `[]` |
| S6 | `infeasibleOver V_full` | split {q: divisions, ev}, fixed {q: maxError, ev}, direct {q: divisions, ev} | sugg `[]` |
| S7 | `found fixed`; `bestOver V_full [wgsl]` | split {cap}, direct {cap}, both `met`; both are in the record and in the revision | — |
| S8 | `infeasibleOver V_full [wgsl]` | split {cap, ev}, fixed {ev}, direct {cap} (`met`) | sugg `[]` |
| S8b | `infeasibleOver V_unl` | split {ev}, fixed {ev}, direct {uns: noLowering} `blocked` | sugg `[]` |
| S9 | `found direct`; `bestOver D2` | none | conditions `R_p`, `Q_div2` |
| S9r | `replayOk direct`; `notEstablished (new [fixed])` | — | no selection is run |
| S9d | `found fixed`; `bestOver D3'` | none | — |
| S9p | `found direct`; `notEstablished (unexamined [fixed])` | none | — |
| S10 | `replayRejected [unmetAssurance (own requirement of direct)]` | — | no other entry is examined |
| S10b | `replayRejected [unmetAssurance (own requirement of direct)]` | — | — |
| S11 | `infeasibleOver V_full` | all three {ev} | sugg `[A1, A2]`; conditions `R_p`, `Q_acc` |
| S12 | `found direct`; `bestOver V_full`; alt 1 | under `A1`: split {ev} | conditions `R_t`, `Q_acc`; kept: primary `infeasibleOver`, all {ev}, conditions `R_p`, `Q_acc` |
| S12r | `found fixed`; `bestOver V_full`; alt 1 | under `A2`: split {ev} | conditions `R_t`, `Q_div2`; kept primary as in S12 |
| S13 | `partial`; examined `[split, fixed]`; unexamined `[direct]`; `prefixDecision refused` | split {ev}, fixed {ev} | no retry |
| S14 | `infeasibleOver V_full []` | each of the three {cap, ev} | no retry; sugg `[]` |
| S15 | `undecided (tie [direct, split])` | none | no retry |
| S16 | `partial`; examined `[direct, split]`; unexamined `[fixed]`; `prefixDecision tie [direct, split]` | none | — |
| S17 | `replayRejected [siteUnavailable rust]` | — | — |
| S18 | `replayOk fixed`; `notEstablished (environmentChanged [wgsl] [rust, wgsl])` | — | — |
| S19 | `found direct`; `bestOver V_unfit` | split {ev}, fixed {ev}, narrow {pre: unfit domain} `blocked` | — |
| S20 | `infeasibleOver V_full`; alt 2 | under `A2`: all three {ev} | conditions `R_t`, `Q_div2`; kept: primary and `A1`, each `infeasibleOver`, all {ev}; sugg `[]` |

## 6. Hypotheses, predictions and falsifiers

Each prediction is critical unless it is marked otherwise. The kinds of evidence are:

- **proof**: a theorem in the trial package, checked by the kernel;
- **exhaustive**: every cell of the grid or the replay grid;
- **single**: a named case.

### H0 (baseline, descriptive): today's interfaces conflate the states

H0 is stated against the oracle's **primary** outcome, the outcome with alternative index 0, in every grid cell.

**`V0`.** `V0` is `Offer.selectFeasible` at T with these inputs:

- the cell's primary request `R_p` and quality requirement;
- the cell's claims and sites;
- profile `[]`;
- the offers of the examined entries that have an offer, in examined order.

`V0` is mapped to `ok name` or `error decision`.

**The memo key (R4).** It is (the set of examined offers, the claim vector, the sites, the quality requirement).

- **Why a set.** Using a set rather than a list rests on `Offer.selectFeasible_perm` (`Feasible.lean:518` at T): the result does not depend on the order of the offers.
- **`narrow`.** It is kept in the set when it was examined. That makes 15 reachable sets: the 8 subsets of `{split, fixed, direct}`, and 7 prefix sets of the `V_unfit` rotations that contain `narrow`. The key does not rely on `narrow` giving no candidate.
- **The check.** P3 checks the memo against fresh calls.

**Prediction (exhaustive).**

| Oracle primary outcome | Predicted `V0` |
| --- | --- |
| `partial` with `prefixDecision refused` | `error refused` |
| `infeasibleOver` of any kind | `error refused` |
| `undecided (tie ns)` | `error (tie ns)` |
| `partial` with `prefixDecision tie ns` | `error (tie ns)` |
| `found o`, with `bestOver` or `notEstablished` | `ok o` |

**Prediction (single).**

| Case | `V0` |
| --- | --- |
| S1, S2, S4, S8, S8b | all `error refused` |
| S12, S12r, S13 | all `error refused` (their primary outcomes are `infeasibleOver`, `infeasibleOver` and `partial`) |
| S15, S16 | both `error (tie ["direct", "split"])` |
| S3 | `ok direct` |
| S9p | `ok direct` |

**Falsifier.** One cell where `V0` separates two oracle classes that the table maps to one value, or where `V0` differs from the predicted value.

A falsified H0 means the survey's reading is wrong. The survey is then amended before H1 to H5 are read. H0 changes no verdict on H1 to H5.

### H1: budget is not infeasibility

`W` returns `infeasibleOver`, `undecided` or `bestOver` only when the stop is `exhausted`.

- *Prediction (proof).* A theorem over all inputs: `budget < |domain|` implies that no outcome of the result is `infeasibleOver`, `undecided` or `found … bestOver`.
- *Prediction (exhaustive; single S1, S2, S9p, S13, S16).* Agreement with the oracle.
- *Falsifier.* A counterexample cell, or the theorem not proved.

### H2: reasons are classified and kept

Per examined entry, the set of (kind, reason) and the evidence status of `W` equal the oracle's. Every entry of the domain appears in the record and the revision, including the entries excluded before selection. No `checkFailed` occurs.

- *Prediction (exhaustive; single S5 to S8b, S19).* Agreement.
- *Falsifier.* One entry with a missing, extra or misclassified reason, or a wrong evidence status; or one `checkFailed`.

### H3: no silent relaxation

The effective request and quality requirement are the cell's own, unless an alternative was tried by step 5.

- A budget stop, an `undecided` outcome or a suggestion never leads to an alternative.
- With no alternatives, nothing changes.
- The order of the alternatives is the given one.
- Suggestions are reported and never applied.

*Prediction (exhaustive; single S11 to S15, S20).* Agreement on the effective index, the effective conditions of the final outcome and of every kept outcome, and the suggestions.

*Falsifier.* One cell with a different index, conditions, kept outcome or suggestion list.

### H4: replay rechecks, never rediscovers

`replay` agrees with the oracle on every replay cell.

- *Prediction (proof).* `replayOk` holds only when `Offer.check` with the current claims and sites, and the recorded request, returns code. By `Offer.check` (`Offer.lean:358-363` at T) and `Plan.check_ok_iff` (`Plan.lean:403`), the plan then passes `Plan.check` with those claims and sites.
- *Prediction (single S9r, S10, S10b, S17, S18; exhaustive on the replay grid).* Agreement.
- *Falsifier.* Any one of these:
  - a replay that accepts a plan whose check fails;
  - a replay that examines another entry or calls the selection;
  - a replay that checks with recorded rather than current claims or sites;
  - a replay that keeps `bestOver` after the revision or the environment changed;
  - a `checkFailed`.

### H5: optimality has a domain

Every `bestOver` names a revision of the whole domain and an environment. It is stated only after an exhausted search of exactly that revision under that environment.

- *Prediction (exhaustive; single S3, S7, S9, S9d, S9p, S9r, S18, S19).* Agreement.
- *Falsifier.* A `bestOver` with an unexamined, new, removed or changed name, a revision over fewer entries than the domain, or a changed environment.

### Predicted limits

These are not critical. Each is reported as confirmed or not.

- **L1.** A record withdrawn without a change to the code text is visible only through removal or a `refuted` replacement. A claim has no revision (survey (e)).
- **L2.** `bestOver` is relative to the objectives and to the first-objective theorem (`selectWith_chosen_best_first`). Nothing here proves optimality on later objectives.
- **L3.** The domain is what the trial enumerates. Completeness against all realizations that could exist is not claimed.
- **L4.** The budget counts entries, not time or memory.
- **L5.** The revision covers name, subject and values. A change that alters none of them, such as a different proof of the same fit, is invisible to it.
- **L6.** Unreachable in the fixture, and so untested:
  - `notLowerable`;
  - `undetermined`;
  - `tieBroken`;
  - `replayUnfit`;
  - `checkFailed`, which is also predicted never to occur.
- **L7.** The oracle's rule for the refusals of a replay recheck (section 5) restates the documented contract of `Plan.check` at T. An error shared by that contract and `Plan.check` would not be found by the comparison of refusals. The replay class (`replayOk` or `replayRejected`) is decided by the same rule, through whether its refusals are empty; but that depends only on whether the site is present and on the verdict table, which the oracle models independently.

## 7. Counting rules

- **Unit.** The unit is a cell of the grid or of the replay grid, or a named case. Named cases are counted apart from the grids even when a setting coincides.
- **Agreement.** A cell agrees when every field of the oracle's result equals that of `W`, through `project`. There is no tolerance and no partial credit. The fields are:
  - for the final outcome **and for each kept outcome**:
    - the outcome class;
    - the chosen name;
    - the stop;
    - the examined and unexamined names;
    - `prefixDecision`;
    - the per-entry sets of (kind, reason) and the evidence status;
    - the optimality, with its revision, environment and `notEstablished` reasons;
    - the effective request (level and further requirements) and the effective quality requirement;
    - the alternative index;
  - the suggestions;
  - for replays: the replay class, the refusals, and the optimality with its reasons.
- **Report.** The report gives the counts per oracle outcome class and per hypothesis. It lists every disagreement with its first differing field, and the first disagreeing cell in registered order. That order is the named cases in table order, then the grid in the axis order of section 4 (each axis in the order listed), then the replay grid in recording order.
- **Incomplete cells.** A cell in which `W` or the oracle raises is incomplete, not a disagreement. A run with any incomplete cell is incomplete for the hypotheses that the cell bears on.
- **H0.** H0 is counted on the same grid cells and reported separately.

## 8. Controls

### Negative controls: mutants of `W`

Each mutant is in its own module and elaborates at T. It is **caught** only when both of these hold:

- it is caught by **every** named case listed in its row;
- it is caught by one or more cells of the grid or the replay grid.

The stop rule of section 4 runs exactly what this needs.

| Mutant | Change | Named case | Reachable in the grids by |
| --- | --- | --- | --- |
| M1 wrong infeasibility | the stop is `exhausted` whatever the budget | S1, S2 | every budget below the domain size |
| M2a silent relaxation | a budget stop triggers the next alternative | S13 | alternatives ≠ `[]`, prefix with only evidence reasons |
| M2b silent relaxation | an `undecided` outcome triggers the next alternative | S15 | `Q_tie` with alternatives |
| M2c silent relaxation | the first suggestion is applied when the request authorizes none | S11 | alternatives `[]`, claims with `Tst` |
| M3a stale evidence | replay returns the recording without `Offer.check` | S10, S10b | replay with a removed or `Ref` record |
| M3b stale evidence | replay checks with the recorded claims | S10 | replay grid, claims axis |
| M3c rediscovery | replay runs `W` on `domain'` with budget `|domain'|` and the recorded effective conditions, and returns its choice | S9r (gives `fixed`) | replay over `V_unfit`, `V_unl` |
| M3d stale environment | replay checks with the recorded sites | S17 | replay grid, sites axis |
| M4a overstated optimality | `bestOver` under a budget stop | S9p | budget below the domain size with a winner |
| M4b overstated optimality | replay keeps `bestOver` after the revision changes | S9r | replay of a `V_full` recording over `V_unfit` |
| M4c overstated optimality | replay keeps `bestOver` after the environment changes | S18 | replay grid, sites axis |
| M4d narrowed domain | the revision is taken over the admitted entries only | S7 | any cell with an excluded entry |
| M5 lost reasons | per entry, only the reasons of the first non-empty group of (pre-selection, quality, evidence) are kept. This extends `exclusions`' first-step rule to the pre-selection reasons | S6 (loses ev), S8 (split loses ev) | `Q_imp` with missing claims; unavailable sites with missing claims; `V_unl` and `V_unfit` cells with missing claims are unaffected, since their pre-selection entries have no evidence reason |
| M6 silent drop | entries with a pre-selection reason are left out of the record and revision, as `Offer.feasibleCandidates` does (R1 with the site test restored, plus unfit and unlowered entries dropped) | S7, S8, S8b, S19 | sites ≠ `[rust, wgsl]`; `V_unl`; `V_unfit` |
| M7 order ignored | alternatives sorted by name | S12r | alternatives `[A2, A1]` with claims where both succeed differently |
| M8 trigger ignored | any `infeasibleOver` triggers the next alternative | S14 | sites `[]` with alternatives |

A mutant that elaborates and is not caught makes the trial **refuted as registered**, because the oracle and grids are then too weak. A mutant that does not elaborate is incomplete, never a catch.

### Other controls

- **Zero mutant.** `W` copied unchanged into a mutant module must agree with `W` on every cell. If it does not, the mutant rows are incomplete.
- **Guard twins.** For each named case there is a twin with one expected field changed, in its own module. Each twin must fail to elaborate **with the `#guard` failure of its own changed line**. The harness checks that the error names that line and is a `#guard` failure. A twin that fails for any other reason is invalid, and its row is incomplete. The harness prints the number of guards, of valid twins and of failing twins.
- **Oracle hash, tamper and self-test.** These are as in section 5.
- **Precondition row.** P1 to P4 are as in section 5, including the projection twin.
- **Axiom report.** `#print axioms` runs on every theorem of the trial package. It fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. A scratch copy with the H1 theorem's proof replaced by `sorry` must be flagged.
- **Independence check.** The oracle file imports no module of the repository and reads no file. A grep of the oracle for `Evidentc`, `lake`, `subprocess` and `open(` must return nothing.

## 9. Verdict, fixed in advance

- **The minimum addition separates the states as registered** when all of these hold:
  - H1 to H5 hold in every kind of evidence they name;
  - P1 to P4, the self-test and the hash pass;
  - every guard twin is valid and fails;
  - the zero mutant agrees;
  - every mutant M1 to M8 (all sixteen rows) elaborates and is caught as section 8 defines it: by every listed named case and by at least one grid or replay cell.
- **Refuted as registered** when a critical prediction is falsified in any cell it names, or when a mutant that elaborated is not caught. The report names the prediction or mutant and the first differing cell.
- **Incomplete** for the rows whose method is not met: a failed precondition, hash or self-test, an invalid twin, a zero-mutant disagreement, a mutant that does not elaborate, a run over the time limit of Amendment 2, a registered run started without the pilot or Amendment 2, or a tool that is unavailable.
- **H0** is reported as confirmed or refuted, and changes no other verdict. A refuted H0 means the survey must be corrected before the result is used to argue for a library change.
- **Reading the result.** A narrower reading formed after a result is labelled post hoc and does not replace the verdict. A passing trial supports only the claim that the wrapper's fields are enough on this fixture. It does not decide where the fields belong in the library, which is the selection placement's decision.

## 10. Relation to other work, and non-interference

- **The assurance-policy trial (#856).** This trial reads no allowed assumptions and no `Policy`, and changes no file of that trial or its design. It uses only `Request`, which #856 keeps unchanged as the strict entry.
- **The selection placement work (#828, #844, #847, #834).** No library file is changed. The baseline H0 is measured at T as pinned. The wrapper's fields are evidence for a placement, not a proposal of one.
- **Reuse.**
  - Budgets and joint search: [Independent realization decisions can conflict (#317)](https://github.com/kamiazya/takakazu/issues/317) and [A mathematical specification does not determine which algorithm is best (#311)](https://github.com/kamiazya/takakazu/issues/311).
  - Capabilities: [Investigate runtime resource capability validation and guarded realization selection (#552)](https://github.com/kamiazya/takakazu/issues/552). Only the site is modelled.
  - Evidence: [Evidence invalidation: which changes leave an old assurance usable (#810)](https://github.com/kamiazya/takakazu/issues/810). Only removal, refutation and a site change are modelled.
  - The solver comparison: [Investigate directional realizations of finite mathematical relations (#490)](https://github.com/kamiazya/takakazu/issues/490). The distinction between absent and partial solutions is the one compared.
  - The design intent: `docs/architecture.md` of [Document how requirements, checked plans and generated libraries fit together (#861)](https://github.com/kamiazya/takakazu/issues/861).

## 11. Reproduction (planned)

From a clone at the trial commit:

```sh
cd research/selection-outcomes
LEAN_NUM_THREADS=1 ./check.sh
```

`check.sh` prints the commit and tool versions. It then runs, in order:

1. the oracle hash and tamper control, and the oracle self-test;
2. the build of the library at T and of the trial package;
3. the precondition row P1 to P4;
4. the guards and their twins, with the line check;
5. the named cases, the grid and the replay grid, for `W`, the zero mutant, M1 to M8 (with the stop rule) and `V0`, and the oracle on the same cells;
6. the axiom report;
7. the comparison.

It writes the log under `results/`, named with the commit, with the wall-clock time of each part.

## Changes after review

The independent review of the first draft had 14 findings; its records are not published, and its findings and what changed are summarized below. No rule was loosened.

| # | Severity | Finding | What changed |
| --- | --- | --- | --- |
| 1 | blocking | S5/S6 expected values wrong for `fixed` | S5 now reads `fixed {q: maxError}`, and S6 `fixed {q: maxError, ev}`. Every row was recomputed by hand from the fact table, and that is recorded above the table |
| 2 | blocking | H0 contradicted by S12/S12r | H0 is stated against the oracle's primary outcome (alternative index 0). `V0` is written out for S12, S12r, S13, S15 and S16, and the tie classes are added to the prediction table |
| 3 | blocking | M7 and M4b unreachable in the grids | Claims axis per offer `{none, P, Tst}` (27). Alternatives `[]`, `[A1, A2]`, `[A2, A1]`. The replay grid runs over three domain variants and 28 claim lists, including a `Ref` record. Every mutant now names the grid cells that reach it |
| 4 | major | effective conditions not compared; M2c undefined | The effective request and quality requirement of the final outcome and of every kept outcome are compared fields. Step 6 defines suggestions (catalogue entries not authorized, reported only). M2c means "a suggestion is applied". The old M2b moved to the `undecided` trigger |
| 5 | major | missing mutants | Added M3c (rediscovery, S9r), M3d (recorded sites, new S17), M4c (environment change, new S18) and M4d (revision over admitted entries, S7) |
| 6 | major | unreachable behaviours; outcomes undefined | Added `Q_tie` with S15 (undecided, no retry) and S16 (budget before tie). Added the unfit offer `narrow`, `V_unfit` and S19 (precondition kind). Defined `checkFailed` (always a disagreement), `replayUnfit` and `replayMissing`. Fixed the precedence of a budget stop over a tie, the effective index when every alternative fails (last tried, with S20), and the untested items (L6) |
| 7 | major | oracle facts unpinned; hash timing; file reads; projection | P2 pins the `Tst`/`Ref` verdicts. The hash is recorded in Amendment 1 before any trial code, and development runs are disclosed. The oracle embeds its facts and reads no file (with an added `open(` grep). The projection is registered as R5 and checked by P4 with a projection twin |
| 8 | major | cost not estimated | Code reuse and memoization registered as R2–R4 and checked by P3. Added a cost table with an expected 15–20 min and a worst case of about 60 min, a mutant stop rule, and a 120-minute incomplete rule with no post hoc cuts. The order axis keeps all 6 permutations for the 3-entry domains (not reduced) |
| 9 | blocking | licence | Replaced with: "Licence: to be fixed in Amendment 0 under the repository's rules (the repository's experiments are under the root licence; the package imports Evidentc)" in revision 2; superseded in revision 3 (see N-table below) |
| 10 | minor | placement against the acceptance policy | States that the package is not proposed for `main`, and what keeping results on `main` would require |
| 11 | minor | loose description of kinds and interfaces | `quality` and `unsupported` marked as trial-only kinds. `Candidate.facts` is listed. R1 registers the re-implemented candidate builder, which is M6's reference. The evidence status, including `blocked`, is a compared field. H4's proof cites `Offer.check` and `Plan.check_ok_iff` only |
| 12 | minor | twins can fail for the wrong reason | A twin counts only when it fails with the `#guard` failure of its own changed line. Otherwise it is invalid and incomplete |
| 13 | minor | revision omits values | The revision now includes values. L5 states the remaining limit |
| 14 | minor | Amendment 0 could remap expected values | Amendment 0 maps names only. Any fact-table change voids the expected values, which are then rewritten and re-registered before the oracle |

### Re-review (revision 3)

The re-review found the first review's findings resolved, apart from the licence (now decided) and the cost (now redone). It raised eight new findings, all addressed here. No rule was loosened.

| # | Severity | Finding | What changed |
| --- | --- | --- | --- |
| N1 | blocking | The mutant stop rule made the "named case **and** grid cell" criterion unobservable | A mutant runs every listed named case, then stops at its first caught cell of the grid or replay grid, and both are reported. Sections 8 and 9 define a catch as every listed named case **and** at least one grid or replay cell |
| N2 | major | R1 calls `Offer.toCandidate`, which regenerates code on every call | R2 now memoizes the real `Offer.toCandidate` under (offer, request, claim list), at most 432 keys. That is more than the review's 224, because N3 adds 27 claim lists with one `Ref` record. The keys are added to P3, and the cost estimate is redone |
| N3 | major | Recordings did not carry the claims | The claim vector is in each recording and in its deduplication key. The 28th claim list is now defined per recording |
| N4 | major | M5 was not caught by S8 | M5 is redefined: per entry, only the first non-empty group of (pre-selection, quality, evidence) is kept. S8's `split {cap, ev}` then loses `ev`. The S8 and site routes stay |
| N5 | minor | M3c's budget was unspecified | M3c runs `W` with budget `|domain'|` and the recorded conditions. S9r then gives `fixed` |
| N6 | minor | `V0`'s cost and memo key | The key is a set, justified by `Offer.selectFeasible_perm` (`Feasible.lean:518`). `narrow` is kept in the key, so there are 15 sets and at most 6,480 keys. `V0` is estimated at about 30 min, and the total at 60–75 min, under the unchanged 120-minute limit |
| N7 | minor | The scope of Amendment 0 was inconsistent | Section 1 lists the three permitted changes: names, fixed commits, and dropping `narrow`. Dropping `narrow` also drops S19, `V_unfit` (25,920 cells, leaving 62,208), the replay domain and the M6 route. A fact-table change needs its own amendment and voids the expected values |
| N8 | minor | Redundant cells | The repeats are noted under the grid: two of every three `V_unl` cells (20,736 of 31,104), and the budget-0 cells. Distinct-cell counts are reported beside the registered counts |
| 9 | (first review) | The licence was deferred | It is decided now: under the repository's root licence, with no SPDX line, like the earlier trials under `research/` |

### Re-review 2 (revision 4)

The second re-review found no blocker. It raised two items, both addressed before Amendment 1. No rule was loosened.

| # | Severity | Finding | What changed |
| --- | --- | --- | --- |
| R2-1 | major | The cost totals did not follow from the table, and an over-time run would print outcomes before a re-registration | Totals corrected from the table: about 95 min before mutants (79 with `V0` at 30), about 115 min expected, and about 350 min worst case. `V0` is now 45–50 min expected and up to about 97 (`selectFeasible` stays unmemoized inside, since it is the function measured). An outcome-free timing pilot is mandatory. Amendment 2 then fixes the time limit or a parallel plan of at most 4 processes, disjoint ranges merged in registered order, from the pilot and before any outcome is printed. The fixed 120-minute limit is replaced by that amendment's limit, and no registered run may start before it. The order of steps in the hold section now includes the pilot and Amendment 2 |
| R2-2 | minor | "Repeat" was not defined against the compared fields | The harness counts distinct cells mechanically, by equality of the full projection on every compared field. The `V_unl` and budget-0 statements are now only expected checks of that count. The budget-0 cells are corrected to repeat across claim vectors only |
| licence wording | minor | The precedent wording | "like the experiments on `main` and the trial under `research/` on the assurance-policy branch (#856)" |

### Review of the survey and the draft (revision 5)

A further independent review of `SURVEY.md` and this file (accept with fixes) had five findings, and its re-review four more. No rule was loosened.

| # | Severity | Finding | What changed |
| --- | --- | --- | --- |
| 15 | major | the oracle could not write the refusals of a replay, or the order of tie names, from this file alone | Section 5 fixes tie names in name order and a rule for the refusals of a replay recheck, compared as a multiset. The rule restates `Plan.check`'s documented contract, recorded as L7 |
| 16 | major | no disk estimate (up to about 5 million replays; about 1.4 GB free) | Per-cell digests and a streamed comparison; the pilot measures disk; Amendment 2 fixes a disk limit; the 350 MB stop; not feasible here if the projection does not fit |
| 17 | minor | references to files that are not in the repository | The survey is `SURVEY.md`; the first review's records are stated as not published |
| 18 | minor | survey line numbers | `SURVEY.md` cites the guard line of `FeasibleExamples.lean` and the same range of `Offer.toCandidate` as R2 |
| 19 | minor | moving to `experiments/` would not fit A-resources | Stated under Placement |
| 20 | major (re-review) | per-cell digest lines would themselves exceed the free disk (about 500 MB per file for the replay grid) | Digests per block of 10,000 cells; a differing block is recomputed and compared per cell through a pipe |
| 21 | major (re-review) | the projection held the printed subject, which the oracle does not model | Subjects are symbols in R5; P1 checks once that each symbol stands for the real subject |
| 22 | minor (re-review) | L7 overstated what does not depend on the refusal rule | L7 states that the replay class uses the same rule, and why it is still independently decided |
| 24 | minor (second re-review, accept) | how symbols are made; block boundaries under a parallel plan; a table reference | Symbols by lookup in P1's table, else incomplete; blocks numbered over the whole grid; R2 named |
| 23 | minor (re-review) | line ranges | `Offer.toCandidate` is cited as `:200-206`; the guard line is `:137` |

## Amendments

None yet.

- Amendment 0, before the oracle, will make only the three changes that section 1 permits: names, fixed commits, and, if it cannot be built, dropping `narrow`.
- Amendment 1, before any trial code, will record the oracle hash.
- Amendment 2, after the outcome-free timing pilot and before any outcome is printed, will fix the time limit or the parallel plan (at most 4 processes), and disclose the pilot's output.
