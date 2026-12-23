# Why trials 6 and 7 hit resource limits, and how the next trial could be made executable

Read-only analysis. Nothing was built, elaborated, committed or pushed. No formal candidate's
trial outcome was used. Trial 7 has none. Trial 6's published verdicts are cited from its
records. Statements marked **[F]** are facts with a citation. Statements marked **[J]** are
judgements.

## 0. Sources and how they are cited

| Tag | Branch (head read) | Path prefix |
| --- | --- | --- |
| T7 | `origin/research/offer-interface-trial-7` (`a184ff6`) | `research/offer-interface-trial-7/` |
| T6 | `origin/claude/select-own-properties` (`8c213a9`) | `research/selection-own-properties-trial-6/` |
| T5 | `origin/claude/realization-offer-trial-2` | `research/realization-offer-trial-2/` |
| T4 | `origin/claude/realization-trial-offer` | `research/realization-offer-trial/` |
| main | `origin/main` (`b680e47`) | repository root |

A citation such as `T7 PREREGISTRATION.md:817` means that line of that file at that branch head.
`PR` is T7's `PREREGISTRATION.md`. Line numbers in T7's own files that cite "PR:<n>" use the
older numbering, from before the status paragraph was added. This document uses the current
numbering.

Branches used: all four above. `git log --all -- 'research/*trial*'` also lists the trial
commits on `claude/realization-offer-trial-2` and `claude/realization-trial-offer`. The other
`research/*` branches that `git branch -r` lists are not trials of this area and were not read.

## 1. What happened, in short

**Trial 6.** (History only: run 1's outcome and its cause below are context, and no option or
prototype in this document uses them.)
- Run 1 is the registered run. It was **refuted as registered**: three `decide` proofs reached
  `maxRecDepth`, so the trial package did not build (T6 `results/RUN1.md:9-40`). It took 4
  minutes (`RUN1.md:3-4`), with a warm cache (the cache state is recorded in
  `results/CONFIRMATION-2-RUN.md:29`: "runs 1 and 2 took 3–4 minutes with a warm cache").
- Three confirmation registrations followed, and none of them produced a judged pair:
  - registration 1 lapsed at a pre-run text check (T6 `results/CONFIRMATION-1-LAPSED.md:8-10`);
  - registration 2 was **Incomplete**: the machine restarted after more than 85 minutes, with an
    effectively empty cache (T6 `results/CONFIRMATION-2-RUN.md:3`, `:16`, `:29`);
  - registration 3 was **Incomplete**: the registered cache never reached `run.sh`, and the
    operator's own 60-minute tool limit stopped the cold run inside mutation K1 (T6
    `results/CONFIRMATION-3-RUN.md:3-6`, `:34-48`).
- Registration 3 had estimated 5 to 15 minutes (T6 `CONFIRMATION-3.md:373-377`). The cold run
  took about 16 minutes before the mutations and then about 12 minutes per mutation
  (`CONFIRMATION-3-RUN.md:52-63`).

**Trial 7.** It was never registered (PR:3-11).
- **First method (P1c).** Phase M was estimated at 92.8 min × 1.5 = 139.2 min, above 60 minutes (T7
  `p1c/CALIBRATION.md:228-253`). That method costed each of 18 wrapper elaborations at the wall
  time of the whole largest calibration file, 295.6 s. That file holds 429 elaborations
  (`CALIBRATION.md:233-234`, `:255-259`).
- **The one approved re-estimate (P1c-2).** Its fixed terms already decided run 1 before
  anything was measured (T7 `p1c-2/RESULT.md:5-18`):
  - with the axiom prints costed as plan v2 wrote: (865.0 + 105 × 26.77) × 1.5 = **91.9 min**;
  - without them: (865.0 + 57 × 26.77) × 1.5 = **59.8 min**, before any other positive term.
- RESULT names the two deciding terms (`RESULT.md:22-25`):
  - **rule P**, which costs each uncalibrated item at c_unc = 26.77 s;
  - **the cold build of main inside run 1**, 865 s.

## 2. Root causes [F, then J]

1. **Run 1 builds main cold, though nothing in the trial required it** [F]. `run.sh run1` copies
   the pinned cache into F's checkout but never into `MAIN_CHECKOUT` (T7 `p3/run.sh:467-468`).
   Its own comment says "main is built (BM-warm)" (`run.sh:466`). PLAN v2 therefore costs it at
   BM-cold, 865.0 s (`p1c-2/PLAN.md:182`, `:200-201`, `:231-232`), and REVIEW-2 (e) fixed it as
   cold (`p1c-2/REVIEW-2.md:5`). After the factor 1.5, this one term is 21.6 of the 60 minutes.
   This is a cost defect, not a correctness defect: a cold build of main gives correct results.
   Copying F's pinned cache into main's checkout would be wrong, because the two commits differ.
   The fix is a separately pinned main cache (4.4 (a)). PLAN v2 had already noted the term
   (`p1c-2/PLAN.md:200-201`, `:231-232`).
2. **Rule P makes every candidate-side proof uncalibrated by construction** [F].
   - `count.py` counts a proof as calibrated only when it is in a module of the main package
     (`T7Fixtures`) *and* uses no tactic of its list (T7 `p1c-2/tools/count.py:20-23`, `:36-46`).
   - All 56 proof declarations of run 1's build loop are therefore uncalibrated, whatever their
     form (`p1c-2/PLAN.md:98-100`; table `:64`, "calibrated proofs 0").
   - Calibration may not elaborate any trial theorem about F (PR:678-680). So under this
     definition, no F-side proof can ever become calibrated.
3. **The cost of an uncalibrated item multiplies several pessimistic factors** [F, arithmetic
   from T7 `p1c/logs/analysis.md`]:

   | Factor | Value | Source |
   | --- | --- | --- |
   | heartbeat bound, 4 × H1's need | 4 × 27,956,327 = 111,825,308, rounded up to 111,826,000 (111826 in units of 1000) | `CALIBRATION.md:176` |
   | slowest rate s_max | (3 + 1) ms / 16,712 heartbeats = 2.39e-4 ms per heartbeat | `analysis.md:89` (K4) |
   | H1's own rate | 2779 / 27,956,327 = 9.94e-5 ms per heartbeat | `analysis.md:101` |

   - s_max comes from the smallest problem (K4), where the +1 ms rounding guard dominates. It is
     2.41 times H1's rate.
   - So c_unc = 26.77 s is **9.6 times the slowest problem measured** (H1, 2.78 s). The factor
     1.5 is then applied on top.
   - [J] The K4 rate is mostly fixed overhead and rounding, not a per-heartbeat cost.
4. **The problem list was fixed before the trial code existed** [F]. The list had to be
   committed before P1c, "since the trial's own shapes do not exist until P3" (PR:681-685). P3
   then used `rfl`, `cases`, `obtain`, `dsimp` and `simp only` with local hypotheses, none of
   which the list held (`p1c-2/REVIEW-1.md:18-23`).
5. **Estimates assumed an environment that the procedure did not enforce** [F].
   - T6 registration 3 assumed the cache, but the cache variable was given as a prefix of the
     pre-run command only (`CONFIRMATION-3-RUN.md:34-43`).
   - `check.sh` silently degraded to "building without a cache" (T6 `check.sh:81-82`).
   - An agent's 600 s limit killed trial 6's first E build (T6 `amendment-0/logs/resources.log:2`).
   - Registration 3's run was killed by a 60-minute tool limit, chosen from the warm estimate
     (`CONFIRMATION-3-RUN.md:44-48`).
6. **The rules allow no restart and no shards** [F]. Any stop is Incomplete, nothing is run again
   under the registration, and "there is no restart or shard rule" (PR:825-830). T6's D6 adds
   that there is no further registration (`CONFIRMATION-3.md:272-281`).
   - [J] One stop therefore ends a registration, so each stage must be robust and fit with a
     margin.

[J] The verification work itself was never the measured bottleneck. Warm runs of trial 6 took 3
to 4 minutes (`CONFIRMATION-3-RUN.md:122-123`). Trial 5's runs 2 and 3 agreed line for line,
apart from three lines (T5 `results/RESULTS.md:238-247`). The limits were reached by cold
rebuilds, by procedural gaps, and by estimation rules that turned missing measurements into
upper costs.

## 3. Rule classes used below

- **Nothing**: no rule or preregistration text changes. This covers harness engineering and
  operations.
- **Prereg choice**: a choice that a new trial's preregistration can make. Under PR:829-830, any
  further trial "needs the maintainer's approval before it is registered", and PR:7-8 says that
  trial 8 is not registered and that no further change of the method, the limits or the targets
  is approved. So every prereg choice still needs the maintainer to approve a trial 8, but it
  does not touch the protected rules: 1.5, 4×, the 60-minute cap and the verdict and refutation
  conditions.
- **Rule change (maintainer)**: it changes a protected rule, a resource ceiling (one Lean build at
  a time, PR:814-816, and trial 7's own per-step wall limits, `p1c/CALIBRATION.md:177-180`),
  the stop and no-restart rule (PR:825-830), a governance rule on `main`, or **the estimation
  method** (rule P, the derivation of s_max, what counts as calibrated, or a re-estimate of the
  same F). The method was changed once with approval, and RESULT.md:24 and PR:7-8 forbid a second
  change, above all one chosen knowing that it lowers the estimate. So any option below that
  would re-estimate trial 7's F is a rule change, whatever label it carries. The label "prereg
  choice" applies only to a new trial of a new candidate.

The governance rules that bear on this:
- A-resources: `timeout-minutes` at most 60, and no `cache-lake-packages` (main
  `docs/experiment-acceptance-policy.md:166`, `:170`).
- "The trusted side restores no cache that an untrusted run wrote" (`:143`).
- A-reproducible: two clean runs give the same manifests (`:160`).
- An assessment is current only at the same revision, policy and evidence snapshot, and is
  invalidated otherwise (main `governance/Governance/Lifecycle.lean:261-265`, `:403-409`).
- [J] These rules govern experiments accepted on `main`, not research trial runs on a local
  machine. Trial 7 imports the 60-minute bound from A-resources (PR:816), so the cache rules are
  a sensible standard to align with.

## 4. The nine aspects

### 4.1 Accuracy of resource estimation

**Evidence [F].** The errors went in both directions, by a factor of about 10:

| Estimate | Basis | What it was compared with | Error |
| --- | --- | --- | --- |
| T7 Phase M, first method: 92.8 min × 1.5 = 139.2 min (`CALIBRATION.md:235`) | file proxy | its own descriptive per-problem reading: about 5 min (`CALIBRATION.md:255-259`); P1c-2's reading: about 10 min (`RESULT.md:20`) | over, about 14× |
| T7 run 1 under rule P: at least 59.8 or 91.9 min (`RESULT.md:15-16`) | bound × worst rate | never measured | unknown; [J] likely over |
| T6 R3: 5 to 15 min (`CONFIRMATION-3.md:376`) | warm cache assumed | cold run: more than 59 min, stopped (`CONFIRMATION-3-RUN.md:52-63`) | under, more than 4× |
| T6 R2: none named; cache "may be warm" | — | more than 85 min (`CONFIRMATION-2-RUN.md:29`) | — |

**Options.**
- (a) **Estimate from end-to-end stand-in runs** of the real `run.sh`, with the same counts of
  modules, steps and proof forms, at main. *Prereg choice.*
- (b) **A cold bound and a warm bound**, both measured, as ANALYSIS-2 suggests
  (T6 `ANALYSIS-2.md:292-294`). Registration requires the bound of the configuration actually
  enforced, and every supervising limit must exceed it. *Prereg choice.*
- (c) **Back-test the estimator** on the published step times of trials 5 and 6 before using
  it. Times are not outcomes. *Nothing* (a tool and a record).

**Risks.**
- (a): a stand-in could under-represent F's cost. Kernel evaluation of F's printer by `rfl` or
  `decide` has no stand-in (`p1c-2/PLAN.md:217-218`; T7 `p3/README.md:294-299`).
- (c): uses timings only; no outcome is read.

**Cost [J].**
- (a): 1 to 2 days of harness work; machine time about one stage per repetition, 5 repetitions
  (PLAN rule C).
- (b): one extra cold run, about 15 to 30 min (BM-cold 865 s).
- (c): 2 to 3 hours.

### 4.2 Calibration independent of the trial and of the candidate

**Evidence [F].**
- P1c ran at main, on fixtures of main and standard types (PR:669-677). No declaration of F was
  read, and the run is recorded as "not a result of the trial" (`CALIBRATION.md:5-7`).
- Its 100 problems all needed 512 to 4096 recursion depth and at most 27,956,327 heartbeats
  (`CALIBRATION.md:58-62`, `:170-171`).
- The list was fixed before P3 (PR:681-685), so it did not cover P3's forms (REVIEW-1:18-23).
- The rule "nothing may be added after P1c starts" (PR:684-685; `p1c/DECISIONS.md:19-22`) froze
  the gap.

**Options.**
- (a) **A standing calibration table of proof forms at a pinned main commit**, owned by no trial.
  - It covers every tactic of `count.py`'s list, `#print axioms`, `#eval`, `#guard`, and kernel
    evaluation of main's own printers (as M6 does with `Plan.toRust?` and `Plan.toWgsl?`,
    `PLAN.md:147`).
  - Each form is measured at several sizes.
  - It is published with its toolchain, main commit, machine description and SHA-256.
  - A trial cites it by hash. *Prereg choice* for its use. Building it changes nothing.
- (b) **Reorder the phases of the new trial:** P3's texts are fixed first, then a problem list
  is derived *mechanically* from their forms and sizes (a `count.py`-like tool), then calibration
  runs at main. *Rule change (maintainer).* Section 0's order is trial 7's own, but for F this
  is a re-estimate of the same candidate by a new method, which PR:7-8 and RESULT.md:24 forbid
  without the maintainer. For a different candidate under a new preregistration it would be a
  prereg choice.
- (c) **Calibrate on F unmutated** with stand-in statements over F's types. This is forbidden for
  trial theorems about F (PR:678-680), and [J] it moves towards observing the candidate. *Rule
  change; not recommended.*

**Risks.**
- (a): the table goes stale when the toolchain, main or the machine changes. Treat it as current
  only for the same toolchain, commit and machine class, by analogy with
  `Lifecycle.lean:261-265`.
- (b): the derived list depends on P3 text, not on outcomes. [J] Independence holds if the
  derivation is mechanical and committed before measuring.

**Cost [J].**
- (a): 4 to 6 hours to write the generator and driver. Machine time 1 to 2 h: P1c's six files took
  407.5 s in total (`CALIBRATION.md:53-55`); more forms and 5 repetitions multiply that.
- (b): no extra machine time beyond (a).

### 4.3 Separating fixed build cost from the real verification cost

**Evidence [F].**

| Measurement | Value | Source |
| --- | --- | --- |
| cold build of main / of F | 865.0 s / 759.5 s | `CALIBRATION.md:37`, `:39` |
| warm rebuild, nothing changed | at most 1.0 s | `CALIBRATION.md:38`, `:40` |
| partial rebuild after a change in one file | 11.1 to 22.2 s | `CALIBRATION.md:41-44` |
| largest calibration file, CalA | 295.6 s for 429 elaborations | `CALIBRATION.md:255-258` |
| slowest single problem (H1, a CalH problem) | 2.78 s | `CALIBRATION.md:165`, `:256`; `p1c/lean/CalH.lean` |
| header and import of main's `Examples` | about 1.2 s | same |
| T6: cache build of E′ | 649 s | `CONFIRMATION-3.md:143` |
| T6: one warm mutation step | seconds (projected by the registration, not measured) | `CONFIRMATION-3.md:368-371` |
| T6: one cold mutation step | about 12 min | `CONFIRMATION-3-RUN.md:60-62` |

PLAN v2 already separates `L_env`, `I_E`, `L_fix` and `D(m)` (`p1c-2/PLAN.md:140-147`,
`:157-163`), but none of them was measured (`RESULT.md:3`).

**Options.**
- (a) **Pinned prebuilt caches for every library build the run needs** (main and F), so that run
  1 pays only `L_fix` and `I_E` per module (see 4.4). *Prereg choice.*
- (b) **Measure the fixed terms once** (`lake env true`; a one-`def` file importing `Evidentc`;
  a no-op `lake build`) as part of the standing calibration. *Nothing.*
- (c) **Cost a wrapper or a trial file as fixed cost + Σ per-proof cost**, never as a whole file
  of repeated problems. The first method's error came from that (`p1c-2/PLAN-v1.md:37-40`).
  *Prereg choice.*

**Risks.** Low for independence. Fixed costs are candidate-independent.

**Cost [J].** (b): under 1 hour of machine time.

### 4.4 Safe cache reuse: when may a prebuilt `.lake` or `.olean` be trusted?

**Evidence [F].**
- T6 registration 3 pinned a cache:
  - built by `make-cache.sh` from a `git archive` of the pinned E′ (`CONFIRMATION-3.md:130-146`);
  - 992 files with a SHA-256 manifest (`:150-155`);
  - pre-run checks PR4: no Lake artifact cache, the manifest equal, no trial path, and a probe
    showing that a one-line change recompiles exactly `Select` and its 3 importers (`:187-245`);
  - a post-run log check, R-cache, that every mutated module was `Built`, not `Replayed`
    (`:247-270`).
- Its argument rests on Lake 5.0.0's `depHash`, which is 64-bit and not cryptographic. The
  collision risk is stated as an assumption (`:286-356`, `:348-351`).
- T7 copies a pinned F cache and checks its manifest against Amendment 0 (I8) before and after
  each stage (PR:706; `run.sh:313-317`, `:325-330`). It never does this for main (`run.sh:468`).
- The policy on main: the trusted side restores no cache an untrusted run wrote, and no
  `cache-lake-packages` (main `docs/experiment-acceptance-policy.md:143`, `:166`).

**What may be trusted [J].**
- Only library oleans built **from a pinned commit by a pinned recipe** (archive → `lake build` →
  manifest). They must hold no trial-package path and no output from mutated text.
- Their manifest must equal the registered digest before and after the stage.
- **The run must still rebuild:**
  - every module whose source differs from the pinned commit: each mutant and its importers;
  - the whole trial package;
  - anything whose correctness the verdict reads from compilation, such as error sets.
- Tool E and `check.sh` reading cached main oleans is acceptable when main is not the candidate
  and the oleans are pinned.

**Options.**
- (a) **Extend T7's I8 scheme to main:** a pinned main cache, copied in by `cache_in`, manifest
  checked before and after. This removes 865 s from run 1, which is 21.6 min after the factor 1.5.
  *Prereg choice.*
- (b) **T6's full kit:** PR4's probe, R-cache, and a launcher with `run.env` and `REQUIRE_CACHE=1`
  that refuses rather than degrades (T6 `ANALYSIS-2.md:239-278`). *Prereg choice.* The trial's
  harness is new code.
- (c) **Content-address the cache** by SHA-256 of each source plus the toolchain, in place of
  Lake's 64-bit trace. Lake's own artifact cache is excluded by the rules today
  (`CONFIRMATION-3.md:307-309`; main policy `:166`). *Rule change if used through Lake's
  artifact cache; nothing if only checked externally.*

**Risks.**
- A silently missing cache turns a 4-minute run into a run of more than 85 minutes (T6 R2, R3).
- A tampered artifact is detected only by the manifest (`CONFIRMATION-3.md:352-354`).
- A trace collision is detected only by the R-cache log check.

**Cost [J].**
- (a): 2 to 3 h of work plus one cold build (865 s).
- (b): 4 to 6 h, reusing T6's `cachecheck.py`, which is 269 lines.

### 4.5 Incremental proof checking

**Evidence [F].**
- T7 already isolates one outcome row per module, so that a failure stops only its own row
  (`p3/README.md:61-106`).
- Run 1 makes 75 separate `lake build` invocations (`p1c-2/PLAN.md:64`, `:185`; `run.sh:474-477`).
- Each invocation pays `L_fix` plus `I_E·r` (`PLAN.md:161-163`).
- Lake's default job parallelism inside one build is allowed (`CALIBRATION.md:24`). The machine
  has 4 CPUs (`:13`).

**Options.**
- (a) **Reuse the oleans of the shared base modules** (`T7Stmt`, `T7SpecDef`, `T7ChainDefs`)
  within the run. Lake already does this. Never reuse them across runs (see the risks).
  *Nothing.*
- (b) **Build the independent outcome modules in one `lake build` with many targets**, so that
  Lake's job parallelism and one trace check serve them all. Logs must still be attributable per
  module. *Rule change (maintainer).* Running modules in parallel relaxes "one Lean build at a
  time" (PR:814) in substance, and it replaces the per-step wall limits of each module build
  (`p1c/CALIBRATION.md:177-178`) with one limit for many modules.
- (c) **Proof-level incremental elaboration** across processes. Lean v4.36 has no such
  supported mode for batch builds [J, not verified]. *Not available.*

**Risks.**
- (a) across runs: reusing trial-package oleans would let an earlier elaboration stand in for
  this run's. T6 explicitly requires the trial package to be rebuilt in every run
  (`CONFIRMATION-3.md:323-329`).
- (b): failure isolation and per-module error sets depend on Lake continuing other jobs after one
  fails, and on separable logs (not verified).

**Cost [J].** (b): 2 to 4 h. It might cut run 1's module time by up to about 4 on 4 CPUs, minus
the memory headroom: peak 1970 MB per build (`CALIBRATION.md:23`), 15 GiB in all.

### 4.6 Interruption and resumption, keeping "a stop is Incomplete"

**Evidence [F].**
- T6 R2 lost K3's buffered output at a machine restart (`CONFIRMATION-2-RUN.md:16-17`).
- T7's `run.sh` line-buffers each step (`run.sh:91`) and checks the budget after the last step
  (`:79-82`; `p3/REVIEW.md:35`).
- It also starts detached (`run.sh:22-25`).
- The stop rule: undecided rows become Incomplete, decided rows keep their outcome, and nothing
  is rerun (PR:825-830).

**Options.**
- (a) **Hardening only:**
  - a detached supervisor (`setsid` or `nohup`, or a systemd unit where available; T7 found
    `systemd-run --user` unavailable, `CALIBRATION.md:17`);
  - a heartbeat file naming the current step;
  - an append-only log with a running SHA-256 per finished step;
  - a disk margin precondition, as T6 used 1500 MB (`CONFIRMATION-3.md:390-394`).
  *Nothing.*
- (b) **Preregistered checkpoints:** each finished work unit's records are committed or hashed
  as soon as it ends, so that a later stop cannot blur what was decided. This follows the
  existing rule "rows already decided keep their outcome". *Prereg choice.*
- (c) **Resume under the same registration** after a stop. This contradicts PR:828-829.
  *Rule change (maintainer).*

**Risks.**
- (b): a decided row must really be final at its checkpoint. Rows such as B3, where "a
  mismatching cell observed before a stop decides B3 refuted" (PR:583-584), need care.
- (c): it invites runs that are restarted until they pass.

**Cost [J].** (a): 2 to 3 h. (b): 3 to 4 h, plus review.

### 4.7 Decomposition into independent work units, each with its own budget

**Evidence [F].**
- T7 has two stages, Phase M and run 1, each capped at 60 minutes and each required to fit 1.5 ×
  its estimate (PR:817-819).
- T6's analysis found that narrowing the scope saves little and loses the part (b) verdict
  (`ANALYSIS-2.md:199-219`).
- The 60-minute bound comes from A-resources (PR:816; main policy `:166`), which is a per-job
  bound.

**Options.**
- (a) **More preregistered stages before any result**, for example:
  - R1a: integrity, self-tests, B1, B2;
  - R1b: part (a) outcome modules;
  - R1c: grid, B3, B4 and the controls.
  Each stage has its own 60-minute cap and the factor 1.5. All stages and their order are fixed
  in advance, and a stop in any stage makes its undecided rows and all later stages Incomplete.
  *Rule change (maintainer).* [J] Formally it keeps 1.5 and 60 per stage, but it raises the
  total wall time and alters the D7 stop rule. PR:7-8 rules out changing the limits without
  approval.
- (b) **Move work from run 1 into Phase M**, where it is outcome-neutral (for example, building
  main and the base modules) and Phase M has room: about 10 min × 1.5, `RESULT.md:20`.
  *Prereg choice.* [J] Anything that elaborates trial theorems belongs to run 1 and cannot move.
- (c) **Cut per-unit overhead** (4.3, 4.5) so the two existing stages fit. *Nothing or prereg
  choice.*

**Risks.**
- (a): selective reporting across stages. Mitigate by fixing every stage and its output before
  run 1, and by having a stop cascade as Incomplete.
- (b): a stage boundary must not let Phase M observe a run-1 outcome.

**Cost [J].** (a): 1 day of preregistration work plus maintainer review. (b): 2 to 3 h.

### 4.8 Reproducibility and independence of results

**Evidence [F].**
- T5's runs 2 and 3 agree in every PASS and FAIL line and every count; only three lines differ
  (T5 `results/RESULTS.md:238-247`).
- A-reproducible requires two clean runs to give the same manifests (main policy `:160`).
- The independent reviews of T7 caught a latent defect in the fixed P3: `package` stops when
  `research/t7pkg` exists, so a reused checkout makes run 1 Incomplete (`REVIEW-2.md:5`;
  `RESULT.md:39`; `run.sh:320-324`).
- T6's procedural gap (the cache variable) was missed by its fresh-clone test, because that test
  ran `prerun.sh` only (`ANALYSIS-2.md:232-233`).

**Options.**
- (a) **A preflight of the whole chain in a fresh clone**, up to `run.sh`'s preamble, with
  negative controls (`ANALYSIS-2.md:274-278`). It runs no outcome step. *Nothing.*
- (b) **Fresh checkouts for every stage, enforced by the script.** For example, the script
  refuses a checkout that has `research/t7pkg` or `.lake` not from the cache. *Prereg choice.*
- (c) **Two warm runs of the stand-in harness, compared line by line**, as T5 did, before
  registration. *Nothing.*

**Risks.**
- Caches reduce independence only if they hold outputs from candidate or trial texts. 4.4's
  checks address that.
- Calibration at main keeps independence from the candidate.

**Cost [J].** (a): 2 to 3 h. (c): 2 stand-in runs.

### 4.9 Handling of uncalibrated proofs (rule P)

**Evidence [F].**
- c_unc = 111,826,000 heartbeats × 2.3935e-4 ms per heartbeat = 26.77 s (`p1c-2/PLAN.md:101-104`).
- All 56 F-side proofs, A6's printer `decide`, ExtraAxiom's control and (in v2) the 48 `#print
  axioms` lines were costed at c_unc (`RESULT.md:13-16`).
- REVIEW-2 (b): `#print axioms` is not bounded by `maxHeartbeats`, so c_unc is "not an upper
  bound" for it. Prints should be costed by a measured stand-in (`REVIEW-2.md:5`).
- Changing rule P after seeing its effect would be a second method change (`RESULT.md:24`).

Sensitivity of run 1 [F arithmetic; X = every other term of run 1, never measured]:

| Configuration | Condition for R1 × 1.5 ≤ 60 min |
| --- | --- |
| main cold, prints at c_unc | impossible (91.9 min before X) |
| main cold, prints measured, 57 items at c_unc | X ≤ 2400 − 865 − 1525.9 = 9.1 s, so impossible [J] |
| **main cached**, prints at c_unc (105 × 26.77 = 2810.9 s > 2400 s) | impossible |
| **main cached, prints measured**, 57 × 26.77 = 1525.9 s | X ≤ 874 s |
| main cached, prints measured, c_unc from the slowest problem of at least 100 ms (1.656e-4 ms per heartbeat → 18.52 s); **rule change**, 4.9 (c) | X ≤ 1344 s |
| main cached, F-side proofs costed from a form table at the largest measured problem (2.78 s × 57 = 158 s); **rule change**, 4.9 (b) | X ≤ 2242 s |

In general, u uncalibrated items fit only if u ≤ (2400 s − X) / 26.77 s.

**Options.**
- (a) **Keep rule P, and calibrate prints.** Measure `#print axioms` at main on stand-ins
  (REVIEW-2 (b)). Combined with the main cache, the new trial is registrable only if X ≤ 874 s.
  *Prereg choice for a new trial of a new candidate only*; applied to trial 7's F it is a
  re-estimate of the same F and so a *rule change (maintainer)*. [J] Possible but tight. X includes 75 `L_fix`, 33 axiom mains, 20 grid runs, 7
  T7Meta runs and `check.sh` at F. Trial 6's `check.sh --update` alone took 65 s
  (`amendment-0/logs/resources.log:13-14`).
- (b) **Define "calibrated" by form and size**, not by module location. An F-side proof is
  calibrated when its tactic form and its literal sizes fall within a cell of the standing table
  (4.2 (a)). This is checked by text, as `count.py` does. *Rule change (maintainer).* It
  touches none of 1.5, 4×, 60 or the verdicts, but it is a new estimation method for the same F,
  which PR:7-8 and RESULT.md:24 forbid without the maintainer.
  - Kernel evaluation of candidate functions (`rfl` or `decide` over F's printer and
    `Assurance.check`, `p3/README.md:294-299`) stays uncalibrated unless the table has a main
    analogue of the same shape.
- (c) **Change how s_max is derived**, for example a fitted slope `ms = a + b·hb`, or excluding
  problems under 100 ms. *Rule change (maintainer).* It is chosen knowing that it lowers c_unc,
  which is the loosening that REVIEW-2, RESULT.md:24 and the closure (PR:7-8) forbid. [J] Weaker
  than (b) as well: it keeps the assumption that every item uses the whole 4× bound.
- (d) **Fewer F-side proof items**, for example several negations in one declaration. *Prereg
  choice.* [J] Not recommended: it weakens per-row isolation and per-theorem conditions 2 to 5
  (PR:543-553).

**Risks.**
- On the B-own rows, a proof over its bound **refutes** (PR:409-414, :573). Under-estimating them
  is not only a scheduling risk. Keep the heavy B-own proofs pessimistic, or give them measured
  main analogues.
- (b) and (c) must be fixed and reviewed before any measurement, by a reviewer who did not write
  them.

**Cost [J].** (a): 1 to 2 h. (b): see prototype 1. (c): 1 h.

## 5. Ranked prototypes that can be built tonight, without any candidate's results

All three run only at main or on synthetic inputs, read no declaration of F, and elaborate no
trial file of trial 7.

### Prototype 1: a standing calibration of proof forms at main, and a coverage checker

It addresses 4.1, 4.2, 4.3 and 4.9. This is the main lever on rule P.

**What it is.**
- `formcal/gen.py` writes problem files for every word of `count.py`'s `TACTICS` that the trial
  family uses (`rfl`, `cases`, `obtain`, `dsimp`, `unfold`, `refine`, `show`;
  `count.py:36-42`). It also covers two forms that are not in `TACTICS` but that `count.py`
  still treats as uncalibrated at F: `decide`, and `simp only` with local hypotheses or lemmas
  outside `SIMP_LIST` (`count.py:43-46`, `:54-57`).
- It also writes files for `#print axioms` (one to 48 lines), `#eval` and `#guard`, and for
  kernel `rfl` or `decide` over main's own printers (`Plan.toRust?` and `Plan.toWgsl?` on
  `Examples` fixtures, as M6, `PLAN.md:147`).
- Each form has 3 to 4 sizes.
- A driver runs each file 5 times (cold first) under a fixed `maxRecDepth` and `maxHeartbeats`,
  and records the depth need, heartbeats, ms, and the fixed costs `L_env`, `I_E` and `L_fix`.
- `formcal/cover.py` reads a trial directory's text. It assigns each proof a (form, size) cell,
  or marks it uncalibrated with the reason.

**Acceptance checks.**
1. `gen.py` is deterministic: two runs give byte-equal files, with SHA-256 recorded.
2. Import scan: no generated file imports anything outside main's `Evidentc` and `Lean`; reuse
   `imports.py`.
3. Every problem elaborates, or fails only with the expected depth message, as in P1c
   (`CALIBRATION.md:58-62`). Rule F applies: a failure is recorded and never repaired.
4. Heartbeat counts are equal across the 5 repetitions. The spread of the ms values is reported.
   If the counts of a problem differ, the check fails for that problem: its (form, size) cell is
   marked unusable, and `cover.py` treats every proof mapped to it as uncalibrated. The table is
   not repaired or re-measured to make the counts agree.
5. Negative controls for `cover.py`:
   - a proof using a tactic absent from the table is flagged;
   - a literal larger than the largest calibrated size is flagged;
   - a `simp only` with an unlisted lemma is flagged.
6. Back-test: `cover.py` on trial 7's `p3/` prints the counts by form, from text only. This is
   descriptive and is not used to re-estimate trial 7.

**Independent review.**
- A reviewer who wrote none of it checks that the form list and sizes were committed before
  measuring, and that no file reads F.
- The reviewer also checks that the table states its toolchain, main commit and machine, and
  that `cover.py`'s mapping is mechanical.

**Cost [J].** 4 to 6 h of work; 1 to 2 h of machine time.

**Rule class.** Building it: nothing. Using it to count F-side proofs as calibrated: rule change
(maintainer), 4.9 (b).

### Prototype 2: a pinned-cache kit for main and the candidate, with checks and a launcher

It addresses 4.4, 4.6 and 4.8. It removes the 865 s term and closes trial 6's gap.

**What it is.**
- `make-cache.sh <commit>`: `git archive` → `lake build` → `.lake` and `std/.lake` → a sorted
  SHA-256 manifest, as T6 (`CONFIRMATION-3.md:130-157`).
- `cachecheck.py`, generalised from T6:
  - the manifest;
  - no trial path;
  - `lake build --no-build` reports up to date;
  - a probe change recompiles exactly the expected modules;
  - a post-run log check that every module whose source differs from the pinned commit was
    `Built`, not `Replayed`.
- `launch.sh run.env`: an `env -i` launch with an allowlist of variables and `REQUIRE_CACHE=1`.
  It writes a stamp after the pre-run, and the run re-verifies the stamp before any outcome line
  (`ANALYSIS-2.md:239-278`). It runs detached and keeps a heartbeat file.
- Demonstrate it on main twice: once as "main" and once on a scratch commit of main with one
  trivial change, standing in for "a candidate".

**Acceptance checks.**
1. A cold build and the manifest are reproducible: two builds from the same commit give the same
   manifest. Any difference fails the check.
2. Probe: a one-definition change compiles exactly the module and its importers.
3. Negative controls, each refused before any step:
   - a variable missing;
   - one changed value in `run.env`;
   - one changed byte in the cache;
   - a cache from another commit;
   - a cache containing an `OfferTrial` path;
   - a stamp from another HEAD;
   - an existing `research/t7pkg` (the latent defect of `RESULT.md:39`).
4. A doctored log with `Replayed` for a changed module is reported `BAD`, as T6 tested
   (`CONFIRMATION-3.md:268-270`).
5. Warm timing of a full no-op stage is recorded. Expected: seconds, by `CALIBRATION.md:38`.

**Independent review.**
- A reviewer re-reads the Lake 5.0.0 reuse argument (`CONFIRMATION-3.md:286-356`) for the toolchain
  in use and runs the negative controls.
- The reviewer also checks the kit against main policy `:143` and `:166`. It is a local research
  harness, not a CI cache, and it uses no Lake artifact cache.

**Cost [J].** 4 to 6 h of work; about 2 cold builds (about 30 min of machine time).

**Rule class.** Nothing to build. Its use in a trial: prereg choice.

### Prototype 3: an estimator that turns counts and the two prototypes into a per-stage budget

It addresses 4.1, 4.5 and 4.7.

**What it is.**
- `budget.py` takes:
  - a `count.py`-style count of a trial directory;
  - prototype 1's table;
  - a cache configuration (prototype 2: cached or cold per checkout).
- It prints each stage's estimate × 1.5 against 60 minutes, term by term. It applies rule P
  unchanged to every item that `cover.py` marks uncalibrated, so the effect of each choice is
  visible before a preregistration commits to it.
- It optionally models one multi-target `lake build` (4.5 (b)) and the move of outcome-neutral
  work into Phase M (4.7 (b)).

**Acceptance checks.**
1. On P1c's own inputs it reproduces `CALIBRATION.md:228-249` (139.2 min; 348.6 s + 295.6 s × n),
   and on PLAN v2's constants it reproduces `RESULT.md:15-16` (91.9 and 59.8 min).
2. Back-test on published **totals** only. Per-mutant step times are not used, because they
   depend on whether each mutated library built, which is an outcome. The totals are affected by
   outcomes too (a failed library stops the layers above it, `CONFIRMATION-3.md:369`); only their
   durations are used, never a verdict line, and this limitation is stated in the estimator's
   record.
   - T6 warm total: 3 to 4 min, from run 2 only (`CONFIRMATION-3-RUN.md:122-123`). Run 1 is
     history only and is not used.
     The warm estimate, before the factor 1.5, must lie in [3, 8] min.
   - T6 cold total: at least 59 min, the elapsed time when registration 3 was stopped
     (`CONFIRMATION-3-RUN.md:130-131`). The cold estimate, before the factor 1.5, must lie in
     [59, 177] min.
   The upper ends are fixed multiples chosen [J] after reading the published totals, not
   independently of them: 2 × the upper warm figure (an estimator that more than doubles a
   measured warm total is not usable for planning), and 3 × the cold lower bound (the true cold
   total is unknown above 59 min; a reading-based figure is about 16 + 6 × 12 ≈ 88 min for the
   six mutants L6–L8 and K1–K3). Both intervals can fail on either side.
   An estimate outside either interval fails the check. No outcome line is read.
3. Monotonicity checks: adding a module or an uncalibrated item never lowers an estimate.
4. A stated list of terms it cannot estimate. For example: grid evaluation at F
   (`PLAN.md:217-218`), I2's network time (`:222`).

**Independent review.** A reviewer checks:
- that the formulas match `run.sh`'s steps in order (as PLAN v2 did, `PLAN.md:165-195`);
- that rule P, 1.5, 4× and 60 are hard-coded, not parameters;
- how the back-test data were chosen: only published totals, fixed before the estimator is run,
  with no per-mutant times and no outcome lines.

**Cost [J].** 3 to 4 h of work; seconds to run.

**Ranking rationale [J].**
- Prototype 2 alone takes 21.6 min off run 1 after the factor 1.5. For a new trial of a new
  candidate, with the prints measured, it leaves a narrow but real path under rule P as it stands
  (X ≤ 874 s). It gives no path for trial 7's F, which is closed.
- Prototype 1 is the only one that can move F-side proofs out of c_unc. Using it for that is a
  rule change (4.9 (b)) and needs the maintainer.
- Prototype 3 makes either decision checkable before registration.
- Prototype 1 is ranked first because rule P decided trial 7. Prototype 2 is the cheapest and
  lowest-risk win.

## 6. Not verified

- **The other terms of run 1 (X).** No term other than the reused P1c values was ever measured:
  `L_env`, `I_E`, `L_fix`, `G_eval`, `E_meta`, `W_all`, CS (`RESULT.md:3`). Whether X ≤ 874 s
  holds is unknown.
- **Lake and Lean behaviour.**
  - Whether Lake v5.0.0 continues independent targets after one fails in a multi-target `lake
    build`, and whether its logs can be split per module.
  - Whether Lean's heartbeat counts are exactly repeatable across runs on this toolchain.
  - Whether Lean v4.36 offers any cross-process incremental proof checking for batch builds.
- **The machine.** Whether `drop_caches` is permitted on the run machine (`PLAN.md:88-90`).
- **Trial 7's forms.**
  - Whether trial 7's 56 F-side proofs would map onto calibratable forms and sizes.
  - Whether kernel evaluation of F's printer has a main analogue of comparable cost.
- **Cached main.** That a cached main build leaves tool E's B1 output unchanged. It should, if
  the oleans are from the pinned commit, but this was not run.
- **Scope of the maintainer's closure.** Whether PR:7-8 is meant to block these method choices
  for any trial 8, or only for trial 7. This needs the maintainer.
- **Scope of governance.** Whether the acceptance policy's cache rules (main policy `:143`,
  `:166`) are meant to bind local research trial runs, and not only experiments accepted on
  `main`.
- **Other branches.** The other `research/*` branches were not read beyond their names.
- **Partial reading.** The governance Lean files were read only for staleness. The placement
  policy (`docs/placement-policy.md`) was not read.
