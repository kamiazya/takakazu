# Trial 6: analysis for a new preregistered confirmation

Scope: the registered run 1 (trial commit `52eec87`) and the supplementary run 2 (`ad89026`) of
trial 6, on E′ = `b64ae72` (parent E = `eb2b02f`); `Plan.check` at main `e810e5f`. This file
changes no verdict. Run 1's verdict ("refuted as registered") stands. Run 2 stays descriptive and
post hoc.

How each claim is supported:

- **[ran]**: a Lean check or command run for this analysis. The files are in `lean/`, and the
  exit codes are listed at the end.
- **[read]**: read from a file at a commit, with `file:line`.
- **[log]**: read from a committed run log.
- **[proposal]**: a suggestion. Nothing here has checked it.

Path abbreviations: `T6` = `research/selection-own-properties-trial-6/`; `Sel` =
`Evidentc/Realization/Select.lean` at E′ (blob `aac7d407…`); `Asr` =
`std/Evident/Verification/Assurance.lean` (blob `00c1a8a9…`, equal at main, E and E′ by R1);
`Plan` = `Evidentc/Realization/Plan.lean` at main (blob `a418474b…`, equal at E′).

How the checks were run [ran]: E′'s worktree was copied with its build cache. The cached
`Select.olean` was out of date for E′: `lake build --no-build Evidentc.Realization.Select` in the
original worktree exited 3 with "target is out-of-date". The last step of each run (extra-axiom)
had built a variant there. `Select` and `Plan` were rebuilt in the copy. The trial package was
assembled with `T6/tools/package.py Ep` from the trial checkout. All its code files have
`ad89026`'s blobs: `T6.lean` is `e50cbd43…`, `T6Spec.lean` is `8e65d9a9…` (the pinned blob),
and `T6Meta.lean` and `package.py` are unchanged. `OfferTrial.T6` was then built. Lean was
v4.36.0 with `LEAN_NUM_THREADS=1`. The peak resident memory over all builds and checks was
1.63 GiB. No file of the trial checkout or of the E′ worktree was changed.

---

## 1. What differs between run 1 (`52eec87`) and run 2 (`ad89026`)

**Code [read, `git diff 52eec87 ad89026`]**

- Four changed lines in two files:
  - `T6/OfferTrial/T6.lean`: `set_option maxRecDepth 8192 in` is added before `P50_T3m_P3a`,
    `P50_T8_P8c` and `NK1_T4a` (lines 218, 295 and 352 at `ad89026`).
  - `T6/OfferTrial/T6Scratch.lean:49`: one structure-instance field line (`assurance := …` in
    `SCneg_h`) is re-indented. `git diff -w` of this file is empty.
- Blob hashes:

  | file | `52eec87` | `ad89026` |
  | --- | --- | --- |
  | `T6.lean` | `90c2d23c…` | `e50cbd43…` |
  | `T6Scratch.lean` | `741caa0b…` | `68ef090e…` |

  `T6Spec.lean` (`8e65d9a9…`), `mains/T6Meta.lean` (`4e0f9bdd…`), `check.sh` (`06119997…`),
  `run.sh` (`88d4f720…`) and every `tools/*.py` are equal at both commits. The SHA-256 list at
  the head of each log, lines 3–44, agrees: only `T6.lean` and `T6Scratch.lean` differ.
- The rest of `git diff 52eec87 ad89026` is the run 1 record, `results/52eec87.log` and
  `results/RUN1.md` (commit `e8f3f22`). These files are under `results/`. Neither the file
  hashing nor the clean-tree test of either run reads them: `run.sh:33` uses `':!results'` and
  `check.sh:151` filters `results/`.

**Environment [log]**

These are equal in both runs:

- Lean 4.36.0, commit `611c117b…`, Release;
- Lake 5.0.0-src+611c117;
- Python 3.13.18;
- the pinned commits (main, E, E′, REG, T5, T5PREREG and T4PREREG are all "present");
- "working tree: clean".

These differ:

- the commit lines;
- the time: run 1 ran from 13:36:23Z to 13:39:47Z, run 2 from 13:49:39Z to 13:52:19Z;
- the free disk space, by 0 to 13 MB per probe. Run 1's first free-disk probe read 1385 MB,
  run 2's read 1375 MB;
- the remote branch head read by `git ls-remote` (log line 67): `52eec87` in run 1 and
  `ad89026` in run 2. E′ is an ancestor of both, and the integrity row passed in both.

Neither log records the OS, the kernel version or the state of the build cache.

**Logs [ran: `tools/sections.py`]** The two logs were split at their `### check.sh` headers.
Clock times and `disk:` lines were removed, and the sections were compared byte for byte.

| section | run 1 vs run 2 |
| --- | --- |
| tool-e-selftest, classifier-selftest, es-selftest, mutate-selftest | equal |
| comb main | equal |
| p2c, p41, p1, p1b | equal |
| mutation L6, L7, L8, K1, K2, K3 | equal |
| extra-axiom, cache-return | equal |
| header, integrity | differ: commit, file hashes of `T6.lean` and `T6Scratch.lean`, `ls-remote` head |
| comb Ep | differs (374 vs 527 lines) |
| pairs, summary | differ |

Inside comb Ep:

- **The library part** (up to "Ep: lake build of the trial package") differs in one line only:
  the last progress line of `lake build`. It reads `✔ [248/251] Built …SelectControls (1.7s)`
  in run 1 and `✔ [249/251] Built …OfferExamples (715ms)` in run 2. This line depends on the
  cache and the timing, not on the inputs.
- **The tail** (P41 printed forms and the P2(c) twins' records) is byte-equal. Both runs print
  the twins' records as 30720 lines, sha256 `864517fe…`.
- **What differs** is the trial package build and everything that reads `OfferTrial/T6.olean`:
  - the axiom check;
  - every `reg` row;
  - the twins `B2.K1` and `B2.T4aL8`;
  - `T6Meta` (IS, SC, DP);
  - then `pairs`.

**Run 1's build log [log, `52eec87.log`, lines 300–318]** It lists exactly three errors, all
`maximum recursion depth has been reached` (`error set: 3 declarations`). No other declaration of
`T6.lean` reported an error during that build, and none of them refers to the three (checked
with grep). But `T6.olean` was not written, so the axiom check of every trial theorem failed
for want of the file. That check is the criterion "elaborates, on the three axioms at most".
`RUN1.md:16-17` says the log "does not show whether each would have elaborated". This is
accurate for the registered criterion, which includes the axiom check. It is slightly stronger
than the log on elaboration alone: no error was reported for the other declarations.

The W controls (`T5W`, which does not import `T6`) passed in run 1 too (log lines 560–576).

---

## 2. What `set_option maxRecDepth 8192 in` can and cannot affect

**Mechanism [read]**

- `set_option … in` changes the options for one command, here a theorem declaration. The
  elaborator reads `maxRecDepth` as a bound on its own recursion. Exceeding it throws "maximum
  recursion depth has been reached".
- In Lean 4.36 the same option is also passed to the kernel. `Kernel.Environment.addDecl` calls
  `addDeclCore env maxHeartbeats (maxRecDepth.get opts) decl`
  (`src/lean/Lean/AddDecl.lean:23-28`; the `extern "lean_add_decl"` declaration is at
  `src/lean/Lean/Environment.lean:309-311`).
- So the statement in `RUN2.md:17` ("the option bounds the elaborator's recursion only") is
  **not accurate in general**. The option bounds the kernel's recursion as well. For these
  three declarations this has no effect (see "kernel" below).
- The option is a resource bound. It can make a check fail or succeed. It is not part of the
  type or value of a declaration (the types and values compared below carry no trace of it).
  Whether the `.olean` records the option anywhere else was neither read nor checked.

**What was checked [ran, `lean/MaxRec.lean`, exit 0]**

| check | `P50_T3m_P3a` | `P50_T8_P8c` | `NK1_T4a` |
| --- | --- | --- | --- |
| `#print axioms` | propext, Classical.choice, Quot.sound | same | same |
| stored type `Expr.equal` to the statement elaborated **without** the option (as a `Prop` definition) | true (hash 1096926220 both) | true (371821946) | true (2096260871) |
| proof re-elaborated at maxRecDepth 2048 and 65536 vs the stored proof (8192) | `Expr.eqv` true, `Expr.equal` false (binder names or binder annotations only, which `Expr.eqv` ignores), same value hash, same constants | `Expr.equal` true | `Expr.equal` true |
| kernel alone (`Kernel.Environment.addDecl` of the stored type and value under a fresh name), maxRecDepth 512 (default) and 128 | accepted | accepted | accepted |
| same, maxRecDepth 32 and 8 | rejected: "(kernel) deep recursion detected" | rejected | rejected |
| the same proof **without** the option (as `example`, under `#guard_msgs`) | "maximum recursion depth has been reached" | same | same |

The last row reproduces run 1's failure. `example` adds nothing to the environment.

**Conclusions**

- *Statement.* Unchanged. The stored types are the statements as elaborated under the default
  options [ran].
- *Proof term.* At the three limits tried, 2048, 8192 (stored) and 65536, the proof terms are
  equal up to binder names or binder annotations (`Expr.eqv`) [ran]. This is three points, not
  the range. Other values were not compared, except that the default 512 fails.
- *Kernel check.* The stored terms pass the kernel at the default limit 512, and even at 128
  [ran]. So the raised limit was needed by the elaborator's `decide` (Meta-level reduction),
  not by the kernel. The kernel's acceptance of these terms does not depend on the option.
- *Axioms.* Unchanged, the three standard ones [ran].
- *What it cannot do.* It cannot make a false statement provable. It cannot change which
  statement a name denotes, and it cannot add an axiom.
- *What it can do.* It decides whether the declaration exists at all. Here it decided whether
  `T6.olean` was written, and therefore every downstream row. In principle a limit can also
  change which branch a tactic combinator takes, if a failure is caught (for example inside
  `first`). That did not happen here, because the terms are equal across limits.
- *What run 2 verified* beyond run 1 for these three: that they elaborate, and their axioms.
  Run 2's other rows are verified only in the sense that the same deterministic code ran with
  `T6.olean` present.

---

## 3. Pre-run checks that would have caught run 1's failure without producing outcome rows

Run 1's package failed for two reasons: (a) a resource limit in three proofs, and (b) a syntax
error in `T6Scratch.lean`, masked by (a). An outcome-free check must not elaborate any
declaration whose success is a registered row. P50, the negations, selectivity, soundness, COR
and NCOR are all rows.

**Checks shown to work here [ran]**

1. **Parse-only gate** (`lean/ParseOnly.lean`, `lake env lean --run`). It parses every command of
   a file with the syntax of named imports. It elaborates nothing, so it reveals no outcome. Run
   with the imports `Evidentc OfferTrial.T5S OfferTrial.T6Spec`, which stand in for the trial-6
   header; no trial-6 file declares syntax (grep).

   | file | commands | parse errors | exit |
   | --- | --- | --- | --- |
   | `T6Scratch.lean@52eec87` | 16 | 1 (`48:45: unexpected identifier; expected '}'`) | 1 |
   | `T6Scratch.lean@ad89026` | 16 | 0 | 0 |
   | `T6.lean@52eec87` | 98 | 0 | 0 |
   | `T6.lean@ad89026` | 98 | 0 | 0 |
   | `mains/T6Meta.lean` | 36 | 0 | 0 |

   It catches (b). It does not catch (a), which is not a syntax error. Lean 4.36 rejects a
   structure-instance field line that starts left of the opening `{`. The same parse error
   happened in this analysis's own first draft of `MaxRec.lean`.
2. **`decide` on the stuck goals (shown here after the fact, NOT proposed as a pre-run
   check).** `lean/Calibrate.lean` imports trial 4's `OfferTrial.S` only and runs `decide` on:
   - `Requirement.Satisfied (x3 [r3] [k3split]).claims r3`, the exact subgoal at which
     `P50_T3m_P3a` failed;
   - `exclusions QA ((x3 [r3] [k3split]).facts p0) = []`, the subgoal of `P50_T8_P8c`.

   Both fail at the default 512 with the run-1 message. Both succeed at 1024 and at 8192.
   Their truth is already recorded by trial 4's guard P3.a (`S.lean:239-243`), so the check adds
   nothing **within the facts already recorded**. But a guard records truth, not elaborability
   under a limit. P50's falsifier is "does not elaborate", and these are exactly the goals of two
   P50 rows. So running this before a registered run would **preview those two rows**. It
   covers **2 of the 3** failing declarations. The third, `NK1_T4a`, was not calibrated:
   `MaxRec.lean` tried 512 (fails) and 2048, 8192, 65536 (pass), not 1024. Its goal is a
   statement about the held-out K1 wrapper, which nothing outside trial 6 records, so it cannot
   be calibrated without revealing a result.

**Proposals [proposal]**

3. **Register the limit in advance.** Put a file-level `set_option maxRecDepth <N>` in the
   confirmation's trial files, with N fixed in the preregistration rather than added after a
   failure. N must not be chosen by calibrating registered rows (item 2). Any N must be one
   that suffices for all three declarations. Of the values run here, only 2048, 8192 and 65536
   are checked on all three. 1024 is checked on the two P50 goals only.
4. **Separate definitions from outcome-bearing theorems.** Move `Stmt_j`, the wrappers and
   `factsSpec` into a definitions-only module, built before registration as `T6Spec` was (its
   elaboration is not a row). Keep every row in modules that are built only in the registered
   run.
5. **Build each module independently** in the run, and report a build failure per module. A
   failure in `T6` then cannot hide a failure in `T6Scratch`. Run 1 never reached
   `T6Scratch`.
6. **Classify instrument faults in advance.** The confirmation's preregistration could state
   that a build failure whose only messages are parse errors, "maximum recursion depth", "deep
   recursion detected" or "(deterministic) timeout" makes the run **void**, rather than a
   refutation or a FAIL row. It would also state one pre-registered remedy and one re-run. This
   changes the counting rule. It is legitimate only if registered before the confirmation, and
   it does not re-read run 1. **Risk:** a negation or selectivity theorem whose statement is
   false can also stop at the recursion limit (or a timeout) before `decide` reaches `false`.
   A refutation could then hide inside a void run. A void rule would need either a limit high
   enough that every row is decided, or a re-run whose outcome counts whatever it is. Without
   one of these, this proposal should not be adopted.
7. **A dry build is not outcome-free.** A full "every module builds" gate at the trial commit,
   run before the registered run, reveals outcomes: whether a negation or selectivity theorem
   elaborates is the outcome. So it would itself be a run, not a pre-check. Run 1's own build
   log shows this: every non-failing declaration of `T6.lean` elaborated in it.

---

## 4. What a confirmation must re-run, and what could be reused

**Rule.** A step's earlier output may be reused only if every input the step reads is
byte-identical, and the step is deterministic. The inputs are:

- the commit SHAs of the trees it builds;
- the blobs of every file it reads;
- the trial-4/5 tools, pinned by `SHA256SUMS`;
- the toolchain;
- the Python version.

How to show identity:

- `git rev-parse <c>:<path>` for each file read, or `git diff --quiet <old> <new> -- <paths>`;
- the SHA-256 list that `run.sh` prints at the head of the log;
- the logged toolchain lines;
- after the run, the normalized section hashes of `tools/sections.py`. These must agree with
  the earlier run, or the reuse claim is withdrawn.

**Must be re-run in a confirmation (inputs differ, or the step is time-dependent)**

- **integrity.** It reads the commit, the clean-tree status and `git ls-remote` of the remote
  branch head. The head moved between the two runs (`52eec87`, then `ad89026`) and will move
  again.
- **comb Ep, the trial-package part**: build, error set, twins (`B2.K1`, `B2.T4aL8`), the
  axioms of every trial theorem, every `reg` row (P2(a) to P50, negations, selectivity,
  StmtEq, soundness, COR, NCOR), the wrapper identity check on the package copies, and
  `T6Meta` (IS, SC, DP). They read `T6.lean` and `T6Scratch.lean`, which differ between run 1
  and run 2, and will differ again unless the confirmation reuses `ad89026`'s bytes.
- **pairs, summary.** They read the above.

**Reusable in principle, with identical inputs at the confirmation's commit and the
log-section hashes checked afterwards**

- tool-e-selftest, classifier-selftest, es-selftest, mutate-selftest;
- comb main;
- p2c, p41, p1, p1b;
- the six mutation sections L6, L7, L8, K1, K2, K3;
- extra-axiom.

These read only E′, E or main and the instruments (`check.sh`, `tools/*.py`, trial 4/5 files).
None of them reads `T6.lean`, `T6Scratch.lean` or `T6Meta.lean`. In particular, no mutant
library built, so the trial package was never assembled in a mutation section (`check.sh`:
`mutation()`). Each of these sections is byte-equal between run 1 and run 2 after
normalization [ran].

Of comb Ep, the library part (E′ build, `tests/library/check.sh`, shards, imports, tool E) and
the P41/P2(c) tail are also identical in inputs. Their logged text is equal except the Lake
progress line [ran].

**Caveats that argue against reuse in practice**

- **Not everything is logged.** The build cache state, the OS and the kernel are not logged.
  This analysis found that the shared cache, after a run, holds a non-E′ `Select.olean` (from
  the last variant built). Lake's trace hashes protect correctness, but "the same artifacts"
  cannot be claimed from the log.
- **The saving is small.** A full run took about 3 to 4 minutes (both logs). Re-running
  everything costs little.
- **Run 2's outcomes are known.** A confirmation that reuses run 2's trial code byte for byte
  is a **reproducibility** check (same deterministic computation, independent review), not a
  blind test. Its preregistration should say so.

**Recommendation [proposal].** Re-run every step. Use the run-1 and run-2 sections listed above
as expected outputs, byte-equal after normalization, to detect environment drift.

---

## 5. Existing results that are reusable (the other side of section 4)

- **Reusable as recorded facts about identical inputs** [log; identity of the sections, ran]:
  - tool E self-test;
  - classifier self-test (i)–(v);
  - ES self-test, four names;
  - `mutate.py` self-test;
  - comb main, including P41 at main and the twins' records sha `864517fe…`;
  - P1′ and P1b′, both the tool-E part and the text check;
  - P10 at E′: library builds; `tests/library/check.sh` passes with 2272 theorems; shard
    counts 108 and 37; the five on the three axioms; imports;
  - the six mutation builds: the mutated definition elaborates in each, and the library does
    not build in each;
  - the error sets per mutation;
  - the extra-axiom control.

  Run 1 and run 2 agree on all of these, so the registered run 1 itself provides them.
- **Not reusable as confirmation evidence:**
  - every row of the trial package and the pairs. Run 1 lacks them, and run 2's are post hoc;
  - the integrity row, which is time-dependent.
- **Reusable as independent checks of this analysis** (not trial rows): sections 2, 6 and 7.
  Their files and exit codes are at the end.

---

## 6. K3 (own requirements duplicated): what changes, for the product functions on E′ and for `Plan.check`

**Setting.** K3 replaces the body of `Candidate.profile` (`Sel:525-526`) by
`c.own ++ c.own ++ p.map (retarget c.subject)`. The trial's wrapper is `factsVia profileK3`
(`T6.lean:59-60`; `factsVia` at trial 5's `T5S.lean:36-38`). To reason about `selectWith`
under K3, this analysis defines `selectWithVia F` (`lean/K3.lean:192`). Its body is
`selectWith`'s text (`Sel:672-679`) with `Candidate.facts p` replaced by `F p`, checked byte
for byte by `tools/bodycmp.py` (5 lines, identical after the two substitutions, exit 0) [ran]. The private `select` is reached by its kernel name.
`selectWithVia (fun p c => c.facts p) = selectWith` holds by `rfl` (`selectWithVia_product`,
`K3.lean:201`).

**Proved [ran, `lean/K3.lean`, exit 0]** All 32 printed theorems depend on propext,
Classical.choice and Quot.sound only.

| observable | under K3 vs E′ | theorem (`K3.lean` line) |
| --- | --- | --- |
| structure | K3's facts of `c` are E′'s facts of `dbl c := {c with own := c.own ++ c.own}` (by `rfl`); K3's `selectWith` on `ks` **is** E′'s `selectWith` on `ks.map dbl` | `factsK3_eq` (61), `selectWithK3_eq` (204) |
| verdict met/unmet | preserved: `met` under K3 iff `met` under E′ | `factsK3_met_iff` (71), from `check_dup_met_iff` (35) |
| accept/reject of a candidate | preserved: `exclusions … = []` under K3 iff under E′ | `exclusionsK3_eq_nil_iff` (104) |
| rejection reasons | **exactly** `exclusions q (K3 facts) = (exclusions q (E′ facts)).map (dupOwn c)`: every `.unmetAssurance f` becomes `.unmetAssurance (failing c.claims c.own ++ f)`; reasons of steps 0 and 1 (ambiguous, violates, missing) are unchanged | `exclusionsK3` (137) |
| duplicates in the failing list | each failing own requirement appears **twice**, the extra copy in front; the failing requirements of `p` once | `failing_dup` (51), `exclusionsK3` |
| number of reasons (Exclusion entries) per candidate | preserved | `exclusionsK3_length` (175) |
| number of failing requirements reported | grows by the number of failing own requirements | `exclusionsK3`; instance `ex_exclusions_K3` (426) vs `ex_exclusions_E` (428): `[.unmetAssurance [rq, rq]]` vs `[.unmetAssurance [rq]]` |
| reasons when every own requirement is satisfied | equal | `exclusionsK3_of_own_met` (180) |
| record: profile, considered, comparison (ranking steps), decision | **equal for every input** | `selectWithK3_fields` (257), `selectWithK3_decision` (313), `selectWithK3_comparison` (319) |
| record: excluded | same candidates, reasons mapped by `dupOwn` (for distinct names and subjects) | `selectWithK3_excluded` (327) |
| whole record | can differ | `ex_record_differs` (445) at `c0` (own `[rq]`, no claims, `p = []`), where both decisions are `.refused` (`ex_decision_same`, 449) |
| trial 4's guard P4.fff (`S.lean`: `p4 false false false == [.unmetAssurance [r4, rA', rB]]`) | under K3 the record holds `[.unmetAssurance [r4, r4, rA', rB]]` | `ex_trial_P4fff_E` (469), `ex_trial_P4fff_K3` (472), `ex_trial_K3` (460) |
| order invariance (reproducibility under permutation) | preserved: K3's record is invariant under permutations of the candidates | `selectWithK3_perm` (214), via E′'s `selectWith_perm` |
| determinism | holds trivially. All functions involved are pure and total Lean definitions; this is not a theorem | — |

Survivors and ranking: a candidate without a reason has the **same** `Facts` value under K3 and
E′ (`factsK3_eq_of_nil`, 113). So the name-sorted survivors are the same list
(`survivorsK3`, 249). This is why the comparison and the decision agree.

**Not proved here.** `bestCandidates` and `admitted` under K3. The same survivors argument
suggests they agree with E′, but no check here shows it.

**Records of allowed or adopted assumptions [read].**

- No such record exists on E′ or on main for these functions.
- `Facts` (`Sel:432-438`) and `Record` (`Sel:538-549`) have no assumption field.
- `Candidate.facts` calls `Assurance.check` (`Sel:531-532`). `check` allows no assumption
  (`Asr:2672-2684`).
- `Plan.check` uses plain `check` too (`Plan:386-401`; docstring `Plan:127-128`).
- `checkAllowing` (`Asr:4391`) exists, but neither `Select` nor `Plan` calls it (grep).

So there is nothing for duplication to change on this point.

**`Plan.check` on main [ran, `lean/PlanClosure.lean`, exit 0; read].** The walk ran in E′'s
environment, not main's. It applies to main because `Plan.lean` has the same blob at main and E′
(R1, `a418474b…`) and imports no `Select` (`Plan:1-7`). Its other imports were not compared
between main and E′.

- A transitive walk from `Evidentc.Realization.Plan.check` reaches 5488 constants in 118
  modules. Under `Evidentc.Realization` the only module reached is `Plan`. No constant of
  `Evidentc.Realization.Select` is reached, nor `Candidate.profile` or `Candidate.facts`.
- `Plan.lean` imports no `Select` (`Plan:1-7`), and its blob is equal at main and E′.
- So K3 changes **no** verdict or refusal of `Plan.check`, by construction.
- The analogous duplication inside `Plan.check` [read]: a requirement listed twice in
  `Plan.requirements` (`Plan:376-378`, e.g. a repeated `further`) would give the refusal
  `.unmetAssurance r` twice. The refusals are `failing.map .unmetAssurance` (`Plan:394-397`),
  and `failing` is a filter (`Asr:2669-2670`; `failing_append`, `K3.lean:30`, proved). `ok` or
  refused would be preserved, since `Plan.check_ok_iff` (`Plan:403`) reads only `check … =
  .met`, and `met` is invariant under duplication (`check_dup_met_iff`).
- This analog is read, not proved on `Plan.check` itself. It is not K3.

**Drafts with `Offer`/`Feasible` [read only, not built].**

- `Offer.lean@2ae12ed:346-347` and `Feasible.lean@3cfcbcb:226` use `r ∈ c.profile p`, via
  `rw [Candidate.profile_eq]`.
- Membership is invariant under K3. Those proofs would break (`profile_eq` is false under K3),
  but the statements that need only membership would not become false.
- Not checked.

**Is duplication semantically acceptable?** It is acceptable exactly for consumers that read:

- the verdict as met/unmet;
- the decision, the ranking (comparison steps), the profile and the considered names;
- failing requirements as a **set** (membership).

All of these are preserved for every input. The set (membership) follows as a corollary of
`exclusionsK3`; the others are proved directly. It is **not** acceptable for consumers
that read:

- the failing list as a sequence or multiset (counts, positions other than "own first, profile
  last");
- the `excluded` reasons or whole records by equality.

Trial 4's P4 guards compare records exactly. Under K3 they would expect `[r4, rA', rB]` and get
`[r4, r4, rA', rB]` (proved). Equality-based comparisons of records across versions would also
break.

The difference appears only for a candidate that has a failing own requirement **and** is
excluded at step 2 (assurance). Candidates excluded at step 0 or 1, and candidates whose own
requirements all hold, get identical reasons.

Summary:

- **Preserved:** accept/reject, decision, ranking, the number of reasons, permutation
  invariance. The set of failing requirements is also preserved: a corollary of `exclusionsK3`
  (the extra copies are copies of requirements already in the list), not a separate theorem.
- **Not preserved:** the multiplicity of failing own requirements in the reasons, and record
  equality.

---

## 7. Are the five statements still true under K3?

**Yes, all five [ran, `lean/K3.lean`].** Each `Stmt_j (factsVia profileK3)` is proved twice:

- **directly**, from `Assurance.check_met_iff`, `check_unmet_iff`, `List.filter_append` and
  E′'s `meets_of_exclusions_nil`, without the five theorems: `K3_Stmt3x` (351), `K3_Stmt3m`
  (358), `K3_Stmt4a` (370), `K3_Stmt4b` (377), `K3_Stmt8` (384);
- **through E′'s five theorems** applied to `dbl c` (cross-check): `K3_Stmt3x'` … `K3_Stmt8'`
  (394–411).

All ten depend on propext, Classical.choice and Quot.sound only.

This confirms the hand computation in PREREGISTRATION.md (the K3 column of "Expected class",
and its justification) and in `RUN2.md`. Under K3 no negation theorem of the five can exist.
Every (K3, P_j) pair is therefore not caught by any of the five, as run 2 recorded. The
detection of K3 in the trial rests on:

- `NCOR_K3`, class C: profiles differ;
- record-level guards such as trial 4's P4 guards, which would fail under K3 if the mutant
  library built (proved at the record level above). It did not build, so these guards were
  never run against K3 (log, mutation K3).

What these proofs show and do not show:

- They are about the wrapper `factsVia profileK3`, which run 2 tied to the mutant by its text
  identity check (log `ad89026.log:106`, PASS; not re-run here).
- They do not show that the five theorems' **proofs** survive K3. They do not: all five are in
  K3's error set (log, mutation K3, class B). Only the statements stay true.

---

## Files and exit codes

All files were run with `lake env lean` from the assembled trial package on E′, Lean v4.36.0,
`LEAN_NUM_THREADS=1`, under an RSS watcher with an 8 GiB cap (`tools/memrun.py`, a copy of the
trial's `amendment-0/tools/memrun.py`).

| file | sha256 | exit | output |
| --- | --- | --- | --- |
| `lean/MaxRec.lean` | `0e4a8449…` | 0 | `lean/MaxRec.out` |
| `lean/K3.lean` | `f27ddf73…` | 0 | `lean/K3.out` (32 axiom lines, all standard) |
| `lean/PlanClosure.lean` (run from the E′ root) | `2fddae59…` | 0 | `lean/PlanClosure.out` |
| `lean/Calibrate.lean` | `752ddbb1…` | 0 | `lean/Calibrate.out` (empty: every `#guard_msgs` matched) |
| `lean/ParseOnly.lean` (`--run`) | `11d8385c…` | 1 on `T6Scratch@52eec87` (expected); 0 on the other four files | `lean/ParseOnly.out` |
| `tools/sections.py` (Python) | `474a3028…` | 0 | section table in section 1 |
| `tools/bodycmp.py` (Python) | `2f7f003a…` | 0 | section 6, the body of `selectWithVia` |

No `sorry`, `native_decide`, `bv_decide`, `decide +native` or `axiom` is used in any of them.
`MaxRec.lean` and `Calibrate.lean` contain `example`s that are **expected to fail** inside
`#guard_msgs`. They add nothing to the environment.
