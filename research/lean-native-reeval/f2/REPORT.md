# F2: binding one model to several realizations

Research only; nothing here is adopted. This report covers pre-registration `PREREG.md` §1 F2
(H2.1–H2.4), corpus items R-12 and R-13, and the §2 criteria. The pre-registration was checked
before and after the runs: sha256 `686acdc9…0d50981` matches `PREREG-SHA256.txt`.

- **Base.** `kamiazya/takakazu` main `6b164d73e5a49c77f670fe5cf2b77b9c71417a17`, a clean checkout.
  It is required by local path, read-only.
- **Toolchain.** Lean v4.36.0 with Lean core, evidentc and evident only. There is no Mathlib.
- **Dependency check.** The dependency's build directory was not modified: its snapshot hash
  `54fb49a8…` was the same before and after (`tools/run.sh`).

**Revision.** This version answers an independent review whose verdict was "accept after fixes".
- The reviewer's counterexamples are kept as recorded controls in `review/`, with the v1 results
  pinned (§6).
- Smallest fixes for them are prototyped in a separate, post-hoc **v2** (§7).
- The v1 results are unchanged: v1's `Registry.lean` and controls are not edited, except
  that a T instance was renamed (§4).

Evidence labels:
- **[proof]**: a Lean theorem. Its axioms are listed in §9.
- **[kernel-decided]**: a theorem closed by `decide` or `rfl` on stated values.
- **[pinned]**: an elaborator or meta-level message fixed by `#guard_msgs`, so a different
  message fails the build. Every pinned message was taken from the observed output (with
  `tools/pin.py`) and read before it was kept. A pin records what happened; it is not an
  independent expectation.
- **[measured]**: an output of `tools/run.sh` or `tools/axioms.sh`, saved in `out/`.
- **[code reading]**.
- **[inference]**.

A pinned refusal is **not** kernel-checked. It is produced either by the elaborator (type
mismatch, failed instance synthesis) or by the meta code in `F2/Registry.lean`.

## 1. Verdicts (refuted first)

### H2.4: refuted under the literal reading [code reading]

- **The pre-registered criterion** is "at most one explicit plan line per model".
- **What was measured.** The model `scale` needs two explicit plan lines, `planScale` and
  `planScaleSmall`, because it is planned for two needs. That is more than one line per model.
- **What was not run.** Cases A–C of F3 were not run in F2. Case D is only a substitute (see
  H2.3). The counterexample above is enough to refute under the literal reading.
- **An interpretation, not a verdict (post hoc).** Read as "one line per `(model, need)`", every
  measured plan needs exactly one line (§3). This reading was formed after seeing the data.

**Automatic search, evaluated separately from determinism, reproducibility and checking.**
- **Determinism and reproducibility:** `R.autoSelect` sorts candidates by name, so it does not
  depend on import order [measured].
- **Availability:** it chooses only when there is exactly one candidate.
  - It selects `fixed` for `needSmall12`.
  - It refuses `needNoOverflow9` as ambiguous, with two candidates and again with three after
    `u64` [pinned].
- [inference] Adding a compatible realization to a need that has one candidate would turn a
  working automatic consumer into a refusal.

### H2.3: refuted on a substitute case D; F3 case D pending [kernel-decided, code reading]

- **The substitute case.** Two models share the library (`word`, `within`) and the realization
  `u32`: `scale` and `scaleAlt x = x * 7 / 10`. The models are equal as propositions, not
  definitionally.
- **S needs no repetition.** S adds one bundle (`S.u32AltB`). The bundle only *references* the
  model, the realization, its soundness proof, the need and the compatibility proof.
- **The new proof** `u32_rel_alt` is a rewrite of `u32_rel`. It is needed under every
  mechanism.
- **Nothing is copied.** No mechanism copies a model, a realization or a proof
  (`CaseD.all_choose_u32`).
- **Pending.** F3's case D (two Exports and two Layouts) has not been run.

### H2.1: not refuted for the pre-registered controls; four weaknesses found in review (M1–M4)

R + E + P means:
- R: attributes plus the environment extension;
- E: the theorem `RealizesR scale r t`, whose type names the model;
- P: `Outcomes`, `Status` and `Refusal.Kind`.

| Pre-registered condition | Result | Evidence |
|---|---|---|
| Refuses R-13 (c1), which N accepts | Refused at the plan with a type mismatch. N accepts (`N.c1_accepted`) | [pinned], [kernel-decided] |
| Refuses R-12 (c2) | Refused at registration: `refused (capability): … relates its realization to half, not to F2.scale` | [pinned] |
| Import order and local instances do not change the selection | Unchanged for the plans checked (c4: the plans are written out literally; c5: code reading, see §2) | [measured], [code reading] |
| Deterministic and reproducible | Two clean builds gave identical results: 37 `.olean` hashes (31 before the review modules were added), the info messages and both import-order outputs. Determinism holds **per module import closure**, not per program (M4) | [measured] |
| The relation is checked by the kernel | **Partly; the split is below** | [proof], [code reading] |
| No new DSL or IR, no registry outside Lean | No new IR. The new syntax is three attribute names; the registry is a `SimplePersistentEnvExtension` | [code reading] |

**What the kernel checks and what is trusted.**
- **Kernel-checked:** the type of E's `Candidate scale need`, that is:
  - the realization theorem `RealizesR scale r t`;
  - its soundness;
  - its compatibility with the need.

  The kernel checks these up to definitional equality.
- **Trusted, not kernel-checked:** the binding checks, which are 128 lines of meta code in
  `F2/Registry.lean`:
  - that the statement names the very model constant;
  - that the cited theorems are registered;
  - that the axioms are allowed;
  - that a plan is unique.

**Weaknesses found in review** (reproduced and pinned in `review/`, §6). None is a pre-registered
control.

| Id | Weakness |
|---|---|
| M1 | A second plan for the same need through an alias of the need is accepted. The duplicate check compares need *names* |
| M2 | `t` in `RealizesR M r t` is unbounded. With `t = 100`, a realization of `x / 2` is registered and planned for `scale` |
| M3 | A realization whose definition has `implemented_by` passes every R check. The kernel proves value 70 while the compiled code returns 0 |
| M4 | Two modules never imported together each plan a different realization for the same pair, and nothing detects it |

The review also found three smaller issues:
- A model with an implicit argument is refused with a confusing message.
- Universe levels are ignored by the model check.
- `attribute [f2_realizes …] … in` registers globally anyway, with only Lean's error message.

**Other caveats from v1.**
- **Declarations remain after refusal.** A declaration whose attribute was refused remains
  unregistered (`R.c3`, `R.c3inline`, `R.c7`). A declaration with an elaboration error remains
  with `sorryAx` (`R.c1`, `E.c1`, `E.c2`, `T.c2I`).
- **Duplicates across imports** are found only at `planFor` (post hoc, §4).
- **Name matching:** the model is matched by constant name, not by definitional equality.

### H2.2: supported (T selects unintended realizations) [kernel-decided, measured]

T changed the selection with no message in each of these cases:
- overlap: the instance declared last wins (`T.c6_overlap_silent`);
- `attribute [local instance high]` (`T.c5_local_changes`);
- a `local instance` (`T.u32LocalI`, `T.c5_local_instance`);
- import order: AB chooses `u32Checked`, BA chooses `u32` (`out/order-diff.txt`);
- adding a fourth realization: `u64` becomes the choice (`Fourth.t_changed`);
- an instance whose relation is an axiom becomes the choice (`T.c7_axiom_instance_chosen`).

## 2. Mechanism × control (v1)

How to read the cells:
- **A** = accepted; **X** = refused.
- The check that decides:
  - **K**: kernel-checked statement (`decide` or `rfl`);
  - **El**: elaborator refusal, pinned;
  - **M**: meta check in `Registry.lean`, pinned;
  - **CR**: code reading.
- **2 runs:** identical in every cell [measured].
- **Import order:** only T's choice differs.
- **P** is the substrate of every column. P alone binds by claim id; it was not re-run (#766
  `claimId_not_equivalence`).

**Controls that cannot fail, relabelled.**
- **R c4:** the plans are written out literally. The import order can change only the raw order
  of the extension, which selection does not read.
- **R c5:** code reading. No R selection reads instances, so the local-instance cell only shows
  that nothing changed.
- **R c1, automatic choice:** refused because nothing is registered for `Alt.needNoOverflow9`.
  That says nothing about content.

| Control | N (names) | E (theorem type) | T (type class) | S (bundle) | R + E + P |
|---|---|---|---|---|---|
| c1 R-13 | **A** K `N.c1_accepted` | **X** El type mismatch | **X** El failed to synthesize | **A** K by name; X only with the consumer's equation | **X** El type mismatch at the plan; same full name: Lean "already declared"; automatic: `capability` (nothing registered) |
| c2 R-12 | **A** K | **X** El | **X** El | **A** K; X only with the consumer's equation | **X** M `capability` at registration |
| c3 defeq copy M′ | **A** K | **A** (defeq) | **A** for an instance stated for M; an instance stated for M′ is not found for M (K) | **A**, `rfl` holds | **X** M `capability`; plan citing it: `capability`; inline proof: `precondition` |
| c4 import order | unchanged | unchanged | **changed** | unchanged | unchanged (plans written literally); duplicate plans → `internal` at `planFor` (**post hoc**) |
| c5 local instance/attribute | CR | CR | **changed** (K, two forms) | CR | CR for instances; local/scoped registration refused `precondition`, erase refused (M/Lean, pinned) |
| c6 overlap | explicit strings; not reported; duplicate key: first wins (K) | explicit term; not reported | **implicit, silent** | explicit name; not reported | explicit plan; others reported, sorted; second plan for the pair `internal` (**post hoc**); automatic refuses `precondition` |
| c7 `sorry`/axiom | **A** silent (K) | **A**; visible in `#print axioms` | **A**; the axiom instance is chosen | **A** | **X** M `evidence`; plan citing it `capability` |
| c8 fourth realization (beyond 5 shared declarations) | 1 edit of the table | 1 new declaration | 1 instance; **selection changes** | 1 bundle + 1 list edit | 2 attributes; 0 new declarations; plans unchanged |

## 3. Plan lines (H2.4) [code reading]

The lines a plan author writes to choose one realization for one `(model, need)`, once the
candidates exist:

| Mechanism | Lines | Checked |
|---|---|---|
| N | 1 (`select table "scale" "u32" "…"`) | no (strings) |
| E | 1 (`def plan : Candidate scale need := …`) | type |
| T | 0 | no |
| S | 1 + 1 (`ForModel` equation, needed to refuse c1/c2) | only with the equation |
| R + E + P | 1 (`@[f2_plan] def …`) | type, registry, axioms |
| R automatic | 0 if there is one candidate; refused otherwise | as R |

Per model this is one line per planned need: 2 for `scale`, 1 for `scaleAlt`.

## 4. Deviations from the pre-registration

1. **Build environment.**
   - Under `ulimit -v 8388608`, `lake build` and `lean` aborted at random with "failed to
     create thread". Lean v4.36 reserves about 1 GiB of address space per thread stack
     (VmPeak 4.8–8.0 GB; 3 of 4 runs aborted) [measured].
   - The bound was kept. Three settings were added:
     - `MALLOC_ARENA_MAX=2` (as in earlier experiments);
     - `LEAN_NUM_THREADS=1` (`tools/env.sh`);
     - `--tstack=65536` (`lakefile.toml`, `lnv`).
   - [inference] These affect resources only.
2. **Dependency and manifest.** evidentc is required by absolute local path, and
   `lake-manifest.json` was written by hand.
3. **Fixture.**
   - Only #766 case (c) is reused.
   - The #766 layer is copied into `Base.lean`, not imported.
   - `RealizesR` and `Candidate` are new.
4. **Case D and F3 cases A–C.** Case D is a substitute, and F3 cases A–C were not run (H2.3,
   H2.4).
5. **Post hoc, in v1 R.**
   - The duplicate-plan refusal (`internal`) and `planFor` were added after two plans for one
     pair were seen. Two controls were replaced by queries.
   - The duplicate check was then moved after the specific checks, so that c3 and c7 show their
     own refusals.
   - In §2 these are marked in c4 and c6.
6. **Refusal kinds** for F2 were not pre-registered. Ambiguity is `precondition`, a duplicate is
   `internal`.
7. **Narrowed checks.** P alone was not re-run. c5 for N, E, S and R is code reading.
8. **Runs.** "2 runs" means two sequential clean builds on one machine.
9. **Pinned messages** were taken from observed output (`tools/pin.py`), then read. They pin
   behaviour; they were not written as expectations beforehand.
10. **Revision after review.**
    - The verdicts H2.1, H2.3 and H2.4 were reworded as the review asked.
    - The T instance `fixedAsNoOverflow` was renamed `u32LocalI` (it holds `u32`).
    - Labels in §2 were changed.
    - `review/` and v2 (§7) were added.
11. **Re-review.** The re-review required by §5 is pending.
12. **One run aborted, then repeated.**
    - After the last edit, one `tools/run.sh` built run 1. Run 2 then aborted inside `lake`
      with "failed to create thread", the same flakiness as in deviation 1.
      `LEAN_NUM_THREADS=1` reduced it but did not remove it.
    - Free space on `/tmp` then briefly fell to 115 MB, below the 150 MB stop line, mostly from
      other processes. This directory holds about 6 MB.
    - No `lake` call was made until the free space was back above the line (278 MB).
    - Then a full `tools/run.sh` passed: two clean builds with 31 identical `.olean` (sha256
      list `7c47d235…`), identical info and order outputs, and an unchanged dependency
      snapshot (`out/run.log`).

13. **Re-review of v2.**
    - The re-review's v2 counterexamples were pinned in `review/v2/RV2/`.
    - Only the M2 tolerance fix was made (§7.1); `review/V2/Setup.lean` was changed with it.
    - The disk stop line was raised to 180 MB for this step.
    - The final `tools/run.sh` passed: two clean builds of `F2`, `Review` and `RV2`, 37
      identical `.olean` (sha256 list `a5645d66…`), an unchanged dependency snapshot and 120
      `#guard_msgs` in total.
    - The build outputs (`.lake/build`) were deleted afterwards. Rebuilding requires running
      `tools/run.sh` again.

## 5. Criteria of §2 [code reading unless marked]

| Criterion | R + E + P (v1) | Notes |
|---|---|---|
| Reuse of Lean assets | elaborator type checking, attributes, `SimplePersistentEnvExtension`, `collectAxioms`, `#guard_msgs` | |
| New representations | `RealizesR` (a relation naming the model), `Candidate` (a typed plan record), registry entries | one relation kind only |
| Trusted computing base | 128 non-comment lines of meta code (v1); v2 adds 156 | E and T trust only the elaborator and the kernel |
| Proof amount and reuse | one relation theorem per (model, realization), one compatibility theorem per (need, realization) | 58 theorems in `F2/` |
| Edit sites | c8 row of §2 | |
| Risk of accepting a wrong model | N, S: high. E, T: up to defeq. R v1: M1–M4 (§1). R v2: §7 | |
| Compile time | clean build of F2 and Review: 24–25 s [measured, single-threaded] | not separated per mechanism |
| Migration | `Outcomes`, `Status`, `Refusal.Kind` used unchanged | |

## 6. Review controls (v1 results, pinned) [pinned, kernel-decided]

These files are copied from the review (`lnf/f2-review/cx`, `repro/F2/Review`). Only a comment
and `#guard_msgs in` lines were added. They are built by `tools/run.sh` (library `Review`).

| File | Case | v1 result |
|---|---|---|
| `review/CX.lean` CX-A | M2: `halfSmall` (`x / 2` on `x < 100`), `RealizesR scale halfSmall 100` | registered and planned: `plan F2.Review.planHalf uses F2.Review.halfSmall`; `(halfSmall.impl 90, scale 90) = (ok 45, 63)` |
| CX-B | M1: plan through `needAlias := needNoOverflow9` | second plan accepted; `planFor needNoOverflow9` → `planScale` (u32), `planFor needAlias` → `planAlias` (u32Checked) |
| CX-C | M3: `@[implemented_by zeroImpl] scaleImpl` | `ib_rel` registered (`[propext, Quot.sound]`); compiled `ib.impl 100` gives 0, kernel `decide` gives 70 |
| CX-D | model with an implicit argument (`@scaleK 7`) | refused, message: ``relates its realization to `scaleK`, not to `F2.Review.scaleK` `` (confusing: an application, not a constant) |
| CX-E | `attribute [f2_realizes scale] fixed_rel2 in …` | Lean reports "Despite the `in`, the attribute … is added globally"; the entry is present (`true`) |
| CX-F | universe-polymorphic model `scaleU.{1}` | registered for `scaleU`; levels are ignored |
| `review/CX2.lean` | M3 to a plan | `planIb` accepted; `planFor` → `planIb`; compiled `impl 100 matches .ok 0` is `true`; `kernel_says_70` proved; `planIb` axioms standard |
| `review/F2/Review/P1.lean`, `P2.lean`, `ExportA.lean`, `ExportB.lean` | M4 | P1 plans u32, P2 plans u32Checked for `(scale, needOrd)`; ExportA reads `P1.plan`, ExportB reads `P2.plan`; never imported together, so no conflict is reported |

## 7. v2 mitigations (not pre-registered)

**Status.** This whole section is post hoc. It was designed after the review and is not a test of
any pre-registered hypothesis. The v1 results in §1–§6 are unchanged.

**Code.** `F2/V2/Registry.lean` has 156 non-comment lines (144 before the re-review fix). It defines its own extension and the
attributes `f2v2_realizes`, `f2v2_compat`, `f2v2_need_tol`, `f2v2_contract` and `f2v2_plan`, and
reuses v1's helpers.

**Runs.** The counterexamples were run again in `review/V2/`:
- `Setup.lean` registers the fixture;
- `Main.lean` is one Export (M1–M3);
- `P1.lean`, `P2.lean`, `ExportAB.lean` and `ExportBA.lean` cover M4.

| Id | Fix | v2 result on the counterexample [pinned] | Positive control [pinned] | Limits |
|---|---|---|---|---|
| M1 | The duplicate check and `planFor` compare needs by `isDefEq` (default transparency), not by name | `planAlias` refused: ``refused (internal): Export `V2.Main` already has a plan for `F2.scale` and a need equal to `F2.Review.needAlias`: [F2.V2Main.planScale]``; `planFor needAlias` → `planScale` | `planScale`, `planSmall` accepted | Needs that are equal only as propositions are still distinct; `isDefEq` may unfold deeply (cost not measured) |
| M2 | `t` is recorded at registration (it must be a numeral); a need declares its tolerance in model units (`f2v2_need_tol`); a plan with `t >` the tolerance is refused | `planHalf` refused: ``refused (capability): `F2.Review.halfSmall_rel` relates `F2.Review.halfSmall` to `F2.scale` within 100; `F2.Review.needLoose` allows 1`` | `fixed` (t = 1) for `needSmall12` (tolerance 1) accepted; `u32` (t = 0) accepted | The tolerance of `needLoose` (1) was chosen here. A need that declares 100 would accept `halfSmall`, which is then the consumer's stated choice. The need's tolerance is not derived from its `accept` function; that would be a proof obligation |
| M3 | The realization's constant closure is scanned through definition values; `implemented_by` and `extern` are refused (`evidence`) unless a contract `∀ xs, c xs = impl xs` is registered | `ib_rel` refused: ``reaches [(F2.Review2.scaleImpl, implemented_by F2.Review2.zeroImpl)] with no registered contract``. The contract it would need is false (`cx_contract_false`). A contract of the wrong shape is refused (`precondition`) | `ibOk` (`implemented_by fastScale`) refused before its contract, accepted after `scaleImplOk_contract` is registered (entry present: `true`) | Modules whose names start with `Init`, `Std` or `Lean` are not scanned (their implementations are trusted); the skip matches the module-name prefix, so a user module named `Lean.*` or `Init.*` would also be skipped (found by code reading in review, not tested). The scan is conservative: a first version of `ibOk` built with `{ ib with … }` was refused through `ib`. `csimp` is not checked. The contract is a theorem about the logical definitions; the compiled `impl` is still trusted to match its own definition |
| M4 | Option chosen: **plans belong to an Export.** A plan is recorded with the module that declares it; `planFor E M need` reads only `E`'s plans | `planFor V2.P1` → `V2P1.plan`; `planFor V2.P2` → `V2P2.plan`. The same answers come with both import orders (`ExportAB`, `ExportBA`). An importing module has no plan of its own (`capability`) | — | Two Exports may still choose differently. That is now explicit (each answer names its Export), not detected as a conflict |

**Why Export ownership was chosen for M4.** The alternative, only stating the limit, costs no
code. Ownership costs about 10 lines: one field and a filter. It makes the answer depend only on
the named Export, so determinism no longer depends on the import closure for a given Export.
Detecting disagreement across programs is not possible from inside one Lean environment
[inference]. It would need a step outside Lean, which H2.1 excludes.

### 7.1 Re-review of v2 (post hoc)

The re-review gave "accept after fixes" (v1 is fine) and reproduced bypasses of v2. They are kept
in `review/v2/RV2/` with their observed results pinned and are built by `tools/run.sh` (library
`RV2`). Only the M2 tolerance issue was fixed; the rest is stated here and **not fixed**: v2 is
a post-hoc candidate, not a verdict.

**The fix (M2, import-order dependence came back).**
- `needTol?` read the *first* tolerance for a need. `RV2/TolLoose.lean` declares tolerance 100
  for `needLoose` without importing `V2.Setup`, which declares 1, so the answer depended on the
  import order.
- Now a second tolerance for the same need (by name or `isDefEq`) is refused at registration
  (`internal`). A tolerance on a declaration whose type is not `Need` is refused (`precondition`).
- Two tolerances that meet only through imports are refused when read (`internal`, the values
  sorted).
- Side effect: `Order.needOrd` (definitionally `needNoOverflow9`) can no longer declare its own
  tolerance; `review/V2/Setup.lean` was changed to rely on the inherited one.

**OrderA / OrderB (the two import orders of `TolLoose` and `V2.Setup`)** [pinned]:

| | Before the fix | After the fix |
|---|---|---|
| OrderA (`TolLoose` first): `needTol? needLoose` | `some 100` | ``Except.error "refused (internal): `F2.Review.needLoose` has several tolerances [1, 100]"`` |
| OrderA: plan `planHalf` (t = 100) | **accepted** (`within 100 ≤ 100`) | refused, `internal`, same message |
| OrderB (`V2.Setup` first): `needTol? needLoose` | `some 1` | same refusal as OrderA |
| OrderB: plan `planHalf` | refused, `capability` (`allows 1`) | refused, `internal`, same message |

In `RV2/Main.lean`, `attribute [f2v2_need_tol 7] needSmall12` and `attribute [f2v2_need_tol 3]
scale` were accepted before (`(some 1, some 3)`). They are now refused (`internal`, `precondition`).
The pre-fix pinned files are kept in `out/rv2-prefix/`.

**Remaining v2 limits, not fixed** [pinned unless marked]:
- **M3 (a), contract chain.** The right-hand side of a contract may itself be `implemented_by`.
  `c4` (`implemented_by i4`), `i4` (`implemented_by zero4`) and the contract `c4 = i4` are all
  accepted, and `chainR` is registered. The compiled `chainR.impl 100` gives 0; the kernel proves
  70.
- **M3 (b), `csimp`.** A `@[csimp]` lemma replaces the clean `sSlow` by `sFast`, which reaches
  `implemented_by zero5`. The scan follows definition values only, so `csR` is registered. The
  compiled result is 0; the kernel proves 70.
- **M1, irreducible alias.** `@[irreducible] def needIrr := needNoOverflow9` escapes the `isDefEq`
  duplicate check. It also takes its own tolerance (1000), and a second plan `planIrr` is
  accepted. `planFor` then gives `planScale` for one name and `planIrr` for the other.
- **M1, recursion.** For needs computed by a large expression (`RV2/Cost.lean`, `Cost2.lean`),
  `isDefEq` throws "maximum recursion depth has been reached". That is an error, not a
  refusal with a kind. Since the fix it also happens at tolerance registration. Cause: the
  checks call `isDefEq` on every registered need, without first filtering by Export and model,
  and without a time or depth budget [code reading].
- **Over-refusal of `t`.** A tolerance that is a definition (`tt := 0`) is refused with
  `precondition` ("must be a numeral"). `0 + 0` is accepted, because `evalNat` evaluates it.
- **M4 limits.**
  - A plan belongs to the module that declares it, so plans in a helper module do not belong to
    the Export that imports it [code reading].
  - Under `lake env lean FILE` every file's main module is `_stdin`, so all such files share one
    "Export" [observed by the re-review; not re-run here].
- **Caught paths.** The scan catches `implemented_by` reached through an instance and a projection
  (`instR_rel` refused, `evidence`).

**Not addressed in v2 (from the first review):**
- CX-D: the confusing message and the over-refusal of applied models.
- CX-E: `attribute … in`. Lean reports it, but registration still happens.
- CX-F: universe levels.
- The general point that the binding checks are trusted meta code.

## 8. Files

All paths are under `lnf/f2/`.

- **Lean, v1:**
  - `F2/Base.lean`, `F2/Model.lean`, `F2/Bad.lean`;
  - `F2/Mech/{N,E,T,S,R}.lean`, `F2/Registry.lean`;
  - `F2/Order/*`, `F2/Fourth.lean`, `F2/CaseD.lean`, `F2/Query.lean`.
- **v2 (post hoc):** `F2/V2/Registry.lean`, `review/V2/*`.
- **Re-review controls of v2:** `review/v2/RV2/{Main,OrderA,OrderB,TolLoose,Cost,Cost2}.lean`
  (library `RV2`); the pre-fix pinned copies are in `out/rv2-prefix/`.
- **Review controls:** `review/CX.lean`, `review/CX2.lean`, `review/Export{A,B}.lean`,
  `review/F2/Review/P{1,2}.lean`.
- **Tools:**
  - `tools/env.sh`: limits;
  - `tools/run.sh`: hash checks, two clean builds of `F2`, `Review` and `RV2`, comparisons and the
    count of review pins. The pre-registration check no longer pipes into `head` (which could
    kill `sha256sum` with SIGPIPE under `pipefail`);
  - `tools/axioms.sh`;
  - `tools/pin.py`: fills empty `#guard_msgs` docstrings from observed output, for `lake env
    lean` and `lake build` logs;
  - `tools/unpin.py`: removes the docstrings a build reports as mismatched, used once after the
    M2 fix so that the new output could be pinned (old versus new in §7.1).
- **Logs:** `out/`.

## 9. Axioms (`#print axioms`, all 337 declarations of the `F2` modules, `out/axioms.txt`) [measured]

`F2.V2.Registry` is included. The `review/` modules are not scanned. Their axiom results are
pinned where relevant: `ib_rel` has `[propext, Quot.sound]`, and `planIb` has the standard three.

| Axioms | Declarations |
|---|---|
| `propext, Classical.choice, Quot.sound` | 125 |
| none | 116 |
| `propext` | 82 |
| `propext, Quot.sound` | 1 (`scaleAlt_eq`) |
| with `sorryAx` | 7: `fixed_rel_sorry`; `E.c1`, `E.c2`, `R.c1`, `T.c2I` (refused declarations kept with a synthetic `sorry`); `E.c7sorry`, `S.c7sorry` |
| with `F2.fixed_rel_axiom` | 6: the axiom itself, `E.c7axiom`, `S.c7axiom`, `T.c7I`, `T.c7_axiom_instance_chosen`, `R.c7` (unregistered) |

- **The standard three:** the relation theorems (`u32_rel`, `u32Checked_rel`, `fixed_rel`,
  `half_rel`, `u32_rel_copy`, `u32_rel_alt`, `Fourth.u64_rel`), the control theorems of §2 and
  the plans.
- **Not used anywhere:** `Lean.ofReduceBool` and `bv_decide`.

## 10. Implications for F3/F5 (inference)

- **Binding for F3.** F3 can bind with R + E and take plans only from `planFor`. The v2 fixes are
  candidates, each a design decision:
  - M1: identify needs by definitional equality;
  - M2: state tolerances in model units;
  - M3: register contracts for `implemented_by`;
  - M4: plans owned by Exports.
- **v2 is not ready to adopt** (§7.1). The contract chain and `csimp` paths leave M3 open. The
  irreducible alias and the `isDefEq` recursion leave M1 open. Export ownership needs a
  definition of an Export that does not rest on the main-module name. Any F3 use of these fixes
  must first close these gaps, or state them as assumptions.
- **M3 meets F4.** The `implemented_by` closure scan is the same walk as F4's dependency closure.
  The two should share one walk.
- **Cases B and C** need relation kinds other than "within `t` on Nat". Each kind needs its own
  subject and its own bound (M2).
- **Trusted base.** If the binding checks must be kernel-checked, the plan must carry a proof
  that names the registry entry. An environment extension alone does not give that.
- **F5.** The binding layer uses no `Frontend.Exp`.

## 11. Not done or not checked

- The re-review.
- F3 cases A–C and F3 case D.
- `elab_rules` or macro-produced registrations.
- Registering a Lean-generated auxiliary proof by hand.
- The cost of `isDefEq` in v2.
- `csimp` and contract chains in M3 (stated in §7.1, not fixed).
- Runs on another machine.

## Note added after an independent reproduction

An independent reproduction on another machine (commit `f7043741`) reproduced the 37 identical
`.olean` hashes, the `OrderA`/`OrderB` refusal and the 120 guards. It found that `out/run.log` is
stale: it reports 87 guards, from a run before the guard-count fix; the final count is 120. It also
noted that, besides T, the raw order of entries in R's environment extension (a diagnostic line)
changes with import order; the lines that decide selection do not change. Its counterexamples
(recorded on #689) add two cases outside this report's scope: a relation theorem added with
`debug.skipKernelTC` (caught by `leanchecker`, not by the axiom check) and user meta code writing
registry entries directly (an instance of the trusted-meta-code limit in §7 and §10).
