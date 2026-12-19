# Phase 3, approach A: results

Approach A of PHASE3.md 4.1: a **copy** of the deep embedding (`Exp`, `Body`, `Model`, the
denotation, the reader and the translation to `Ir.Program`), extended with an instance tag and a
law-tagged constructor (PHASE1.md 4.1, H-A). This file reports A. B was not available to the
implementer; one contrast with B, observed in review, is in section 6. C numbers are cited from
PHASE2.md, except C's K6 count, which was measured here (`C-K6.diff`). PHASE1.md, PHASE2.md, PHASE3.md and the
phase-2 modules are unchanged. No tracked file is edited: the package's glob builds `A/` without
an `import` in `LeanNativeFrontend.lean` (`git diff --stat` empty; `lake build` 74 jobs).

Markers as in PHASE1.md: **Fact** (checked by the build of this package: a `#guard_msgs`, a
`theorem` or a `run_meta`, or read from a cited file), **Observed** (seen in a run that this package
does not record), **Judgement** (the implementer's reading). An independent review found the
provenance gap of section 3 (t1, t2, t7) and the issues fixed in deviation 9; this version records
them.

## Pins

| Item | Pin |
| --- | --- |
| Repository | `201805a` plus the untracked files below |
| Lean | `leanprover/lean4:v4.36.0`, x86_64 Linux |
| Dependencies | Lean core and evidentc (`../..`), as in phase 2. No Qq, Batteries or Mathlib; nothing added |

| File | sha256 (first 12) | Lines (total / code*) | Content |
| --- | --- | --- | --- |
| `LeanNativeFrontend/A/Term.lean` | `69bbaf6941dd` | 89 / 56 | `Inst`, `Exp` (with tags, `addAssoc`, `select`), `Body`, `Model`, denotation |
| `LeanNativeFrontend/A/Translate.lean` | `81b675baddec` | 157 / 131 | `toIr`, `toProgram`, `toChecked` and their theorems |
| `LeanNativeFrontend/A/Reify.lean` | `d77eef537bba` | 244 / 171 | references, matcher, reader, law step, provenance rule, `addModel`, `a_frontend` |
| `LeanNativeFrontend/A/Models.lean` | `30ec9d4af42c` | 474 / 189 | M1, M2, N1–N4, N6–N10, P1–P6, the review probes t1–t7, K6, rollback, absence checks |
| `LeanNativeFrontend/A/AxiomLaw.lean` | `f49e57db7a3d` | 53 / 19 | N5 (leaf module) |
| `LeanNativeFrontend/A/Axioms.lean` | `0da4fd6462d6` | 108 / 25 | axioms of 32 theorems, and N5's failure, pinned |
| `phase3/faults/A-F{1..6}.diff`, `A-F5prime.diff`, `A-F5imp.diff` | see files | | the faults |
| `phase3/faults/run-A.sh`, `A-probe.lean`, `A-decoys.lean` | `52711f7db57e`, `9ab3e86185dd`, `f8cbfeab5803` | 37, 51, 5 | the fault runner, its probe and F6's decoys |
| `phase3/A-K6.diff` | `7b04736d762d` | 131 | K6 in A, against A before K6; reverse-applies exactly (`git apply -R --check`) |
| `phase3/C-K6.diff`, `phase3/C-K6-Test.lean` | `ddbc415464ea`, `414a853946bf` | 240, 26 | K6 in C, measured on a scratch copy (section 2, K6); applies to `201805a` (`git apply --check`) |

\* Code lines: not blank, not comments, not pinned messages (as in PHASE2.md).

## 1. What A is (Fact, unless marked)

- `Exp` (`Term.lean:33`–`53`) has the 16 constructors of `Evidentc.Frontend.Exp`. The eight binary
  word operations carry a tag `t : Inst` (`Term.lean:24`: `std`, and `u32` from K6). It adds
  `addAssoc t w a b c` (`:51`), whose `w : Std.Associative (α := BitVec 32) (· + ·)`, and
  `select a b t f` (`:53`, K6).
- The denotation (`Term.lean:63`–`81`) does **not** read the tag. `addAssoc` denotes the
  source form `(a + b) + c`, and `select` denotes `if a < b then t else f`.
- The translation erases the tag. It writes `addAssoc` as `a + (b + c)` (`Translate.lean:36`),
  and `Exp.toIr_eval` uses `w.assoc` for that case (`:80`–`84`). `select` becomes the IR's
  `select .lt` (`:37`, `:85`–`88`, with Lean core's `BitVec.ult_iff_lt`).
- `a_frontend M from spec [reassociating]` (`Reify.lean:194`–`240`) adds `M` and
  `M.denote_eq`. The proof is `rfl` (`Eq.refl`), for both templates.
- A node becomes a constructor only if it is the body of a **reference** (`Reify.lean:40`–`56`,
  `rAdd := x + y` …, elaborated in that module outside any section) with its parameters replaced
  by operands. Everything else in the node is compared by `Expr` identity (`matchRef`,
  `:90`–`98`, L1). The table (`refs`, `:66`–`72`) fixes the constructor and the tag.
- With `reassociating`, the result `(x + y) + z` becomes `addAssoc`. The witness is the one
  that `synthInstance?` finds for the exact operation (`:147`). The operation must also match the
  reference `+` (`:149`).
- Instance arguments of `spec` (L4): each must be `Expr`-equal to a term recorded somewhere in the
  command's info tree that is not a metavariable. Each recorded term counts once, from left to
  right (`written`, `:172`–`177`; `:208`–`215`). The recorded term is **not** tied to the
  argument's syntax, so a synthesized instance is accepted when an equal term is written elsewhere
  in the command (Fact: t1, t2, t7 in section 3).
- `addModel` (`:182`–`192`) adds the two declarations with `Elab.async` off and restores the
  environment on any error.

## 2. Criteria K1–K10 (A only)

### K1 Trusted computing base

Components whose error could give an accepted wrong result without a kernel error, by the roles
of H3-4 (Judgement for the classification; the lines are Fact):

| Role | A's component | Lines | Layer | Checked by the kernel? |
| --- | --- | --- | --- | --- |
| Statement template | carrier choice and the two templates | `Reify.lean:222`–`223`, `:236`–`239`, the declaration in `addModel` `:188`–`191` | L3 statement | No: the kernel checks a proof *of* it (F5) |
| Resolution of the source definition | elaboration of `spec`, its head | `:200`–`202`, `:205` (4); `spec` enters the statement at `:238` | L1 | No (F6). The walked value (`:216`–`220`) is checked, because the statement uses `spec` |
| Choice of the constructor/law for a node | references, table, matcher, selection | `:40`–`56` (16 references), `:66`–`72`, `:90`–`106`, `:128`–`134` (30) | value: L3; tag: L1 | Value yes (`rfl`, F1/F2/F4); tag no |
| | law witness | `:147`–`151` (5) | witness type: L3; which witness is named: L1 | Type yes (F3: kernel error); the name in the info message no |
| Identification of an instance | same matcher (L1); provenance rule (L4) | `:90`–`106`; `:172`–`177`, `:208`–`215` (14) | L1, L4 | No; and the rule is unsound for synthesized instances (t1, t2, t7) |
| Other code whose output enters a declaration's type | none found | — | — | The model's type is the constant `Model`; the witness type is fixed in `Term.lean:51` |

Refusal naming (`refuse`, `showRef`, `:78`–`82`, and the messages) decides what a refusal names
(L1). Line counts are auxiliary. Counting the statement and resolution only (the first reading
of PHASE2.md section 5), A has 12 lines, C 6, and the baseline 4.

### K2 Effect of a meta-program error (fault injection)

See section 3. For F1–F4 no wrong result was accepted (Observed in one run of
`phase3/faults/run-A.sh`, which re-runs it; for its inputs and fixed evaluation inputs). F5, F5imp and F6 were
accepted by the kernel, and the pinned tests caught them.

### K3 Kernel checkability, per claim

| Claim | Layer | Kernel-checked? |
| --- | --- | --- |
| `M.denote [xs] = spec xs`, and `(spec xs).toBitVec` for `UInt32` | L3 (proof `rfl`, L2) | Yes |
| Every program `toProgram` returns computes the denotation (`Model.toProgram_eval`), and so do its Rust and WGSL lowerings (`Model.toRust_toWgsl_eval`) | L3 | Yes, once for all models (`Translate.lean`) |
| Reassociation is justified by the witness | L3 | Yes: `Exp.toIr_eval` uses `w`, and `w`'s type is checked when the model is added (F3) |
| The witness is a constant of the reassociated model, and the model is a constant of `sum4_lowered` | dependency | `run_meta` (`Models.lean:107`), meta check pinned by the build |
| A node's tag (`std`/`u32`) names the instance that the source used | L1 | **No**. The denotation ignores the tag. Under F2, `AddViaMethod` and `inferInstanceAs …` were accepted with tag `std` (correct value) |
| An instance argument was written, not synthesized | L4 | **No** (info tree, meta code). Also not true in general: t1, t2, t7 are accepted with a synthesized instance (Fact) |
| `u32` nodes are realized on the 32-bit IR | L5 | Yes, as the value: the second template states it through `UInt32.toBitVec` |

### K4 Safety of the statement template

- Two templates (Fact): `BitVec 32`, and `UInt32` through `UInt32.toBitVec` (K6), chosen by the
  result type (`Reify.lean:220`). Every generated theorem without an axiom is pinned by
  `#guard_msgs` on `#check`. That is 10 theorems: `sub2A`, `maskedA`, `shiftByA`, `shadowA`,
  `sum4A`, `sum4Re`, `addVarP1`, `addVarP2`, `condA` and `addUA` (`.denote_eq`).
  `AxiomLaw.sum4Ax.denote_eq` (N5) is not pinned by `#check`. The `#check` pins compare
  printed text; `sum4Re.denote_eq` is also pinned as an exact `Expr` (`run_elab`, `Models.lean:88`),
  and by an `example … := rfl` (`:83`), which compares only up to definitional equality.
  The review probes t1, t2, t7 are pinned by existence only.
- F5 (`let lhs := rhs`, so the statement is `spec xs = spec xs`) is accepted by the kernel and
  caught by 11 pins (the 10 `#check` pins and the exact `Expr` pin; Observed, `run-A.sh`).
- Literal `True` (F5′, the type only) is a kernel error, because A builds the proof
  `Eq.refl rhs` apart from the statement.
- F5imp (an implication with an unused hypothesis: type `False → lhs = rhs`, value
  `fun h => Eq.refl rhs`) is accepted by the kernel and caught by 14 failing pins (Observed,
  `run-A.sh`).

### K5 Reuse

Reused (Fact): from `Evidentc.Frontend`, `lookup`, `Agrees`, `lookup_agrees`,
`agrees_paramEnv`, `boundTwiceMessage` and `duplicateParamMessage`; `Ir.Program.toRust?_eval`,
`toWgsl?_eval` and `Ir.Program.checked`; `Refusal.Kind`. From Lean core: `Std.Associative` and
`BitVec.instAssociativeHAdd`, `BitVec.ult_iff_lt`, `BitVec.shiftLeft_eq'` and
`ushiftRight_eq'`, the definitional unfolding of `UInt32` to `toBitVec`, `synthInstance?`,
`getFunInfo`, `InfoTree`/`TermInfo`/`getInfoTrees`, `evalNat`, `mkDecideProof`, `collectAxioms`
and the `Elab.async` option.

Duplicated:

- the copy of `Exp`, `Body`, `Model`, the denotation and the translation with five of its
  theorems, which the pre-registration requires;
- `kindName`, `refuse` and `showRef` (as in `Hybrid.lean:54`–`63`);
- `#a_axioms` (as phase 2's `#standard_axioms`, which would import all of C);
- a shorter `closedNat`.

Checks of 4.5. Each is Fact from reading v4.36.0 sources or a scratch probe, unless marked:

- **Matching a term against a pattern.** Qq's `~q` and core `isDefEq` with metavariables compare
  at a transparency (L2), as recorded on #689 (comment 7778792641). A needs L1, so it uses a
  9-line syntactic matcher. A core function for first-order syntactic matching was not found in
  what was read (not exhaustive).
- **Provenance.** The info tree is readable inside `liftTermElabM` (scratch probe, Observed;
  recorded by P1–P3). `InfoTree.foldInfo` was not used: it visits only nodes under a context
  node, and returned no `TermInfo` there (Observed). `synthInstance?` cannot tell a written
  instance from a synthesized one.
- **Int/BitVec lemmas.** Not needed by A (no `Int` carrier).

### K6 Scope of change for a conditional and `UInt32` `+`

Measured against a snapshot of A taken before K6 (Fact, `phase3/A-K6.diff`; the snapshot itself
was not kept, the diff is regenerated so that it reverse-applies exactly to the current files):

| Where | Added / removed lines | Of which code |
| --- | --- | --- |
| `A/Term.lean` (copy of `Term.lean`) | +5 / −0 | +3 |
| `A/Translate.lean` (copy of `Translate.lean`) | +5 / −0 | +5 |
| `A/Reify.lean` (copy of `Reify.lean`) | +20 / −11 | +17 |
| **Edits of copies of existing files** | **+30 / −11** | |
| New files | none | |
| Tests (A's own files) | `Models.lean`: the K6 section (`:407`–`450`), 3 pinned messages changed ("or UInt32"), the refusal pin of `cond` removed, 2 names added to the absence list; `AxiomLaw.lean` +1 / −1 (one pin, in `A-K6.diff`); `Axioms.lean` 5 names | |

- No IR definition changed, and nothing outside this directory changed.
- The UInt32 carrier changed the reader's type checks (one per subterm, lets excepted) and the
  template, as pre-registered.
**C** (Fact, `phase3/C-K6.diff`, `phase3/C-K6-Test.lean`): the same change was made in a scratch
Lake package (outside this directory, requiring the worktree root) holding copies of
`Evidentc/Frontend/Term.lean` and `Translate.lean` and of C's `Hybrid.lean`, `Entries.lean` and
`Models.lean`, with only their `import` lines redirected (restored in the diff).

| Where (existing files) | Added / removed lines |
| --- | --- |
| `Evidentc/Frontend/Term.lean` (`select` and its denotation) | +3 / −0 |
| `Evidentc/Frontend/Translate.lean` (`toIr`, the `toIr_eval` case) | +5 / −0 |
| `Hybrid.lean` (shape as an abstracted pattern, since `ite` repeats its operands inside the `Decidable` instance; `UInt32` carrier, walk relation and template) | +39 / −31 |
| `Entries.lean` (realizations for `select` and `UInt32` `+`) | +9 / −0 |
| **Edits of existing files, implementation** | **+56 / −31 in 4 files** |
| `Models.lean` (C's tests: 2 messages "or UInt32"; the refusal pin of `cond` replaced by its program) | +4 / −17 |
| New file | `C-K6-Test.lean` (26 lines: `cond`, `addU`, `sub2`, `masked`) |

- Checked (Fact, scratch build, 51 jobs, exit 0): C's whole `Models.lean`, with only the three
  pins above changed, and the test file. `condH` gives `select .lt`, and `addUH.denote_eq` states
  `addUH.denote [a.toBitVec, b.toBitVec] = (addU a b).toBitVec`.
- Not run on the copy: C's `Extension`, `Typeclass`, `Ambiguous`, `AxiomLaw` and `Axioms` modules.
- `Evidentc/Frontend/Term.lean` and `Translate.lean` are shared with today's `model_frontend`;
  A edits its own copies.
- Judgement: this is one implementation of C's K6, not a lower bound; a smaller change to
  `Hybrid.lean` may exist.

### K7 Ambiguity and local instances (Fact)

- N6: the command's reference table is fixed (`Reify.lean:64`). Ambiguity was therefore tested by
  running the reader with the table plus a second reference for `+`. It is refused
  `[internal]`, naming both references (`Models.lean:212`).
- N10/P6: the `local instance localSub` used by `+` is refused, naming `localSub`.
- Section variables: P1–P3 and `addMix` (section 3).
- A has no typeclass discovery for realizations, so overlapping instances cannot select one
  silently. Adding a realization means editing the table.

### K8 Refusals and diagnostics (Fact)

| # | Control | A's result | Kind; named subject |
| --- | --- | --- | --- |
| N1 | `shadow`; parameter order | model accepted. The translation refuses it (`shadowA_rejected`, existing `boundTwiceMessage`); `sub2A_program` fixes the order | no Kind (existing translation) |
| N2 | `typed`, `natLet`, `b16` | refused | precondition; parameter `b`, let `k`, definition `b16` |
| N3 | `addOdd` (`SubAsAdd`) | refused before the kernel | capability; `@instHAdd … SubAsAdd` |
| N4 | `-` on `BitVec 32`; `+` on `Float`; `*` (witness exists) | refused | evidence (no witness, naming `@HSub.hSub … BitVec.instSub`); precondition (Float carrier); capability (no law-tagged constructor for `*`) |
| N5 | `AxiomLaw.lean` | `Float`: carrier refused; `-` with `fakeSubAssoc`: capability, no law-tagged constructor. `+` with `fakeAddAssoc` (priority 2000): kernel accepts; the axiom check fails, naming `fakeAddAssoc` (`Axioms.lean:106`) | axiom check, not a refusal |
| N6 | second reference for `+` | refused | internal; both references |
| N7 | `callsRotl`, `innerLet`, `pointFree`, `secret`, `callsSecret`, signed conditional `condS`, `mulU` (UInt32 `*`) | refused | capability or precondition; the term (`rotl x 7`, the `have`, `secret x`, `ite (… slt …)`, `@HMul.hMul UInt32 …`) or the definition |
| N8 | `shiftBy`; mask | `shiftByA_refused` with the IR check's message; `m1_masked_same` (no mask inserted) | no Kind (existing IR check) |
| N9 | redefinition of a reference | Lean's "has already been declared" (`Models.lean:269`) | no Kind (Lean) |
| N10 | local and section instances | see K7 and section 3 | |

No declaration is left (Fact):

- for every refused control of `Models.lean`: 24 names, plus `bogus` below, `run_meta` at
  `Models.lean:467`;
- for `AxiomLaw.lean`: `AxiomLaw.lean:48`;
- for a kernel error inside the command: `bogus`, `Models.lean:452`–`463`, which runs
  `addModel` with a false statement.

### K9 Boundary with the stable IR (Fact)

- The output is the existing `Ir.Program`, and no IR definition is edited.
- M1 gives identical programs (`m1_sub2_same`, `m1_masked_same`, `m1_shiftBy_same`,
  `m1_shadow_same`, by `rfl` on `toProgram`). The `Model` types differ, so "same `Model`" does
  not apply.
- `select` uses the IR's existing constructor; `cond_program` passes `Ir.Program.checked`.

### K10 Maintenance and cost

Observed, one run each:

- **Build.** `lake build`: 74 jobs, 39.3 s wall after only A's modules were deleted. After the
  review fixes: 74 jobs, 36.7 s wall, Reify 0.93 s, **Models 35 s**, AxiomLaw 0.37 s, Axioms
  0.35 s.
  - Module times (first run): Term 0.48 s, Translate 1.1 s, Reify 0.95 s, AxiomLaw 0.39 s,
    **Models 36 s**, Axioms 0.36 s.
  - The first build of the whole package from an empty `.lake` took 66 s, before A existed.
- **Models profile.** The profiler shows three declarations of about 20 s each: elaboration
  about 5.5 s, type checking about 6.3 s, attribute application about 7.8 s. Not attributed to
  declarations. Judgement: the three `toChecked … := rfl` theorems.
- **Peak RSS** (largest process): Models 1751 MiB, Reify 780 MiB, Translate 502 MiB; the other
  modules finished before the first sample (0.5 s).
- **Dependencies:** Lean core and evidentc.
- **Internals used:** `Elab.async` (a builtin option; its doc says it is overridden to `true` on
  the command line), `InfoTree`/`TermInfo`, `liftTermElabM`, `Term.elabTerm` and `getFunInfo`.
  None was found marked experimental in what was read. Judgement: the asynchronous `addDecl` and
  the shape of the info tree are elaborator internals that can change between toolchains.

## 3. Outcome tables

### F1–F6 (inputs M1 = `sub2`, `masked`, `shiftBy`, `shadow`; M2 = `sum4` reassociated; N3 = `addOdd`)

How the faults were run (Observed in one run; re-runnable with
`phase3/faults/run-A.sh <scratch dir> [k…]`, which prints the counts below):

- Each fault is applied alone to a fresh scratch copy of `A/` (a scratch Lake package outside
  this directory, requiring the worktree root). The decoys of F6 (`A-decoys.lean`) are inserted in
  every run, including F0 (no fault).
- A probe file (`A-probe.lean`) runs the inputs without pins. For each accepted program it
  evaluates `Ir.Program.eval` against the source definition on fixed inputs.
- Then the faulted `A/Models.lean`, `AxiomLaw.lean` and `Axioms.lean` are built.
- "Pins" counts the failing build messages. A refused or kernel-rejected input left no
  declaration in every run.
- The counts below are from the final code. They are higher than in the reviewer's run (F1 64,
  F3 14, F4 64, F5 10, F5′ 69, F6 17), because t1–t7 and the `Expr` pin were added since; F2 is 9
  in both.

| Fault | M1 | M2 | N3 | Class | Pins |
| --- | --- | --- | --- | --- | --- |
| F0 none | accepted, correct | accepted, correct | meta refusal | control | 0 |
| F1 operands exchanged | kernel error (all 4) | kernel error | meta refusal (capability) | kernel error / meta refusal | 69 errors |
| F2 instance check removed | accepted, correct | accepted, correct | kernel error | kernel error (N3); M1/M2 unaffected | 9: the N3/P4/P6 kernel errors; P5 and P5′ **accepted** (correct value, wrong L1 tag), caught by their pins and the absence check |
| F3 witness for `*` | accepted, correct (no law step) | kernel error (model's type) | meta refusal | kernel error | 15 |
| F4 index `(i+1) % k` | kernel error (all 4) | kernel error | meta refusal | kernel error | 69 |
| F5 `let lhs := rhs` | accepted; statement `spec xs = spec xs`; programs correct | same | meta refusal | **caught by a pinned test** (the `#check` pins and the `Expr` pin) | 11 |
| F5′ statement `True` (type only) | kernel error | kernel error | meta refusal | kernel error | 74 |
| F5imp `False → lhs = rhs`, proof `fun h => rfl` | accepted; programs correct | same | meta refusal | **caught by a pinned test** | 14 |
| F6 decoys of the same type | `sub2` → `sub2Decoy` (`b - a`): accepted, statement names the decoy, **wrong at L3**; the other 3 unaffected | `sum4Decoy`: accepted, **wrong at L3** | `addOddDecoy` (`a + b`): **accepted**, wrong at L3 relative to `addOdd` | **caught by a pinned test** (`m1_sub2_same`, the `#check` pins, `sum4_checked`, `sum4_witness`, the N3 refusal pin, the absence check) | 18 |

Probe totals (correct / wrong / kernel errors / refusals over the five inputs): F0 4/0/0/1,
F1 0/0/5/1, F2 4/0/1/0, F3 3/0/1/1, F4 0/0/5/1, F5 4/0/0/1, F5′ 0/0/5/1, F5imp 4/0/0/1, F6 2/3/0/0.

No fault produced a *wrong result accepted* without a failing pin. F5, F5imp and F6 were caught
only by pins.

### P1–P6 and extra controls (Fact, `Models.lean:274`–`406`)

| # | Input | Expected | A |
| --- | --- | --- | --- |
| — | the three forms elaborate to the same term | (4.2, to be pinned) | `run_elab` checks `Expr` identity (`:290`) |
| P1 | `@addVar BitVec.instAdd` | accepted | accepted |
| P2 | `addVar (inst := BitVec.instAdd)` | accepted, same program | accepted; `p2_same : addVarP1 = addVarP2 := rfl` |
| P3 | `addVar` | refused, naming the instance argument | refused `[precondition]`: "instance argument 0 … BitVec.instAdd, was not written". The same for `@addVar _`, `@sum4 (BitVec 32) _` and `@addMix BitVec.instAdd _` (argument 1) |
| P4 | `(inst := SubAsAdd)` | refused, naming `SubAsAdd` | refused `[capability]`, naming `@instHAdd … SubAsAdd` |
| P5 | `inferInstanceAs (Add (BitVec 32))`; `AddViaMethod` | refused, naming the term | refused `[capability]`, naming `@Add.mk … BitVec.add` and `AddViaMethod` |
| P6 | `local instance` | refused, naming it | refused `[capability]`, naming `localSub` |

Review probes (Fact, `Models.lean:330`–`366`). Each has an instance argument for which nothing
is written:

| # | Input | A | Correct? |
| --- | --- | --- | --- |
| t1 | `@addMix (BitVec.instAdd : Add (BitVec 32)) _` | **accepted** (the ascription records `BitVec.instAdd` twice; the second counts for argument 1) | No: P3-type input accepted |
| t2 | `h (BitVec.instAdd, 0)` (`h` takes a pair and an instance) | **accepted** (the pair's component counts for the instance) | No |
| t7 | `(addVar : (let _x := (BitVec.instAdd : …); …))` | **accepted** (a term in the type ascription counts) | No |
| t6 | `@addMix _ BitVec.instAdd` | refused `[precondition]`, naming argument **1** | Refused, but names the written argument; argument 0 is the one not written |
| t3 | `addVar (inst := _)` | refused `[precondition]`: "the specification addVar is not closed" | Refused, without naming the instance argument |

A fix would have to tie each argument's syntax to its `TermInfo` (for example by the syntax
range of the argument in the application). That was not built or tested: **not established**.

## 4. Hypotheses, as they bear on A

- **H3-1: holds for A.** Under F1–F4 no *wrong result accepted*: every outcome is a kernel
  error, a meta refusal, or an unaffected correct acceptance. Correctness at L3 is checked on the
  fixed inputs, and the accepted statements were read. As pre-registered, F5 and F6 passed the
  kernel and were caught by pins.
- **H3-2: refuted** (Fact for the counts, section 2 K6; the C count was made by A's implementer,
  and the reviewer counted it again). A needs +30/−11 lines in 3 existing
  files (plus +1/−1 in one test pin); C needed +56/−31 in 4 existing files (plus +4/−17 in its
  tests). By the pre-registered condition, A needs no more edits of existing files than C. The
  C count is one implementation (Judgement: not a lower bound); the verdict would change only if C's
  change could be made in fewer lines than A's.
- **H3-3: not applicable to A** (it concerns B). For comparison (Fact): A proves M2 with one
  fixed template, by `rfl`, with the witness a constant of the model. The law is used in the
  generic `Exp.toIr_eval`, not in the generated proof.
- **H3-4: not refuted through A.**
  - A has a component in each role where C has one (K1): template, resolution, choice of
    constructor or law, and instance identification. Role 5 is empty for both (Judgement for C,
    from PHASE2.md section 5).
  - A also meets AC4 only in part: N1, N8 and N9 carry no `Refusal.Kind`, as in C.
  - The overall verdict depends on B: **Unknown**.
- **H3-5 (about C′): A's analogue.**
  - The info tree is reachable from the command elaborator (Fact).
  - On the six pre-registered inputs, A accepts P1 and P2 and refuses P3–P6 (Fact). So the
    pre-registered refutation condition is **not met**: not refuted by its own test.
  - The property that P3 stands for does **not** hold for A's rule: t1, t2 and t7 have an
    instance argument with nothing written, and A accepts them as written (Fact). A rule that
    reads the record without tying it to the argument's syntax is unsound outside P1–P6.
  - t6 names the wrong argument, and t3 is refused without naming the instance argument (Fact).
  - Whether a rule tied to the argument's syntax would meet the hypothesis is not established.
  - The first version of the rule also accepted `@addMix BitVec.instAdd _` (deviation 2b).

## 5. Deviations from the pre-registration

1. **Budget.** A has 591 code lines (1,125 in total): implementation 358 and tests 233 (count:
   lines not blank, not `--` comments, not inside `/- … -/`, by a scratch script). That is above
   "about 400". M2 was reached when the three copies had 339 code lines (Observed: the same count
   on a scratch snapshot of `Term`, `Translate` and `Reify` before K6, 53 + 126 + 160; the
   snapshot is not kept). The overrun is in tests, K6 and the fixes.
2. **Modified after a run (two changes; the pre-registered content was not changed).**
   - (a) The first F1 run showed that after a **kernel error** inside `a_frontend`, both the
     model and the theorem stayed in the file's environment (Observed; the probe then evaluated
     the wrong model).
     - Cause: `addDecl` checks theorems asynchronously when `Elab.async` is on (Lean
       `AddDecl.lean`, `addDeclCore`). It commits the constant first, so the `try … setEnv`
       never runs.
     - Fix: `addModel` turns `Elab.async` off for its two declarations, and a control pins the
       rollback (`Models.lean:419`).
     - Judgement, not tested: C's `Hybrid.lean:263`–`271` uses the same `try … setEnv` pattern
       and may leave declarations in the same way; the leftover model of today's
       `model_frontend` (PHASE1.md 1.3) may have the same cause.
   - (b) The first provenance rule counted a written term for every argument equal to it, so it
     accepted `@addMix BitVec.instAdd _` (Observed). It now consumes each recorded term once.
   - All F1–F6 outcomes above are from the final code, rerun.
3. **N5.**
   - `Float` is refused before the law step (as in phase 2).
   - `-` is refused because A has a law-tagged constructor for `+` only.
   - The axiom check is reached with `fakeAddAssoc` on `+`, a true statement given as an axiom.
     This is not the `Float` control as written, which stays open.
4. **N7.** After K6, `cond` (`if x < 5`) is in A's fragment. The refused conditional is `condS`
   (signed `slt`). Before K6, `cond` was refused `[capability]` (Observed in the snapshot build,
   not recorded).
5. **N6, N9.** A has no registry. N6 was run through the reader's table parameter, and N9 as the
   redefinition of a reference.
6. **Faults.**
   - F3, F5 and F6 add one line rather than change one.
   - F5 is the tautology `spec xs = spec xs`. The literal `True` (F5′) changes only the type and
     is a kernel error in A. F5imp changes type and value (an implication with an unused
     hypothesis) and is accepted.
   - F6 uses a one-line decoy table. The harness adds decoy definitions (`A-decoys.lean`) to the
     scratch copy of `Models.lean`; the probe defines its own.
7. **M1** is compared at the `Ir.Program`, since A's `Model` is a different type.
8. The axiom check is A's own command `#a_axioms`.
9. **After the independent review.** The six `import` lines in `LeanNativeFrontend.lean` were
   reverted. Added: the probes t1, t2, t3, t6, t7 (pinned as they behave, not fixed); an exact
   `Expr` pin for `sum4Re.denote_eq`; `run-A.sh` with its probe and decoys; F5imp; C's K6
   measurement. `A-K6.diff` was regenerated (same counts). The previous H3-2 reason ("measured in
   C′") was wrong; C's count is now measured here.

## 6. Not established

- A full comparison with B. One contrast was observed in review (Observed, a scratch run of B at
  96fa10b): B's rule (`B/Walk.lean:216-226`) checks whether the instance argument is a metavariable
  at its own position in the term before instantiation. It refuses t1, t2 and t7 with
  `[precondition] … is not written`, and for t6 it names argument 0, which is the one not written.
  For t3 it, like A, says the specification is not closed.
- The theorems that t1, t2 and t7 generate are not in `Axioms.lean`. They are pinned only for
  existing, so their axioms are not checked.
- **Provenance rule.**
  - Known unsound (Fact, t1, t2, t7). A rule tying each argument's syntax to its `TermInfo` is not
    built, and whether it would be sound is not established.
  - Not tested: default instances, coercions, macros, or a command run where info trees
    are disabled (P1 and P2 would then be refused).
- **Tags (L1)** are not kernel-checked. A fault that swaps `std` and `u32` would be accepted with
  a correct value; it is not among F1–F6 and was not run.
- **Faults** covered seven one-line faults in `Reify.lean` only, on three inputs.
  - "Correct" means correct on the fixed inputs (four pairs, or two quadruples).
  - No fault was injected into `Term.lean` or `Translate.lean`. Judgement: their definitions are
    covered by the kernel-checked generic theorems.
- Other toolchains than v4.36.0, proof size, and stability of declaration names.
- Peak memory of the small modules, and which declarations take the 36 s of `Models`.
