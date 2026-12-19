# F3: use cases A–D bound with R + E + P

Research only; nothing here is adopted. This report covers pre-registration `PREREG.md` §1 F3
(cases A–D, H3), corpus item R-14, and the §2 and §4 criteria. `tools/run.sh` checked the
pre-registration against `PREREG-SHA256.txt` (`PREREG.md: OK`).

- **Base.** `kamiazya/takakazu` main `6b164d73e5a49c77f670fe5cf2b77b9c71417a17`. The evidentc sources
  are a byte-identical copy of the `p1` checkout (deviation 1).
- **Reused code.** F2's `Base.lean` and `Registry.lean` were copied and generalized (deviation 2). The M3 files
  come from takakazu `a5f3a24` (`research/lean-native-frontend/LeanNativeFrontend/M3/`). `R2`, `R3`, `R3Lower` and
  `Boundary` are unchanged except for their import lines (`out/m3-copy.diff`).
- **Toolchain.**
  - Lean v4.36.0 with Lean core, evidentc and evident only. There is no Mathlib.
  - rustc and cargo 1.97.1.
  - naga 30.0.2.
- **F2 status.** F2 v1 is used, including the weaknesses found in its independent review (M1–M4 and parametric
  models). §5 says where each case depends on them. F2's v2 mitigations were not used.
- **This version.** It is revised after F3's independent review ("accept after fixes", no blocker; findings
  R1–R4, C1–C5).
  - The reviewer's four attack files are pinned as recorded controls in `F3/Review/`, built by `tools/run.sh`.
  - Their v1 results are kept in `out/review-v1/`.
  - Two post-hoc fixes were made: the claim checks of R1 and the duplicate checker of R3.
  - After the re-review, a third post-hoc fix (v3) was made to the duplicate checker: the re-review's attack
    `DupC.lean` showed that v2 missed private copies, copies with a `_`-prefixed name component and copies
    that differ only in universe parameter names. The attack is pinned as `F3/Review/DupC.lean`; its v2
    results are kept in `out/review-v2/`.
  - After the second re-review, a fourth post-hoc fix (v4) was made to the duplicate checker: its probes showed
    that v3 missed copies in two modules whose values contain a `by` proof. The probes are pinned as
    `F3/Review/{Dup3a,Dup3b}.lean`; their v3 results are kept in `out/review-v3/`.

Evidence labels:
- **[proof]**: a Lean theorem. Its axioms are in §7.
- **[kernel-decided]**: a theorem closed by `decide`, `decide +kernel` or `rfl` on stated values. For a sample,
  it covers only that sample.
- **[pinned]**: a message fixed by `#guard_msgs`. It comes from the elaborator or from the meta code
  (`Registry.lean`, `Emit.lean`, `Tools.lean`), so it is not kernel-checked.
- **[measured]**: an output of `tools/run.sh`, saved in `out/`.
- **[code reading]**.
- **[inference]**.

## 1. Verdicts (refuted first)

### H3 (overall) as worded: refuted; the no-copy half is not refuted, within what the checker sees

H3 says: "The F2 binding covers A–D with no copy of any model or proof." It has two halves.

**"The F2 binding covers A–D": refuted** [code reading, pinned]. There are three reasons.

1. **F2 v1 as built cannot state A, B or C.**
   - F2's `RealizesR (m : α → Nat) (r : Realization α Nat ε) (t : Nat)` and its `Candidate` work only on `Nat`
     outputs with a `within t` tolerance.
   - They needed post-hoc changes: `Realizes m r rel` with relation kinds (`Rel.exact`, `Rel.within`); three claim
     kinds and the attribute `f3_claim` for case C; and an emitter (`Emit.lean`).
   - The diff is `out/f2-copy.diff`, +151/−55 lines including the R1 fix.
2. **Even after generalization, the binding expresses B and C but does not enforce them.**
   - Case B: the target is not enforced (R4; below).
   - Case C: the claims carry no content the binding checks (R1; below).
3. **The emitted code is not tied to the relation** (R2; cases B and D).

The mechanism itself (attribute + extension + kernel-checked statements + `Refusal.Kind`) needed no new IR and no
change to evidentc.

**"No copy of any model or proof": not refuted, for verbatim copies** [measured, pinned].

The duplicate checker was fixed post hoc three times: after the review (R3; v2), after the re-review (v3) and after
the second re-review (v4).
- It compares definitions by type and value, theorems by statement, and inductives by their constructor types with
  their own name abstracted (v2).
- Universe parameters are renamed by position before the comparison (v3).
- Every constant that the checker skips (below) and that is a theorem, i.e. an auxiliary proof such as
  `idxA._proof_1`, is replaced by one placeholder before the comparison (v4). v3 compared these by name, so
  `def idxA : Fin 48 := ⟨3, by decide⟩` and an identical `idxB` in another module were not grouped (their values
  name `idxA._proof_1` and `idxB._proof_1`). Justification [inference, not proved in Lean]: the proposition that
  each replaced proof proves is fixed by the rest of the compared term (the function it is passed to and the
  earlier arguments), so two terms equal up to the placeholder differ only in proofs of the same propositions, and
  by proof irrelevance they are definitionally equal. The placeholder cannot hide a difference in what a
  definition computes. Only skipped constants are replaced; a proof written as a named theorem is still compared
  by name.
- It skips matchers (`isMatcherCore`), `casesOn`, `recOn`, `below` and the like (`isAuxRecursor`), and internal
  names (`Name.isInternal`: a `_`-prefixed component, including the `_private` prefix) that have no declaration
  range recorded by the elaborator (v3). That last test drops auxiliaries such as `_sizeOf_1`, `_unsafe_rec`,
  `_proof_1`, `mk._flat_ctor` and the private `match_1.eq_1` and `match_1.splitter`; a declaration written in the
  source has a range and is compared. This was checked by listing the skipped and kept names of case D, of all F3
  modules and of an unsaved probe module, not proved. A generator that records a range is compared too (below).
- v2 skipped every internal name, so it also skipped `private` declarations and names such as `_lumaU`; it also
  compared universe names literally (re-review).
- Private names are reported as written (`privateToUserName?`).

**Declaration counts are not hand-written counts.** The counts below and in the pins (472, 53, …) count the
declarations the checker keeps after `skip` (some, such as `.rec`, have no shape and are never
compared), and they include generated ones: `.rec`, `noConfusion`, `noConfusionType`,
`mk.inj`, `mk.injEq`, projections, derived-instance methods (`instReprRgb.repr`), equation lemmas (`eq_1`) and
`_aux_…` macro-rule auxiliaries (`Review/Dup3b.lean` pins the full list for one probe).

**Structures with the same field types are grouped, whatever their field names** (a false positive by design).
Inductives are compared by their constructor types, and binder (field) names are not part of the comparison. So
`Rgb {r, g, b : Nat}` and `Yuv {y, u, v : Nat}` form a group [pinned, `Review/Dup3b.lean`], as do `Px` and `PxN`
(`Review/DupC.lean`). Such a group must be judged by hand.

Results with v4 (v3 gives the same results except for `Review/Dup3b.lean`):
- **All F3 modules except the controls and the review attacks** (472 declarations; 466 under v2): one group,
  `F3.R.Kind` and `F3.RefusalKind`. Both are abbreviations of `Refusal.Kind` from F2's copied files, so the group is
  in the binding layer, not a model or a proof. The 6 added declarations are the five private `initFn` functions
  that `initialize` generates in `Registry.lean` (hygienic names, with ranges; now compared, in no group) and the
  new `Tools.userName`.
- **Planted copies, all found:**
  - `Control/Copy.lean`: 2 of 2.
  - `Review/DupA.lean`: 1 of 1.
  - `Review/DupB.lean`: `recLuma`, `injLand255` and the structure `Px2`. The v1 checker missed all three: it
    skipped names starting with `rec` or `inj`, and it did not compare inductives.
  - `Review/DupC.lean` (re-review): the `private` copy `lumaP`, the copy `_lumaU` and the pair `idA.{u}`/`idB.{v}`.
    The v2 checker missed all three (`out/review-v2/DupC.lean`: 2 groups; v3: 3 groups). The copy with another
    binder name (`lumaB`), the `abbrev` copy with a type ascription (`lumaA`) and the structure with other field
    names (`PxN`) were found by v2 and v3.
  - `Review/Dup3a.lean` and `Review/Dup3b.lean` (second re-review, two modules): `idxA`/`idxB` and the two
    instances `instFoo`/`instBar` (`⟨⟨3, by decide⟩⟩`). v3 missed both (`out/review-v3/Dup3b.lean`: 1 group, `Rgb`
    and `Yuv`); v4 finds them (3 groups). The two macros `seven` and `eight` (both expand to `7`) and `tagA`/`tagB`
    are not grouped.
- **Planted copies not found:** the copy with commuted summands (`lumaC`, `DupB`) and the copy through a `let`
  (`lumaL`, `DupC`) stay **undetected** [pinned]. The checker finds verbatim copies under another name, not copies
  rewritten into a different term.

### Case A (integer): the falsifier was not tested

**Pre-registration.**
- Hypothesis: out-of-range inputs are refused only at selection time, as in M3.
- Falsifier: "the generated code refuses at run time".

**Verdict: not tested** (review C1).
- The only run-time-refusing realization, `oneWordChecked`, cannot be emitted: Evidentc's `Ir.Program` has no
  failure outcome. `Emit` refuses it (`refused (capability): … contains no lowerable code`) [pinned].
- So no generated code could refuse at run time, whatever the binding does. The falsifier was not exercised.
- What was observed:
  - The generated code for the M3 realizations (plans `need30` → `r2Program`, `need62` → `r3Program`) has no check
    and wraps: `sum4_30(i32::MAX, 1, 0, 0) == i32::MIN` [measured; code reading of `out/gen/run1/caseA/src/`].
  - The planned `oneWordChecked` refuses at run time in Lean [kernel-decided, pinned]. So "refused only at
    selection time" is false for the bound system as a whole.

**Was `oneWordChecked` planned before the run?**
- It was required by the coordinator's brief ("a realization with a checked failure outcome, such as an overflow
  `Outcome`"), which was given before any F3 code.
- It is not in `PREREG.md`, and F3 has no timestamped record of the brief.
- It is therefore labelled **post hoc relative to the pre-registration**.

**Refusal at selection time** [pinned, kernel-decided]:
- `need64` gives `refused (capability): no plan` from `planFor`, and `no registered candidate` from `autoSelect`.
- A plan that cites the 62-bit compatibility is a type mismatch.
- `*_not_compat64` are counterexamples.

**Refusal at run time:**
- `oneWordChecked` adds words with `BitVec.saddOverflow` and returns `Outcome.err "overflow" ()`. The failure is
  declared with `FailureKind.realization`.
- Relation and soundness [proof]: `oneWordChecked_rel` and `oneWordChecked_sound`, through `chk_spec`.
- `runtime_refusal` [kernel-decided]: on `(2^31−1, 1, 0, 0)`, which is in the need's space.
- Compiled `#eval` gives the same [pinned].

**The two refusals differ in kind and in the record.**
- Selection: `Refusal.Kind.capability`, in a meta-level message.
- Run time: an `Outcome.err` with `FailureKind.realization`, declared in `Decl.failures` (`refusal_kinds`).

**Finding: the parametric M3 model `@sum4 Int _` cannot be registered** [pinned]. A named adapter `sum4V` (it calls
`sum4`) is bound instead. This is F2 review item 5.

### Case C (equal numeric procedures, R-14): holds as written in `CaseC.lean`; not enforced by the binding

**The hypothesis's three parts hold for the theorems written in `CaseC.lean`:**
1. **Real equality over `Rat`** [proof]: `horner_exact` and `reassoc_exact`, by `grind`, with the standard
   axioms.
2. **`Float` results differ on some inputs.**
   - `r14_counterexample` shows one input [kernel-decided].
   - "Expanded and reassociated differ on 18 of 48" is **measured** (compiled `#eval`, `out/caseC-measure.txt`), not
     kernel-decided (review C4).
3. **Bit equality with the reference holds for exactly one procedure, on the 48 recorded inputs** [kernel-decided,
   against bits measured from rustc].
   - `horner_bits` matches all 48; expanded mismatches 25 and reassociated 23 (`mismatch_counts`).
   - The reference is Horner in `f64` (`rust/c_ref`), so Horner's bit equality is largely by construction (review
     C3).
   - The content of the result is that Lean's `Float` (its kernel model and the compiled code) gives the same bits
     as rustc for the same sequence of operations.

**(ii) is a claim about the sample only.**
- Each procedure is within `2^-45` on the 48 inputs and not within `2^-47` (`err_tight_refuted`). The bound was
  chosen after measuring.
- Measured maxima: Horner 1.80e-14, expanded 1.15e-14, reassociated 7.4e-15.

**What the binding does not enforce** (review R1; `Review/Claims.lean`):
- **The claims' content is not recorded or checked.** The registry records only the kind, the model, the procedure
  and the theorem name. It does not record the sample, the reference or the bound.
- **v1 accepted all five attacks:**
  - an empty bit reference;
  - a "reference" computed by the procedure itself;
  - an error claim on an empty sample with bound 0;
  - an error bound of `10^9`;
  - a sampled bit check over `Fin 48 → Nat` registered as kind (i), "proof (every input)".

  Kind (i) is chosen by the statement's head, not by what the proof covers.
- **The post-hoc fix** (`checkNonEmpty`, and `exactCarriers := [Rat]`; about 15 lines):
  - The two empty-sample claims are now refused (`precondition`).
  - The `Fin 48 → Nat` claim is now refused (`capability`).
  - The self-referential reference and the huge bound are still accepted.
  - A sampled check over `Fin n → Rat` would still be labelled "proof".

So the three kinds are *stated* separately (the falsifier "cannot state the three separately" does not fire). Their
meaning holds only as written in `CaseC.lean`, and a reader must check the samples and bounds there.

**R-14** is refused in three ways [kernel-decided and pinned]:
1. by the kernel (`r14_counterexample`, `r14_not_exact`);
2. by the registry, because `ClaimExact` over `Float` is not an exact carrier (`capability`), even when proved with
   `sorry`;
3. as a bit claim proved with `sorry` (`evidence`).

### Case D (shared library, two Exports, two Layouts): not refuted, with two limits

**No duplicates** [pinned, measured]. The v2, v3 and v4 checkers each find 0 duplicate groups among the 53
declarations (generated ones included, §1) of the library and the two Exports. Under v1 the count was 35
declarations and 0 groups.

**Shared parts.**
- `Px`, `lo8`, `luma` and `lumaW` are each defined once.
- Each Export has its own need, one compatibility line through `total_compat`, and one plan line naming `lumaW`.

**Layouts and generated code.**
- Per Layout, `struct Px` and `fn luma_kernel` occur once in Rust and once in WGSL [measured].
- `cargo test` passes and naga validates the WGSL [measured], subject to the R2 condition below.

**Edit-site check** [measured]: Export 2's plan line is changed (one plan line plus three pinned lines).
- `Export1.olean` and `Lib.olean` are unchanged, and only `Export2.olean` changes.
- The only changed generated texts are the two WGSL files.
- **Limit (review C2):** this shows import isolation only (Export 1 does not import Export 2). It does not show
  anything about plans that share a need (M4).

**Limit (review R2): the emitted code is not tied to the relation.** `Emit.codeOf` takes the IR program or AST that
occurs as a direct constant of the realization's definition. `impl` need not compute it:
- `Review/Emit2.lean` binds a realization whose `impl` is the model, but whose definition mentions a wrong program.
- The plan is accepted, and the emitted Rust is `pub fn mix(x: u32, y: u32) -> u32 { x }` [pinned].

The cargo and naga results of B and D are therefore conditional on `impl` evaluating the same code constant. In
F3's realizations it does, by code reading. This was not fixed; it is a design input for F5 (§8).

### Case B (CPU/GPU): expressed, but the binding does not enforce the target

**What is shown.**
- `mixB` reaches 0 target constants (`Tools.mentions`).
- `rustReal` and `wgslReal` are defined through Evidentc's lowered ASTs. Their relations come from `toRust?_eval`
  and `toWgsl?_eval` [proof].
- The plan gives `needCpu` → Rust and `needGpu` → WGSL [pinned].
- `cargo test` and naga pass [measured], subject to R2.

**What is not enforced (review R4).**
- A `Need` cannot name a target. A plan giving the Rust realization to a need named "gpu" is accepted
  (`Control/GpuNeedRust.lean`, `Review/Emit2.lean`).
- The mismatch is found only at emission, by the type of the AST.

This counts against H3's "covers A–D". `implemented_by` and `extern` are not used in case B (`out/caseB-extern.txt`),
and the binding does not check them (F2 review M3).

## 2. Determinism (2 clean builds) [measured, `out/run.log`]

Each run deleted the F3 build directory. The evidentc dependency build was kept.

| Item | Run 1 vs run 2 |
|---|---|
| F3 `.olean` files (28, including the review controls; 25 before v3, 26 with v3) | identical (sha256 of the list `c850f3d4…`) |
| Unguarded messages | identical (none) |
| Generated texts (9 files) | identical (`e79128712f776aac`, the same as before the revision) |
| Build time | 132 s and 132 s, single-threaded (v4 run) |

The table is from the run after the v4 fix (post hoc, after the second re-review). The generated texts have the same hash
as before both revisions. All 65 `#guard_msgs` (61 before v3, 63 with v3) passed in both runs, including the review controls. Each case's result is the same in both
builds.

## 3. Refusals recorded, by kind

| Case | Refusal | Kind | Where | Evidence |
|---|---|---|---|---|
| A | no plan, or no candidate, for 64-bit inputs | `capability` | `planFor`, `autoSelect` | pinned |
| A | a plan citing the 62-bit compatibility for `need64` | type mismatch | elaborator | pinned |
| A | `overflow` at run time | `Outcome.err`, `FailureKind.realization` | realization (Lean) | kernel-decided, pinned |
| A | emitting the checked realization | `capability` (no lowerable code) | `Emit` | pinned |
| A | registering the parametric model `sum4` | `capability` | registry | pinned |
| B | Rust AST asked for WGSL, and the converse | `capability` | `Emit` | pinned |
| C | `ClaimExact` over `Float` (R-14) | `capability` | registry | pinned |
| C | a bit claim proved with `sorry` (R-14) | `evidence` | registry | pinned |
| C | a claim through `expandG cQ` | `capability` (name binding) | registry | pinned |
| C (post hoc) | empty sample or reference | `precondition` | registry | pinned |
| C (post hoc) | `ClaimExact` over `Nat`, or another non-`Rat` carrier | `capability` | registry | pinned |

## 4. Deviations from the pre-registration and the brief

1. **The evidentc dependency is a copy, not the p1 path.**
   - p1's evidentc had only 3 modules built, and case B needs 15 more.
   - The sources were copied to `vendor/evidentc`: 124 files identical, checked every run.
   - The p1 snapshot (`54fb49a8…`) was unchanged before and after.
2. **The vendored lakefiles were edited**: `--tstack=65536`, F2's deviation 1.
3. **The F2 files were copied and changed** (`out/f2-copy.diff`).
4. **New meta code** (trusted, not kernel-checked): `Emit.lean`, `Tools.lean`, `CaseD/Layout.lean`.
5. **M3's `Models.lean`.** Only its `sum4` line was copied.
6. **Post hoc, first version:**
   - case D's plans were removed from the summary pins;
   - `Tools.moduleOf` was fixed for the current module;
   - the case C bound `2^-45` was chosen after measuring.
7. **The run-time refusal is in Lean only.** Case A's falsifier was not tested.
8. **"2 clean builds"**: two sequential builds on one machine, with the dependency build kept.
9. **Post hoc, after the review:**
   - (R1) empty samples are refused, and kind (i) is restricted to `Rat`;
   - (R3) the duplicate checker compares inductives and skips only compiler-generated names;
   - the review attacks were added as pinned controls (v1 results in `out/review-v1/`);
   - `tools/repin.py` was added (it re-pins changed messages; each was read);
   - the disk stop was raised to 180 MB.
10. **`oneWordChecked`.** It came from the brief, not from the pre-registration (case A).
11. **Review.** The independent review is done. The re-review reported the duplicate-checker gap of item 12, and
    the second re-review the gap of item 13.
12. **Post hoc, after the re-review:** the duplicate checker v3 (`skip` keeps internal names that have a
    declaration range; universe parameters are renamed by position; private names are reported as written), the
    re-review attack `DupC.lean` pinned as `F3/Review/DupC.lean` (v2 results in `out/review-v2/`), and the
    `tools/run.sh` line that compares the review controls with their earlier pins.
13. **Post hoc, after the second re-review:** the duplicate checker v4 (skipped auxiliary theorems are replaced
    by a placeholder in `shape`), the probes `Probe3a.lean` and `Probe3b.lean` pinned as
    `F3/Review/{Dup3a,Dup3b}.lean` (v3 results in `out/review-v3/`), and the statements in §1 on generated
    declarations in the counts and on structures grouped by field types.

## 5. Limits of the binding: F2 review items and F3 review items

| Item | Where F3 depends on it |
|---|---|
| F2 M1: a need alias gets a second plan | Case D gives each Export its own need constant; aliases were not tested. Case B's controls use fresh needs with the same contents (accepted) |
| F2 M2: tolerance unbounded | Every F3 plan uses `Rel.exact`. The relation is recorded and printed. `Rel.within t` is still unbounded |
| F2 M3: `implemented_by` passes R | Not used in A–D. `Float` arithmetic in C is `@[extern]` with a kernel model; compiled and kernel bits agree on the 48 inputs; the binding does not check `extern` |
| F2 M4: plans in modules never imported together | Not tested. Case D's edit check shows import isolation only (C2) |
| F2: parametric model refused | Case A (adapter `sum4V`); case C (named instances; a claim via `expandG cQ` is refused) |
| **F3 R1: claims carry no content** | The registry records neither the sample, nor the reference, nor the bound. Self-referential references and any bound are accepted. Kind (i) is read from the head: after the fix, only `Rat` is accepted, but a sampled check over `Fin n → Rat` would still be labelled "proof". Case C holds as written in `CaseC.lean` and is not enforced by the binding |
| **F3 R2: emitted code not tied to the relation** | `codeOf` may find a constant that `impl` does not compute (`Review/Emit2.lean`). The cargo and naga results are conditional on this |
| **F3 R4: target not enforced** | Case B: a "gpu" need takes a Rust realization; this is caught only at emission |
| F3: claim (iii) names no model | `f3_claim M` records `M` for `ClaimBitsOnSample` unchecked |
| F3: duplicate checker | v4 finds verbatim copies, including inductives, private copies, `_`-prefixed names, copies that differ only in universe names and copies whose values contain `by` proofs (across modules). Structures with the same field types are grouped whatever their field names (false positive by design). A copy rewritten into a different term (commuted summands, a `let`) is not found. Which names are skipped rests on the elaborator recording a declaration range for source declarations (observed, not proved) |

## 6. §2 criteria

| Criterion | Result |
|---|---|
| Reuse of Lean assets | Elaborator, attributes, `SimplePersistentEnvExtension`, `collectAxioms`, `#guard_msgs`. Evidentc's `Ir`, lowerings, printers and `Outcomes` are used unchanged. M3's files are unchanged except for imports. Lean core's `Float.Model` |
| New representations | `Realizes` and `Rel.*`; three claim heads; `floatExact`; `Emit.Target`; the Layout items. No new IR |
| Trusted base | Meta code, not kernel-checked: `Registry.lean` 219, `Emit.lean` 79, `Tools.lean` 106 (84 before v3, 101 with v3), `Layout.lean` 69 non-blank, non-`--` lines. **`floatExact` (`Base.lean`)** is a definition the error claims (ii) rely on: a wrong reading of `Float.Model.unpack` would make them wrong. It was checked only on the four coefficients (`cF_exact`, kernel) and on `0.1`, `0.5`, `-6` and `1e300` in an unsaved `#eval` run (review C5) |
| Amount of proof | 128 theorems in all, including the controls (127 before v4; the added one is the probe's `t1`). Reused lemmas: `total_*`, `exactReal_*`, M3's |
| Edit sites | A plan: 1 line. Case D, change an Export's plan: 1 line (+3 lines of pins), no other module |
| Risk of accepting a wrong model | Model by name only (parametric and definitionally equal forms refused). Target, claim content and emitted code are not enforced (§5) |
| Compile time and memory | About 120 s for a clean F3 build, single-threaded. Peak memory was not measured |
| Migration | `Realization`, `Need`, `Compatible`, `Outcomes`, `Status`, `Refusal.Kind` are used unchanged |

Plan lines (H2.4 data):
- Case A: 3 lines for 1 model (3 needs).
- Case B: 2 lines.
- Case C: 1 line.
- Case D: 2 lines, one per Export.

That is one line per `(model, need)`. Per model, cases A, B and D need more than one; the reading stays open.

## 7. Axioms [measured, `out/axioms.txt`, 512 declarations; 453 before v3, 471 with v3]

| Axioms | Declarations |
|---|---|
| `propext, Classical.choice, Quot.sound` | 196 |
| none | 240 (187 before v3, 201 with v3) |
| `propext` | 50 (47, 48) |
| `propext, Quot.sound` | 23 (20 before v3) |
| with `sorryAx` | 3, all refused controls kept in the environment: `CaseA.plan64wrong`, `CaseC.r14_claim`, `CaseC.r14_bits` |

- Every key result uses only the standard three axioms (the list is unchanged from the first version).
- `Lean.ofReduceBool` and `bv_decide` are not used.
- The added declarations are those of `Review/DupC.lean` and `Tools.userName` (v3, 18) and of
  `Review/{Dup3a,Dup3b}.lean` (v4, 41).
- The review attacks that the registry now refuses (`expand_bits_empty`, `reassoc_err_empty`,
  `horner_bits_as_exact`) are still in the environment, with standard axioms.

## 8. Implications for F4/F5 (inference)

- **F4 (dependencies).**
  - Case B shows realization and target dependencies only after selection. The model's closure has 0 target
    constants. Each realization's closure has 2 constants of its own target and 0 of the other.
  - `Tools.mentions` is a starting point for H4.1 and T2, but it expands only F3's declarations. A target constant
    reached through a library definition would not be counted.
  - Case D's emission shows shared items once per Layout (T4) on one fixture only.
- **F4 (`Float`).** `Float` arithmetic is kernel-evaluable in Lean v4.36 (`Float.Model`). Dependency or
  equivalence checks on concrete `Float` values no longer need `native_decide`. Plain `decide` failed through
  `floatExact` (elaborator reduction); `decide +kernel` worked.
- **F5 (the code field).** R2 shows that the realization needs a `code` field, with the relation stated over
  `code.eval`, so that the emitted text and the proved behaviour refer to the same term. F3 had them only
  coincide by construction.
- **F5 (claims).** R1 shows that a claim's sample, reference and bound must be part of the recorded claim (or of
  its type), and that "proof (every input)" should follow from the statement's form (a `∀` over the model's
  domain), not from its head.
- **F5 (`Frontend.Exp`).** None of A–D needed `Frontend.Exp`. Models stay Lean definitions. Code comes from
  Evidentc's IR programs or ASTs referenced by the realization.
- **What a lowering needs that the IR lacks.**
  - A failure outcome (case A's checked realization cannot be emitted).
  - A place to put a target in a need (case B).
  - A relation kind for finite-precision procedures (case C). Their claims are sample-level only.
- **The binding is name-based.** Parametric models need a named adapter, and definitionally equal forms are
  refused. A design that keys models by an elaborated term up to defeq would remove the adapter but reopen F2's c3
  question.

## 9. Not done or not checked

- A review of v4 of the duplicate checker (after the second re-review).
- Running on a GPU. The WGSL was only validated by naga.
- Lowering a run-time-refusing realization to generated code. This needs an encoding of failure in the IR.
- An error bound for all inputs (case C). Claim (ii) holds on 48 inputs only.
- Needs that are aliases (M1) in cases A–D. Two Exports sharing one need across modules (M4).
- Peak memory. Runs on another machine.

## 10. Files (all under `lnf/f3/`)

- **The binding** (copied from F2 and generalized):
  - `F3/Base.lean`: `Realizes`, `Rel.*`, `Candidate`, the claim kinds and `floatExact`.
  - `F3/Registry.lean`: the attributes `f3_realizes`, `f3_compat`, `f3_plan` and `f3_claim`, and the queries.
- **New meta code:**
  - `F3/Emit.lean`: emission per plan.
  - `F3/Tools.lean`: closure, duplicate and count checks.
- **M3 copies:** `F3/M3/{Models,R2,R3,R3Lower,Boundary}.lean`.
- **The cases:**
  - `F3/CaseA.lean`;
  - `F3/CaseB.lean`;
  - `F3/CaseC.lean`, with `F3/CaseC/Ref.lean` (generated by `tools/gen_ref.py`);
  - `F3/CaseD/{Lib,Export1,Export2,Layout}.lean`.
- **Controls:** `F3/Control/{Copy,GpuNeedRust}.lean`.
- **Review controls:** `F3/Review/{Claims,Emit2,DupA,DupB}.lean`, the reviewer's attacks, pinned. Their v1 pins are
  in `out/review-v1/`. `F3/Review/DupC.lean`, the re-review's attack, pinned; its v2 pins are in `out/review-v2/`.
  `F3/Review/{Dup3a,Dup3b}.lean`, the second re-review's probes, pinned; their v3 pins are in `out/review-v3/`.
- `F3/Summary.lean`: the duplicate count and what a consumer reads.
- **Rust:**
  - `rust/c_ref`: the case C reference implementation.
  - `rust/gen-skel`: the hand-written Cargo skeleton and tests for the generated code.
- **Tools:**
  - `tools/run.sh`: everything above.
  - `tools/env.sh`, `tools/axioms.sh`, `tools/split.py`, `tools/gen_ref.py`.
  - `tools/pin.py`, copied from F2.
  - `tools/repin.py` (post hoc).
  - `tools/lean/*`.
  - `tools/Export2.edited.lean`.
- `out/`: the logs, hashes, generated texts (`out/gen/`) and diffs.

Build outputs: after the final run, `.lake/`, `vendor/evidentc/.lake/`, `vendor/evidentc/std/.lake/` and
`out/rust-ws/` were deleted to free disk. `tools/run.sh` rebuilds them (about 30 s for the dependency and 2 × 2 min
for F3). The shared Cargo target directory (`rkmain/target`) was left as is.
