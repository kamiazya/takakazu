# A Lean-native semantic frontend: phase 2 (bounded prototype of the hybrid, findings)

Phase 2 of the research for issue [#689](https://github.com/kamiazya/takakazu/issues/689). It runs
the comparison pre-registered in `PHASE1.md`, section 4, and does not change it. It is a draft research record, not
for merging. The prototype is the Lake package in this directory (`lakefile.toml`). It requires
the repository root by `path` and Lean core only. Nothing in the repository imports it, and no
file outside this directory was changed. The Lake package is only a build container for this
draft record: it is not a dependency of anything, not a governance unit and not built by CI, and
the root `lakefile.toml` is untouched.

Statements are marked as in phase 1:

- **Fact**: from a cited file at the pin, or checked by the build of this package. A
  `#guard_msgs`, a `theorem` or a `run_meta` check makes the build fail if it no longer holds.
- **Observed**: seen in a scratch run that this package does not record.
- **Judgement**: the author's reading.

## Pins

| Item | Pin |
| --- | --- |
| Repository | `main` at `07df11b`, plus the untracked files of this directory |
| Lean | `leanprover/lean4:v4.36.0`, x86_64 Linux |
| Build | `lake build` in this directory: 8 modules, 15.2 s after the root modules were built, peak RSS 1753 MiB (Observed, one run, measured as the largest child RSS) |

| File | sha256 (first 12) | Lines (total / code*) | Content |
| --- | --- | --- | --- |
| `lakefile.toml` | `5040f81d3096` | 13 | package, requires `../..` |
| `LeanNativeFrontend/Hybrid.lean` | `22ec6f9faf71` | 273 / 195 | registry, attribute, walker, law step, command |
| `LeanNativeFrontend/Entries.lean` | `3c5b5e895e6c` | 40 / 27 | 11 registered theorems (standard `BitVec 32` operations) |
| `LeanNativeFrontend/Models.lean` | `12b85b66ee48` | 357 / 130 | M1, M2, controls N1–N4, N7, N8, N10 |
| `LeanNativeFrontend/Extension.lean` | `d55946b4c4ed` | 90 / 34 | H-C2 |
| `LeanNativeFrontend/Ambiguous.lean` | `3ef488f88f5a` | 81 / 25 | N6, N9, registration kinds |
| `LeanNativeFrontend/AxiomLaw.lean` | `4059d6fdecf9` | 36 / 11 | N5 |
| `LeanNativeFrontend/Typeclass.lean` | `31523e759dd5` | 81 / 30 | the arm with typeclass discovery |
| `LeanNativeFrontend/Axioms.lean` | `6289018a481f` | 140 / 31 | axioms of every theorem, pinned |
| `PHASE1.md` | `089212385ca5` | | unchanged |

\* Code lines: lines that are not blank, not comments and not pinned messages. The prototype has
483 code lines in total, within the budget of about 600 (4.6). It has 1,098 lines in total; 308 of
them are pinned messages of `#guard_msgs`. M3 was not attempted.

## 1. What the prototype does (Fact, `Hybrid.lean`)

- `hybrid_frontend M from spec [reassociating]` elaborates `spec`, which is a constant, possibly
  applied to type and instance arguments (a specialization). It unfolds the head constant once
  and walks the value. It adds `M : Evidentc.Frontend.Model`, the existing term language, so
  `Translate.lean` applies unchanged. It also adds
  `M.denote_eq : ∀ xs, M.denote [xs] = spec xs`, the template of `model_frontend` with `spec` in
  place of `f`.
- The proof is not `rfl`. It is assembled from theorems registered with `@[hybrid_realizes]`,
  one per operation node, plus one structural lemma `let_cert`. Variables and literals are
  proven by `Eq.refl`.
- A registered theorem has the fixed shape
  `a₁.denote ρ = x₁ → … → (C a₁ … aₖ).denote ρ = c t…`. The registry stores only
  `(head constant, theorem name)`, and the shape is read again from the statement at each use
  (`shapeOf`).
- A node matches an entry only if the head, the levels and every non-operand argument (types,
  instance) are **equal as `Expr`** (`Shape.match?`). More than one match is refused.
- `reassociating` rewrites `(x ∘ y) ∘ z` to `x ∘ (y ∘ z)` with
  `Std.Associative.assoc`. The witness is found by `synthInstance?` for the exact `∘` of the
  source, which carries its instance.
- A refusal is `hybrid_frontend [<Refusal.Kind>]: …` and names the term, the operation (printed
  with `pp.explicit`), the instance argument or the theorem.
- On a kernel error the environment is restored (`setEnv`). A refusal by the frontend itself
  happens before any declaration is added.
- An instance argument of the specialization must be written as a positional argument of
  `@f …`. It may not be found by instance synthesis at the command, nor given as a named
  argument.

## 2. Models

**M1 (Fact).** `hybrid_frontend` on `sub2`, `masked`, `shiftBy` and `shadow` of
`Evidentc.Frontend.Negative` gives the same `Model` as `model_frontend`:

- the theorems `m1_sub2_same`, `m1_masked_same`, `m1_shiftBy_same` and `m1_shadow_same`, by
  `rfl`, so the `Ir.Program`s are identical too;
- `masked_checked` (reusing `masked_accepted`), `masked_rust` and `masked_wgsl` go through the
  existing `Model.toRust_eval` and `Model.toWgsl_eval`;
- the statements are pinned by `#guard_msgs` on `#check`. This holds for every theorem that
  `hybrid_frontend` generates without an axiom: `sub2H`, `maskedH`, `shiftByH`, `shadowH`,
  `sum4H`, `sum4Re`, `addVarStd` (`Models.lean`), `addSameH` and `addFnH` (`Extension.lean`).
  `AxiomLaw.sub4Re` (N5) is not pinned.

*Observed:* in a scratch run on generated definitions with 50 and 200 `let`s, the two frontends
also gave equal models (by `rfl`).

**M2 (Fact).** `sum4 {α : Type u} [Add α]` is specialized as `@sum4 (BitVec 32) BitVec.instAdd`
and reassociated:

- The info message names the witness `@BitVec.instAssociativeHAdd 32`.
- `sum4_checked` gives the program `(a + b) + (c + d)`, and `sum4_rust` and `sum4_wgsl` relate
  its Rust and WGSL lowerings to `sum4 a b c d`.
- A `run_meta` check requires `BitVec.instAssociativeHAdd` to be a constant of the value of
  `sum4Re.denote_eq`, and not of `sum4H.denote_eq` (the one without reassociation).
- An `example` pins the statement with the explicit instance.
- A `#guard_msgs` records that `rfl` does not prove the reassociated model (`Type mismatch`).
  Proving it needs a step that uses the law.

**Axioms (Fact, `Axioms.lean`).** All 44 listed theorems depend on a subset of `propext`,
`Classical.choice` and `Quot.sound`. The generated `denote_eq` theorems depend on
`[propext, Quot.sound]`. The list includes `Extension.addSameModel.denote_eq`, generated by
today's `model_frontend`, and `Ambiguous.add_again`. There is no `sorry`, `native_decide` or `bv_decide` in the package
(checked with grep).

## 3. Negative controls (4.5)

All of these are Fact: each is a `#guard_msgs`, a theorem or a `run_meta` check.

| # | Control | Result |
| --- | --- | --- |
| N1 | `shadow`; parameter order | `shadowH_rejected` (`boundTwiceMessage`); `sub2H_program` fixes the order; the hand-written swapped program stays refuted by the existing `sub2Swapped_refuted` |
| N2 | `Bool` parameter, `Nat` let, `BitVec 16` | refused `[precondition]`, naming the parameter `b`, the let `k` and the definition `b16` |
| N3 | `SubAsAdd` through `+` | refused `[capability]` before the kernel, naming `@instHAdd (BitVec 32) SubAsAdd`; `run_meta` checks that neither `addOddH` nor its theorem is left. Today's `model_frontend` on the same definition is recorded: a `(kernel) declaration type mismatch` error, and `addOddModel` **is** left in the environment |
| N4 | reassociating `-` on `BitVec 32`; `+` on `Float` | refused `[evidence]`: "no Std.Associative witness for the operation", naming `@HSub.hSub … BitVec.instSub` and `@HAdd.hAdd Float … instAddFloat` |
| N5 | `@[instance] axiom fakeSubAssoc : Std.Associative (· - ·)` on `BitVec 32` | the reassociation elaborates and the kernel accepts the false certificate. `#standard_axioms` in `Axioms.lean` fails, naming `fakeSubAssoc`; that failure is pinned. With `fakeFloatAssoc`, the law step passes and the `Float` carrier is refused |
| N6 | a second theorem for the standard `+` | refused `[internal]`, naming `Entries.add` and `Ambiguous.add_again` |
| N7 | `cond`, `callsRotl`, `innerLet`, `pointFree`, an `opaque`, a call of an `opaque`, `x <<< 3` | each refused, naming the term (`ite …`, `rotl x 7`, the `have`, `secret x`, `HShiftLeft … Nat`) or the declaration |
| N8 | `shiftBy`; mask | `shiftByH_refused` uses the IR check's message; the mask is not inserted (`m1_masked_same`); `masked_refuted` stays |
| N9 | a statement outside the template; an entry forced into the extension without the attribute; redefinition | refused at registration and at use (`[internal]`, naming `comm`); a redefinition fails with "has already been declared" |
| N10 | `local instance` used by `+`; section variable `[inst : Add (BitVec 32)]` | the local instance is refused, naming `localSub`. `from addVar`, `from addVar (inst := SubAsAdd)` and `from @sum4 (BitVec 32) _` are refused, naming the instance argument. `from @addVar BitVec.instAdd` is accepted as a specialization |
| — | `local`/`scoped` registration | refused: "only a global registration is accepted" |

**Deviation (Observed: no build of the first run is recorded).** In the first run, `from addVar` was **accepted**. Elaborating the
specification filled the section instance with the global `BitVec.instAdd`, which is what N10
forbids. The rule "instance arguments are written positionally" was added after that run; it
adds 9 lines. The pre-registered content was not changed.

## 4. Registry versus typeclass discovery (`Typeclass.lean`, Extension)

Facts:

- With two instances of `Realizes (· + ·)`, discovery picks the higher priority, with no
  diagnostic (`overlap_silent`). A `local instance` attribute changes the program built in a
  section (`local_changes`: `.add (.var 1) (.var 0)`). The registry refuses both (N6, kinds).
- `#synth` does not find the standard instance for an operation written with
  `AddViaMethod`, a semireducible `def`. It does find `addStd` when the same operation uses an
  `instance` (instance-reducible) with the same value. So typeclass discovery identifies
  instances up to defeq at instance transparency.
- The registry refuses `AddViaMethod` until a theorem for it is registered.
- **The kernel does not enforce instance identity.** `addSame_by_std` proves the node of
  `addSame` with the standard `Entries.add`; the kernel accepts it because it checks up to
  definitional equality. That the hybrid names `AddViaMethod` is decided by the untrusted matcher
  (`Shape.match?`, 9 lines). What the kernel guarantees is the value: a mismatch that is not
  defeq, like `SubAsAdd`, could not pass.

## 5. Trusted code (4.4)

Lines are counted by hand in `Hybrid.lean`, unchanged since the first count. 4.4 leaves room
for reading, so the count is a range.

| Part | Lines | Counted |
| --- | --- | --- |
| Statement and resolution of the specification | `:218`–`:220`, `:253`, `:260`, `:261` (6) | always |
| Refusal messages that name a reference, and what they print | `:63`, `:162`, `:169`–`:170`, `:205`, `:227`–`:235`, `:92`, `:123` (16) | always |
| What the law-step refusal names (`split`, the operation compared) | `:196`–`:198`, `:200`, `:202` (5) | by interpretation |
| The witness named in an info message, which is not a refusal | `:206` (1) | by interpretation |
| Which entries a refusal names: the lookup, and the matcher that feeds N6's message at `:169`–`:170` | `:157`–`:160` (4), `:130`–`:138` (9) | by interpretation |
| The shape reader (it decides which theorem a node is matched to; `:92` already counted above) | `:89`–`:116` without `:92` (27) | by interpretation |

The baseline is 4 lines: `Reify.lean:136` and `:158`–`:160`. It names no reference. Its 12
`throwError` lines name terms and parameters; like the walker, they count zero under 4.4.

| Reading | Hybrid | Baseline |
| --- | --- | --- |
| Statement and resolution only | 6 | 4 |
| Narrowest reading of 4.4 (the first two rows) | 22 | 4 |
| As first counted (adds `:196`–`:202`, `:206`) | 28 | 4 |
| Broadest reading (every row) | 68 | 4 |

The first count put `:92` in two rows; the table above counts it once.

## 6. Verdicts

- **H-C: refuted under the rule of PHASE1.md 4.1.** That rule says that H-C fails if the
  trusted-code count exceeds the baseline. The count exceeds it under every reading of
  section 5: 22–68 against 4.
  - The statement and resolution lines alone are 6 against 4. So the refutation holds even if
    the refusal-naming code that AC4 requires is set aside, that is, against a baseline that
    would meet AC4.
  - **N10 also meets a refutation condition, in the first run.** That run accepted the N10
    control, and "a negative control of 4.5 is accepted" is a refutation condition of 4.1
    (Observed; no build of it is recorded).
  - The final run is a **modified version**, with the rule of section 3 added after the first
    run. In it, the other refutation conditions are not met (Fact): the certificate for the
    monoid model is kernel-checked; the witness is in its dependency closure; no control of 4.5
    is accepted; the Frontend statements are unchanged.
  - Instance identity is enforced by meta code (`Shape.match?`), not by the kernel (Fact,
    section 4).
- **The two refutation rules do not agree (Fact).** The public summary of the pre-registration,
  issue comment 7777685978, says that H-C fails if A or B meets
  the same criteria with less trusted code. PHASE1.md 4.1 says that H-C fails if the
  trusted-code count exceeds the baseline. Under the public rule the verdict is **unknown**,
  because A and B were not implemented. This record uses the rule of PHASE1.md and records
  both.
- **H-C2: supported within the template (Fact).** `addSame` (a defeq instance) and `addFn`
  (`BitVec.add` called directly) are refused before registration and accepted after one
  theorem each, with no edit elsewhere. `addSameH_same` and `addFnH_program` check the result.
  Judgement: this does not extend to an operation without an `Exp` constructor, nor to a `Nat`
  operand (`x <<< 3` is refused). Those need edits of `Exp` or of `shapeOf`, as in A.
- **H-A: not implemented; unknown.** Recorded Facts: `model_frontend` accepts `addSame`
  silently and refuses `addFn`. Adding `addFn` to A is one line in `binOps`, an edit of an
  existing module. Judgement: to name instances (N3, AC4), A would need code comparable to the
  16 refusal-naming lines of section 5.
- **H-B: not implemented; unknown.** Fact: `rfl` cannot prove M2. A direct walker would
  therefore need a proof step that uses the law (about 14 lines here) and the same
  instance-naming code. Judgement: B is not shown to meet the criteria with less trusted code.

## 6a. Acceptance criteria (4.3), one by one

- **AC1, no edit to existing modules: met (Fact).** `git diff` is empty; the new files are in
  this directory only.
- **AC2, kernel-checked with the standard axioms only: met (Fact).** 44 theorems are listed in
  `Axioms.lean` with their axioms pinned. There is no `native_decide` or `bv_decide`. The N5
  certificate fails the check, as the control requires.
- **AC3, one fixed template, pinned by `#guard_msgs` on `#check`: met (Fact).** All nine theorems
  generated without an axiom are pinned (section 2).
- **AC4, refusals name the declaration or instance and are classified by `Refusal.Kind`, and no
  declaration is left: met in part (Fact).** Every refusal of `hybrid_frontend` carries a
  `Refusal.Kind` and names its subject. N3 is checked to leave no declaration. These refusals
  carry **no** `Refusal.Kind`:
  - the `local`/`scoped` registration (`Hybrid.lean:123`, a plain `throwError`);
  - the redefinition (`Ambiguous.lean`, Lean's own "has already been declared");
  - N1 (`boundTwiceMessage`) and N8 (`Ir.Program.uncheckedMessage`), refused by the existing
    translation and IR check, as for `model_frontend`;
  - N5, caught by the axiom check, which is not a refusal of the frontend.

  That no declaration is left is checked for N3 only.
- **AC5, M1 and M2 through existing IR paths: met (Fact).** See `masked_rust`, `masked_wgsl`,
  `sum4_rust` and `sum4_wgsl`.
- **AC6, effort, footprint and cost for A, B and C: met for C only.** See sections 1 and 7 and
  the line table. A and B were not implemented.

## 7. Cost

All of this is Observed:

- **Build.** Module times are 0.3–1.1 s, except `Models` at 13 s. Most of that is
  `sum4_checked := rfl`, which evaluates `Ir.Program.checked`, as the existing `masked_accepted`
  does.
- **Certificate against `rfl`.** In a scratch probe, kernel type checking took 291 ms against
  215 ms (50 `let`s) and 2.88 s against 2.05 s (200 `let`s), about 1.4 times as long.
- **Dependencies.** Lean core and evidentc only; no Qq; no new dependency.

## 8. Not established, and decisions needed

**Not established:**

- M3.
- Implementations of A and B.
- A kernel failure inside `hybrid_frontend` that exercises the `setEnv` rollback: no control
  reaches it.
- Whether a semireducible instance could ever pass `Shape.match?` through `consumeMData` or
  instantiation differences.
- Stability of declaration names across toolchains.
- Proof size.
- Any statement about another carrier or a target.
- The certificate-cost probe and the 50/200 `let` identity are not recorded by this package.

**Deviations:**

- The axiom inventory lives in this package (`Axioms.lean`), following 4.3 AC2 and the rule in
  4 that nothing under `tests/` is edited, rather than in `tests/library/axioms/`.
- The N10 rule (section 3): the final run is a modified version.
- N5 pre-registered a law axiom on `Float`. With `fakeFloatAssoc`, the `Float` carrier is
  refused after the law step, so no theorem reaches the axiom check. The axiom check caught
  `fakeSubAssoc` (subtraction on `BitVec 32`) instead.

**Decisions needed:**

1. Which refutation rule governs, PHASE1.md 4.1 or the public comment. Under 4.1, H-C is
   refuted under every reading of 4.4. Under the public rule, the verdict stays unknown until A
   and B are implemented.
2. Whether instance identity must be kernel-checkable. If it must, a syntactic re-check of the
   certificate's inferred type would itself be meta code.
3. Whether a named argument `(inst := …)` should count as a written instance.
4. Whether M3, A or B should be implemented, or the research stopped here.
