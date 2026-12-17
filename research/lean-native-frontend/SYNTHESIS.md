# A Lean-native semantic frontend: synthesis of phases 1–4b (draft)

Research for issue [#689](https://github.com/kamiazya/takakazu/issues/689). This file integrates
the records of this branch and lists what remains before an architecture decision. It is a draft
research record on the branch of the draft pull request #692. It **adopts no architecture**, does
not propose merging #692, and proposes no public API change as decided. Every option below is
input for an independent review and a maintainer decision.

Nothing here is new evidence. Each claim cites the record it comes from. Markers follow the
records: **Proved** (a kernel-checked theorem, axioms pinned), **Pinned** (a `#guard_msgs`,
`decide`, `rfl` or `run_meta` check on finitely many cases, fails the build if it changes),
**Measured** (a recorded, re-runnable run), **Observed** (a run that nothing records),
**Judgement** (a reading). The older records use "Fact" for both Proved and Pinned.

Labels used below:

- **A** extends a copy of the deep embedding `Exp`. **B** walks elaborated `Lean.Expr` directly to
  `Ir.Program`. **C** is the phase-2 hybrid: semantic references plus a registry of theorems.
  **C′** is C with phase 3's checks on instance arguments.
- **N1–N10** are negative controls (`PHASE1.md` 4.5). **AC1–AC6** are acceptance criteria (4.3).
  **K1–K10** are comparison criteria, **F1–F6** injected faults and **P1–P6** named/positional
  instance controls (`PHASE3.md` 3, 4.2). **Q1–Q12** are the M3 questions of phases 4 and 4b.

Pins: branch `research/lean-native-frontend` at `0d7a8e7`; Lean `v4.36.0`, x86_64 Linux;
rustc 1.97.0 for the Rust runs. `main` has moved on since (`da3c634`); in particular #709 is
on `main`. `main` (including #709) was merged into this branch after this file was written; no
record here was re-run on that merge. No claim here covers another toolchain.

## 1. What each phase established, and what it did not

### Phase 1 — inventory and pre-registration (`PHASE1.md`, commit `9420fbb`; comment 7777685978)

| Claim | Evidence | Kind |
| --- | --- | --- |
| Today's reifier matches head constants and ignores the instance argument, type arguments and universe levels; laws and contracts have no place in `Exp`, `Model` or `Ir.Program` | `PHASE1.md` 1.1–1.2, from `Reify.lean`/`Term.lean` at `07df11b` | read from source |
| The trusted part of the reifier is the statement template and the resolution of `f` (4 lines), not the walker, because `denote_eq` is checked by the kernel | `PHASE1.md` 1.3 | Judgement |
| A non-standard `Add (BitVec 32)` instance gives a kernel error and leaves the model behind; a defeq instance is accepted (instances are identified up to defeq) | Appendix A | Observed (later Pinned, phase 2 N3; fixed on `main` by #702) |
| `Std.Associative` witnesses exist for `BitVec` and `Int` addition and not for `Float` | Appendix A | Observed |

Not established: anything about the hybrid (C); certificate cost; stability of declaration names
across toolchains (`PHASE1.md` section 5).

Note: the public summary (7777685978) stated a different refutation rule from `PHASE1.md` 4.1.
It was corrected in 7778792641, and decision D1 (`PHASE3.md` section 1) keeps both on record.

### Phase 2 — bounded prototype of the hybrid C (`PHASE2.md`, `Hybrid.lean`, `9420fbb`; comment 7778792641)

| Claim | Evidence | Kind |
| --- | --- | --- |
| M1: C gives the same `Model` as `model_frontend` on `sub2`, `masked`, `shiftBy`, `shadow` | `m1_*_same` by `rfl` | Pinned |
| M2: `@sum4 (BitVec 32) BitVec.instAdd` is reassociated only through `BitVec.instAssociativeHAdd`, which is a constant of the certificate; lowers through `Model.toRust_eval`/`toWgsl_eval` | `sum4_rust`, `sum4_wgsl`, `run_meta` | Proved / Pinned |
| N1–N4, N6–N10 refused with named diagnostics; N5 (law from an axiom) passes the kernel and is caught only by the axiom check | `Models.lean`, `Ambiguous.lean`, `AxiomLaw.lean`, `Axioms.lean` | Pinned |
| The kernel does not enforce instance identity: a standard theorem also proves a defeq instance (`addSame_by_std`) | `PHASE2.md` section 4 | Proved |
| Typeclass discovery picks overlapping realizations silently and a local instance changes the program; the registry refuses both | `overlap_silent`, `local_changes` | Pinned |
| H-C2: one registered theorem turns a refused operation into an accepted one, within the template | `Extension.lean` | Pinned |
| **H-C refuted** under `PHASE1.md` 4.1 (trusted lines 6–68 against 4); the first run also accepted N10 | `PHASE2.md` sections 5–6; D1 | verdict |

Not established: A and B; M3; rollback inside `hybrid_frontend`; N5 as pre-registered (a `Float`
law); proof size; name stability. C keeps `Elab.async` at its default; RESULTS-B deviation 1
shows that this exports a rejected theorem as an axiom when the kernel error is pinned
(`phase3/C-addOdd-axiom.lean`, Measured against the phase-2 package).

### Phase 3 — decisions, A and B against C, C′, M3 (`PHASE3.md` `201805a`; comments 7785550888, 7787582157, 7788088376)

Decisions D1–D7 (`PHASE3.md` section 1): H-C stays refuted; line counts are auxiliary; instance
identity need not be a kernel guarantee, but the correspondence and every applied law must be;
provenance is meta-level and never reported as kernel-checked; named and positional arguments are
treated alike wherever they mean the same thing; #692 is not merged. The layers L1
(syntax/declaration), L2 (defeq), L3 (proven equivalence), L4 (provenance) and L5 (realization
semantics) are fixed in `PHASE3.md` section 2.

| Hypothesis | Result | Evidence |
| --- | --- | --- |
| H3-1: faults F1–F4 never give a wrong accepted result | holds for A and B; F5 (weakened template) and F6 (wrong source resolved) pass the kernel and are caught only by pinned tests; F6 gives programs wrong at L3 | `RESULTS-A.md` section 3, `RESULTS-B.md` K2; fault runs Observed, re-runnable (`run-A.sh`, `run-B.sh`) |
| H3-2: C needs fewer edits than A for K6 (`select`, `UInt32 +`) | refuted: A +30/−11 in 3 files, C +56/−31 in 4; the C count is one implementation, not a lower bound | `A-K6.diff`, `C-K6.diff` |
| H3-3: B cannot reach M2 with one template | refuted: B proves M2 with one template; the witness is in the proof | `B/Models.lean:80`, `:86`, `:125` |
| H3-4: C's trusted roles include none that A or B avoid | not refuted: all three have a component in each role (template, resolution, node choice, instance identification) | K1 tables |
| H3-5: provenance separates P1–P2 from P3–P6 without a surface-syntax rule | not refuted on P1–P6 for C′, with a deviation: every version that resisted the review probes needed a form gate | `RESULTS-CPRIME.md` section 6 |
| H3-6: R2 (one word) and R3 (two words) agree with `sum4` on `Int` assuming only their domain | holds | `r2_agrees`, `r3_agrees`, `r2Program_agrees` (Proved) |

Findings beyond the verdicts:

- Three successive rules for "the instance was written" were bypassed in review: the info tree
  (A: t1, t2, t7 accepted, Pinned), the metavariable at the argument's position (B and C′ v1:
  `haveI`/`letI` and class-typed defaults; for B only `haveI`/`letI` and `addOpt` were tried,
  not `addAuto`, Observed; Measured for C′ v1 with
  `CPrime-bypass.lean`), and a gate read before macro expansion (C′ v2: g8, g9). C′ v3 refuses all
  eight known bypasses. Completeness is **not** established; `elab_rules` is untested;
  over-refusals remain (tacN, tacP, optW, Pinned).
- `Elab.async` breaks a `try … setEnv` rollback (RESULTS-B deviation 1). A, B and C′ add
  declarations with it off; `main` fixed `model_frontend` the same way (#702) and gave the
  generated declarations source ranges so the axiom inventory sees them (#709).
- Both A and B need one statement template per carrier (`UInt32` is a second), a deviation from
  AC3's "one fixed template".

Not established in phase 3: fault injection and K1–K10 for C′; rollback after a kernel **type**
error in C′ (mutation M-c, `Elab.async` on, is not caught by any test); N5 as pre-registered;
coercions, `outParam`s, default instances with a closed standard specification; toolchains other
than `v4.36.0`. `phase3/RESULTS-M3.md` was written once (`aae4ef1`) and never updated. Its lines
40 and 42 cite findings "Observed in review", yet its deviation 4 still says "no independent review
yet". The only record that M3 was reviewed is comment 7788088376.

### Phase 4 — M3 to a Rust run (`PHASE4-M3.md` `0993dbc`, `phase4/RESULTS-M3.md` `6078cf6`; comment 7791115687)

| Claim | Kind |
| --- | --- |
| Q1–Q3: edge vectors of `Dom 32`/`Dom 64` behave as stated; `Dom 32` is strictly stronger than "inputs and result fit" (`dom32_stricter`) | Pinned / Proved |
| Q4: a classical `select` gives one word for `Dom 32`, two words for `Dom 64`, refusal for unbounded intermediates | Proved, for a tag only |
| Q5: R3 lowers to an existing `Ir.ArrayProgram` (carry by `select .lt`) that passes `checked` and agrees on `Dom 64` (`r3Program_agrees`) | Proved |
| Q6: the printed Rust of both programs, compiled by rustc at opt-level 0 and 3 with overflow checks on, agrees with the IR's `eval` on 114 vectors | Measured |
| Q7: inputs in 30 bits give `Dom 32`, in 62 bits `Dom 64`; 31 bits do not | Proved; general `n` Remaining |

Not established: a link from the tag to a program; the refusal in the IR or the Rust; WGSL.

### Phase 4b — one claim from bounds to the Rust AST (`PHASE4b-M3.md` `4cf1bb1`, `phase4/RESULTS-M3b.md` `0d7a8e7`; comment 7791237425)

| Claim | Kind |
| --- | --- |
| Q8: `choose` reads four input widths and returns `r2Program`, `r3Program` or `refuse`; it depends on no axiom | Pinned |
| Q9: each program outcome agrees with `sum4` on every input within the bounds | Proved |
| Q10: the same through `Ir.Program.toRust?_eval`/`toRust?_ok_iff` and their `ArrayProgram` versions, to the Rust AST, with no extra hypothesis | Proved |
| Q11: `choose` refuses iff the widest input exceeds 62 bits; refusal is a constructor | Proved |
| Q12: the chosen Rust is byte-identical to phase 4's and passes 114/114 | Measured |

Not established: printed text → rustc (measured only); a refusal in the generated Rust; that
`choose` agrees with `select`; edges of the bounds 30 and 62 in the Rust run. The stop line
(250 lines) was crossed at 255 (deviation 1).

### Against the completion criteria of #689

Not attempted on this branch: exact rational arithmetic; a Mathlib real-valued model with a bounded
approximate realization; an approximate or refinement relation in a registry entry (only exact
entries were registered); unjustified floating-point reassociation beyond N4 and N5's `Float` arm.
Done in part: overflow/precision mismatch (M3 domains only), stale entries (N9 substituted).

## 2. The six evaluation points

Each point lists the evidence, the gaps, the options and one next experiment with a falsifiable
prediction. "B", "C′", "C" name the phase-3 components, not designs.

### a. How far to use `Lean.Expr` directly

- **Evidence.** B walks elaborated `Expr` to `Ir.Program` with one template per carrier and
  proves M1 by `rfl`, M2 with one law step, and a conditional via a bridge lemma (`selectLt_eq`)
  carried by congruence (`RESULTS-B.md` section 1). Accepted forms in all three prototypes:
  `BitVec 32` (and `UInt32` in A and B) parameters, top-level `let`s, closed literals, a fixed
  operation table matched at L1, unsigned `<` conditionals (A, B), and a specialization `@f args`
  with instances given. Refused: other carriers, inner `let`, `fun`, calls on variables, opaque or
  `partial` definitions, universe-polymorphic heads, local instances, `x <<< 3` by a `Nat`.
- **Gaps.** No accepted form beyond `BitVec 32`/`UInt32`; nothing on `Int`, structures, recursion or
  arrays; `mdata`, `outParam` and coercions are untested; the walker is `partial`; only `v4.36.0`.
- **Options.** (1) Keep `Expr` only up to a fixed list of elaborated forms and convert at once to an
  existing IR (B); (2) keep a reference to the declaration until a registry boundary (C); (3)
  convert to a deep embedding first (A).
- **Next experiment.** Write the accepted/refused form list as data (one row per elaborated form,
  with the refusal kind) and run B's walker against it with the existing negative controls plus
  `mdata`-wrapped, `outParam` and coercion inputs. *Prediction:* every input outside the list is
  refused with a named `Refusal.Kind` and leaves nothing; *falsified* by any input outside the list
  that is accepted, or any refusal without a kind.

### b. Instance explicitness (provenance) versus semantic identity (correctness)

- **Evidence.** The value is kernel-checked at L3 in every approach; F2 (instance check removed)
  never produced a wrong accepted result (Observed, fault runs). Which instance a node names is
  L1, decided by meta code (`Shape.match?`, `Op.match?`). "Written" is L4 and every rule for it was
  bypassed at least once (section 1). P1, P2 and P3 elaborate to the same term (Pinned,
  `CPrimeModels.lean:38`). D2 says defeq instances are not, for that reason alone, the same
  realization requirement.
- **Gaps.** No experiment has separated the two questions: all provenance rules were tested
  together with the L1 matcher. Whether the provenance rule protects anything that L1 plus the
  kernel does not is not measured.
- **Options.** (1) Correctness only: accept any instance that the L1 matcher maps to a registered
  realization, whether written or synthesized; record provenance as information. (2) Provenance as a
  separate, opt-in policy layer (strict mode refuses unwritten instances, C′ v3 rule), never part
  of the correctness claim. (3) Keep C′ v3 as a precondition (today's research state).
- **Next experiment.** Run all P, t, g, hv/lv, opt/auto, mac and def controls with C′'s L4 rule and
  gate disabled and C's L1 matcher kept. *Prediction:* no accepted program is wrong at L3, and every
  input that changes from refused to accepted has an instance that L1 identifies as the registered
  standard one; *falsified* by an accepted input whose resolved instance is non-standard or
  local, or any L3-wrong program. This tells the maintainer what the provenance rule buys.
- **Conflict to note.** Option (1) widens the accepted inputs. It conflicts with N10 and with P3,
  whose expected result is fixed as "refused" (`PHASE3.md`:127, "never map an unwritten instance to
  the global standard one"), and with the maintainer's "do not silently widen accepted inputs"
  (7790630224). The experiment above only measures; adopting option (1) would need an explicit
  decision that changes N10 and P3, recorded as such.

### c. Selecting a computational realization from a requirement

- **Evidence.** M3: a requirement as four input widths; `choose` returns one word, two words or
  refusal, axiom-free, with one agreement theorem per outcome down to the Rust AST (Q8–Q11). The
  key is the requirement (L5), not the instance (`Int.instAdd` is the same for R2 and R3).
- **Gaps.** One model and one operation; the width lemmas are proved for 30 and 62 only (general
  `n` Remaining); the choice reads the widest input, so it is conservative (deviation 2) and
  refuses some inputs that would fit; no link to the classical `select`. A native `u64`
  realization (#699) was not tried. `u64` is not an IR type, but the pair form and its `u64`
  lowering already exist on both `0d7a8e7` and `main`: `Evidentc/Ir/U64.lean` (`Pair.add` carries
  with `select .lt`, the same shape as R3) and `Evidentc/Ir/U64Native.lean` (`toNative?` prints a
  pair `ArrayProgram` as `u64` Rust, proved by `toNative?_eval`). Whether `r3Program` has the
  shape of `Pair.add` and passes `toNative?` is **not verified**.
- **Options.** (1) A per-model `choose` written by hand with its theorems (today's M3); (2) a table of
  candidate realizations, each with a decidable requirement and a `Meets` theorem, and one generic
  chooser proved once ("first entry whose requirement holds"); (3) a registry by attribute, as C's
  law registry, keyed by model and requirement shape.
- **Next experiment.** Option 2 on two models: `sum4` and one different model (for example the
  reassociated `sum4` of M2 at `Int`, or a dot product of two short vectors), with the general-`n`
  width lemma. *Prediction:* the generic chooser and its soundness theorem are written once, and
  per-model work is only the realizations, their agreement theorems and one width lemma;
  *falsified* if the second model needs a change to the chooser or its theorem.

### d. The generated Rust's input contract and refusal conditions

What **is** covered for the M3 programs (`Chain.lean`): for bounds `w` with `choose w` a program,
and Int inputs that satisfy `w.Holds`, the Rust **AST** evaluated on the encoded words
(`enc32`, or `W2.ofInt` split into `hi, lo`) reads back as `sum4` (Proved). The Rust AST equals the
IR on **every** argument list (`toRust?_eval`). The printed text, compiled by rustc 1.97.0 at
opt-level 0 and 3 with overflow checks on, matches the IR's `eval` on 114 vectors (Measured). The
runs compare Rust with the IR's `eval`, not with `sum4`. Outside the domain the expected value is
the wrapped word. Agreement with `sum4` on the inside vectors comes from separate `#guard`s
(`M3/Boundary.lean:100`–`104`) and from the theorems.

What is **not** covered:

- The printed function takes any `u32` arguments and does not check the bounds. Outside them it
  returns the wrapped word, with no refusal and no panic (`wrapping_add`). Refusal exists only at
  choice time, in Lean (RESULTS-M3b, chain table).
- Encoding the Int inputs and reading back the result (`enc32`/`toInt`, `W2.ofInt`/`W2.val`) are
  obligations of the caller; no generated code does them.
- No theorem links the printer to the AST semantics; only x86_64, edition 2021, opt-level 0 and 3.
- WGSL was not run for M3. For the `BitVec 32` frontend models (M1, M2), the generated function is
  exact on every input (no contract beyond arity, which the Rust signature fixes); their only
  refusals are compile-time (`Ir.Program.checked`, frontend refusals).

Options. (1) State the contract in the generated documentation and evidence record only. (2) Emit a
checked entry point that computes a validity word in the IR (e.g. an extra `ArrayProgram` result)
and a Rust wrapper that returns `Option`. (3) Make the contract a type: a constructor for an
input type that checks the range (#302's territory).

Next experiment. Option 2 on `r2Program` with bounds 30. On `main`, `CmpOp` has only `eq` and
unsigned `lt`, and `shr` is logical (`Evidentc/Ir.lean:162`–`211`). A signed range check needs
neither a signed comparison nor an arithmetic shift: it can offset and then compare unsigned (for
30 bits, `lt (add x 2^29) 2^30`). *Prediction:* one validity word per input, built from `add`, `lt`
and `select`, and a theorem, proved with no IR change, that the flag is `1` iff the `toInt` of each
input word fits its width. An `Int` input that does not fit in 32 bits is already wrapped by
`enc32` before any check, so that part of the contract stays with the caller.
*Falsified* if the theorem needs a hypothesis beyond the bounds, or the extended program fails
`ArrayProgram.checked`. That failure would be recorded as the first obstacle, with no construct
added.

### e. Reuse of existing IR and proofs

- **Reused without change (Proved through them):** `Model.toProgram_eval`, `Model.toRust_eval`,
  `Model.toWgsl_eval` (C, A's copy), `Ir.Program.checked`, `Ir.Program.toRust?_eval`/`_ok_iff` and
  the `ArrayProgram` versions (B, M3), `boundTwiceMessage`, `Refusal.Kind`, and Lean core lemmas
  (`BitVec.toInt_ofInt`, `ofInt_add`, `ult_iff_lt`, `let_congr`, `Std.Associative`). No IR
  definition was edited by any phase.
- **Duplicated:** A copies `Exp`, `Body`, `Model`, the denotation and five theorems (required by the
  pre-registration); B and C′ copy C's law step, `refuse`, `showRef` and the axiom command. M3's
  `W2` (value, encoding, addition with a carry by `ult`) re-derives the pair form that
  `Evidentc/Ir/U64.lean` already has (`Pair`, `Pair.add`); M3 did not use it.
- **Gaps.** B targets `Ir.Program` directly, so it does not use the generic `Model` theorems: each
  model's correspondence is a per-model `rfl` or congruence proof. C reuses `Model` but needs an
  edit of `Term.lean` for `select`. No frontend reaches `ArrayProgram` (M3 built its programs by
  hand). The `Realization`/`Preserves₂` notions were related to M3 only in prose (Judgement,
  `phase3/RESULTS-M3.md` section 5).
- **Options.** Frontend output = existing `Frontend.Model` (generic theorems, needs `Term.lean`
  growth per operation); = `Ir.Program`/`ArrayProgram` directly (no new term language, per-model
  proofs); or both, by fragment.
- **Next experiment.** Make B's walker emit `Frontend.Model` for the M1 fragment and compare with
  its `Ir.Program` output. *Prediction:* identical `Ir.Program`s by `rfl` (as `m1_*_same`), and the
  per-model proof becomes `rfl` against `denote` with no congruence code; *falsified* if any M1
  model differs or needs per-model proof code beyond the template.

### f. Responsibility boundaries for Evidentc generating its own Rust

Judgement, from the Evident/Evidentc boundary described in the body of #604 (summarized as a table
in `.agents/skills/organizing-evident-modules/resources/boundary.md`) and the records:

| Belongs in | What, as seen in this research |
| --- | --- |
| Evident | the model (`sum4` on `Int`), laws (here from Lean core: `Std.Associative`), domains and requirements as plain propositions (`Fits`, `Dom`, `Bounds.Holds`), failure semantics (`none` outside the domain), generic representation relations |
| Evidentc, Lean-native part | elaboration, the `Expr` walker, the form/instance checks, the law registry, statement templates, certificate construction, `addDecl` and rollback, axiom audit |
| Evidentc, data part | closed IR values, `checked`, lowering, the printer, representation selection over closed requirement data (`choose` is computable and axiom-free) |
| Generated code | the realized function on words only; no `Expr`, registry or proof; contract and evidence travel in a record next to it |

The Lean-native part needs the elaborator and kernel and so stays in Lean. Only the data part is
a candidate for being generated as Rust, because its inputs are closed inductive data. Not
established: whether `choose`-style selection or the IR checks are actually emitted as Rust by the
existing generator; no experiment ran Evidentc's own code through it.

Next step: a **design check**, not a falsifiable experiment. Write `choose` with `BitVec 32` widths
(the fragment's only parameter type), so that each comparison is an unsigned `lt` and each outcome
is a result word (1, 2 or 3). Then run it through today's `model_frontend` and the checked Rust
lowering. This would give the first concrete answer to "can a selection step of Evidentc be emitted
as Rust by Evidentc", and would list the gaps by name: results that are programs rather than words,
and the conditional, which `model_frontend` refuses today. The check does not decide the boundary
of the table above; it tests one row.

## 3. Remaining blockers before an adoption decision (by dependency)

1. **Separate correctness from provenance (point b).** Done when the experiment of 2b is recorded
   and the maintainer decides whether provenance is a correctness precondition, an opt-in policy
   or information only.
2. **Close the open controls.** `elab_rules` on the head; rollback after a kernel **type** error with
   async on (C′ mutation M-c); N5 with a `Float` law reaching the axiom check; the over-refusals;
   #704 (editor, real heartbeat limit, upstream report decision). Done when each is pinned as
   refused/accepted or recorded as untestable with a reason, and fault injection F1–F6 is run on
   the candidate combination (never run on C′).
3. **Choose the frontend's output boundary (point e).** Done when 2e is recorded and the generated
   declarations of the candidate are listed by the library axiom inventory (as #709 does for
   `model_frontend`), not by a hand-written list.
4. **Form list for `Expr` (point a).** Depends on 1 and 3. Done when the accepted/refused form list
   exists as data with one control per row.
5. **Requirement language and generic selection (point c).** Independent of 1–4. Done when the
   generic chooser serves two models and the general width lemma is proved or recorded as remaining.
6. **Generated Rust contract (point d).** Depends on 5. Done when the contract is stated per output
   and either a checked entry point is proved or the first IR obstacle is recorded.
7. **Toolchain and cost.** Done when the candidate is rebuilt on the next toolchain the repository
   moves to (name and instance stability, the metavariable record, `Elab.async`), and certificate
   time and size are measured on a large model in a recorded run (the 50/200-`let` numbers are
   Observed only).
8. **Amend the records.** Done when `phase3/RESULTS-M3.md` deviation 4 records the review that
   comment 7788088376 reports, and `RESULTS-B.md` records B's acceptance of the `haveI`/`letI` and
   `addOpt` bypasses, as new dated notes, not rewrites.
9. **One cross-approach review.** Done when an independent reviewer checks this synthesis against the
   records and the maintainer has the remaining open questions (section 6) answered.

## 4. A staged migration path (proposal only)

Each stage keeps `main` building, keeps `model_frontend`'s accepted models and statements, the
public contract and the axiom set (`propext`, `Classical.choice`, `Quot.sound`) unchanged, and is a
separate, independently reviewed pull request. Stages 0–2 need no architecture decision; stages
3 onwards do.

| Stage | Change | Keeps | Review needs |
| --- | --- | --- | --- |
| 0 (done) | Rollback with `Elab.async` off (#702); source ranges for generated declarations (#709) | all | done |
| 1 (not done; #703 open) | #703: refuse a non-standard instance before the kernel, by an L1 comparison with an elaborated reference (B's `Op.match?` shape), refusing only | accepted set, statements, shards | that it only refuses more; P1/P2 still accepted with the same model; no provenance rule adopted |
| 2 (not done; #704 open) | #704: tests for heartbeat failure and the editor; upstream reproduction decided | all | that the reproduction does not depend on this repository |
| 3 | A second command next to `model_frontend` for the agreed form list, emitting the agreed output (stage after blocker 3), with M1 identity pinned by `rfl` | `model_frontend` unchanged | fault injection F1–F6, all N/P controls, axiom inventory, build cost under the memory bound |
| 4 | Law-dependent rewrites as a checked pass on the IR or `Model` (#567, composing by #376's `Checked`), using the law registry | exactness of `spec = id` passes | that L5 conditions (failure, precision) block a rewrite; N4/N5 |
| 5 | Requirements in Evident, selection in Evidentc (#302, #180), generic chooser | existing generated outputs | per-outcome theorems to the Rust AST; contract per output |
| 6 | Checked entry points or documented contracts for generated Rust | existing function signatures | the measured run per target; no claim of printer correctness |
| 7 | Retire or keep `model_frontend` | — | maintainer decision only after 3–6 |

## 5. The maintainer direction of 2026-12-17 (comment 7790630224)

| Direction | Status in this branch |
| --- | --- |
| Treat B + C′ + C's registry as a candidate, not a decision; keep negative results; pre-register the next comparison | addressed in part: nothing adopted, negative results kept; the next comparison (section 2) is proposed, not yet pre-registered |
| Reconsider whether syntactic explicitness is necessary; separate provenance policy from correctness | remaining: experiment 2b proposed, not run |
| Do not silently widen accepted inputs | kept so far; option (1) of 2b would widen them (see 2b) |
| Investigate `elab_rules`, `haveI`/`letI`, defaults, over-refusal, rollback, N5; do not claim completeness | `haveI`/`letI`, defaults and over-refusal are pinned in C′ v3; `elab_rules`, rollback after a kernel type error, and N5 on `Float` remain (blocker 2); completeness is not claimed |
| Prioritize M3 with #302/#180/#567; two-word lowering through the checked IR and reference evaluation before claiming backend equivalence | addressed for `sum4`: phases 4 and 4b; generalization remains (2c) |
| Native `u64` versus paired `u32` (#699); an instruction-count ratio is not a speed ratio | remaining: not tried (2c, question 5); no speed claim is made here |
| #701: failed commands leave nothing; audit generated declarations without source ranges; upstream reproducer for async/`#guard_msgs` | addressed on `main` by #702 and #709; heartbeat, editor and the upstream decision remain in #704 |
| Execution oracle for ir-fuzz (#627/#697, now #706) | out of scope for this branch |
| External-asset re-evaluation of Lean core/Std/Mathlib | out of scope here (delegated elsewhere); this branch only records the per-phase "checks before implementing" |

## 6. Open questions for the maintainer

1. Is "the instance was written" a correctness precondition, an opt-in policy, or information only
   (point b)? The answer decides whether C′'s gate is needed at all.
2. Should the frontend emit `Frontend.Model` (generic theorems, a growing term language) or the IR
   directly (per-model proofs), or both by fragment?
3. Is one template per carrier acceptable, given that AC3 asked for one fixed template?
4. Should the generated Rust carry its input contract as code (a checked entry point), as type, or
   only in the evidence record? Is "wrapped result outside the bounds" acceptable for an unchecked
   entry point?
5. Is the existing `Evidentc/Ir/U64Native.lean` (`toNative?`, proved by `toNative?_eval`) enough
   for a native-`u64` realization of R3 (#699)? That `r3Program` has the pair shape it accepts is
   not verified.
6. Which completion criteria of #689 not attempted (rationals, a real-valued approximate model) are
   still required before a decision, and which move to #302/#180/#567?
7. Should the upstream report on `Elab.async` and rejected theorems (#704) be made before any
   frontend change that relies on `Elab.async` off?

## Ambiguities in the records

- `phase3/RESULTS-M3.md` was written once (`aae4ef1`) and never updated: its lines 40 and 42 cite
  "Observed in review", but deviation 4 still says no review. The only record of the review is
  comment 7788088376 (blocker 8).
- A's size: comments 7787582157 and 7788088376 say 574 lines. That value is wrong and has no source.
  `RESULTS-A.md` gives 591 code lines (56 + 131 + 171 + 189 + 19 + 25, deviation 1), and the
  reviewer recounted 591.
- Job counts differ between records (68, 74, 80, 84, 86, 90, 98, 104) because modules were added over
  time; they are not reproductions of one build.
- B's acceptance of `haveI`/`letI` and `addOpt` is Observed only (`RESULTS-CPRIME.md` section 3a);
  `RESULTS-B.md` was not changed to record it.
- The phase-2 package still exports `addOddModel.denote_eq` as an axiom when built at its pin
  (RESULTS-B deviation 1); after `daccf6e` the branch's pin expects no message, and whether the
  current branch build still exports that axiom was not re-checked here.
