# Security model

This page describes what takakazu trusts, what it checks, and where each kind of input crosses a trust boundary. It is a description, not a decision record: decisions stay on the issues they were made on, and this page links to them. To report a security problem, follow [SECURITY.md](../SECURITY.md).

takakazu compiles mathematical models written in Lean into Rust and WGSL (WESL). The library Evident (`std/`) holds the models, the assurance model and their proofs; the compiler Evidentc (`Evidentc/`) lowers checked programs to target syntax trees and prints them.

## What is trusted

| Trusted | Why |
| --- | --- |
| Lean source whose execution a developer has approved | Loading Lean source runs code: elaboration executes macros, `#eval`, `initialize`, `run_cmd` and other metaprograms, and Evidentc's frontend reads definitions with metaprograms (`MetaM`). There is no step at which a Lean source is read without being run. |
| Dependencies and the build environment | Lake and Cargo dependencies, the Lean toolchain (`lean-toolchain`), rustc, naga-cli, Mesa lavapipe, the CI runner image and GitHub Actions run with the same authority as the source. They are inside the trust boundary, not checked by it. |
| `main`, and the specific commit of a pull request that was explicitly approved | Approval is given to a commit. It does not carry over to commits pushed after it; each new commit needs its own approval. This is a policy for maintainers and reviewers: CI itself runs on every push to a pull request branch without an approval step. |

Approving code to run and granting write access are separate. In CI, running a commit gives that code no right to write to the repository: workflows run with `contents: read`, and code of a pull request runs without a write token (see [Build environment](#build-environment)). On a developer's machine, approving code to run does not separate these rights: elaborating Lean runs with the user's own credentials (for example git or `gh`). Build approved code there, and build anything else only in an environment that holds no such credentials.

### Out of scope

Compiling or elaborating an arbitrary, possibly malicious Lean project in a sandbox is not supported. Do not build Lean source you have not reviewed, from this repository or elsewhere, on a machine or in a CI job that holds secrets or write access. Separately, the compiler compiles only models written in the modelling language, not arbitrary Lean programs ([README](../README.md#non-goals)).

The project does not accept external pull requests ([CONTRIBUTING.md](../CONTRIBUTING.md)). For changes to `experiments/`, the [experiment acceptance policy](experiment-acceptance-policy.md) defines the trusted side and the untrusted run in the same terms as this page; that policy is report-only ([Experiment pull requests can pass their own checks, so CI alone cannot yet establish safe merge eligibility](https://github.com/kamiazya/takakazu/issues/325)).

## Trust boundaries of inputs

Trusted code can still read untrusted data. Code being trusted does not make the values it reads from files, command lines or JSON trustworthy, and those values are checked where they enter.

| Input | Who supplies it | Where it is checked | What is not checked | Responsible layer |
| --- | --- | --- | --- | --- |
| External data read by a generator (files, arguments, JSON) | Whoever produced the file; read by trusted generator code | At the boundary, by the code that reads it: `Evidentc/Report.lean` rejects claims with unknown values or missing fields | Values that a generator passes on without converting them to a checked form | The generator that reads it |
| Identifiers: parameter, declared, state and function names | The model author, or a generator | `Target.validName` in every checked program and entry point (below) | Names given to the unchecked printers | Code generation (Evidentc) |
| Module, crate, package and output file names | The generator (`Main.lean` of a test or experiment) and `Cargo.toml` | Not by Evidentc, which writes no files | Paths built from names by a generator | The generator |
| Configuration: `ci.json`, `lakefile.toml`, `lake-manifest.json` | Maintainers | `scripts/experiments-matrix.py` rejects unknown keys, wrong types, tools outside its list and arguments outside `^--[a-z0-9][a-z0-9-]*$`; the placement collector reports a manifest that disagrees with `lakefile.toml` | The content of git dependencies, which the manifest pins only by revision | Build environment |
| Metadata: claims, statuses, assumption names, scopes, inventories | Generators, which write manifests by hand in Lean | `Evidentc/Claim.lean`, `Evidentc/Report.lean`, the placement collector, the checkers of `Evident.Verification.Assurance` | See [Known limitations](#known-limitations-of-metadata-and-evidence) | Assurance model (Evident) and generators |
| Evidence: proofs, test records, CI results | Lean's kernel, check scripts, CI | Axioms of every library theorem recorded in `tests/library/axioms/`; tested claims verified against observed records (`scripts/tested-claims.py`); a proven claim whose evidence string contains `Lean.ofReduceBool`, `sorryAx`, `Lean.trustCompiler` or the word axiom reads as unknown to the collector (a string match, not an analysis of the proof) | A theorem named as evidence is matched by name, not by its statement | Assurance model and CI |
| Run-time inputs of generated code | The downstream program that calls it | By proof, for checked programs, over the IR semantics (below) | Buffer lengths and resources provided by the host; behaviour on targets never run | Generated code and its caller |

How each layer is checked is in the [Trust boundaries](placement-policy.md#trust-boundaries) section of the placement policy for the collector's inputs, and in the sections below for the build, code generation and generated code.

## Responsibilities

| Layer | Proven | Tested | Trusted (assumed) |
| --- | --- | --- | --- |
| Build environment | — | Daily comparison of the Lean and Mathlib pins with upstream | Toolchains, dependencies, runner image, GitHub Actions |
| Code generation | Lowering from checked IR to the target AST preserves values; that the identifier rule equals the conjunction of its parts (`validName_eq`) | The identifier rule against the lexers of rustc and naga (`scripts/identifier-check.py`); fuzzed checked programs through rustc and naga; printer round trip on the reference consumer | The printers print the AST faithfully; the AST semantics agrees with the real compilers |
| Generated code at run time | No division by zero and no shift of 32 or more in a checked program, over the IR semantics | Generated tests with each Cargo feature, mutation testing, GPU conformance on lavapipe | Physical GPUs, other drivers and browsers |

### Build environment

- The Lean toolchain is pinned by `lean-toolchain`; rustc (1.97.1) and naga-cli (30.0.2) are pinned in the workflows and installed with `--locked`. The lavapipe version follows the runner image and is not pinned ([WGSL backend](backends/wgsl/README.md)).
- Every third-party action is pinned to a commit SHA. Dependabot updates GitHub Actions only. It does not cover Lake or Cargo dependencies; the `lean-upstream` workflow compares the Lean toolchain and the Mathlib pins with upstream daily.
- The elan installer is downloaded at a fixed version and checked against its SHA-256 before it runs. The toolchain that elan then fetches is not checked by hash.
- Workflows run with `contents: read`. The only job with a write token is the `notify` job of `lean-upstream` (`issues: write`), which runs only on `main` for scheduled and manual runs; the job that runs a pull request's code has no write permission ([#814](https://github.com/kamiazya/takakazu/pull/814)).
- Rulesets forbid deleting or force-pushing `main`, require pull requests, linear history and status checks, and protect tags.
- No artifact is distributed or signed at present (the README section Verifying artifacts).

### Code generation

**Identifiers.** A name that Evidentc prints must satisfy `Target.validName` (`Evidentc/Target/Identifier.lean`): lower snake case ASCII, not starting with a digit, not a keyword or reserved word of Rust or WGSL, and not a predeclared WGSL name. `Evidentc/Backend/Split.lean` states the rule as the conjunction of its parts (`validName_eq`: `isLowerSnake`, `rustNameFree`, `wgslNameFree`), so each backend can report the part it needs. The rule is deliberately narrower than either language's identifiers: a name that passes it is valid in both, and contains no `/` or `.`.

- Checked programs refuse parameter and declared names that fail the rule, and the in-place and indexed lowerings refuse such state names ([Program checks accept names that are not identifiers or are keywords in Rust or WGSL](https://github.com/kamiazya/takakazu/issues/114)).
- Every checked lowering (`toRust?`, `toWgsl?` and their in-place forms, `toNative?`, `toKernel?`, `toUKernel?`) refuses a function name that fails the rule before lowering. For `toRust?`, `toWgsl?`, their in-place forms and `toNative?`, theorems (`*_validName`) derive `Target.validName name = true` from acceptance. `toKernel?` and `toUKernel?` refuse by definition (`entryNameOk`, which includes the rule, and which they applied before this rule covered every lowering); no theorem states it for them, and finitely many examples check it. `toNative?` also refuses a `u64` function whose parameter or binding names, read back from the names of the halves, fail the rule; `toNative?_namesValid` derives `Target.validName` for each of them from acceptance.
- The backend adapters check the part of the rule for their own language: `rustLower?` and `wgslLower?` refuse a name that fails `isLowerSnake` or that language's keyword check (so the Rust side accepts a WGSL-only reserved word), `Adapter.emit` guarantees that an emitted name is lower snake case and not a keyword of its language (`Adapter.emit_name`), and `OpenAdapter.emit` only that it is lower snake case: an `OpenAdapter` supplies its own name rule, whose obligation (`nameIssues_sound`) is lower snake case. Theorems such as `rustAdapter_emit_checked` take `validName` as a hypothesis; they do not derive it.
- The unchecked printers (`toRust name`, `toWgsl name` and their in-place forms, and setting `FnDef.name` before printing) do not check the name. Callers pass a valid name or use the checked entry points. Code that takes a name from external data converts it through a checked entry point.

**Printing.** The printers are trusted to print the AST they are given (`rust_printer_faithful`, `wgsl_printer_faithful`, recorded as `assumed`). The printer round trip is run on the reference consumer `tests/generation`, not on every generated function. Template filling (`Evidentc/Template.lean`) is a `partial` function outside the proofs.

**Target semantics.** Lowering theorems are about the target ASTs and their semantics in Lean. That these semantics agree with rustc and with WGSL implementations is an assumption (`rust_semantics_faithful`, `wgsl_semantics_faithful`), and every lowering proof is relative to it ([Rust backend](backends/rust/README.md), [WGSL backend](backends/wgsl/README.md)).

### Generation from derived evidence

`Evidentc/Realization/Evidence/` derives tested claims from result files of runs of generated text (`deriveClaims`), and generates through the command `#generate_with_evidence job` (with `as name`, it also adds a constant holding the generated text, its digest, its report and the environments asked, on acceptance only; the text is what the compiled printer produced, not checked by the kernel), where `job` is one Lean constant that holds the generation input and what is handed in from outside (references, environments, runs with their result files, an optional inventory and outside refutations). The command evaluates one function of the job once (`Job.choose`); the encoding the kernel compares and the text it stores both come from that evaluation, and a theorem (`Job.choose_ok`) states that the stored text is the one the generation's code prints and the one the kernel is asked to compare.

The command is not the only route to a generation: `Offer.generateDerived` takes a report whose constructor is private to the command's module, but a report can be read back from a generated constant and reused with another derivation of the same input. Every rule of the judgement (the inventory rule below, the audit of the claims passed against the derived claims, outside refutations and completeness) is therefore checked in one function that `Offer.generateDerived`, `judge` and `Job.choose` all run, and theorems (`Offer.generateDerived_ok`, `Offer.generateDerived_inventoryRequired`, `Job.choose_ok`) state it for both routes.

The type `GeneratedText` alone does not show that a constant came from the command: a metaprogram can build the name of the private constructor (`_private.….GeneratedText.mk`, and that of `AxiomReport.mk`) and add a declaration the kernel accepts. (`open private` is not syntax in this toolchain; building the name is the bypass.) The defence is `#verify_generated name` (or `verifyGenerated` in `MetaM`): it succeeds only if `name` is recorded in a persistent environment extension that `#generate_with_evidence … as name` alone writes, the kernel finds the constant's digest equal to the recorded one, and the text the kernel finds in the constant has that digest. A tool that writes a generated text to a file runs it on the constant first. The extension (`generatedExt`) is public, since the command's module and the module that declares it are two, and a metaprogram can write it directly: that is a trust boundary. A metaprogram that writes it with a text and that text's own digest is not told apart (residual): the check binds the text to the recorded digest, not to the job. Refusals and acceptances are printed with control and line-separator characters (U+0000–U+001F, U+007F, U+2028, U+2029) escaped, in values read from a file and in the names of marks alike.

An outside refutation refuses when its claim id is that of a requirement asked of the chosen offer, whatever its subject (none, or that of an older text), range and stated level. Without an outside inventory, more than one environment asked at a site refuses: dropping an environment from both the environments and the runs would otherwise leave claims complete against their own inventory. With one environment per site and no outside issuer, a drop down to that one is not detected; the generated constant records the environments asked, site by site, so a reader can compare them with what was meant to be asked.

A result file's `program_sha256`, `tool` and `seed` are required and recorded, but compared to nothing, since the library holds no reference for them: they are for the audit re-run only, and a change of the tool does not make a result stale. A result file carries no date, so its age is not a condition of staleness.

An environment is one text value, compared exactly. A device type belongs in it (for example `wgsl, Vulkan, Cpu` for a software Vulkan device against `wgsl, Vulkan, DiscreteGpu` for a hardware one), and evidence from a run in one does not match a run asked in the other. Nothing reads the parts of the value, and nothing checks that the text describes the device the run used.

The reader does not catch a rewritten file that stays consistent: forged counts with matching `planned` and `samples` (and `control_differ` at most `samples`), another device in `environment`, or rewritten `tool`, `against` or `program_sha256` notes. Each rests on the run being the runner's, and only a re-run of the audit detects it. A file must end with the line `end=ok`; a file without it (truncated), with a line after it or with it twice is unreadable, unless a failure line is already present, which reads as a refutation. Lines end at LF or CR only: a file that holds another line separator (VT, FF, NEL U+0085, U+2028, U+2029) is unreadable rather than split there, so a line that another reader would see cannot hide inside a value.

Known follow-ups: the derived inventory (`inventoryOf`), against which completeness adds nothing, stays as the fallback when there is no outside issuer; and the instance `DecidableEq` for `Assurance.Claim` that the audit uses is declared in `Evidentc/Realization/Evidence/Derive.lean`, outside the module that declares the type.

| Part | How it is established |
| --- | --- |
| Result file | Read failure first, then by an ASCII-key grammar (a file that does not parse gives an `unknown` claim that stays in the inventory), then compared with keys recomputed from the offer: digest of the printed text, entry, environment, range from the lowering, reviewed reference and counts. Theorems of `Derive` and `Correspond` state what an accepted file satisfies. |
| Candidate the run chose | Checked by the kernel: its `CandidateId` encoding is compared with the kernel's value of the job constant. |
| Printed text | The kernel does not reduce the printers, so the text is the one compiled code printed, checked by a mark scan over every constant reached from the job and from what the command evaluates or asks the kernel to reduce (`Job.choose`, `Job.keyAt`, `Job.textAt`; the axioms are checked over the same list), except the constants of the core library, that is, modules under `Init`, `Std` or `Lean` whose `.olean` the search path finds in the toolchain's library directory. From each constant reached, core or not, the walk goes on to each `@[csimp]` theorem that replaces it (global, or scoped in any namespace, active or not), which is judged by its own module: one outside the core library is listed, also for a core function, and added to the roots of the axiom check. A constant passes when it carries no `@[implemented_by]`, `@[extern]` or `opaque` and each `@[csimp]` theorem passes the axiom allowlist. Two exceptions are accepted: a `T.ctorIdx` whose terms equal those Lean generates for `T`, and `partial def` code in an imported `Evidentc` module. A walk that does not end, or a scan that does not run, refuses. The report records whether the text was checked by the kernel or by the mark scan. |
| Trusted | The compiler and the core library; `partial def` code in an imported `Evidentc` module (listed in the report as a trusted partial); the issuer of the references, environments, inventory and outside refutations (without an outside inventory, allowed only with one environment asked per site, the derived one is used and the audit of the claims passed against the derived claims is the only check of completeness); and the run itself: a hand-written result file with the right digests and counts passes, and the library sets no minimum sample count. |
| Not seen by the mark scan | Attributes no longer active when the command runs (a `local` `@[csimp]` of a closed section among them); compiled code that differs from its declaration without any of the marks above; anything accepted by name or shape rather than by term (a trusted partial is recognised by its `._unsafe_rec` companion and the root name of its module; a core module by the path the search path finds, which may differ from the file loaded if the search path changed after the import; the generated `ctorIdx` by equality with Lean's terms, trusting that its `_impl` returns the constructor index); a metaprogram that builds the private constructors' names (for a generated text, caught by `#verify_generated` unless it also writes the extension with a text and that text's own digest); and direct calls of `Offer.generate`. A core module found outside the toolchain is tested only by a probe outside the library build. |

### Generated code at run time

- The IR semantics is total: it gives `a / 0` the value `0`, `a % 0` the value `a`, and a shift of 32 or more the value `0`. `Program.checked` excludes all of these from a checked program by syntactic rules proven sound (`Expr.nonZero_eval`, `Expr.below32_eval`); under these bounds Rust and WGSL agree with the IR (`Evidentc/Ir.lean`). The unchecked printers do not apply this check, and a program that fails it can behave differently on each target, for example a panic in Rust.
- Integer `+`, `-` and `*` wrap modulo 2^32 and are lowered to wrapping operations. The GPU conformance programs are built with overflow checks; experiments check their emitted Rust in release only ([#705](https://github.com/kamiazya/takakazu/issues/705)).
- The indexed IR checks its indices against the program's bounds; the length of a buffer passed by the host is the caller's responsibility.
- WGSL has been run only on Mesa lavapipe, which runs on the CPU. Physical GPUs, other drivers and browsers have not been run. Lavapipe can reassociate products with a literal, so floating-point WGSL can differ from the tree the theorems evaluate ([#443](https://github.com/kamiazya/takakazu/issues/443)); rounding modes and floating-point exceptions are not modelled per target ([#155](https://github.com/kamiazya/takakazu/issues/155)).

## Known limitations of metadata and evidence

A claim's status is the generator's record of its evidence, not a guarantee (`Evidentc/Claim.lean`). The following limitations are known and tracked. Where one of them could make a result read as stronger than its evidence, resolving it is a condition for adopting the feature that depends on it.

| Limitation | Issue |
| --- | --- |
| A claim names its evidence by a string; nothing checks that the named theorem proves the intended proposition. | [#174](https://github.com/kamiazya/takakazu/issues/174) |
| Manifests and their claims are written by hand in each generator. | [#174](https://github.com/kamiazya/takakazu/issues/174), [#173](https://github.com/kamiazya/takakazu/issues/173) |
| Assumptions are matched by name. Nothing checks that an allowed name denotes the intended assumption, or that an allowed assumption holds. | Stated in the module documentation of `Evident.Verification.Assurance`; see also [#804](https://github.com/kamiazya/takakazu/issues/804) |
| A missing entry in the assumption table strengthens a verdict. | [#793](https://github.com/kamiazya/takakazu/issues/793) |
| `tested` is one level: exhaustive checks, sampled tests and independent reproduction look the same. | [#185](https://github.com/kamiazya/takakazu/issues/185) |
| Scopes are strings, and a finite-precision claim carries no input domain. | [#175](https://github.com/kamiazya/takakazu/issues/175), [#775](https://github.com/kamiazya/takakazu/issues/775) |
| Removing a refuted claim or a record can raise a result, and the inventory that would detect a removal has no issuer. | [#774](https://github.com/kamiazya/takakazu/issues/774), [#733](https://github.com/kamiazya/takakazu/issues/733), [#789](https://github.com/kamiazya/takakazu/issues/789) |
| Policies do not see which axioms and trusted paths a proof uses. | [#178](https://github.com/kamiazya/takakazu/issues/178) |

Evident accepts no proof by native evaluation (`native_decide`, `bv_decide`); a theorem of Evidentc that uses one is listed in `tests/library/native.txt`, and the placement collector reads a claim whose evidence names `Lean.ofReduceBool` as unknown.

## Related documents

- [SECURITY.md](../SECURITY.md): how to report a problem, and what is in scope.
- [README](../README.md), section Guarantees: the statuses of claims.
- [Placement policy: Trust boundaries](placement-policy.md#trust-boundaries): how far each input of the placement collector is trusted.
- [Experiment acceptance policy](experiment-acceptance-policy.md): the trusted side and the untrusted run.
- [Backends](backends/README.md): assumptions and target environments of each backend.
