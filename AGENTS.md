# Instructions for agents

- This repository is meant to be public. Write in English. Keep every document self-contained: do not link to, quote, or mention private repositories, private issue numbers, or internal discussions.
- Keep claims honest. Distinguish proven (with the theorem name), tested (with platform and inputs), assumed, unknown, and refuted. Do not present a test over finitely many inputs as a guarantee.
- Do not weaken a requirement to make a check pass. Report it as unmet.
- Do not commit generated build output (`.lake/`, `out/`). Record how to regenerate it instead.
- The one exception is the distributable crates under `crates/`: each is generated from one or more models and committed, so that releases can be attributed by path. Do not edit their generated files by hand; regenerate them with the experiment's command (for `crates/evident-kernels/`, `bash experiments/evident-kernels/generate-crate.sh`, which runs the `generate-crate.sh` of the experiments integer-prng, chip-word, xoshiro128-output, xoshiro128-state, bounded-u32 and crc16) and commit the result. CI regenerates each crate and fails when it differs from the committed files (for `crates/evident-kernels/`, the `check (evident-kernels)` job of the experiments workflow runs `experiments/evident-kernels/check.sh`, without `--exhaustive`). Only `Cargo.toml`, the package metadata and version, is written by hand; `Cargo.lock` is committed too and kept by cargo.
- Write README and design documents about the intended final design and its principles, not about current status. Current status, progress and open questions belong in issues. A status line in a document goes stale and has to be maintained.
- The README may also be shown on package registries such as crates.io or npm, which do not render mermaid. Use images stored in this repository (`docs/assets/`, SVG with plain text labels and a white background) and real sample code and output. Keep image alt text descriptive. Take samples from code that actually runs, and update them when the code changes.
- Never put links to AI assistant sessions (for example `claude.ai/code/session_...` or a `Claude-Session:` trailer) in commit messages, pull requests, issues or files. They point to private conversations. Run `git config core.hooksPath .githooks` once per clone; the commit-msg hook strips such lines, and CI rejects pull requests that contain them.
- Keep runtime library files in a dedicated `runtime/` directory, separate from the generator's own source, so that it is obvious which files are the Runtime Library under the Output Exception. Fixed text hard-coded in the generator is not Runtime Library.
- Every file that takakazu copies into its output, or that is meant to be included in or linked with the output (templates, runtime library files), must start with `SPDX-License-Identifier: LicenseRef-AGPL-3.0-only-with-takakazu-output-exception`. Fixed text embedded in the generator's source is covered because the exception applies to takakazu as a whole.
- Before defining a new mathematical concept or proving a general lemma, search mathlib and Lean core (Std, Batteries) for an existing definition: grep a pinned copy under an experiment's `.lake/packages/mathlib/`, a shallow clone of the latest mathlib4, or the search tools Loogle and LeanSearch. Reuse what exists. Evidentc and evident-std depend on Lean core only, so a mathlib theorem is used in a package that depends on mathlib (as `experiments/derive-rayleigh` does), and the core refers to it by theorem name as evidence. When nothing fits, write down what was searched for, and follow mathlib's naming and conventions so that the definition can be replaced later.
- Where a result of an experiment may go (evidentc, evident-std, a shared mathematics package, a model kernel, test infrastructure, an external integration, or nowhere, retained) and what it must show to get there is decided by [docs/placement-policy.md](docs/placement-policy.md). Do not move a result into any destination of that policy, Evidentc, evident-std and `crates/` among them, without an eligible assessment under the policy (one with no gap) and a maintainer's approval of that placement; a result placed directly needs the same, bound to the head revision of the pull request that creates it. A pull request that places a result must not also change the policy, its evaluator or another result's evidence. An agent may assess and propose; it never approves. The policy's tables are checked against its machine form in `governance/` by `experiments/placement-policy/check.sh`; change both together. A new experiment with a `check.sh` gets an entry in `governance/units.json` (its package, and any set of modules meant to move on its own, with the destinations to assess them for), or that check fails.

## Tested claims

A claim of status `tested` states what was run: tools and their versions, the platform, the numbers of inputs, mutants and mismatches. Do not write these values from memory. The check that produces the evidence records what it observed, and fails when the manifest says something else (`scripts/tested-claims.py`, whose header gives the details):

- An experiment whose manifests have tested claims keeps `experiments/<name>/tested-claims.txt`: for each tested claim, one or more texts with placeholders for observed values. Its `check.sh` records what it observes in `out/tested-claims.json` (a tool's `--version`, a count printed by a test program, a crate version from a `Cargo.lock` that cargo used with `--locked`), then runs `tested-claims.py verify`, which fails when a rendered text is not in the claim, when a tested claim has no rule, or when a rule names no claim. `tested-claims.py teeth` is the negative control: the manifest with one count changed must fail verification.
- The manifest is verified against the record, not regenerated from it, so that generated text never depends on the machine that ran the check. Values that differ between machines are pinned to CI: the rustc of the `rust-toolchain` tool where `ci.json` selects it, naga-cli, and the host (x86_64 Linux). A run with other versions fails; run with the pinned versions (for example `RUSTUP_TOOLCHAIN=1.97.1`). A claim of a check whose rustc is not pinned does not name a rustc version.
- A run that CI cannot repeat on every pull request (the GPU runs of `experiments/gpu-conformance`) writes a record of what it observed and fails unless it equals the committed record in `experiments/gpu-conformance/records/`, the date apart. The claims name that record and the date of its run, and the check of the experiment verifies them against it. When a run observes something else (a new driver, a changed count), replace the record with the new one, update the claims and regenerate.
- A claim whose run left no record (for example a run by hand in a browser) is not `tested`: give it the status `unknown`, with evidence that says the run was made but not recorded. Record such a run when it is next made, and only then raise the status. A rule `!unrecorded <why>` may note such a claim, which `verify` then reports as not verified on every run; on a tested claim that rule fails `verify`.

## Adding an experiment

An experiment is a directory `experiments/<name>/` (lowercase letters, digits and hyphens) with a `check.sh` that exits nonzero on any failure. `.github/workflows/experiments.yml` finds every such directory and runs `bash experiments/<name>/check.sh` in its own job, `check (<name>)`; the job `experiments`, which fails unless every selected job succeeded (on a push to `main`, every one of those jobs), is the required status check. Adding an experiment therefore needs no workflow edit. Do not add a workflow per experiment.

On a pull request the workflow runs only the jobs that the change can affect; a push to `main` and a manual run check every experiment. The selection is made by `scripts/experiments-matrix.py`, whose header gives the rules: a change under `experiments/<name>/` selects `<name>`, every experiment that depends on it, and `placement-policy`, which reads every experiment; a change to the policy (`governance/`, `docs/placement-policy.md`, `AGENTS.md`, `experiments/README.md`) selects `placement-policy`; a change to documents that no check reads (the documents at the root, and the `.md` and `.svg` files under `docs/`) selects nothing; anything else, the shared libraries, scripts, crates and workflows and any other file under `docs/` among them, selects every experiment, and so does every case that the script cannot decide. The log of the `discover experiments` job gives the reason for each selected job.

The selection sees a dependency of one experiment on another in these forms only, so write it in one of them:

- a `path` requirement in `lakefile.toml`, or `lake-dependencies` in `ci.json`;
- in `tested-claims.txt`, a rule `CLAIM<TAB>@<name>` or a line `record <prefix> ../<name>/records/<file>.json` (a committed record selects its readers when a file of `<name>` changes, and not when an experiment that `<name>` names changes);
- in any other file except `*.md`, on a line that is not a comment, `../<name>/...`, or `experiments/<name>/...` from the root of the repository. Of a `*.lean` file only `../<name>` is read.

An experiment that leaves its directory without naming where it goes (`cd ..`, `../$name`, `../*`, `$(dirname "$PWD")`, `git rev-parse --show-toplevel`, `Path(__file__).parent.parent`, `"$root/experiments/$name"`, a symbolic link) is taken to depend on every experiment: every change under `experiments/` then runs its job, and the log says which file caused it. The selection does not see a name built from parts or held in a variable set elsewhere, a file that a Lean program opens under another spelling than `../<name>`, or a file tracked under `.lake/`, `out/` or `target/`. Nothing checks that an experiment keeps to the forms above: a dependency that the selection does not see is checked only on `main`, after the merge.

What differs from the defaults goes in an optional `experiments/<name>/ci.json`. Every key is optional; an unknown key, a wrong type or a tool outside the list fails the `discover experiments` job (`python3 scripts/experiments-matrix.py` runs the same validation locally):

| Key | Default | Meaning |
| --- | --- | --- |
| `timeout-minutes` | `15` | Job timeout, an integer from 1 to 360. |
| `lake-dependencies` | `[]` | Other experiments that this one uses as Lake path dependencies. Their `.lake/build` is cached with the experiment's own, and their `lean-toolchain` and `lake-manifest.json` are part of the cache key (the root package's and the experiment's always are). |
| `tools` | `["naga-cli"]` | Tools to install, from `naga-cli`, `cargo-hack`, `rust-toolchain` (sets `RUSTUP_TOOLCHAIN` for the job) and `mathlib-cache` (runs `lake exe cache get` in the experiment before `check.sh`). The list replaces the default, so keep `naga-cli` if `check.sh` needs it. The versions are pinned in the workflow; `ci.json` only selects among them, and a new tool needs a workflow edit. |
| `exhaustive-args` | `[]` | Arguments, each matching `^--[a-z0-9][a-z0-9-]*$`, with which `check.sh` runs instead of none on pushes to `main` and manual runs (for example `["--exhaustive"]`). Pull requests run `check.sh` without arguments, so these checks must include the default ones. |
| `cache-lake-packages` | `false` | CI caches the Lake build outputs (`.lake/build`) and fetches the dependencies under `.lake/packages` in every job (`lake exe cache get` for mathlib). `true` also caches the experiment's `.lake/packages`, about 2 GB with mathlib of the 10 GB that the repository's caches may hold: set it only where an executable imports mathlib, so that Lake compiles the C code of mathlib into the packages (`derive-rayleigh`). |

For example, `experiments/evident-kernels/ci.json`:

```json
{
  "timeout-minutes": 30,
  "lake-dependencies": ["integer-prng", "chip-word", "crc16"],
  "tools": ["naga-cli", "cargo-hack", "rust-toolchain"]
}
```

An experiment that has theorems lists them in `experiments/<name>/Axioms.lean`, one `#print axioms` line for each, and its `check.sh` checks what Lean reports with the shared script `scripts/check-axioms.py`. Do not parse the reports in `check.sh`: Lean breaks a report longer than its line width over several lines, which the script reads and a pattern for one line does not.

```bash
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
python3 -I ../../scripts/check-axioms.py check --count 12 <<<"$axioms"
```

`--count` is the number of `#print axioms` lines. Without other options every theorem may depend on `propext`, `Classical.choice` and `Quot.sound` only. A theorem proved with `bv_decide` or `native_decide` also depends on `Lean.ofReduceBool`: name each such theorem with `--native FULL.NAME`. `sorryAx`, an axiom outside the allowed set, a wrong number of reports and any output that is not a report each fail the check. `python3 -I scripts/check-axioms.py self-test`, which `experiments/placement-policy/check.sh` runs, shows that the script rejects each of these, also in a report of several lines.
