# Contributing

The project does not accept external pull requests at this stage; issues that report problems or ask questions are welcome. This file is for the maintainers and the agents that work for them: it says how to set up a clone, check a change and submit it. The rules for the content of a change are in [AGENTS.md](AGENTS.md).

## Layout

| Path | What it is |
|---|---|
| `Evidentc/`, `Evidentc.lean` | evidentc, the shared Lean library of the generators |
| `std/` | evident, the Lean library that model authors import |
| `experiments/<name>/` | one experiment each, in most cases a Lean package, with its claims and a `check.sh` ([experiments/README.md](experiments/README.md)) |
| `tests/<suite>/` | maintained test suites, each with a `check.sh`: `library` (the shared libraries on their own), `ir-fuzz` (the fuzz of the IR's checked lowerings), `generation` (a reference consumer that generates Rust and WESL from one model and checks the output) and `gpu-conformance` (a Rust package that runs the WESL kernels on lavapipe, with the records that experiments cite) |
| `governance/` | the placement policy as Lean data, and `units/`, the results that can be placed, one file per result |
| `scripts/` | checkers shared by the experiments |
| `docs/` | design documents |
| `.github/workflows/` | CI; `experiments.yml` runs every `experiments/<name>/check.sh` on `main`, and on a pull request those that the change can affect |

## Tools

| Tool | Version | Pinned in | Install |
|---|---|---|---|
| Lean | v4.36.0 | `lean-toolchain` (the root, `std/`, `governance/`, every suite under `tests/` with a Lake package and every experiment hold the same file) | Install [elan](https://github.com/leanprover/elan); `lake` then takes the version from `lean-toolchain`. |
| Rust | 1.97.1 | `RUST_TOOLCHAIN` in `.github/workflows/experiments.yml` | Install [rustup](https://rustup.rs); `rustup toolchain install 1.97.1 --profile minimal`, then run checks with `RUSTUP_TOOLCHAIN=1.97.1`. There is no `rust-toolchain` file, so rustup does not select it on its own. |
| naga-cli | 30.0.2 | `NAGA_CLI_VERSION` in the same file | `cargo install naga-cli --locked --version 30.0.2` |
| cargo-hack | 0.6.46 | `CARGO_HACK_VERSION` in the same file | `cargo install cargo-hack --locked --version 0.6.46` (used by `tests/generation`) |
| Python | 3.11 or later | not pinned | The scripts use the standard library only; `scripts/placement-collect.py` imports `tomllib`. |

Which of these CI installs for an experiment is in its `ci.json` (`tools`; the default is naga-cli alone). Lean is always installed.

The `lean-upstream` workflow checks every day whether a newer Lean release with a Mathlib tag of the same name exists, and keeps one issue open while any `lean-toolchain` or `mathlib` pin is older (`scripts/lean-upstream.py`). Lake dependencies are not covered by Dependabot.

**Run checks with the pinned versions.** Tested claims name the rustc version, the naga-cli version and the host (x86_64 Linux) that CI uses. A check run with another version records that version, and its `tested claims` step then fails because the claim names the pinned one. The claim is right: run the check again with `RUSTUP_TOOLCHAIN=1.97.1` and naga-cli 30.0.2. Do not edit a claim to match your machine; CI would reject it.

## Once per clone

```sh
git config core.hooksPath .githooks
```

This enables `.githooks/commit-msg`, which removes from a commit message every line that contains `claude.ai/code/session` or starts with `Claude-Session:`. The rule is that no link to an AI assistant session appears in a commit message, a pull request, an issue or a file. CI checks the commit messages and the body of a pull request (below).

## Checking a change

```sh
python3 scripts/experiments-matrix.py . > /dev/null   # validates every ci.json
python3 scripts/experiments-matrix.py . --event pull_request --base origin/main --head HEAD > /dev/null
                                                      # prints the jobs a pull request of HEAD would run, and why
python3 -I scripts/lint-experiments.py --strict .     # what differs between the experiments; fails on a code that starts with E
bash experiments/<name>/check.sh                      # one experiment, as CI runs it
```

The first three run nothing of an experiment and take about a second. The lint prints, for each experiment, one line `<code> <name>: <message>` for what contradicts itself (`E`: for example a `--count` in `check.sh` that is not the number of `#print axioms` lines, a Lake dependency missing from `ci.json`, or a file that leaves the experiment without naming the one it goes to: `cd ..`, `../$name`, `git rev-parse --show-toplevel`, where `../<name>/...` names it) and for a shared block that it lacks (`W`, which does not fail).

A `check.sh` takes no arguments on a pull request, prints each step, and exits nonzero on any failure. The lightest one, `experiments/contract-vacuity/check.sh`, needs Lean only and takes under a minute from an empty `.lake`. Build output (`.lake/`, `out/`, `target/`) is ignored by git.

`tests/generation/check.sh` fails when `tests/generation/expected/` differs from what the generator produces; `bash tests/generation/generate.sh tests/generation/expected` regenerates it.

## Adding an experiment

The mechanics and the keys of `ci.json` are in [AGENTS.md](AGENTS.md), Adding an experiment. `python3 -I scripts/new-experiment.py <name>` creates `check.sh`, `ci.json`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `Axioms.lean`, a library module and `README.md` under `experiments/<name>/` and changes nothing else; it prints the commands that check them and the unit to add. The unit is added as its own file, `governance/units/<name>/package.json`, in a separate step (`--destination <destination> --scope "<one sentence>"` makes the script write it instead, and refuses a destination that [docs/placement-policy.md](docs/placement-policy.md) does not define). The files, and what CI does with each:

| File or entry | Needed | What CI does |
|---|---|---|
| `experiments/<name>/check.sh` | always | Found by the `discover experiments` job and run in a job `check (<names>)`, alone or with up to seven others. No workflow edit is needed. |
| A unit, the file `governance/units/<name>/package.json`: `{"unit": "<name>/package", "experiment": "<name>", "destinations": [...], "scope": "..."}`, written as `json.dumps(unit, indent=1, ensure_ascii=False)` with a final newline; a set of modules meant to move on its own is one more file, `governance/units/<name>/<set>.json` | always, when there is a `check.sh` | Without it the job `governance` fails with `governance/units/: no unit for the experiment <name>`; a file that is not named after the unit it holds, or is in another format, fails it too; `check (<name>)` itself still passes. Check it locally with `bash experiments/placement-policy/check.sh` (`git add` the new experiment first, because the check reads an untracked Lean or Lake file as a change to the root package and then fails for another reason). The destinations are listed in [docs/placement-policy.md](docs/placement-policy.md). |
| `ci.json` | when the defaults do not fit | Validated by `discover experiments`. Add `rust-toolchain` to `tools` when a tested claim names the rustc version. |
| `lean-toolchain` | with Lean code | A copy of the root file. The lint, which the job `governance` runs, fails when it differs (`E-toolchain`). |
| `lakefile.toml`, `lake-manifest.json` | with Lean code | Read by `scripts/placement-collect.py`, which accepts only the keys `name`, `defaultTargets`, `require`, `lean_lib` and `lean_exe`, and no `lakefile.lean`; a problem it reports fails the job `governance`. |
| `Axioms.lean` | with theorems that claims name | After a successful check, CI runs `lake env lean Axioms.lean` and stores the output as evidence for the placement report. Its absence fails nothing. |
| `tested-claims.txt` | with claims of status `tested` | Used by the experiment's own `check.sh` through `scripts/tested-claims.py` (AGENTS.md, Tested claims). |
| `claims.pin` | where `check.sh` pins the claim records | Compared by the experiment's own `check.sh` through `scripts/claims-pin.py verify`, which fails unless the file equals, line by line, the claim records of the generated manifests, and, when given, the tables of the generator that its check reads (assumptions `--table`, subjects `--subjects`, ranges `--domains`) and the requirements it asks (`--requires`). An experiment opts in by committing a `claims.pin` and calling `verify` from its `check.sh`. A digest in the pin fixes the exact text, not whether the text is adequate evidence: CI recomputes the pin and compares, so it detects a change of the source or of the pin made alone; a change of both together passes and is seen only in review, as a diff of the pin. That is the trust boundary: when the declarations, the evidence and the pin (and the expectation) change in one change, an independent review of the pin's diff is what is relied on, and no check replaces it. |
| `claims.expect` | with `claims.pin`, optional | Written by hand and committed, never generated: one line `<claim id><TAB><count>` per claim id. `verify --expect claims.expect` fails when an id has another number of records, and `--update` writes no pin then, so a dropped claim, a refuted one included, fails even after the pin is regenerated, unless this file is edited too, which review sees. It counts records, not their status: it does not detect evidence replaced by other evidence with the same count, nor a refuted record changed in place, or replaced by a record of another status with the same id; the pin's `!! refuted record removed` line and review see those. |
| `cost.json` | where `check.sh` compares a cost | Compared by the experiment's own `check.sh` (through `scripts/cost-check.py` for the static cost). |
| `README.md` | by convention | Not checked. |
| In `tests/gpu-conformance/`: `run-<short>.sh`, `records/<short>.json`, `src/bin/<short>.rs`, a feature and a `[[bin]]` entry with `required-features` in `Cargo.toml`, and a section in its `README.md` (`<short>` need not be the experiment's name) | when a claim cites a GPU run | `tested-claims.txt` reads the committed record (`record gpu ../../tests/gpu-conformance/records/<short>.json`). CI does not check that an experiment that emits WESL has one. The run scripts other than `run.sh` are run by hand on lavapipe; see `tests/gpu-conformance/README.md`. |

## Wording of claims

Every claim has a status: proven (with the theorem name), tested (with the tools, their versions, the platform and the numbers of inputs), assumed, unknown or refuted. A test over finitely many inputs is not presented as a guarantee, and a run that left no record is `unknown`, not `tested`. The definitions are in [README.md](README.md), Guarantees; the rules are in [AGENTS.md](AGENTS.md) (the second item, and Tested claims); the format of the rules file is in the header of `scripts/tested-claims.py`.

## Pull requests

- Required checks: `no-session-links` (no commit message of the pull request and not its body contains `claude.ai/code/session` or a line starting with `Claude-Session:`) and `experiments` (every selected `check (<names>)` job succeeded, and so did the jobs `library`, `governance`, `ir-fuzz` and `generation`, which run on every event; a pull request selects the jobs that its change can affect, none for a change to documents only, and all of them when in doubt: AGENTS.md, Adding an experiment). The `gpu-conformance` workflow (check `GPU conformance on lavapipe`; only when a pull request changes `experiments/`, `tests/gpu-conformance/`, `tests/generation/expected/`, `Evidentc/`, `std/` or the workflow), `placement report` and `lean-upstream` (only when a pull request changes `scripts/lean-upstream.py` or its workflow) are not required.
- Pull requests are merged by squash only, the history of `main` is linear, and every review thread must be resolved before the merge.
- The subject of the squashed commit on `main` is the title of the pull request (for a pull request of one commit, GitHub proposes that commit's subject instead), followed by ` (#<number>)`. Existing titles are one English sentence in the imperative, without a prefix, for example `Add a fixed-point experiment: proven arithmetic and a format derived from a range and a tolerance`. No check enforces this.
