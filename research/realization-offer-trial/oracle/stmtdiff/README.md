# Statement diff

`StmtDiff.lean` prints the statements of the constants declared in some modules, so that two
environments (for example two commits) can be compared line by line.

**Status: written against Lean 4 core APIs for v4.36.0 but never compiled or run.** No Lean
toolchain or build was available to its author. Run the self-test before relying on it.

## Usage

From the root of a Lake project in which the modules are built:

    lake env lean --run /path/to/oracle/stmtdiff/StmtDiff.lean Evidentc.Realization.Select [Module ...]

Output, on standard output, sorted:

- for every constant declared in the given modules: `<full name>\t<type>`;
- for each of the 23 constants of the fixed list (namespace `Evidentc.Realization`; the
  private ones as `_private.Evidentc.Realization.Select.0.Evidentc.Realization.<name>`):
  `<full name>\tvalue\t<value>`.

Expressions are printed with `ppExpr` under `pp.fullNames true`, `pp.all false`,
`format.width 1000`, rendered at width 1000. Exit status: 0 on success; 1 when a constant of
the fixed list is not in the environment (standard output stays empty and standard error names
every missing constant) or on any other error; 2 when no module is given.

## Self-test

    bash selftest.sh ENV_A ENV_B EXPECTED_DIFF MODULE...

1. runs the script twice in `ENV_A` and expects byte-identical output;
2. checks that output: not empty, sorted in byte order, a tab on every line, 23 value lines;
3. negative control: with the single module `Init`, expects a failure, empty standard output,
   and an error naming `Evidentc.Realization.admitted`;
4. runs the script in `ENV_B` and expects the differing lines to equal `EXPECTED_DIFF` byte for
   byte. Format: each line only in `ENV_A` as `- <line>`, then each line only in `ENV_B` as
   `+ <line>`, each group in byte order (from `comm`, `LC_ALL=C`).

`EXPECTED_DIFF` is an argument, not a file in this folder: its content depends on which theorem
the scratch commit changes, which its author did not know. The trial writes it.

## Readings taken where the text is ambiguous

- **S1. "Every constant declared in those modules"** = the `constNames` stored for each given
  module in the imported environment (`env.header.moduleData`), with no filter: auxiliary,
  private, instance, `match_`/`proof_` and other generated constants are included; constants of
  the modules' imports are not. Equation lemmas that Lean generates lazily and did not store in
  the module are not included. A module given twice gives its lines twice.
- **S2. "On one line".** The format is rendered at width 1000; if it still breaks, each line
  break and the indentation after it are replaced by a single space.
- **S3. A listed constant without a value** (an inductive type, a structure, an axiom, a
  constructor) is found, so it is not an error; its value line reads `<no value>`. Definitions,
  theorems and opaque constants print their value.
- **S4. Sorting** is Lean's `String` order (code points), which agrees with byte order
  (`LC_ALL=C`) for UTF-8. Type lines and value lines are sorted together.
- **S5. Other pretty-printer options** are Lean's defaults (for example `pp.proofs`).
- **S6. The missing-constant check** happens before any output, and names all missing ones.

## Untested risks (check these first if it does not compile)

- `importModules imports {}` is called with the default `Import` fields. If the modules use the
  module system (`module` headers), private declarations or definition bodies might not be
  imported unless `importAll := true` is set on each `Import`.
- `Core.Context` is built with `fileName`, `fileMap`, `options` and `maxHeartbeats := 0`; a
  newer `Core.Context` might need another field without a default.
- `MetaM.toIO`, `Array.findIdx?`, `Array.qsort`, `String.trimLeft` and `TheoremVal.value` are
  assumed to have their usual signatures; a deprecation warning does not stop `--run`.

## First run (by the trial author, before the preregistration commit)

The script did not compile on Lean v4.36.0 as first written: `String.trimLeft` does not exist and `Options.setNat` does not exist. Two mechanical API fixes were made, with no change of behaviour intended: each line is trimmed with `dropWhile Char.isWhitespace`, and the width is set with `Options.set`. After that, `lake env lean --run StmtDiff.lean Evidentc.Realization.Select` exited 0 and printed 554 lines, 23 of them value lines (every listed constant was found).
