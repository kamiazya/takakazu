#!/usr/bin/env python3
"""Create the files that every new experiment starts with.

Usage: new-experiment.py NAME [--destination D]... [--scope TEXT] [--root REPO_ROOT]
       new-experiment.py self-test [--root REPO_ROOT]

NAME is the directory name: lowercase letters, digits and hyphens. The script writes
`experiments/NAME/` and nothing else, unless `--destination` is given:

  lean-toolchain      a copy of the root file
  lakefile.toml       the package NAME (named as the directory), which requires the shared
                      evidentc library by path, with the library <CamelName>
  lake-manifest.json  the manifest that Lake writes for that lakefile
  <CamelName>.lean    one theorem to replace
  Axioms.lean         `#print axioms` for that theorem
  check.sh            the blocks that the experiments share: the frame (arguments, PATH, the
                      trap that names the failed step), the builds of evident-std and of the
                      shared library on their own, the build of the package, the search for
                      native_decide in every Lean file of the directory and the shared check
                      of axiom reports, every Lean process under a bound of 4 GiB of virtual
                      memory
  ci.json             `{"tools": []}`: the check runs Lean and Python only
  README.md           the headings to fill in

It leaves out what differs between experiments: a generator (Main.lean), vectors, tested
claims (tested-claims.txt), a cost (cost.json), mutants. Copy those from an experiment
that has them; `python3 -I scripts/lint-experiments.py --strict .` then reports what the
copy lacks or contradicts.

  --destination D  Also add the unit `NAME/package` to governance/units.json, to be assessed
                   for the destination D, one of the table of Destinations of
                   docs/placement-policy.md (a destination here is a proposal, not a
                   decision). May be given more than once. Without
                   it the script prints the entry to add; `experiments/placement-policy/
                   check.sh` fails while an experiment with a check.sh has no unit.
  --scope TEXT     The `scope` of that unit: one sentence on what the package holds. Required
                   with --destination.
  --root REPO_ROOT The repository to write to. Default: the repository of this script.

Exit codes: 0 when the files were written; 1 when nothing was written because NAME is not a
valid name, `experiments/NAME` exists, the repository has no `lean-toolchain`, a destination
is not one that docs/placement-policy.md defines, the scope is not valid text (an argument
with a byte that is not UTF-8), governance/units.json cannot be extended without changing
its other lines (it is not what json.dumps writes with indent 1, or its "units" is not a
list), or a file could not be written; 2 for wrong usage. The files are written to
`experiments/.NAME.new-<pid>` and renamed at the end, and that directory is removed on a
failure, so no run leaves `experiments/NAME` with some of its files. Only a process that is
killed leaves the directory with the other name behind.

`self-test` copies the experiments of the repository (the files git would track, not build
output) and its governance/units.json to a temporary directory, creates an experiment there,
and fails unless: the lint (scripts/lint-experiments.py) reports no finding of any code for
the new experiment and no finding that it did not report before; scripts/experiments-matrix.py
accepts its ci.json; the count that check.sh passes to the shared check equals the number of
`#print axioms` lines; governance/units.json of the repository is in a layout that the script
reproduces; check.sh is valid bash, runs Lean under the bound of 4 GiB (read from
check.sh, not from the lint's table) and searches a module directory and a Main.lean for
native_decide, and no build output; the unit is added and every other line of units.json is
unchanged; and an invalid name, an existing directory, a missing scope, a destination that
the policy does not define, a scope that is not valid text, a "units" that is not a list, a
file that cannot be written and a units.json that cannot be replaced are each refused for
that reason (the text of the refusal is compared), writing nothing. It runs no Lean: that the
package builds and that its check.sh passes is checked by running that check.sh.
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

NAME = re.compile(r"[a-z0-9]+(-[a-z0-9]+)*")
# The bound of virtual memory of every Lean process, in KiB (4 GiB), as in the experiments
# that do not use mathlib.
MEM_KIB = 4194304

CHECK_SH = r"""#!/usr/bin/env bash
# Run the checks of the @NAME@ experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs (Lean core
# and evidentc, no mathlib, every Lean process under a bound of 4 GiB of virtual memory); no
# native_decide; and the axioms of the theorems (none may trust Lean.ofReduceBool).
#
# Usage: bash experiments/@NAME@/check.sh
set -euo pipefail

case "${1:-}" in
  "") ;;
  *) echo "usage: check.sh" >&2; exit 2 ;;
esac

cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
# Lean elaborates the theorems of a module in parallel threads; each thread's malloc arena
# reserves address space, which counts against the bound of ulimit -v below. Two arenas keep
# the reservation within the bound without limiting the threads.
export MALLOC_ARENA_MAX=2

current=""
on_exit() {
  status=$?
  if [ "$status" -ne 0 ]; then
    echo "FAIL: ${current:-setup} (exit code $status)" >&2
  fi
}
trap on_exit EXIT

step() {
  current="$1"
  echo "==> $1"
}

for tool in lake python3; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

mkdir -p out

step "lake build of evident-std alone (std/, Lean core only)"
(cd ../../std && lake build)

# The memory bound of every Lean process (ulimit -v, in KiB).
mem_kib=@MEM_KIB@
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(cd ../.. && ulimit -v "$mem_kib" && lake build)

step "lake build (checks the proofs), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_kib" && lake build)

step "no native_decide in the sources"
# Every Lean file of the experiment, also a module directory or a Main.lean added later.
if grep -rn "native_decide" --include='*.lean' --exclude-dir=.lake .; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$(ulimit -v "$mem_kib" && lake env lean Axioms.lean)
echo "$axioms"
# --count is the number of `#print axioms` lines of Axioms.lean. No proof here may trust the
# compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 1 <<<"$axioms"

current=""
echo "All @NAME@ checks passed."
"""

LAKEFILE = """# @CAMEL@: say here what the package holds and what it depends on.
name = "@NAME@"
defaultTargets = ["@CAMEL@"]

# The shared evidentc library at the repository root (no mathlib).
[[require]]
name = "evidentc"
path = "../.."

[[lean_lib]]
name = "@CAMEL@"
"""

# What Lake v4.19.0 writes for the lakefile above (a package name with a hyphen is quoted).
MANIFEST = """{"version": "1.1.0",
 "packagesDir": ".lake/packages",
 "packages":
 [{"type": "path",
   "scope": "",
   "name": "evidentc",
   "manifestFile": "lake-manifest.json",
   "inherited": false,
   "dir": "./../..",
   "configFile": "lakefile.toml"},
  {"type": "path",
   "scope": "",
   "name": "«evident-std»",
   "manifestFile": "lake-manifest.json",
   "inherited": true,
   "dir": "./../.././std",
   "configFile": "lakefile.toml"}],
 "name": "@LAKE_NAME@",
 "lakeDir": ".lake"}
"""

LIBRARY = """/-! Replace this theorem with the model and its theorems. List every theorem that a claim
names in Axioms.lean, one `#print axioms` line each, and keep `--count` in check.sh equal
to the number of those lines. -/

namespace @CAMEL@

theorem replace_me : (1 : Nat) + 1 = 2 := rfl

end @CAMEL@
"""

AXIOMS = """import @CAMEL@

#print axioms @CAMEL@.replace_me
"""

README = """# @NAME@

State the question of the experiment and what it shows.

## Claims

Each claim with its status: proven (with the theorem name), tested (with the tools, their
versions, the platform and the numbers of inputs), assumed, unknown or refuted.

## Running

```sh
bash experiments/@NAME@/check.sh
```
"""

FILES = (("check.sh", CHECK_SH), ("lakefile.toml", LAKEFILE), ("lake-manifest.json", MANIFEST),
         ("@CAMEL@.lean", LIBRARY), ("Axioms.lean", AXIOMS), ("README.md", README))


class Refused(Exception):
    """Nothing was written."""


class Stopped(Exception):
    """A case of the self-test failed and the cases after it cannot run."""


def camel(name):
    return "".join(part.capitalize() for part in name.split("-"))


def unit_entry(name, destinations, scope):
    return {"unit": f"{name}/package", "experiment": name,
            "destinations": list(destinations), "scope": scope}


def add_unit(path, entry):
    """The text of units.json with `entry` appended, every other line unchanged."""
    try:
        # newline="": a file with CRLF line ends is compared as it is, not as if it had LF.
        with path.open(encoding="utf-8", newline="") as file:
            text = file.read()
        data = json.loads(text)
        units = data["units"]
    except (OSError, ValueError, KeyError, TypeError) as error:
        raise Refused(f"{path}: cannot be read as units.json: {error}") from None
    if not isinstance(units, list):
        raise Refused(f'{path}: "units" is not a list, so no unit can be appended to it')

    def layout(ascii_only):
        return json.dumps(data, indent=1, ensure_ascii=ascii_only) + "\n"

    # The file is written as it is found: with the characters outside ASCII as themselves
    # (as the file of this repository has them) or, failing that, as \u escapes. A file of
    # ASCII only fits both, and the order here gives it the first.
    for ascii_only in (False, True):
        if layout(ascii_only) == text:
            break
    else:
        raise Refused(f"{path}: not in a layout this script reproduces (json.dumps with indent "
                      "1 and LF line ends, the characters outside ASCII either all as themselves "
                      "or all as \\u escapes), so appending would change other lines; add the "
                      "unit by hand")
    if any(isinstance(u, dict) and u.get("unit") == entry["unit"] for u in units):
        raise Refused(f"{path}: the unit {entry['unit']} exists")
    units.append(entry)
    return layout(ascii_only)


def policy_destinations(root):
    """The destinations that docs/placement-policy.md defines: the first column of the table
    of its section Destinations, which experiments/placement-policy/check.sh compares with
    the machine form in governance/."""
    path = Path(root) / "docs" / "placement-policy.md"
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, ValueError) as error:
        raise Refused(f"{path}: cannot read the destinations: {error}") from None
    section = re.search(r"^## Destinations\n(.*?)(?=^## |\Z)", text, re.M | re.S)
    names = set(re.findall(r"^\| `([a-z0-9-]+)` \|", section[1], re.M)) if section else set()
    if not names:
        raise Refused(f"{path}: no table of destinations in a section Destinations")
    return names


def create(root, name, destinations=(), scope=None):
    """Write experiments/NAME under `root`; return the lines to print."""
    root = Path(root)
    if not NAME.fullmatch(name):
        raise Refused(f"{name!r} is not a name of lowercase letters, digits and single hyphens")
    if not camel(name)[0].isalpha():
        raise Refused(f"{name!r} starts with a digit, so it gives no Lean module name")
    target = root / "experiments" / name
    if target.exists():
        raise Refused(f"{target} exists")
    toolchain = root / "lean-toolchain"
    if not toolchain.is_file():
        raise Refused(f"{toolchain}: no such file (is {root} the repository root?)")
    if destinations and not scope:
        raise Refused("--destination needs --scope: one sentence on what the package holds")
    if scope and not destinations:
        raise Refused("--scope needs --destination")
    # A byte of an argument that is not UTF-8 arrives as a lone surrogate, which no file of
    # UTF-8 can hold; as a \\u escape it would be in units.json, where no reader expects it.
    if scope and re.search("[\ud800-\udfff]", scope):
        raise Refused("--scope is not valid text: it has a byte that is not UTF-8")
    units_path = root / "governance" / "units.json"
    units_text = None
    if destinations:
        defined = policy_destinations(root)
        unknown = [d for d in destinations if d not in defined]
        if unknown:
            raise Refused(f"no destination {', '.join(unknown)}: docs/placement-policy.md "
                          f"defines {', '.join(sorted(defined))}")
        units_text = add_unit(units_path, unit_entry(name, destinations, scope))

    values = {"@NAME@": name, "@CAMEL@": camel(name), "@MEM_KIB@": str(MEM_KIB),
              "@LAKE_NAME@": f"«{name}»" if "-" in name else name}

    def fill(text):
        for key, value in values.items():
            text = text.replace(key, value)
        return text

    # Everything is written beside its place and renamed there at the end, so that a failure
    # on the way leaves neither a directory with some of the files nor a part of units.json.
    staged = target.with_name(f".{name}.new-{os.getpid()}")
    units_staged = units_path.with_name(f".units.json.new-{os.getpid()}")
    moved = False
    try:
        staged.mkdir(parents=True)
        shutil.copyfile(toolchain, staged / "lean-toolchain")
        for file, text in FILES:
            (staged / fill(file)).write_text(fill(text), encoding="utf-8")
        (staged / "ci.json").write_text('{\n  "tools": []\n}\n', encoding="utf-8")
        (staged / "check.sh").chmod(0o755)
        if units_text is not None:
            with units_staged.open("w", encoding="utf-8", newline="") as file:
                file.write(units_text)
        staged.rename(target)
        moved = True
        if units_text is not None:
            units_staged.replace(units_path)
    except BaseException:
        shutil.rmtree(target if moved else staged, ignore_errors=True)
        units_staged.unlink(missing_ok=True)
        raise
    lines = [f"created experiments/{name}/: " + ", ".join(sorted(p.name for p in target.iterdir()))]
    if units_text is not None:
        lines.append(f"added the unit {name}/package to governance/units.json")
    else:
        entry = json.dumps(unit_entry(name, ["<destination>"], "<one sentence>"))
        lines.append(f'add a unit to "units" of governance/units.json, or '
                     f"experiments/placement-policy/check.sh fails: {entry}")
    lines += ["next:",
              f"  bash experiments/{name}/check.sh",
              "  python3 -I scripts/lint-experiments.py --strict . "
              f"| grep -E '^[EWX]-[a-z0-9-]+ {name}:'   # no line: nothing differs from the others",
              "  python3 -I scripts/experiments-matrix.py . > /dev/null",
              f"  git add experiments/{name} governance/units.json",
              "  bash experiments/placement-policy/check.sh   # the unit, the lakefile, the lint; "
              "it reads a new experiment only once git tracks it"]
    return lines


def tracked_copy(root, repo):
    """Copy to `repo` what the lint and the matrix read of `root`: the experiments without
    build output, the root toolchain and governance/units.json."""
    shutil.copytree(root / "experiments", repo / "experiments",
                    ignore=shutil.ignore_patterns(".lake", "out", "target"))
    shutil.copyfile(root / "lean-toolchain", repo / "lean-toolchain")
    (repo / "docs").mkdir()
    shutil.copyfile(root / "docs" / "placement-policy.md", repo / "docs" / "placement-policy.md")
    (repo / "governance").mkdir()
    shutil.copyfile(root / "governance" / "units.json", repo / "governance" / "units.json")


def findings(scripts, repo):
    """The finding lines of the lint on `repo`, as a set."""
    p = subprocess.run([sys.executable, "-I", str(scripts / "lint-experiments.py"), str(repo)],
                       capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"lint-experiments.py exited {p.returncode}: {p.stderr.strip()}")
    return {line for line in p.stdout.splitlines() if re.match(r"[EWX]-[a-z0-9-]+ ", line)}


def self_test(root):
    failures, refusals = [], []
    try:
        run_cases(Path(root), failures, refusals)
    except Exception as error:
        # A case that raises is one more failure in the list, after those found before it.
        failures.append(str(error) if isinstance(error, Stopped)
                        else f"stopped by {type(error).__name__}: {error}")
    for failure in failures:
        print(f"self-test: {failure}", file=sys.stderr)
    if failures:
        return 1
    print("new-experiment.py self-test passed: the created experiment is clean for the lint and "
          f"the matrix; {len(refusals)} refusals wrote nothing")
    return 0


def run_cases(root, failures, refusals):
    """The cases of the self-test: append what fails to `failures`, and the name of each
    refusal that was tried to `refusals`."""
    scripts = Path(__file__).resolve().parent
    name, lib = "zz-scaffold-test", "ZzScaffoldTest"

    def expect_refused(what, message, repo, *args, error=Refused, **kwargs):
        """`create` fails with an `error` whose text matches `message`, the reason that this
        case is about and no other, and writes nothing."""
        refusals.append(what)
        before = sorted(str(p) for p in repo.rglob("*"))
        units = (repo / "governance" / "units.json").read_bytes()
        try:
            create(repo, *args, **kwargs)
            failures.append(f"{what}: not refused")
        except Exception as refused:  # any other error is this case's failure, by its name
            if not isinstance(refused, error):
                failures.append(f"{what}: refused with {type(refused).__name__} ({refused}), "
                                f"expected {error.__name__}")
            elif not re.search(message, str(refused)):
                failures.append(f"{what}: refused for another reason: {refused}")
        if (sorted(str(p) for p in repo.rglob("*")) != before
                or (repo / "governance" / "units.json").read_bytes() != units):
            failures.append(f"{what}: refused, but something was written")

    def created(what, *args):
        """`create` succeeds; when it does not, the cases that read its files cannot run, and
        the self-test stops with the name of this case."""
        try:
            return create(repo, *args)
        except Exception as error:
            raise Stopped(f"{what}: {type(error).__name__}: {error}") from None

    with tempfile.TemporaryDirectory() as tmp:
        repo = Path(tmp) / "repo"
        repo.mkdir()
        tracked_copy(root, repo)
        before = findings(scripts, repo)
        units_file = repo / "governance" / "units.json"
        units_before = units_file.read_bytes().decode("utf-8")

        # The file of the repository is in a layout that the script reproduces. When it is
        # not, that is the one failure to report: the cases below then run on the same units
        # in the layout of the script, so that each still tests the refusal it is about.
        try:
            add_unit(units_file, unit_entry(name, ["retain"], "a scope"))
        except Refused as refused:
            failures.append(f"governance/units.json of the repository: {refused}")
            units_before = json.dumps(json.loads(units_before), indent=1, ensure_ascii=False) + "\n"
            units_file.write_bytes(units_before.encode("utf-8"))

        # add_unit on files of its own, so that these cases do not depend on what the file of
        # the repository happens to hold: characters outside ASCII stay as the file has them,
        # a file of ASCII only, which fits both layouts, gets them as themselves, and a layout
        # that json.dumps does not reproduce is refused.
        sample = {"schema": "s", "units": [unit_entry("a", ["retain"], "over \u2102 and \u00e9")]}
        entry = unit_entry(name, ["retain"], "a scope with \u2102")
        scratch = Path(tmp) / "units.json"
        for what, text, written in (
                ("characters outside ASCII as themselves",
                 json.dumps(sample, indent=1, ensure_ascii=False) + "\n", "\u2102"),
                ("characters outside ASCII as \\u escapes", json.dumps(sample, indent=1) + "\n",
                 "\\u2102"),
                ("ASCII only", json.dumps({"schema": "s", "units": [unit_entry("a", ["retain"], "b")]},
                                          indent=1) + "\n", "\u2102")):
            scratch.write_bytes(text.encode("utf-8"))
            try:
                got = add_unit(scratch, entry)
            except Refused as refused:
                failures.append(f"add_unit, {what}: {refused}")
                continue
            old, new = text.splitlines(), got.splitlines()
            if (json.loads(got)["units"][-1] != entry or new[:len(old) - 3] != old[:-3]
                    or new[-2:] != old[-2:]):
                failures.append(f"add_unit, {what}: lines other than those of the new unit changed")
            if f"a scope with {written}\"" not in got:
                failures.append(f"add_unit, {what}: the character outside ASCII of the new unit "
                                f"is not written as {written!a}")
        raw = json.dumps(sample, indent=1, ensure_ascii=False) + "\n"
        cases = [
            ("CRLF line ends", raw.replace("\n", "\r\n"), "not in a layout"),
            ("no newline at the end", raw[:-1], "not in a layout"),
            ("indent 2", json.dumps(sample, indent=2, ensure_ascii=False) + "\n", "not in a layout"),
            ("one character as itself and one as an escape", raw.replace("\u00e9", "\\u00e9"),
             "not in a layout")]
        # "units" of every JSON type but a list, in the layout of the script, so that the
        # refusal is about the type.
        cases += [(f'"units" that is {kind}',
                   json.dumps({"schema": "s", "units": value}, indent=1) + "\n",
                   '"units" is not a list')
                  for kind, value in (("a string", "a/package"), ("an object", {"unit": "a/package"}),
                                      ("null", None), ("a number", 3))]
        for what, text, message in cases:
            scratch.write_bytes(text.encode("utf-8"))
            refusals.append(f"add_unit, {what}")
            try:
                add_unit(scratch, entry)
                failures.append(f"add_unit, {what}: not refused")
            except Refused as refused:
                if message not in str(refused):
                    failures.append(f"add_unit, {what}: refused for another reason: {refused}")
            except Exception as error:
                failures.append(f"add_unit, {what}: not refused, but {type(error).__name__}: {error}")

        expect_refused("a name with an uppercase letter", "is not a name of", repo, "Bad-Name")
        expect_refused("a name with two hyphens in a row", "is not a name of", repo, "bad--name")
        expect_refused("a name that starts with a digit", "starts with a digit", repo, "2d-grid")
        expect_refused("a destination without a scope", "--destination needs --scope", repo,
                       name, ["model-kernel"])
        expect_refused("a scope without a destination", "--scope needs --destination", repo,
                       name, scope="a scope")
        existing = sorted(p.parent.name for p in (repo / "experiments").glob("*/check.sh"))[0]
        expect_refused("an existing experiment", rf"experiments/{existing} exists$", repo,
                       existing)
        expect_refused("a destination that the policy does not define",
                       "^no destination bogus-destination: ", repo, name,
                       ["model-kernel", "bogus-destination"], "a scope")
        # A lone surrogate is what Python makes of a byte of an argument that is not UTF-8;
        # it cannot be written to a file of UTF-8.
        expect_refused("a scope that is not valid text", "--scope .* not valid text", repo,
                       name, ["model-kernel"], "a scope \udcff")
        # The destinations are read from the table of the policy: every destination that
        # governance/units.json uses is one of them.
        used = {d for u in json.loads(units_before)["units"] for d in u["destinations"]}
        if not used or not used <= policy_destinations(repo):
            failures.append(f"units.json uses the destinations {sorted(used)}, the policy "
                            f"defines {sorted(policy_destinations(repo))}")
        policy = repo / "docs" / "placement-policy.md"
        policy.rename(policy.with_name("moved.md"))
        expect_refused("a destination when the policy cannot be read",
                       "cannot read the destinations", repo, name,
                       ["model-kernel"], "a scope")
        policy.with_name("moved.md").rename(policy)
        # A failure while the files are written leaves nothing: neither a directory with
        # some of the files nor a changed units.json.
        global FILES
        files = FILES
        FILES = FILES[:3] + (("no-such-directory/file", ""),) + FILES[3:]
        try:
            expect_refused("a file that cannot be written", "no-such-directory", repo, name,
                           ["model-kernel"],
                           "a scope", error=OSError)
        finally:
            FILES = files
        # The same when the last step fails, the replacement of units.json: by then the
        # directory has its final name and the new units.json is written beside the old one.
        replace = Path.replace

        def no_replace(self, target):
            raise OSError(f"cannot replace {target}")

        Path.replace = no_replace
        try:
            expect_refused("a units.json that cannot be replaced", "cannot replace .*units.json$",
                           repo, name, ["model-kernel"], "a scope", error=OSError)
        finally:
            Path.replace = replace

        created("an experiment with two destinations", name, ["model-kernel", "retain"], "a scope")
        d = repo / "experiments" / name
        want = {"Axioms.lean", "README.md", f"{lib}.lean", "check.sh", "ci.json",
                "lake-manifest.json", "lakefile.toml", "lean-toolchain"}
        if {p.name for p in d.iterdir()} != want:
            failures.append(f"files: {sorted(p.name for p in d.iterdir())}, expected {sorted(want)}")
        leftover = [p.name for p in d.iterdir() if "@" in p.read_text(encoding="utf-8")]
        if leftover:
            failures.append(f"a placeholder is left in {leftover}")
        if (d / "lean-toolchain").read_bytes() != (root / "lean-toolchain").read_bytes():
            failures.append("lean-toolchain differs from the root file")

        # The lint: nothing about the new experiment, and nothing new about the others.
        after = findings(scripts, repo)
        if after != before:
            failures.append(f"the lint reports after the creation: {sorted(after - before)}; "
                            f"no longer: {sorted(before - after)}")
        if any(re.match(rf"\S+ {name}:", line) for line in after):
            failures.append("the lint reports the new experiment")

        # The memory bound, read from check.sh itself and not from the lint's table: every Lean
        # run of the package and of the shared library is under the one bound of 4 GiB, and
        # no theorem is allowed to trust the compiler.
        check = (d / "check.sh").read_text(encoding="utf-8")
        runs = [line for line in check.splitlines()
                if re.search(r"\blake (build|env)\b", line)
                and not re.match(r"\s*(#|step |\(cd \.\./\.\./std )", line)]
        unbound = [line for line in runs if 'ulimit -v "$mem_kib" && ' not in line]
        if len(runs) != 3 or unbound:
            failures.append(f"check.sh has {len(runs)} Lean runs beside that of evident-std, "
                            f"expected 3, all under the bound; not under it: {unbound}")
        if re.findall(r"^mem\w*_kib=(\d+)$", check, re.M) != [str(4 * 1024 * 1024)]:
            failures.append("check.sh does not set the one bound of 4 GiB (mem_kib=4194304)")
        if "--native" in check:
            failures.append("check.sh allows a theorem to trust the compiler (--native)")

        # The search for native_decide reads every Lean file of the experiment, also a module
        # directory and a Main.lean added later, and no build output.
        search = re.findall(r"^if (grep .*native_decide.*); then$", check, re.M)

        def found():
            p = subprocess.run(["bash", "-c", search[0]], cwd=d, capture_output=True, text=True)
            return p.returncode, p.stdout

        if len(search) != 1:
            failures.append(f"check.sh has {len(search)} searches for native_decide")
        else:
            if found()[0] != 1:
                failures.append(f"the search for native_decide finds one as created: {found()}")
            (d / ".lake" / "build").mkdir(parents=True)
            (d / ".lake" / "build" / "Old.lean").write_text("by native_decide\n")
            if found()[0] != 1:
                failures.append("the search for native_decide reads .lake")
            shutil.rmtree(d / ".lake")
            (d / lib).mkdir()
            for added in (d / lib / "Sub.lean", d / "Main.lean", d / f"{lib}.lean"):
                saved = added.read_text(encoding="utf-8") if added.exists() else None
                added.write_text((saved or "") + "example : 1 = 1 := by native_decide\n",
                                 encoding="utf-8")
                code, out = found()
                if code != 0 or added.name not in out:
                    failures.append("the search for native_decide does not find one in "
                                    f"{added.relative_to(d)} (exit code {code})")
                if saved is None:
                    added.unlink()
                else:
                    added.write_text(saved, encoding="utf-8")
            (d / lib).rmdir()

        # The count of the shared check equals the number of `#print axioms` lines.
        counts = re.findall(r"check-axioms\.py check --count (\d+)", check)
        printed = re.findall(r"^#print axioms \S+$", (d / "Axioms.lean").read_text(encoding="utf-8"), re.M)
        if counts != [str(len(printed))] or not printed:
            failures.append(f"check.sh counts {counts}, Axioms.lean prints {len(printed)}")
        p = subprocess.run(["bash", "-n", str(d / "check.sh")], capture_output=True, text=True)
        if p.returncode != 0:
            failures.append(f"check.sh is not valid bash: {p.stderr.strip()}")
        p = subprocess.run(["bash", str(d / "check.sh"), "--unknown"], capture_output=True, text=True)
        if p.returncode != 2:
            failures.append(f"check.sh with an argument exited {p.returncode}, expected 2")

        # ci.json and the name, through the script that CI runs.
        p = subprocess.run([sys.executable, "-I", str(scripts / "experiments-matrix.py"), str(repo)],
                           capture_output=True, text=True)
        if p.returncode != 0 or f'"{name}"' not in p.stdout:
            failures.append(f"experiments-matrix.py: exit code {p.returncode}: {p.stderr.strip()}")

        # units.json: the unit at the end, every other line unchanged.
        units_after = units_file.read_bytes().decode("utf-8")
        added = json.loads(units_after)["units"]
        if added[:-1] != json.loads(units_before)["units"] or added[-1] != unit_entry(
                name, ["model-kernel", "retain"], "a scope"):
            failures.append("units.json: the unit is not appended to the unchanged list")
        old, new = units_before.splitlines(), units_after.splitlines()
        if not (len(new) > len(old) and new[:len(old) - 3] == old[:-3] and new[-2:] == old[-2:]):
            failures.append("units.json: lines other than those of the new unit changed")

        # Without a destination: units.json is untouched and the entry is printed.
        lines = created("an experiment without a destination", "zz-second")
        if (repo / "governance" / "units.json").read_text(encoding="utf-8") != units_after:
            failures.append("units.json changed without --destination")
        if not any('"unit": "zz-second/package"' in line for line in lines):
            failures.append("the entry to add is not printed")
        if any(re.match(r"\S+ zz-second:", line) for line in findings(scripts, repo)):
            failures.append("the lint reports the experiment created without a destination")

        # The unit of a directory that is gone is not added a second time.
        shutil.rmtree(d)
        expect_refused("a unit that exists", rf"the unit {name}/package exists$", repo, name,
                       ["retain"], "a scope")

        # units.json in another layout is not rewritten.
        (repo / "governance" / "units.json").write_text(
            json.dumps(json.loads(units_after), indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        expect_refused("units.json in another layout", "not in a layout", repo, "zz-third",
                       ["retain"], "a scope")


def main(argv):
    parser = argparse.ArgumentParser(prog="new-experiment.py", allow_abbrev=False)
    parser.add_argument("name", help="the directory name, or self-test")
    parser.add_argument("--destination", action="append", default=[])
    parser.add_argument("--scope")
    parser.add_argument("--root", default=str(Path(__file__).resolve().parent.parent))
    args = parser.parse_args(argv)
    if args.name == "self-test":
        if args.destination or args.scope:
            parser.error("self-test takes --root only")
        return self_test(args.root)
    try:
        lines = create(args.root, args.name, args.destination, args.scope)
    except (Refused, OSError) as refused:
        print(f"new-experiment.py: {refused}", file=sys.stderr)
        return 1
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
