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
                      of axiom reports, every Lean process under a bound of 3 GiB of resident
                      memory (scripts/lean-mem.py)
  ci.json             `{"tools": []}`: the check runs Lean and Python only
  README.md           the headings to fill in

It leaves out what differs between experiments: a generator (Main.lean), vectors, tested
claims (tested-claims.txt), a cost (cost.json), mutants. Copy those from an experiment
that has them; `python3 -I scripts/lint-experiments.py --strict .` then reports what the
copy lacks or contradicts.

  --destination D  Also add the unit `NAME/package`, as the file
                   governance/units/NAME/package.json, to be assessed
                   for the destination D, one of the table of Destinations of
                   docs/placement-policy.md (a destination here is a proposal, not a
                   decision). May be given more than once. Without
                   it the script prints the entry to add; `experiments/placement-policy/
                   check.sh` fails while an experiment with a check.sh has no unit.
  --scope TEXT     The `scope` of that unit: one sentence on what the package holds. Required
                   with --destination.
  --root REPO_ROOT The repository to write to. Default: the repository of this script.

Exit codes: 0 when the files were written; 1 when nothing was written because NAME is not a
valid name, `experiments/NAME` exists (other than as below), the skeleton would write a
PREREGISTRATION.md, the repository has no `lean-toolchain`, a destination
is not one that docs/placement-policy.md defines, the scope is not valid text (an argument
with a byte that is not UTF-8), governance/units/NAME/package.json exists, or a file could
not be written; 2 for wrong usage. The files are written to `experiments/.NAME.new-<pid>`
(and the unit beside its place) and renamed at the end, and what was written is removed on
a failure, so no run leaves `experiments/NAME` with some of its files or a unit without its
experiment. Only a process that is killed leaves a file or directory with the other name
behind, and, beside a pre-registration (below), some of the files in `experiments/NAME`; there
an interrupt at the moment a file is moved can also leave that file.

A pre-registration may be committed alone, before any code, as
`experiments/NAME/PREREGISTRATION.md`. When `experiments/NAME` is a directory (not a symbolic
link) whose one entry, hidden ones counted, is a regular file of that name, the files are
moved into it one by one beside the pre-registration, which is never read, changed or
removed; a failure removes the files that were moved and leaves the directory with the
pre-registration alone. Any other `experiments/NAME` is refused.

`self-test` copies the experiments of the repository (the files git would track, not build
output) and its governance/units/ to a temporary directory, creates an experiment there,
and fails unless: the lint (scripts/lint-experiments.py) reports no finding of any code for
the new experiment and no finding that it did not report before; scripts/experiments-matrix.py
accepts its ci.json; the count that check.sh passes to the shared check equals the number of
`#print axioms` lines; every unit file of the repository is in the format that the script
writes; check.sh is valid bash, runs Lean under the bound of 3 GiB (read from
check.sh, not from the lint's table) and searches a module directory and a Main.lean for
native_decide, and no build output; the unit is added as its own file and no other file of
governance/units/ changes; an experiment is created beside a pre-registration that is the
directory's one entry, which is byte for byte the same afterwards, and the lint does not
report it; and an invalid name, an existing directory, a directory with a pre-registration
and another file, with a pre-registration that is a symbolic link or with another file only,
a skeleton with a PREREGISTRATION.md, a missing scope,
a destination that the policy does not define, a scope that is not valid text, a unit that
exists, a file that cannot be written and a unit file that cannot be moved into place (also
beside a pre-registration) are each refused for that reason (the text of the refusal is
compared), writing nothing. It runs no Lean: that the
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
# The pre-registration of an experiment, which may be committed alone before the script runs.
PREREGISTRATION = "PREREGISTRATION.md"
# The bound of resident memory of every Lean process, in KiB (3 GiB), for an experiment that
# does not use mathlib (scripts/lean-mem.py, with its bound of 16 GiB of virtual memory).
RSS_KIB = 3145728

CHECK_SH = r"""#!/usr/bin/env bash
# Run the checks of the @NAME@ experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs (Lean core
# and evidentc, no mathlib, every Lean process under a bound of 3 GiB of resident memory); no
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
# reserves address space, which counts against the bound of virtual memory below. Two arenas keep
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

# The memory bound of every Lean process: resident memory, in KiB (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over it).
rss_kib=@RSS_KIB@
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../.. && $lean_mem "$rss_kib" -- lake build)

step "lake build (checks the proofs), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" -- lake build

step "no native_decide in the sources"
# Every Lean file of the experiment, also a module directory or a Main.lean added later.
if grep -rn "native_decide" --include='*.lean' --exclude-dir=.lake .; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" -- lake env lean Axioms.lean)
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


def unit_text(entry):
    """The text of a unit's file, in the format of governance/units/: json.dumps with indent
    1, the characters outside ASCII as themselves, and a final newline."""
    return json.dumps(entry, indent=1, ensure_ascii=False) + "\n"


def unit_path(root, entry):
    """governance/units/<experiment>/<name>.json, the file of the unit <experiment>/<name>."""
    return Path(root) / "governance" / "units" / f"{entry['unit']}.json"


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
    # A pre-registration is committed alone, before the code, in the directory of its
    # experiment: the files are added beside it when it is a regular file and the only entry.
    prereg = (target.is_dir() and not target.is_symlink()
              and [p.name for p in target.iterdir()] == [PREREGISTRATION]
              and (target / PREREGISTRATION).is_file()
              and not (target / PREREGISTRATION).is_symlink())
    if (target.exists() or target.is_symlink()) and not prereg:
        raise Refused(f"{target} exists")
    toolchain = root / "lean-toolchain"
    if not toolchain.is_file():
        raise Refused(f"{toolchain}: no such file (is {root} the repository root?)")
    if destinations and not scope:
        raise Refused("--destination needs --scope: one sentence on what the package holds")
    if scope and not destinations:
        raise Refused("--scope needs --destination")
    # A byte of an argument that is not UTF-8 arrives as a lone surrogate, which no file of
    # UTF-8 can hold; as a \\u escape it would be in the unit's file, where no reader expects it.
    if scope and re.search("[\ud800-\udfff]", scope):
        raise Refused("--scope is not valid text: it has a byte that is not UTF-8")
    entry = unit_entry(name, destinations, scope)
    units_path = unit_path(root, entry)
    units_text = None
    if destinations:
        defined = policy_destinations(root)
        unknown = [d for d in destinations if d not in defined]
        if unknown:
            raise Refused(f"no destination {', '.join(unknown)}: docs/placement-policy.md "
                          f"defines {', '.join(sorted(defined))}")
        if not units_path.parent.parent.is_dir():
            raise Refused(f"{units_path.parent.parent}: no such directory, so the unit has no place")
        if units_path.exists() or units_path.is_symlink():
            raise Refused(f"{units_path}: the unit {entry['unit']} exists")
        units_text = unit_text(entry)

    values = {"@NAME@": name, "@CAMEL@": camel(name), "@RSS_KIB@": str(RSS_KIB),
              "@LAKE_NAME@": f"«{name}»" if "-" in name else name}

    def fill(text):
        for key, value in values.items():
            text = text.replace(key, value)
        return text

    # No file of the skeleton may be the pre-registration, which the script never writes.
    if PREREGISTRATION in ["lean-toolchain", "ci.json"] + [fill(file) for file, _ in FILES]:
        raise Refused(f"the skeleton would write {PREREGISTRATION}, which it never touches")

    # Everything is written beside its place and renamed there at the end, so that a failure
    # on the way leaves neither a directory with some of the files nor a unit without them.
    staged = target.with_name(f".{name}.new-{os.getpid()}")
    units_staged = units_path.parent.parent / f".{name}.package.json.new-{os.getpid()}"
    # `placed`: the files moved into a directory that holds only a pre-registration, which a
    # failure removes, leaving the directory and the pre-registration as they were.
    moved, made, placed = False, False, []
    try:
        staged.mkdir(parents=True)
        shutil.copyfile(toolchain, staged / "lean-toolchain")
        for file, text in FILES:
            (staged / fill(file)).write_text(fill(text), encoding="utf-8")
        (staged / "ci.json").write_text('{\n  "tools": []\n}\n', encoding="utf-8")
        (staged / "check.sh").chmod(0o755)
        if units_text is not None:
            with units_staged.open("x", encoding="utf-8", newline="") as file:
                file.write(units_text)
        if prereg:
            # A link fails where a file exists, where a rename would replace it. The staged
            # directory is beside the target, on the same file system. A file is recorded
            # after it is linked: an interrupt in between can leave that one file behind, but
            # a file that was there is never recorded, so the clean-up never removes it.
            for file in sorted(staged.iterdir()):
                try:
                    os.link(file, target / file.name, follow_symlinks=False)
                except FileExistsError:
                    raise Refused(f"{target / file.name} exists") from None
                placed.append(target / file.name)
                file.unlink()
            staged.rmdir()
        else:
            staged.rename(target)
            moved = True
        if units_text is not None:
            made = not units_path.parent.exists()
            units_path.parent.mkdir(exist_ok=True)
            units_staged.replace(units_path)
    except BaseException:
        for file in placed:
            file.unlink(missing_ok=True)
        shutil.rmtree(target if moved else staged, ignore_errors=True)
        units_staged.unlink(missing_ok=True)
        if made:
            shutil.rmtree(units_path.parent, ignore_errors=True)
        raise
    lines = [f"created experiments/{name}/: " + ", ".join(sorted(p.name for p in target.iterdir()))]
    if units_text is not None:
        lines.append(f"added the unit {name}/package as governance/units/{name}/package.json")
    else:
        entry = json.dumps(unit_entry(name, ["<destination>"], "<one sentence>"))
        lines.append(f"add the unit as the file governance/units/{name}/package.json, in the "
                     "format of the others (json.dumps with indent 1), or "
                     f"experiments/placement-policy/check.sh fails: {entry}")
    lines += ["next:",
              f"  bash experiments/{name}/check.sh",
              "  python3 -I scripts/lint-experiments.py --strict . "
              f"| grep -E '^[EWX]-[a-z0-9-]+ {name}:'   # no line: nothing differs from the others",
              "  python3 -I scripts/experiments-matrix.py . > /dev/null",
              f"  git add experiments/{name} governance/units/{name}",
              "  bash experiments/placement-policy/check.sh   # the unit, the lakefile, the lint; "
              "it reads a new experiment only once git tracks it"]
    return lines


def tracked_copy(root, repo):
    """Copy to `repo` what the lint and the matrix read of `root`: the experiments without
    build output, the root toolchain and governance/units/."""
    shutil.copytree(root / "experiments", repo / "experiments",
                    ignore=shutil.ignore_patterns(".lake", "out", "target"))
    shutil.copyfile(root / "lean-toolchain", repo / "lean-toolchain")
    (repo / "docs").mkdir()
    shutil.copyfile(root / "docs" / "placement-policy.md", repo / "docs" / "placement-policy.md")
    (repo / "governance").mkdir()
    shutil.copytree(root / "governance" / "units", repo / "governance" / "units")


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
        units = units_of(repo)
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
                or units_of(repo) != units):
            failures.append(f"{what}: refused, but something was written")

    def units_of(repo):
        """The bytes of every file under governance/units/, by its path there."""
        top = repo / "governance" / "units"
        return {str(f.relative_to(top)): f.read_bytes() for f in sorted(top.rglob("*"))
                if f.is_file()}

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
        units_before = units_of(repo)

        # Every unit file of the repository is in the format that the script writes, and the
        # format keeps a character outside ASCII as itself.
        for rel, data in units_before.items():
            if data.decode("utf-8") != unit_text(json.loads(data)):
                failures.append(f"governance/units/{rel}: not in the format that the script writes")
        entry = unit_entry(name, ["retain"], "a scope with \u2102")
        text = unit_text(entry)
        if (json.loads(text) != entry or 'a scope with \u2102"' not in text
                or not text.startswith('{\n "unit": ') or not text.endswith('"\n}\n')):
            failures.append(f"unit_text: not json.dumps with indent 1 and the characters as "
                            f"themselves: {text!r}")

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
        # governance/units/ uses is one of them.
        used = {d for data in units_before.values() for d in json.loads(data)["destinations"]}
        if not used or not used <= policy_destinations(repo):
            failures.append(f"governance/units/ uses the destinations {sorted(used)}, the policy "
                            f"defines {sorted(policy_destinations(repo))}")
        policy = repo / "docs" / "placement-policy.md"
        policy.rename(policy.with_name("moved.md"))
        expect_refused("a destination when the policy cannot be read",
                       "cannot read the destinations", repo, name,
                       ["model-kernel"], "a scope")
        policy.with_name("moved.md").rename(policy)
        # A failure while the files are written leaves nothing: neither a directory with
        # some of the files nor a unit.
        global FILES
        files = FILES
        FILES = FILES[:3] + (("no-such-directory/file", ""),) + FILES[3:]
        try:
            expect_refused("a file that cannot be written", "no-such-directory", repo, name,
                           ["model-kernel"],
                           "a scope", error=OSError)
        finally:
            FILES = files
        # The same when the last step fails, the move of the unit's file to its place: by then
        # the directory has its final name, the unit's directory is made and its file is
        # written beside it.
        replace = Path.replace

        def no_replace(self, target):
            raise OSError(f"cannot replace {target}")

        Path.replace = no_replace
        try:
            expect_refused("a unit file that cannot be moved into place",
                           rf"cannot replace .*/{name}/package\.json$",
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
        # run of the package and of the shared library is under the one bound of 3 GiB, and
        # no theorem is allowed to trust the compiler.
        check = (d / "check.sh").read_text(encoding="utf-8")
        runs = [line for line in check.splitlines()
                if re.search(r"\blake (build|env)\b", line)
                and not re.match(r"\s*(#|step |\(cd \.\./\.\./std )", line)]
        unbound = [line for line in runs if '$lean_mem "$rss_kib" -- lake ' not in line]
        if len(runs) != 3 or unbound:
            failures.append(f"check.sh has {len(runs)} Lean runs beside that of evident-std, "
                            f"expected 3, all under the bound; not under it: {unbound}")
        if re.findall(r"^(?:mem\w*|rss)_kib=(\d+)$", check, re.M) != [str(3 * 1024 * 1024)]:
            failures.append("check.sh does not set the one bound of 3 GiB (rss_kib=3145728)")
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

        # The unit is a file of its own, and no other file of governance/units/ changed.
        units_after = units_of(repo)
        rel = f"{name}/package.json"
        if {k: v for k, v in units_after.items() if k != rel} != units_before:
            failures.append("governance/units/: a file other than that of the new unit changed")
        if units_after.get(rel, b"").decode("utf-8") != unit_text(
                unit_entry(name, ["model-kernel", "retain"], "a scope")):
            failures.append(f"governance/units/{rel}: not the unit in the format of the repository")

        # Without a destination: governance/units/ is untouched and the entry is printed.
        lines = created("an experiment without a destination", "zz-second")
        if units_of(repo) != units_after:
            failures.append("governance/units/ changed without --destination")
        if not any('"unit": "zz-second/package"' in line for line in lines):
            failures.append("the entry to add is not printed")
        if any(re.match(r"\S+ zz-second:", line) for line in findings(scripts, repo)):
            failures.append("the lint reports the experiment created without a destination")

        # A pre-registration committed alone: the experiment is created beside it, which is
        # the same afterwards, byte for byte; a directory that holds anything else is refused.
        pre_name, pre_lib = "zz-prereg", "ZzPrereg"
        pre = repo / "experiments" / pre_name
        pre_bytes = "# Pre-registration of ℂ\r\nwith no final newline".encode("utf-8")

        def prereg_dir(*others):
            """experiments/zz-prereg anew, with the pre-registration and the files `others`."""
            shutil.rmtree(pre, ignore_errors=True)
            pre.mkdir()
            (pre / PREREGISTRATION).write_bytes(pre_bytes)
            for other in others:
                (pre / other).write_text("other\n", encoding="utf-8")

        def prereg_unchanged(what, others=()):
            """The pre-registration is a regular file with its bytes, beside `others` only."""
            file = pre / PREREGISTRATION
            if ({p.name for p in pre.iterdir()} != {PREREGISTRATION, *others}
                    or file.is_symlink() or file.read_bytes() != pre_bytes):
                failures.append(f"{what}: the pre-registration is not left as it was: "
                                f"{sorted(p.name for p in pre.iterdir())}")

        exists = rf"experiments/{pre_name} exists$"
        for others, what in ((("notes.txt",), "a pre-registration and another file"),
                             ((".hidden",), "a pre-registration and a hidden file")):
            prereg_dir(*others)
            expect_refused(what, exists, repo, pre_name, ["model-kernel"], "a scope")
            prereg_unchanged(what, others)
        prereg_dir()
        (pre / "sub").mkdir()
        expect_refused("a pre-registration and a directory", exists, repo, pre_name)
        prereg_unchanged("a pre-registration and a directory", ("sub",))
        shutil.rmtree(pre)
        pre.mkdir()
        elsewhere = repo / "elsewhere.md"
        elsewhere.write_bytes(pre_bytes)
        (pre / PREREGISTRATION).symlink_to(elsewhere)
        expect_refused("a pre-registration that is a symbolic link", exists, repo, pre_name)
        elsewhere.unlink()
        shutil.rmtree(pre)
        pre.mkdir()
        (pre / "README.md").write_text("other\n", encoding="utf-8")
        expect_refused("a directory with another file only", exists, repo, pre_name)
        shutil.rmtree(pre)
        pre.mkdir()
        (pre / PREREGISTRATION).mkdir()
        expect_refused("a pre-registration that is a directory", exists, repo, pre_name)
        shutil.rmtree(pre)
        # A symbolic link to a directory that holds only a pre-registration, and one to
        # nothing: both refused, and nothing is written through the link.
        linked = repo / "linked"
        linked.mkdir()
        (linked / PREREGISTRATION).write_bytes(pre_bytes)
        pre.symlink_to(linked, target_is_directory=True)
        expect_refused("a symbolic link to a directory with a pre-registration", exists, repo,
                       pre_name, ["model-kernel"], "a scope")
        if ([p.name for p in linked.iterdir()] != [PREREGISTRATION]
                or (linked / PREREGISTRATION).read_bytes() != pre_bytes):
            failures.append("a symbolic link to a directory with a pre-registration: written "
                            f"through: {sorted(p.name for p in linked.iterdir())}")
        pre.unlink()
        shutil.rmtree(linked)
        pre.symlink_to(linked, target_is_directory=True)
        expect_refused("a symbolic link to nothing", exists, repo, pre_name, ["model-kernel"],
                       "a scope")
        if linked.exists() or linked.is_symlink() or not pre.is_symlink():
            failures.append("a symbolic link to nothing: written through or replaced")
        pre.unlink()

        prereg_dir()
        FILES = files + (("PREREGISTRATION.md", "replaced\n"),)
        try:
            expect_refused("a skeleton with a PREREGISTRATION.md",
                           "^the skeleton would write PREREGISTRATION.md", repo, pre_name)
        finally:
            FILES = files
        prereg_unchanged("a skeleton with a PREREGISTRATION.md")
        # A failure while the files are written, and after they are moved beside the
        # pre-registration, leaves the directory with the pre-registration alone.
        FILES = FILES[:3] + (("no-such-directory/file", ""),) + FILES[3:]
        try:
            expect_refused("a file that cannot be written beside a pre-registration",
                           "no-such-directory", repo, pre_name, ["model-kernel"], "a scope",
                           error=OSError)
        finally:
            FILES = files
        prereg_unchanged("a file that cannot be written beside a pre-registration")
        Path.replace = no_replace
        try:
            expect_refused("a unit file that cannot be moved into place beside a pre-registration",
                           rf"cannot replace .*/{pre_name}/package\.json$",
                           repo, pre_name, ["model-kernel"], "a scope", error=OSError)
        finally:
            Path.replace = replace
        prereg_unchanged("a unit file that cannot be moved into place beside a pre-registration")

        units_before_pre = units_of(repo)
        created("an experiment beside a pre-registration", pre_name, ["model-kernel"], "a scope")
        prereg_unchanged("an experiment beside a pre-registration",
                         {w.replace(lib, pre_lib) for w in want})
        if not os.access(pre / "check.sh", os.X_OK):
            failures.append("check.sh beside a pre-registration is not executable")
        leftover = [p.name for p in pre.iterdir()
                    if p.name != PREREGISTRATION and "@" in p.read_text(encoding="utf-8")]
        if leftover:
            failures.append(f"a placeholder is left beside a pre-registration in {leftover}")
        if any(re.match(rf"\S+ {pre_name}:", line) for line in findings(scripts, repo)):
            failures.append("the lint reports the experiment created beside a pre-registration")
        p = subprocess.run([sys.executable, "-I", str(scripts / "experiments-matrix.py"), str(repo)],
                           capture_output=True, text=True)
        if p.returncode != 0 or f'"{pre_name}"' not in p.stdout:
            failures.append(f"experiments-matrix.py beside a pre-registration: exit code "
                            f"{p.returncode}: {p.stderr.strip()}")
        rel = f"{pre_name}/package.json"
        if ({k: v for k, v in units_of(repo).items() if k != rel} != units_before_pre
                or units_of(repo).get(rel, b"").decode("utf-8") != unit_text(
                    unit_entry(pre_name, ["model-kernel"], "a scope"))):
            failures.append(f"governance/units/: not the unit {pre_name}/package alone added")

        # The unit of a directory that is gone is not added a second time.
        shutil.rmtree(d)
        expect_refused("a unit that exists", rf"the unit {name}/package exists$", repo, name,
                       ["retain"], "a scope")

        # A repository without governance/units/ gets no unit.
        top = repo / "governance" / "units"
        top.rename(top.with_name("moved"))
        try:
            expect_refused("no directory governance/units", "no such directory", repo,
                           "zz-third", ["retain"], "a scope")
        finally:
            top.with_name("moved").rename(top)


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
