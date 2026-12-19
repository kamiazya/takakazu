#!/usr/bin/env python3
"""Check that every module of the libraries is listed by a unit, or is in the baseline of the
modules that no unit lists, and that this baseline only shrinks.

Usage: unit-coverage.py state ROOT
       unit-coverage.py change ROOT BASE HEAD
       unit-coverage.py self-test

A library module is a module of Evident, EvidentStd or Evidentc: the root module and every
file under its directory, the list that `tests/library/boundary.py modules` prints. A unit
lists a module when the unit is not external (it has no key `external`) and names the module
in its key `modules` (governance/units/<group>/<name>.json; docs/placement-policy.md, Result
units). The baseline is governance/unlisted-modules.txt: one module per line, sorted, each
once, the modules that no unit listed when this check was added.

`state` reads the working tree of ROOT. It fails unless the library modules that no unit
lists are exactly the lines of the baseline:

  * a module that no unit lists and that is not in the baseline: a new module comes with a
    unit that lists it;
  * a line of the baseline that a unit lists, or that has no file: the line is removed in the
    change that lists or removes the module;
  * a baseline that is missing, not sorted, or has an empty or repeated line.

No module is exempt by its name or its place: a module of controls, examples or tests under
a library's directory is a library module.

`change` reads two revisions of the repository in ROOT with git, and no working tree. It
compares the baseline at HEAD with the baseline at the merge base of BASE and HEAD, and fails
when HEAD has a line that the merge base does not have, unless the line follows a rename:
`git diff -M --name-status <merge base> HEAD` reports the file of a module of the old
baseline, whose line is gone, as renamed (R) to the file of the new line. Each rename allows
one line. A file removed and another added that git does not report as a rename allow none.
A merge base without the baseline (the change that adds this check) passes: `state` decides
that baseline. It fails when the repository is shallow, when BASE or HEAD names no commit,
and when they have no single merge base, since the comparison would then not be with what
the change started from. Every git command runs with an environment of its own (no inherited
GIT_* variable, no user or system configuration).

What the two do not establish: that a unit describes the module it lists, or that the module
belongs to that unit. A reviewer reads that. `state` does not read whether a module that a
unit lists has a file; scripts/placement-collect.py reports that.

Prints one line for each problem on standard error, each saying what to do, and exits with
code 1, or prints a summary and exits with code 0. Exit code 2: wrong usage.

`self-test` builds small git repositories in a temporary directory and fails unless each
control is accepted or rejected for the stated reason, and unless the modules this script
finds in the repository it stands in are those that tests/library/boundary.py finds.

Run with `python3 -I`. Standard library only.
"""
import importlib.util
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile

# library root module -> source directory relative to ROOT (LIBRARIES of
# tests/library/boundary.py; the self-test compares the two enumerations).
LIBRARIES = {"Evident": "std", "EvidentStd": "std", "Evidentc": "."}
BASELINE = "governance/unlisted-modules.txt"
UNITS = "governance/units"
POLICY = "docs/placement-policy.md, Result units"


class Unreadable(Exception):
    """An input that could not be read; the check then fails."""


def library_modules(root):
    """Every module of the three libraries: the root module and every file under its
    directory (`library_modules` of tests/library/boundary.py)."""
    root = pathlib.Path(root)
    found = set()
    for library, directory in LIBRARIES.items():
        base = root / directory
        found.add(library)
        found.update(".".join(f.relative_to(base).with_suffix("").parts)
                     for f in (base / library).rglob("*.lean"))
    return found


def module_file(module):
    """The path of a module's file, relative to ROOT with `/`; None when it is of no library."""
    directory = LIBRARIES.get(module.split(".")[0])
    if directory is None:
        return None
    path = module.replace(".", "/") + ".lean"
    return path if directory == "." else f"{directory}/{path}"


def listed_modules(root):
    """module -> the units that list it, external units left out."""
    found = {}
    for path in sorted((pathlib.Path(root) / UNITS).glob("*/*.json")):
        try:
            unit = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError) as e:
            raise Unreadable(f"{path.relative_to(root)}: not read as JSON: {e}") from e
        if not isinstance(unit, dict):
            raise Unreadable(f"{path.relative_to(root)}: not a JSON object")
        if "external" in unit:
            continue
        modules = unit.get("modules", [])
        if not isinstance(modules, list) or not all(isinstance(m, str) for m in modules):
            raise Unreadable(f"{path.relative_to(root)}: modules is not a list of strings")
        name = f"{path.parent.name}/{path.stem}"
        for module in modules:
            found.setdefault(module, []).append(name)
    return found


def baseline_lines(text):
    return text.split("\n")[:-1] if text.endswith("\n") else text.split("\n")


def state_problems(root):
    root = pathlib.Path(root)
    path = root / BASELINE
    if not path.is_file():
        return [f"no {BASELINE}: restore it; it holds the library modules that no unit lists"]
    text = path.read_text(encoding="utf-8")
    lines = baseline_lines(text)
    if not text.endswith("\n") and text:
        return [f"{BASELINE}: no final newline: end the last line with one"]
    if lines != sorted(set(lines)) or "" in lines or any(l != l.strip() for l in lines):
        return [f"{BASELINE}: not one module per line, sorted, each once, without spaces or empty "
                f"lines: write the lines as `sorted` of Python orders them (LC_ALL=C sort -u)"]
    try:
        listed = listed_modules(root)
    except Unreadable as e:
        return [str(e)]
    modules = library_modules(root)
    baseline = set(lines)
    found = []
    for module in sorted(modules - set(listed) - baseline):
        found.append(
            f"{module} ({module_file(module)}) is listed by no unit: list it in the `modules` of "
            f"a unit under {UNITS}/ ({POLICY}). Do not add it to {BASELINE}: that list only shrinks")
    for module in sorted(baseline & set(listed)):
        found.append(f"{module} is listed by the unit {', '.join(listed[module])} and is still in "
                     f"{BASELINE}: remove its line")
    for module in sorted(baseline - modules):
        found.append(f"{module} is in {BASELINE} and has no file ({module_file(module) or 'not a module of a library'}): "
                     f"remove its line; if the module was renamed, put its new name in its place "
                     f"in the change that renames the file")
    return found


def state(root):
    found = state_problems(root)
    for line in found:
        print(f"unit-coverage: {line}", file=sys.stderr)
    if found:
        return 1
    count = len(library_modules(root))
    unlisted = len(baseline_lines((pathlib.Path(root) / BASELINE).read_text(encoding="utf-8")))
    print(f"unit-coverage: of the {count} modules of the three libraries, {count - unlisted} are "
          f"listed by a unit and {unlisted} are in {BASELINE}")
    return 0


# ---------------------------------------------------------------------------------------
# Reading two revisions.

def git_environment():
    """The environment of every git command: nothing inherited that could change what git
    reads, and no user or system configuration (as scripts/classify-change.py)."""
    return {"PATH": os.environ.get("PATH", os.defpath), "LC_ALL": "C",
            "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_SYSTEM": os.devnull,
            "GIT_CONFIG_NOSYSTEM": "1", "GIT_NO_REPLACE_OBJECTS": "1",
            "GIT_TERMINAL_PROMPT": "0", "GIT_OPTIONAL_LOCKS": "0"}


def git(repo, *args):
    """The standard output of a git command, as bytes; Unreadable when it fails."""
    try:
        done = subprocess.run(["git", "--no-pager", "--no-replace-objects", "-C", str(repo), *args],
                              env=git_environment(), stdin=subprocess.DEVNULL,
                              capture_output=True, check=False)
    except OSError as e:
        raise Unreadable(f"git: {e}") from e
    if done.returncode != 0:
        message = done.stderr.decode("utf-8", "replace").strip().splitlines()
        raise Unreadable(f"git {args[0]}: {message[0] if message else done.returncode}")
    return done.stdout


def commit(repo, revision):
    if not revision or revision.startswith("-"):
        raise Unreadable(f"{revision!r} is not a revision")
    try:
        name = git(repo, "rev-parse", "--verify", "--quiet", "--end-of-options",
                   revision + "^{commit}").decode("ascii", "replace").strip()
    except Unreadable:
        name = ""
    if not re.fullmatch(r"[0-9a-f]{40}([0-9a-f]{24})?", name):
        raise Unreadable(f"{revision!r} names no commit of this repository")
    return name


def baseline_at(repo, revision):
    """The lines of the baseline at a revision, as a set; None when it has no baseline."""
    if not git(repo, "ls-tree", revision, "--", BASELINE).strip():
        return None
    text = git(repo, "cat-file", "blob", f"{revision}:{BASELINE}").decode("utf-8")
    return {line for line in text.split("\n") if line}


def renames(repo, base, head):
    """(old path, new path) of every file that `git diff -M --name-status base head` reports
    as renamed."""
    raw = git(repo, "diff", "-M", "-l0", "--name-status", "-z", "--no-ext-diff", base, head)
    fields = raw.decode("utf-8", "surrogateescape").split("\0")
    found = []
    i = 0
    while i < len(fields) and fields[i]:
        if fields[i][0] in "RC":
            if fields[i][0] == "R":
                found.append((fields[i + 1], fields[i + 2]))
            i += 3
        else:
            i += 2
    return found


def change_problems(repo, base, head):
    try:
        if git(repo, "rev-parse", "--is-shallow-repository").strip() != b"false":
            raise Unreadable("the repository is shallow, so the history between BASE and HEAD may "
                             "not be the real one: fetch the whole history (fetch-depth: 0)")
        base, head = commit(repo, base), commit(repo, head)
        try:
            bases = git(repo, "merge-base", "--all", base, head).decode("ascii").split()
        except Unreadable:  # git merge-base fails when there is no common ancestor.
            bases = []
        if len(bases) != 1:
            raise Unreadable(f"BASE and HEAD have {len(bases)} merge bases, not one")
        old, new = baseline_at(repo, bases[0]), baseline_at(repo, head)
        if old is None:
            return [], f"the merge base {bases[0][:12]} has no {BASELINE}: nothing to compare"
        new = new or set()
        moved = dict(renames(repo, bases[0], head))
    except Unreadable as e:
        return [f"{e}"], ""
    # The lines that left the baseline and whose file was renamed: new file -> old module.
    followed = {moved[module_file(m)]: m for m in old - new if module_file(m) in moved}
    found = []
    for module in sorted(new - old):
        if module_file(module) in followed:
            continue
        found.append(
            f"{module} is added to {BASELINE}, which only shrinks: remove the line and list the "
            f"module in the `modules` of a unit under {UNITS}/ ({POLICY}). A line may replace "
            f"another only when git reports the file of the old line as renamed to "
            f"{module_file(module) or 'the file of the new one'} (git diff -M --name-status); "
            f"it does not here")
    return found, (f"{BASELINE} at {head[:12]} has {len(new)} lines, {len(old)} at the merge base "
                   f"{bases[0][:12]}: none added, {len(followed)} following a rename")


def change(repo, base, head):
    found, summary = change_problems(repo, base, head)
    for line in found:
        print(f"unit-coverage: {line}", file=sys.stderr)
    if found:
        return 1
    print(f"unit-coverage: {summary}")
    return 0


# ---------------------------------------------------------------------------------------
# Self-test.

# A body long enough, and different enough from the other files, for git to follow a rename.
OLD = "".join(f"theorem old_{i} : {i} + 0 = {i} := rfl\n" for i in range(40))
TREE = {
    "Evidentc.lean": "import Evidentc.A\n",
    "Evidentc/A.lean": "def a := 1\n",
    "Evidentc/Old.lean": OLD,
    "std/Evident.lean": "import Evident.B\n",
    "std/Evident/B.lean": "def b := 2\n",
    "std/EvidentStd.lean": "import Evident\n",
    f"{UNITS}/a/package.json": json.dumps(
        {"unit": "a/package", "owner": "Evidentc", "modules": ["Evidentc", "Evidentc.A"]}),
    f"{UNITS}/gone/package.json": json.dumps(
        {"unit": "gone/package", "external": {}, "modules": ["Evidentc.Old", "Evident.B"]}),
    BASELINE: "Evident\nEvident.B\nEvidentStd\nEvidentc.Old\n",
}
NEW_UNIT = json.dumps({"unit": "n/package", "owner": "Evidentc.New", "modules": ["Evidentc.New"]})
B_UNIT = json.dumps({"unit": "b/package", "owner": "Evident.B", "modules": ["Evident.B"]})


def without(line):
    return TREE[BASELINE].replace(line + "\n", "")


# (what, files changed from TREE (None removes), wanted text of a `state` problem or None,
#  wanted text of a `change` problem or None)
CONTROLS = [
    ("the base tree", {}, None, None),
    ("a new module that no unit lists", {"Evidentc/New.lean": "def n := 1\n"},
     "Evidentc.New (Evidentc/New.lean) is listed by no unit", None),
    ("a new module with a new unit that lists it",
     {"Evidentc/New.lean": "def n := 1\n", f"{UNITS}/n/package.json": NEW_UNIT}, None, None),
    ("a new module added to the baseline",
     {"Evidentc/New.lean": "def n := 1\n", BASELINE: "Evident\nEvident.B\nEvidentStd\nEvidentc.New\nEvidentc.Old\n"},
     None, "Evidentc.New is added to"),
    ("a new module that only an external unit lists",
     {"Evidentc/New.lean": "def n := 1\n", f"{UNITS}/gone/package.json": json.dumps(
         {"unit": "gone/package", "external": {}, "modules": ["Evidentc.New"]})},
     "Evidentc.New (Evidentc/New.lean) is listed by no unit", None),
    ("a baseline module renamed, its line replaced",
     {"Evidentc/Old.lean": None, "Evidentc/Renamed.lean": OLD + "-- moved\n",
      BASELINE: "Evident\nEvident.B\nEvidentStd\nEvidentc.Renamed\n"}, None, None),
    ("a baseline module renamed into another library, its line replaced",
     {"Evidentc/Old.lean": None, "std/Evident/Area/Old.lean": OLD,
      BASELINE: "Evident\nEvident.Area.Old\nEvident.B\nEvidentStd\n"}, None, None),
    ("a baseline module removed and another one added, which git reports as no rename",
     {"Evidentc/Old.lean": None, "Evidentc/Renamed.lean": "def unrelated := 3\n",
      BASELINE: "Evident\nEvident.B\nEvidentStd\nEvidentc.Renamed\n"},
     None, "Evidentc.Renamed is added to"),
    ("a rename that is used for two new lines",
     {"Evidentc/Old.lean": None, "Evidentc/Renamed.lean": OLD, "Evidentc/New.lean": "def n := 1\n",
      BASELINE: "Evident\nEvident.B\nEvidentStd\nEvidentc.New\nEvidentc.Renamed\n"},
     None, "Evidentc.New is added to"),
    ("a module that a unit lists renamed, and its new name added to the baseline",
     {"Evidentc/A.lean": None, "Evidentc/C.lean": TREE["Evidentc/A.lean"],
      BASELINE: "Evident\nEvident.B\nEvidentStd\nEvidentc.C\nEvidentc.Old\n"},
     None, "Evidentc.C is added to"),
    ("a baseline module now listed by a unit, its line left",
     {f"{UNITS}/b/package.json": B_UNIT}, "Evident.B is listed by the unit b/package", None),
    ("a baseline module now listed by a unit, its line removed",
     {f"{UNITS}/b/package.json": B_UNIT, BASELINE: without("Evident.B")}, None, None),
    ("a baseline module removed, its line removed",
     {"Evidentc/Old.lean": None, BASELINE: without("Evidentc.Old")}, None, None),
    ("a baseline module removed, its line left",
     {"Evidentc/Old.lean": None}, "Evidentc.Old is in governance/unlisted-modules.txt and has no file", None),
    ("a line of the baseline removed while no unit lists the module",
     {BASELINE: without("Evidentc.Old")}, "Evidentc.Old (Evidentc/Old.lean) is listed by no unit", None),
    ("no exemption for a module of controls",
     {"Evidentc/Outcomes/Controls.lean": "def c := 1\n"},
     "Evidentc.Outcomes.Controls (Evidentc/Outcomes/Controls.lean) is listed by no unit", None),
    ("no exemption for a module of tests or examples in Evident",
     {"std/Evident/Internal/Test.lean": "def t := 1\n"},
     "Evident.Internal.Test (std/Evident/Internal/Test.lean) is listed by no unit", None),
    ("no exemption for a module of the deprecated EvidentStd",
     {"std/EvidentStd/Examples.lean": "def e := 1\n"},
     "EvidentStd.Examples (std/EvidentStd/Examples.lean) is listed by no unit", None),
    ("a baseline that is not sorted",
     {BASELINE: "Evident.B\nEvident\nEvidentStd\nEvidentc.Old\n"}, "not one module per line, sorted", None),
    ("a baseline with a repeated line",
     {BASELINE: TREE[BASELINE] + "Evidentc.Old\n"}, "not one module per line, sorted", None),
    ("no baseline", {BASELINE: None}, "no governance/unlisted-modules.txt", None),
    ("a unit that is not JSON", {f"{UNITS}/a/package.json": "{"}, "not read as JSON", None),
]


def scratch(tmp):
    """A repository with the commit `base` of TREE, and a function that commits a tree changed
    from TREE on a branch of its own, checks it out and returns its name."""
    repo = pathlib.Path(tmp) / "repo"
    repo.mkdir()

    def run(*args, at=repo):
        done = subprocess.run(["git", "-C", str(at), "-c", "user.name=self-test",
                               "-c", "user.email=self-test@example.invalid",
                               "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null",
                               *args], check=True, capture_output=True,
                              stdin=subprocess.DEVNULL, env=git_environment())
        return done.stdout.decode().strip()

    def write(files):
        for name, text in files.items():
            path = repo / name
            if text is None:
                path.unlink()
            else:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")

    def branch(name, files, start="base"):
        run("checkout", "-q", "-B", name, start)
        write(files)
        run("add", "-A")
        run("commit", "-q", "--allow-empty", "-m", name)
        return name

    run("init", "-q", "-b", "base")
    write(TREE)
    run("add", "-A")
    run("commit", "-q", "-m", "base")
    return repo, run, branch


def self_test():
    failed = 0

    def expect(what, got, want):
        nonlocal failed
        ok = (not got) if want is None else (len(got) == 1 and want in got[0])
        print(f"{'ok' if ok else 'FAIL'}: {what}: {got}")
        failed += not ok

    with tempfile.TemporaryDirectory() as tmp:
        repo, run, branch = scratch(tmp)
        for i, (what, files, want_state, want_change) in enumerate(CONTROLS):
            name = branch(f"control-{i}", files)
            expect(f"state: {what}", state_problems(repo), want_state)
            expect(f"change: {what}", change_problems(repo, "base", name)[0], want_change)
        # The base branch moves on after the change started: the comparison is with the merge
        # base, so a line that the base branch removed meanwhile is not read as added.
        topic = branch("topic", {"Evidentc/A.lean": "def a := 3\n"})
        later = branch("later", {f"{UNITS}/b/package.json": B_UNIT, BASELINE: without("Evident.B")})
        expect("change: the base branch removed a line after the change started",
               change_problems(repo, later, topic)[0], None)
        # The change that adds the baseline: nothing to compare with.
        run("checkout", "-q", "--orphan", "before")
        (repo / BASELINE).unlink()
        run("add", "-A")
        run("commit", "-q", "-m", "before")
        first = branch("first", {BASELINE: TREE[BASELINE]}, start="before")
        found, summary = change_problems(repo, "before", first)
        expect("change: the merge base has no baseline",
               found if "nothing to compare" in summary else [summary], None)
        expect("change: unrelated histories", change_problems(repo, "base", first)[0], "0 merge bases")
        expect("change: a BASE that names no commit",
               change_problems(repo, "0" * 40, "base")[0], "names no commit")
        expect("change: an empty BASE", change_problems(repo, "", "base")[0], "is not a revision")
        expect("change: a HEAD that is an option",
               change_problems(repo, "base", "--all")[0], "is not a revision")
        # A shallow clone, which may lack BASE and the commits between it and HEAD.
        shallow = pathlib.Path(tmp) / "shallow"
        run("clone", "-q", "--depth", "1", "--no-single-branch", (repo / ".git").as_uri(),
            str(shallow), at=tmp)
        expect("change: a shallow clone",
               change_problems(shallow, "origin/base", "origin/control-3")[0], "is shallow")
        # Variables of the caller's environment do not choose what git reads.
        os.environ["GIT_DIR"] = str(pathlib.Path(tmp) / "nowhere")
        try:
            expect("change: GIT_DIR of the caller is not read",
                   change_problems(repo, "base", "control-3")[0], "Evidentc.New is added to")
        finally:
            del os.environ["GIT_DIR"]

    # The enumeration is the one of tests/library/boundary.py, on the repository of this script.
    root = pathlib.Path(__file__).resolve().parent.parent
    path = root / "tests" / "library" / "boundary.py"
    try:
        spec = importlib.util.spec_from_file_location("boundary", path)
        boundary = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(boundary)
        theirs = {m for _, names in boundary.library_modules(root).values() for m in names}
        differ = sorted(theirs ^ library_modules(root))
        ok = bool(theirs) and not differ
        detail = f"{len(theirs)} modules, differing on {differ}"
    except Exception as e:  # noqa: BLE001 - a script that does not load fails the self-test
        ok, detail = False, f"{path}: cannot be loaded: {e}"
    print(f"{'ok' if ok else 'FAIL'}: the modules found are those of tests/library/boundary.py: {detail}")
    failed += not ok

    if failed:
        print(f"self-test: {failed} case(s) failed", file=sys.stderr)
        return 1
    print(f"self-test: {2 * len(CONTROLS) + 9} cases passed")
    return 0


def main(argv):
    if len(argv) == 2 and argv[1] == "self-test":
        return self_test()
    if len(argv) == 3 and argv[1] == "state":
        return state(argv[2])
    if len(argv) == 5 and argv[1] == "change":
        return change(argv[2], argv[3], argv[4])
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
