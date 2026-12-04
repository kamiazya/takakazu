#!/usr/bin/env python3
"""List the experiments that CI checks, validate their ci.json, select the ones that a pull
request can affect, and print the job matrix.

Usage:
  experiments-matrix.py [REPO_ROOT] [--event EVENT] [--base REV] [--head REV]
  experiments-matrix.py self-test

An experiment is a directory experiments/<name>/ that holds check.sh. Its optional
experiments/<name>/ci.json says how it differs from the defaults (see AGENTS.md):

  {
    "timeout-minutes": 15,                 # integer, 1 to 360
    "lake-dependencies": ["integer-prng"], # other experiments whose .lake/build is cached
                                           # and whose lean-toolchain and
                                           # lake-manifest.json are part of the cache key
    "tools": ["naga-cli"],                 # from TOOLS below; replaces the default list
    "exhaustive-args": ["--exhaustive"]    # on pushes to main and manual runs, check.sh
                                           # runs with these arguments instead of none
    "cache-lake-packages": true            # also cache the experiment's .lake/packages
                                           # (default false)
  }

Every key is optional; an unknown key, a wrong type or a tool outside TOOLS is an error.
The file selects among installs that the workflow defines; it cannot add commands.

Selection. Without --event, or with an event other than pull_request (a push to main, a
manual run), every experiment is selected. With `--event pull_request --base REV --head REV`
the paths that differ between the merge base of the two revisions and REV of --head decide
(`select` below, a function of those paths and of what `read_tree` reads from REPO_ROOT):

  * a path that every experiment builds against or is checked with (SHARED_DIRS,
    SHARED_FILES) selects all experiments;
  * a path under experiments/<name>/ selects <name>, and every experiment that depends on
    it, directly or through others. An experiment depends on another when its lakefile.toml
    requires it by path, when its ci.json lists it in lake-dependencies, or when one of its
    files other than *.md names `../<name>` (a record of gpu-conformance in
    tested-claims.txt, a script of another experiment in check.sh). A directory without
    check.sh (gpu-conformance) depends on what its lakefile.toml requires only. The
    experiments of READS_EVERY_EXPERIMENT depend on every other one;
  * the placement policy and its machine form (POLICY_DIRS, POLICY_FILES) select
    placement-policy;
  * a document that no check reads (DOC_DIRS, DOC_FILES) selects nothing;
  * anything else selects all experiments: a path outside these lists, a path under an
    experiments/<name>/ that the tree does not hold (deleted or renamed), no changed path at
    all, a dependency that cannot be read (a lakefile.toml that is not TOML, a lakefile.lean,
    a required path that does not exist), a shallow clone, a failed git command.

The selection is a decision about cost, not evidence: an experiment that reads a file in a
way this script does not see is not selected, and its failure then shows on main, where
every experiment runs.

Prints, in the format of $GITHUB_OUTPUT: `matrix=<json>`, a job matrix `{"include": [...]}`
with one entry per selected experiment (none: `{"include":[]}`, which a job must not expand);
`count=<n>`, the number of selected experiments; `total=<n>`, the number of experiments; and
`selection=<text>`, one sentence that says what was selected and why. The reasons, with the
changed paths, go to stderr.
Exits with code 1 and one message per problem on stderr if any ci.json is invalid or no
experiment is found. Every ci.json is validated, whatever is selected.
"""

import json
import os
import re
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

# The installs that .github/workflows/experiments.yml knows; their versions are pinned there.
TOOLS = ("naga-cli", "cargo-hack", "rust-toolchain", "mathlib-cache")
DEFAULTS = {
    "timeout-minutes": 15,
    "lake-dependencies": [],
    "tools": ["naga-cli"],
    "exhaustive-args": [],
    "cache-lake-packages": False,
}
MAX_TIMEOUT = 360  # The GitHub-hosted runner limit.
NAME = re.compile(r"^[a-z0-9][a-z0-9-]*$")
ARG = re.compile(r"^--[a-z0-9][a-z0-9-]*$")


def is_string_list(value):
    return isinstance(value, list) and all(isinstance(item, str) for item in value)


def validate(name, config, experiments_dir):
    """Return the list of problems with the ci.json of experiment `name`."""
    if not isinstance(config, dict):
        return ["the top level must be a JSON object"]
    problems = [f"unknown key {key!r}" for key in config if key not in DEFAULTS]

    timeout = config.get("timeout-minutes", DEFAULTS["timeout-minutes"])
    if isinstance(timeout, bool) or not isinstance(timeout, int) or not 1 <= timeout <= MAX_TIMEOUT:
        problems.append(f"timeout-minutes must be an integer from 1 to {MAX_TIMEOUT}")

    deps = config.get("lake-dependencies", [])
    if not is_string_list(deps):
        problems.append("lake-dependencies must be a list of strings")
    else:
        if len(set(deps)) != len(deps):
            problems.append("lake-dependencies has duplicates")
        for dep in deps:
            if not NAME.match(dep) or dep == name:
                problems.append(f"lake-dependencies: invalid experiment name {dep!r}")
            elif not (experiments_dir / dep / "lakefile.toml").is_file():
                problems.append(f"lake-dependencies: experiments/{dep}/lakefile.toml not found")

    tools = config.get("tools", DEFAULTS["tools"])
    if not is_string_list(tools):
        problems.append("tools must be a list of strings")
    else:
        if len(set(tools)) != len(tools):
            problems.append("tools has duplicates")
        problems += [f"tools: {tool!r} is not one of {', '.join(TOOLS)}" for tool in tools if tool not in TOOLS]

    args = config.get("exhaustive-args", [])
    if not is_string_list(args):
        problems.append("exhaustive-args must be a list of strings")
    else:
        problems += [f"exhaustive-args: {arg!r} does not match {ARG.pattern}" for arg in args if not ARG.match(arg)]

    if not isinstance(config.get("cache-lake-packages", False), bool):
        problems.append("cache-lake-packages must be true or false")
    return problems


def entry(name, config):
    deps = config.get("lake-dependencies", [])
    tools = config.get("tools", DEFAULTS["tools"])
    dirs = [f"experiments/{name}"] + [f"experiments/{dep}" for dep in deps]
    packages = [f"experiments/{name}/.lake/packages"] if config.get("cache-lake-packages", False) else []
    result = {
        "experiment": name,
        "timeout-minutes": config.get("timeout-minutes", DEFAULTS["timeout-minutes"]),
        # The directories whose manifests are in the cache key.
        "lake-dirs": " ".join(dirs),
        # What is cached. Build outputs only: the dependencies under .lake/packages (2 GB
        # with mathlib) are fetched again, and Lake replays a build whose inputs have the
        # same hashes. An experiment whose executable links mathlib keeps its packages,
        # which hold the compiled C code of mathlib (cache-lake-packages).
        "lake-paths": "\n".join([f"{d}/.lake/build" for d in dirs] + packages),
        "exhaustive-args": " ".join(config.get("exhaustive-args", [])),
    }
    result.update({tool: tool in tools for tool in TOOLS})
    return result


# What every experiment builds against or is checked with: the shared Lean libraries, the
# shared checkers, the generated crates, and the workflows (tested-claims.py reads the pinned
# versions from experiments.yml).
SHARED_DIRS = ("Evidentc", "std", "scripts", "crates", ".github")
SHARED_FILES = ("Evidentc.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json")
# What only experiments/placement-policy/check.sh reads.
POLICY_EXPERIMENT = "placement-policy"
POLICY_DIRS = ("governance",)
POLICY_FILES = ("AGENTS.md", "docs/placement-policy.md", "experiments/README.md")
# Documents that no check reads. (A README.md inside an experiment is not one of them: the
# lint requires its sections, and a check.sh may compare it with what it measures.)
DOC_DIRS = ("docs",)
DOC_FILES = ("README.md", "CONTRIBUTING.md", "SECURITY.md", "LICENSE", "OUTPUT-EXCEPTION.md")
# Experiments whose check.sh reads every experiment (the lint and the collector of placement
# facts), so that a change to any experiment selects them.
READS_EVERY_EXPERIMENT = (POLICY_EXPERIMENT,)
# Directories of build output, which hold no source.
OUTPUT_DIRS = (".lake", "out", "target", "__pycache__")
SIBLING = re.compile(r"\.\./([a-z0-9][a-z0-9-]*)")
# A sibling named by a variable or a pattern: which one cannot be read from the text.
ANY_SIBLING = re.compile(r"\.\./[$*{]")


ALL_DIRS = object()


class Tree:
    """What `select` reads of the repository: `dirs`, the names of the directories under
    experiments/; `checked`, those with a check.sh; `depends`, for each name of `dirs` the
    set of names it depends on (ALL_DIRS for every other one); `doubt`, a reason why the
    dependencies could not be read completely, or None."""

    def __init__(self, checked, dirs=None, depends=None, doubt=None):
        self.checked = sorted(checked)
        self.dirs = set(dirs if dirs is not None else checked) | set(checked)
        self.depends = {name: set() for name in self.dirs}
        for name, deps in (depends or {}).items():
            self.depends[name] = self.dirs - {name} if deps is ALL_DIRS else set(deps)
        for name in READS_EVERY_EXPERIMENT:
            if name in self.dirs:
                self.depends[name] = self.dirs - {name}
        self.doubt = doubt


def read_tree(root):
    """The Tree of the working tree at `root`."""
    experiments_dir = Path(root) / "experiments"
    dirs = sorted(p.name for p in experiments_dir.iterdir() if p.is_dir()) if experiments_dir.is_dir() else []
    checked = [name for name in dirs if (experiments_dir / name / "check.sh").is_file()]
    depends, doubts = {}, []
    for name in dirs:
        here = experiments_dir / name
        deps = set()
        if (here / "lakefile.lean").exists():
            doubts.append(f"experiments/{name}/lakefile.lean cannot be read for dependencies")
        lakefile = here / "lakefile.toml"
        if lakefile.is_file():
            try:
                requires = tomllib.loads(lakefile.read_text(encoding="utf-8")).get("require", [])
                paths = [r["path"] for r in requires if "path" in r]
                if not all(isinstance(path, str) for path in paths):
                    raise ValueError("a path that is not a string")
            except (ValueError, TypeError, UnicodeDecodeError, OSError) as error:
                doubts.append(f"experiments/{name}/lakefile.toml cannot be read for dependencies: {error}")
                paths = []
            for path in paths:
                parts = Path(os.path.normpath(os.path.join("experiments", name, path))).parts
                if parts[:1] == ("experiments",) and len(parts) == 2:
                    if parts[1] in dirs and parts[1] != name:
                        deps.add(parts[1])
                    else:
                        doubts.append(f"experiments/{name}/lakefile.toml requires the path {path!r}, "
                                      "which is not another experiment")
                elif parts[:1] == ("experiments",):
                    doubts.append(f"experiments/{name}/lakefile.toml requires the path {path!r}, "
                                  "inside an experiment")
                # A path outside experiments/ is shared, and a change to it selects everything.
        try:
            config = json.loads((here / "ci.json").read_text(encoding="utf-8"))
            listed = config.get("lake-dependencies", []) if isinstance(config, dict) else []
            deps |= {dep for dep in listed if isinstance(dep, str) and dep in dirs and dep != name}
        except (OSError, ValueError):
            pass  # No ci.json; an invalid one fails the validation in main.
        every = False
        # The text of a directory without check.sh is not read: no job of this workflow runs
        # its scripts, and what the experiments read of it are committed files (the records
        # of gpu-conformance), which change only with a change to that directory. Its
        # sources name the experiments whose output it runs, and following those names would
        # select every reader of a record for a change to any of them.
        for folder, subfolders, files in os.walk(here) if name in checked else ():
            subfolders[:] = [d for d in subfolders if d not in OUTPUT_DIRS]
            for file in files:
                if file.endswith(".md"):
                    continue
                try:
                    text = (Path(folder) / file).read_text(encoding="utf-8", errors="replace")
                except OSError as error:
                    doubts.append(f"experiments/{name}: {file} cannot be read: {error}")
                    continue
                every = every or bool(ANY_SIBLING.search(text))
                deps |= {dep for dep in SIBLING.findall(text) if dep in dirs and dep != name}
        depends[name] = ALL_DIRS if every else deps
    return Tree(checked, dirs, depends, "; ".join(doubts) or None)


def select(changed, tree):
    """Which experiments of `tree.checked` a change to the paths `changed` can affect.

    Returns (names, reasons): `names` is the sorted list of selected experiments, or None for
    all of them; `reasons` is a list of lines that say why. See the module documentation.
    """
    if tree.doubt:
        return None, [f"all: {tree.doubt}"]
    if not changed:
        return None, ["all: no changed path was found"]
    touched, policy, reasons = {}, [], []
    for path in sorted(changed):
        parts = path.split("/")
        if not path or path.startswith("/") or "" in parts or "." in parts or ".." in parts:
            return None, [f"all: {path!r} is not a path inside the repository"]
        top = parts[0]
        if path in SHARED_FILES or (top in SHARED_DIRS and len(parts) > 1):
            return None, [f"all: {path!r} is shared by every experiment"]
        if path in POLICY_FILES or (top in POLICY_DIRS and len(parts) > 1):
            policy.append(path)
        elif top == "experiments" and len(parts) > 2:
            if parts[1] not in tree.dirs:
                return None, [f"all: {path!r} is under experiments/{parts[1]}, which the tree does not "
                              "hold (deleted or renamed)"]
            touched.setdefault(parts[1], path)
        elif path in DOC_FILES or (top in DOC_DIRS and len(parts) > 1):
            reasons.append(f"nothing: {path!r} is a document that no check reads")
        else:
            return None, [f"all: {path!r} is outside every classified area"]
    selected = {}
    if policy:
        if POLICY_EXPERIMENT not in tree.checked:
            return None, [f"all: {policy[0]!r} changed and there is no experiment {POLICY_EXPERIMENT}"]
        selected[POLICY_EXPERIMENT] = f"{policy[0]!r} changed"
    # Every experiment that reaches a touched directory along the dependencies.
    reached = {name: f"{path!r} changed" for name, path in touched.items()}
    queue = sorted(reached)
    while queue:
        target = queue.pop(0)
        for name in sorted(tree.dirs):
            if name not in reached and target in tree.depends.get(name, ()):
                reached[name] = f"depends on {target}"
                queue.append(name)
    for name in sorted(reached):
        if name in tree.checked:
            selected.setdefault(name, reached[name])
        else:
            reasons.append(f"no job: experiments/{name} has no check.sh ({reached[name]})")
    reasons += [f"{name}: {why}" for name, why in sorted(selected.items())]
    return sorted(selected), reasons


def git(root, *args):
    return subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True).stdout


def changed_paths(root, base, head):
    """The paths that differ between the merge base of `base` and `head` and `head`, with a
    rename as its two paths. Returns (paths, None), or (None, reason) when they cannot be
    computed."""
    for rev in (base, head):
        if not rev or rev.startswith("-"):
            return None, f"no revision to compare ({rev!r})"
    try:
        if git(root, "rev-parse", "--is-shallow-repository").strip() != b"false":
            return None, "the clone is shallow, so the merge base cannot be trusted"
        merge_base = git(root, "merge-base", base, head).decode().strip()
        if not merge_base:
            return None, "no merge base"
        listing = git(root, "diff", "--name-only", "--no-renames", "-z", merge_base, head)
    except (OSError, subprocess.CalledProcessError, UnicodeDecodeError) as error:
        detail = getattr(error, "stderr", b"") or b""
        return None, f"git failed: {error} {detail.decode(errors='replace').strip()}".strip()
    return [p.decode(errors="backslashreplace") for p in listing.split(b"\0") if p], None


def decide(root, event, base, head, names):
    """Returns (selected names, sentence for the report, reasons for the log)."""
    if event != "pull_request":
        why = f"the event is {event}" if event else "no event was given"
        return names, f"All {len(names)} experiments were checked ({why}).", [f"all: {why}"]
    changed, problem = changed_paths(root, base, head)
    if changed is None:
        selected, reasons = None, [f"all: {problem}"]
    else:
        selected, reasons = select(changed, read_tree(root))
        reasons.insert(0, f"{len(changed)} changed paths between the merge base of the pull request and its head")
    if selected is None:
        return names, (f"All {len(names)} experiments were checked: this pull request changes something "
                       "that every experiment may read, or what it changes could not be determined."), reasons
    selected = [name for name in names if name in selected]
    if not selected:
        return [], (f"None of the {len(names)} experiments were checked: this pull request changes nothing "
                    "that one reads."), reasons
    return selected, (f"Only {len(selected)} of the {len(names)} experiments were checked, those that this pull "
                      f"request can affect: {', '.join(selected)}. The others are checked on pushes to main."), reasons


# The tree of the self-test: b requires a, c requires b, d reads a record of gpu, which has
# no check.sh, e is alone, and placement-policy reads every experiment.
TEST_TREE = dict(checked=["a", "b", "c", "d", "e", "placement-policy"],
                 dirs=["a", "b", "c", "d", "e", "gpu", "placement-policy"],
                 depends={"b": {"a"}, "c": {"b"}, "d": {"gpu"}})
ALL = None
PP = "placement-policy"
# (what the case shows, changed paths, selected experiments or ALL)
SELECT_CASES = [
    ("the shared library", ["Evidentc/Ir.lean"], ALL),
    ("the root module of the shared library", ["Evidentc.lean"], ALL),
    ("evident-std", ["std/EvidentStd/Basic.lean"], ALL),
    ("a shared checker", ["scripts/check-axioms.py"], ALL),
    ("a generated crate", ["crates/evident-kernels/src/lib.rs"], ALL),
    ("the root lakefile", ["lakefile.toml"], ALL),
    ("the root toolchain", ["lean-toolchain"], ALL),
    ("the root manifest", ["lake-manifest.json"], ALL),
    ("the workflow", [".github/workflows/experiments.yml"], ALL),
    ("another workflow", [".github/dependabot.yml"], ALL),
    ("one experiment", ["experiments/e/E.lean"], ["e", PP]),
    ("one experiment, two files", ["experiments/e/E.lean", "experiments/e/check.sh"], ["e", PP]),
    ("the README of an experiment", ["experiments/e/README.md"], ["e", PP]),
    ("an experiment and its dependent", ["experiments/b/B.lean"], ["b", "c", PP]),
    ("dependents through another experiment", ["experiments/a/A.lean"], ["a", "b", "c", PP]),
    ("a leaf has no dependents", ["experiments/c/C.lean"], ["c", PP]),
    ("a directory without check.sh selects its dependents", ["experiments/gpu/records/d.json"], ["d", PP]),
    ("the root README", ["README.md"], []),
    ("documents", ["docs/horner-form.md", "docs/assets/overview.svg", "CONTRIBUTING.md", "SECURITY.md",
                   "LICENSE", "OUTPUT-EXCEPTION.md"], []),
    ("the machine form of the policy", ["governance/units.json"], [PP]),
    ("the policy document", ["docs/placement-policy.md"], [PP]),
    ("AGENTS.md", ["AGENTS.md"], [PP]),
    ("the README of experiments/", ["experiments/README.md"], [PP]),
    ("an unknown file at the top", ["Makefile"], ALL),
    ("an unknown document at the top", ["NOTES.md"], ALL),
    ("an unknown directory", ["tools/x.py"], ALL),
    (".gitignore", [".gitignore"], ALL),
    ("the hooks", [".githooks/commit-msg"], ALL),
    ("another spelling of a document", ["readme.md"], ALL),
    ("an unknown file directly under experiments/", ["experiments/Makefile"], ALL),
    ("a file named as a shared directory", ["scripts"], ALL),
    ("a deleted experiment", ["experiments/gone/check.sh"], ALL),
    ("a renamed experiment", ["experiments/gone/check.sh", "experiments/e/check.sh"], ALL),
    ("no changed path", [], ALL),
    ("a path that leaves the repository", ["../x"], ALL),
    ("an absolute path", ["/etc/passwd"], ALL),
    ("an empty path", [""], ALL),
    ("a path that leaves the documents", ["docs/../scripts/check-axioms.py"], ALL),
    ("a path with an empty part", ["docs//x.md"], ALL),
    ("documents and an experiment", ["README.md", "experiments/e/E.lean"], ["e", PP]),
    ("documents, the policy and an experiment", ["docs/horner-form.md", "governance/Governance.lean",
                                                 "experiments/b/B.lean"], ["b", "c", PP]),
    ("two experiments", ["experiments/e/E.lean", "experiments/c/C.lean"], ["c", "e", PP]),
    ("an experiment and a shared file", ["experiments/e/E.lean", "scripts/required-bump"], ALL),
    ("documents and an unknown file", ["README.md", "Makefile"], ALL),
    ("documents and a deleted experiment", ["README.md", "experiments/gone/x"], ALL),
]


def self_test():
    failures = []

    def expect(what, got, want):
        if got != want:
            failures.append(f"{what}: got {got!r}, expected {want!r}")

    for what, changed, want in SELECT_CASES:
        expect(what, select(changed, Tree(**TEST_TREE))[0], want)
    count = len(SELECT_CASES)

    # The order of the paths does not matter.
    expect("reversed order", select(["experiments/e/x", "README.md"], Tree(**TEST_TREE))[0], ["e", PP])
    # A new experiment is in the tree, so it is selected, with placement-policy, which
    # requires its entry in governance/units.json.
    new = Tree(checked=TEST_TREE["checked"] + ["new"], dirs=TEST_TREE["dirs"] + ["new"], depends=TEST_TREE["depends"])
    expect("a new experiment", select(["experiments/new/check.sh", "experiments/new/ci.json"], new)[0], ["new", PP])
    expect("a new experiment and its unit", select(["experiments/new/check.sh", "governance/units.json"], new)[0],
           ["new", PP])
    # Dependencies that could not be read select everything, whatever changed.
    expect("unread dependencies", select(["README.md"], Tree(**TEST_TREE, doubt="unreadable"))[0], ALL)
    # Without placement-policy there is nothing to run for a change to the policy.
    bare = Tree(checked=["a"], dirs=["a"])
    expect("the policy without its experiment", select(["governance/units.json"], bare)[0], ALL)
    expect("an experiment without placement-policy", select(["experiments/a/x"], bare)[0], ["a"])
    # An experiment that depends on every other one.
    wide = Tree(checked=["a", "w"], dirs=["a", "w", "x"], depends={"w": ALL_DIRS})
    expect("depends on every experiment", select(["experiments/x/f"], wide)[0], ["w"])
    # A cycle of dependencies ends.
    cycle = Tree(checked=["a", "b"], depends={"a": {"b"}, "b": {"a"}})
    expect("a cycle", select(["experiments/a/x"], cycle)[0], ["a", "b"])
    # The reasons name the changed path and the dependency.
    reasons = select(["experiments/a/A.lean"], Tree(**TEST_TREE))[1]
    expect("reasons", [r for r in reasons if r.startswith(("a:", "c:"))],
           ["a: 'experiments/a/A.lean' changed", "c: depends on b"])
    # The reason for everything names the kind of path, so that the log tells a shared path
    # from one that is merely unknown.
    for path, kind in (("scripts/check-axioms.py", "shared"), ("lakefile.toml", "shared"),
                       ("Makefile", "outside every classified area"), ("experiments/gone/x", "deleted or renamed"),
                       ("../x", "not a path inside the repository")):
        got = select([path], Tree(**TEST_TREE))[1]
        if len(got) != 1 or kind not in got[0]:
            failures.append(f"the reason for {path}: got {got!r}, expected one that says {kind!r}")
    count += 14

    def write(path, text):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def run_git(repo, *args):
        return git(repo, "-c", "user.name=test", "-c", "user.email=test@example.invalid",
                   "-c", "commit.gpgsign=false", *args).decode().strip()

    def commit(repo, message):
        run_git(repo, "add", "-A")
        run_git(repo, "commit", "-q", "--allow-empty", "-m", message)
        return run_git(repo, "rev-parse", "HEAD")

    require = '[[require]]\nname = "x"\npath = "%s"\n'
    with tempfile.TemporaryDirectory() as tmp:
        # read_tree: where a dependency is read from, and where it is not.
        repo = Path(tmp) / "tree"
        exp = repo / "experiments"
        for name in ("base", "lake", "ci", "script", "claims", "readme", "output", "any", "std-only", PP):
            write(exp / name / "check.sh", "echo ok\n")
        write(exp / "records" / "r.json", "{}")
        # The directory of the records runs the output of an experiment, and has no check.sh.
        write(exp / "records" / "run.sh", "cat ../readme/out/kernel.wgsl\n")
        write(exp / "lake" / "lakefile.toml", 'name = "lake"\n' + require % "../base" + require % "../../std")
        write(exp / "ci" / "ci.json", '{"lake-dependencies": ["base"]}')
        write(exp / "script" / "check.sh", "bash ../base/generate.sh\n")
        write(exp / "claims" / "tested-claims.txt", "record gpu ../records/r.json\n")
        write(exp / "readme" / "README.md", "See [base](../base/README.md).\n")
        write(exp / "output" / ".lake" / "packages" / "x.sh", "bash ../base/generate.sh\n")
        write(exp / "output" / "out" / "log.txt", "../base\n")
        write(exp / "any" / "check.sh", 'for e in base lake; do bash "../$e/generate.sh"; done\n')
        write(exp / "std-only" / "lakefile.toml", 'name = "s"\n' + require % "../../std" + require % "../..")
        tree = read_tree(repo)
        others = set(tree.dirs)
        expect("read_tree: no doubt", tree.doubt, None)
        expect("read_tree: checked", tree.checked, sorted(others - {"records"}))
        for name, want in (("base", set()), ("lake", {"base"}), ("ci", {"base"}), ("script", {"base"}),
                           ("claims", {"records"}), ("readme", set()), ("output", set()),
                           ("any", others - {"any"}), ("std-only", set()), (PP, others - {PP})):
            expect(f"read_tree: dependencies of {name}", tree.depends[name], want)
        expect("read_tree: selection", select(["experiments/base/x"], tree)[0], ["any", "base", "ci", "lake", PP, "script"])
        expect("read_tree: a record", select(["experiments/records/r.json"], tree)[0], ["any", "claims", PP])
        expect("read_tree: dependencies of a directory without check.sh", tree.depends["records"], set())
        expect("read_tree: not through a directory without check.sh", select(["experiments/readme/x"], tree)[0],
               ["any", PP, "readme"])
        count += 16
        # What cannot be read is a doubt.
        for what, file, text in (
                ("a lakefile that is not TOML", "lakefile.toml", "name = "),
                ("a lakefile.lean", "lakefile.lean", "import Lake\n"),
                ("a required experiment that does not exist", "lakefile.toml", require % "../missing"),
                ("a required path inside an experiment", "lakefile.toml", require % "../base/sub"),
                ("a required path that is not a string", "lakefile.toml", '[[require]]\nname = "x"\npath = 1\n')):
            write(exp / "base" / file, text)
            tree = read_tree(repo)
            if not tree.doubt:
                failures.append(f"read_tree: {what} is not a doubt")
            expect(f"read_tree: {what} selects all", select(["README.md"], tree)[0], ALL)
            (exp / "base" / file).unlink()
            count += 1
        expect("read_tree: no doubt after the controls", read_tree(repo).doubt, None)

        # changed_paths and the command line, on a repository with a pull request: main has
        # moved on since the branch started, which must not count as a change of the branch.
        repo = Path(tmp) / "git"
        repo.mkdir()
        run_git(repo, "init", "-q", "-b", "main")
        for name in ("a", "b", "c", "gone", PP):
            write(repo / "experiments" / name / "check.sh", "echo ok\n")
        write(repo / "experiments" / "b" / "lakefile.toml", 'name = "b"\n' + require % "../a")
        write(repo / "experiments" / "c" / "old.txt", "old\n")
        write(repo / "README.md", "readme\n")
        start = commit(repo, "start")
        run_git(repo, "checkout", "-q", "-b", "pr")
        write(repo / "experiments" / "a" / "A.lean", "theorem a : True := trivial\n")
        run_git(repo, "mv", "experiments/c/old.txt", "experiments/c/new.txt")
        head = commit(repo, "change a, rename a file of c")
        run_git(repo, "checkout", "-q", "main")
        write(repo / "scripts" / "shared.py", "pass\n")
        base = commit(repo, "main moves on")
        run_git(repo, "checkout", "-q", "pr")
        expect("changed_paths: against the merge base", changed_paths(repo, base, head),
               (["experiments/a/A.lean", "experiments/c/new.txt", "experiments/c/old.txt"], None))
        expect("changed_paths: nothing changed", changed_paths(repo, base, start), ([], None))
        for what, args in (("an unknown revision", (base, "0" * 40)), ("no revision", ("", head)),
                           ("an option as a revision", ("--all", head)), ("no repository", None)):
            paths, problem = changed_paths(Path(tmp), base, head) if args is None else changed_paths(repo, *args)
            if paths is not None or not problem or (what.endswith("revision") and "unknown" not in what
                                                    and "no revision to compare" not in problem):
                failures.append(f"changed_paths: {what} gives {paths!r} and the reason {problem!r}")
        shallow = Path(tmp) / "shallow"
        run_git(Path(tmp), "clone", "-q", "--depth", "1", "--branch", "pr", repo.as_uri(), str(shallow))
        paths, problem = changed_paths(shallow, head, head)
        if paths is not None or "shallow" not in (problem or ""):
            failures.append(f"changed_paths: a shallow clone gives {paths!r} and the reason {problem!r}")
        count += 7

        def cli(root, *args):
            result = subprocess.run([sys.executable, "-I", __file__, str(root), *args], capture_output=True, text=True)
            outputs = dict(line.split("=", 1) for line in result.stdout.splitlines())
            names = [item["experiment"] for item in json.loads(outputs.get("matrix", '{"include":[]}'))["include"]]
            return result.returncode, names, outputs, result.stderr

        everything = ["a", "b", "c", "gone", PP]
        for what, args, want in (
                ("no event", (), everything),
                ("a push", ("--event", "push", "--base", base, "--head", head), everything),
                ("a manual run", ("--event", "workflow_dispatch"), everything),
                ("a pull request", ("--event", "pull_request", "--base", base, "--head", head), ["a", "b", "c", PP]),
                ("a pull request without revisions", ("--event", "pull_request"), everything),
                ("a pull request with an unknown base", ("--event", "pull_request", "--base", "0" * 40, "--head", head),
                 everything)):
            code, names, outputs, log = cli(repo, *args)
            expect(f"command line: {what}: exit code", code, 0)
            expect(f"command line: {what}: matrix", names, want)
            expect(f"command line: {what}: count", outputs.get("count"), str(len(want)))
            expect(f"command line: {what}: total", outputs.get("total"), "5")
            if "selection:" not in log or not outputs.get("selection"):
                failures.append(f"command line: {what}: no reason in the log or the outputs")
            count += 1
        expect("command line: the sentence names the selection", cli(
            repo, "--event", "pull_request", "--base", base, "--head", head)[2]["selection"],
            "Only 4 of the 5 experiments were checked, those that this pull request can affect: "
            "a, b, c, placement-policy. The others are checked on pushes to main.")
        # A pull request of documents selects nothing, and says so.
        run_git(repo, "checkout", "-q", "-b", "docs", start)
        write(repo / "README.md", "another readme\n")
        docs = commit(repo, "documents")
        code, names, outputs, log = cli(repo, "--event", "pull_request", "--base", base, "--head", docs)
        expect("command line: documents", (code, names, outputs.get("count"), outputs.get("matrix")),
               (0, [], "0", '{"include":[]}'))
        if not outputs.get("selection", "").startswith("None of the 5 experiments"):
            failures.append(f"command line: documents: the sentence is {outputs.get('selection')!r}")
        # A pull request that deletes an experiment selects everything.
        run_git(repo, "checkout", "-q", "-b", "delete", start)
        run_git(repo, "rm", "-q", "-r", "experiments/gone")
        deleted = commit(repo, "delete an experiment")
        code, names, outputs, log = cli(repo, "--event", "pull_request", "--base", base, "--head", deleted)
        expect("command line: a deleted experiment", (code, names), (0, ["a", "b", "c", PP]))
        if "deleted or renamed" not in log:
            failures.append(f"command line: a deleted experiment: the log is {log!r}")
        # A path with a line break reaches the log only, quoted, and no output.
        run_git(repo, "checkout", "-q", "-b", "odd", start)
        write(repo / "experiments" / "a" / "x\nmatrix=bad", "x\n")
        odd = commit(repo, "a path with a line break")
        code, names, outputs, log = cli(repo, "--event", "pull_request", "--base", base, "--head", odd)
        expect("command line: a path with a line break", (code, names, sorted(outputs)),
               (0, ["a", "b", PP], ["count", "matrix", "selection", "total"]))
        # An invalid ci.json fails whatever is selected.
        write(repo / "experiments" / "c" / "ci.json", '{"unknown": 1}')
        expect("command line: an invalid ci.json", cli(repo, "--event", "pull_request", "--base", base, "--head", docs)[0], 1)
        expect("command line: an unknown option", cli(repo, "--unknown")[0], 2)
        count += 6

    for failure in failures:
        print(f"FAIL: {failure}", file=sys.stderr)
    if failures:
        return 1
    print(f"self-test: {count} cases passed")
    return 0


def main(argv):
    args = argv[1:]
    if args == ["self-test"]:
        return self_test()
    options = {"--event": "", "--base": "", "--head": ""}
    positional = []
    while args:
        arg = args.pop(0)
        if arg in options and args:
            options[arg] = args.pop(0)
        elif arg.startswith("--") or positional:
            print(__doc__.split("\n\n")[1], file=sys.stderr)
            return 2
        else:
            positional.append(arg)
    root = Path(positional[0] if positional else ".")
    experiments_dir = root / "experiments"
    problems, check = [], []
    for script in sorted(experiments_dir.glob("*/check.sh")):
        name = script.parent.name
        if not NAME.match(name):
            problems.append(f"experiments/{name}: the directory name must match {NAME.pattern}")
            continue
        path = script.parent / "ci.json"
        config = {}
        if path.is_file():
            try:
                config = json.loads(path.read_text(encoding="utf-8"))
            except (ValueError, UnicodeDecodeError) as error:
                problems.append(f"experiments/{name}/ci.json: not valid JSON: {error}")
                continue
            found = validate(name, config, experiments_dir)
            if found:
                problems += [f"experiments/{name}/ci.json: {p}" for p in found]
                continue
        check.append(entry(name, config))
    if not check:
        problems.append("no experiments/*/check.sh found")
    if problems:
        for problem in problems:
            print(f"error: {problem}", file=sys.stderr)
        return 1
    names = [item["experiment"] for item in check]
    selected, sentence, reasons = decide(root, options["--event"], options["--base"], options["--head"], names)
    for reason in reasons:
        print(f"selection: {reason}", file=sys.stderr)
    print(f"selection: {sentence}", file=sys.stderr)
    # One line each: `sentence` holds validated experiment names and fixed text only, never
    # a path of the pull request, which could hold a line break.
    assert "\n" not in sentence and "\r" not in sentence
    print("matrix=" + json.dumps({"include": [item for item in check if item["experiment"] in selected]},
                                 separators=(",", ":")))
    print(f"count={len(selected)}")
    print(f"total={len(names)}")
    print(f"selection={sentence}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
