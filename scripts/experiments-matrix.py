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
    "exhaustive-args": ["--exhaustive"],   # on pushes to main and manual runs, check.sh
                                           # runs with these arguments instead of none
    "exhaustive-schedule": true,           # run them on the scheduled run (daily) and
                                           # manual runs instead: a push to main then runs
                                           # check.sh without arguments, as a pull request
                                           # does (default false; needs exhaustive-args)
    "cache-lake-packages": true            # also cache the experiment's .lake/packages
                                           # (default false)
  }

Every key is optional; an unknown key, a wrong type or a tool outside TOOLS is an error.
The file selects among installs that the workflow defines; it cannot add commands.

Selection. Without --event, or with an event other than pull_request and schedule (a push to
main, a manual run), every experiment is selected. With `--event schedule` (the daily run of
the default branch) the experiments with `exhaustive-schedule` are selected, and no other. With `--event pull_request --base REV --head REV`
the paths that differ between the merge base of the two revisions and REV of --head decide
(`select` below, a function of those paths and of what `read_tree` reads from REPO_ROOT):

  * a path that every experiment builds against or is checked with (SHARED_DIRS,
    SHARED_FILES) selects all experiments;
  * a path under experiments/<name>/ selects <name>, and every experiment that depends on
    it, directly or through others, also through a directory without check.sh;
  * a path under an experiments/<name>/ that the tree does not hold (deleted or renamed)
    selects every experiment that still names <name> (`../<name>` in a file, `lake-
    dependencies` of a ci.json) or depends on every other one, and what depends on those: the
    others cannot read a directory that they do not name. A name of it in any other form
    that is read (`experiments/<name>` outside a *.lean file, `@<name>` in tested-claims.txt,
    a record, a `path` requirement) already makes its experiment depend on every other one, or
    is a doubt; a Lean file that opens a file under another spelling than `../<name>` is not
    seen (below);
  * the placement policy, its machine form and its evaluator (POLICY_DIRS, POLICY_FILES)
    select nothing: the governance job checks them on every event (governance/check.sh);
  * a document that no check reads selects nothing: the files of DOC_FILES, and under
    DOC_DIRS a file of a document type (DOC_SUFFIXES) only;
  * anything else selects all experiments: a path outside these lists (any other file under
    docs/ among them), no changed path at all, a dependency that cannot be read (a
    lakefile.toml that is not TOML, a lakefile.lean, a required path that does not exist, a
    tested-claims.txt that scripts/tested-claims.py rejects), a shallow clone, a failed git
    command.

What `read_tree` reads as a dependency of experiments/<name>/ on another directory of
experiments/:

  * a `path` requirement of its lakefile.toml, resolved as a path, and `lake-dependencies`
    of its ci.json;
  * in its tested-claims.txt, read with the parser of scripts/tested-claims.py: a rule
    `CLAIM<TAB>@OTHER`, and a `record` line. A record outside build output is committed data,
    so it selects its readers when its own directory changes and not when something changes
    that this directory depends on. A record under tests/ (those of tests/gpu-conformance,
    whose scripts name the experiments whose output they run) is outside experiments/, and a
    change there selects every experiment. The templates of the rules are text, not paths;
  * in every other file that is not *.md, in every subdirectory but build output (.lake,
    out, target), on a line that is not a comment (`#`, `//`): `../<other>`, and
    `experiments/<other>`, the same directory named from the root. Of a *.lean file only
    `../<other>` is read, comments included.

An experiment whose files reach outside its directory without naming where (UNRESOLVED:
`../$name`, `cd ..`, `$(dirname "$PWD")`, `git rev-parse --show-toplevel`, `.parent.parent`,
`$root/experiments/$name`, a symbolic link, and the like) depends on every other one: a
change to any experiment selects it, and the log names the file and the text. So does one
that climbs back past a sibling it named (`../<name>/../..`), although that reaches the
root of the repository, which a file may: a pattern cannot count how far a path climbs, and
a file that means the root writes `../..`.

The selection is a decision about cost, not evidence. It does not see: a name of another
experiment built from parts (`d=..; "$d/other"`, `"exp" + "eriments"`), a path from the
root of the repository whose text does not hold `experiments` (`cd ../..` and then a
variable that holds it), `..` followed by an argument that is not an option (`rsync ..
dest`), a climb past a path of two or more names (`a/b/../../..`, `"$here/sub/../.."`), a
file that a Lean program opens under a name other than `../<other>`, a file tracked under
.lake/, out/ or target/, and what a line that starts with `#` or `//` does when it is not
a comment (in a here-document). An experiment that reads a file in such a way is not
selected, and its failure then shows on main, where every experiment runs.

Prints, in the format of $GITHUB_OUTPUT: `matrix=<json>`, a job matrix `{"include": [...]}`
with one entry per check job (none: `{"include":[]}`, which a job must not expand), each of
which runs the selected experiments in its `members` one after another (`group` below);
`count=<n>`, the number of selected experiments; `total=<n>`, the number of experiments; and
`selection=<text>`, one sentence that says what is selected and why. The reasons, with the
changed paths, go to stderr.
Exits with code 1 and one message per problem on stderr if any ci.json is invalid or no
experiment is found. Every ci.json is validated, whatever is selected.
"""

import importlib.util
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
    "exhaustive-schedule": False,
    "cache-lake-packages": False,
}
MAX_TIMEOUT = 360  # The GitHub-hosted runner limit.
# A check job runs up to MAX_MEMBERS experiments one after another: each job pays for its
# runner, checkout and toolchains once, and experiments that share a Lake dependency build it
# once. The workflow has a step that restores, and one that saves, the Lake build of each
# member (a slot), MAX_MEMBERS of each; the self-test compares the two. A selection of MIN_JOBS
# experiments or fewer runs one job per experiment, and a larger one at least MIN_JOBS jobs, so
# that a pull request that selects a few experiments still runs them side by side.
MAX_MEMBERS = 8
MIN_JOBS = 10
# The minutes a member of a job takes besides its check.sh, which only check.sh's own
# timeout-minutes bounds: restoring its Lake build, the tool versions and the axiom report. The
# job timeout adds them for each member, so that a member that runs to its timeout does not end
# the job before the others.
MEMBER_SLACK = 10
# An experiment whose timeout-minutes is at least this runs in a job of its own: a long check
# delays every member after it, and the job then ends long after the others.
LONG_TIMEOUT = 60
WORKFLOW = Path(__file__).resolve().parent.parent / ".github" / "workflows" / "experiments.yml"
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

    scheduled = config.get("exhaustive-schedule", False)
    if not isinstance(scheduled, bool):
        problems.append("exhaustive-schedule must be true or false")
    elif scheduled and not args:
        problems.append("exhaustive-schedule needs exhaustive-args: the scheduled run would repeat the run of a push")

    if not isinstance(config.get("cache-lake-packages", False), bool):
        problems.append("cache-lake-packages must be true or false")
    return problems


def entry(name, config, mathlib=False):
    """The matrix entry of experiment `name` with its ci.json `config`; `mathlib` is whether its
    lake-manifest.json requires mathlib, which its check.sh may fetch with `lake exe cache get`."""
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
        # The exhaustive-args run on the schedule and manual runs, not on pushes to main.
        "exhaustive-schedule": config.get("exhaustive-schedule", False),
    }
    result.update({tool: tool in tools for tool in TOOLS})
    # Its own job: a mathlib that it fetches or keeps (under .lake/packages, which the job keeps
    # for the next member) fills a runner's disk for one experiment; a long check (LONG_TIMEOUT)
    # would hold back the members after it.
    result["alone"] = (result["mathlib-cache"] or bool(packages) or mathlib
                       or result["timeout-minutes"] >= LONG_TIMEOUT)
    return result


def job_minutes(members):
    """The timeout of a job of `members`, before the runner limit: their timeouts and slack."""
    return sum(item["timeout-minutes"] + MEMBER_SLACK for item in members)


def group(items):
    """The check jobs for the selected entries `items` (of `entry`): a list of matrix entries,
    each with its `members` (entries, by name), a `name` that lists them, a `timeout-minutes`
    of `job_minutes` (each member keeps its own, which the workflow enforces) and,
    for each tool, whether a member needs it.

    An entry with `alone` gets a job of its own. The others are split into at least
    min(MIN_JOBS, their number) jobs of at most MAX_MEMBERS: the experiments joined by a
    Lake dependency (`lake-dirs` in common), so that a job builds a shared dependency once, are
    cut into pieces of at most the average number of members and the average total timeout of
    a job (and halved while there are fewer pieces than jobs), and the pieces go, the longest
    first by timeout, to the job with the least total timeout that has room for them."""
    alone = [item for item in items if item["alone"]]
    rest = sorted((item for item in items if not item["alone"]), key=lambda item: item["experiment"])
    parent = {}

    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for item in rest:
        dirs = item["lake-dirs"].split()
        for other in dirs[1:]:
            parent[find(other)] = find(dirs[0])
    components = {}
    for item in rest:
        components.setdefault(find(item["lake-dirs"].split()[0]), []).append(item)
    jobs_wanted = min(len(rest), max(MIN_JOBS, -(-len(rest) // MAX_MEMBERS)))
    weight = job_minutes
    # A piece holds at most the average number of members of a job, and at most the average
    # total timeout of a job unless it has one member only.
    size = -(-len(rest) // jobs_wanted) if rest else 1
    budget = -(-weight(rest) // jobs_wanted) if rest else 0
    pieces = []
    for members in components.values():
        piece = []
        for item in members:
            if piece and (len(piece) == size or weight(piece) + item["timeout-minutes"] > budget):
                pieces.append(piece)
                piece = []
            piece.append(item)
        pieces.append(piece)
    # Fewer pieces than jobs (experiments joined by dependencies): halve the largest, so that
    # each job gets one. A piece of two or more members is left while there are fewer pieces
    # than jobs, since there are at least as many members.
    while len(pieces) < jobs_wanted:
        largest = max(pieces, key=len)
        pieces.remove(largest)
        half = len(largest) // 2
        pieces += [largest[:half], largest[half:]]
    bins = [[] for _ in range(jobs_wanted)]

    def place(members):
        """Into the job with the least total timeout that has room, or a new one."""
        room = [b for b in bins if len(b) + len(members) <= MAX_MEMBERS
                and weight(b) + weight(members) <= MAX_TIMEOUT]
        if not room:
            return False
        min(room, key=lambda b: (weight(b), len(b))).extend(members)
        return True

    for piece in sorted(pieces, key=lambda members: (-weight(members), members[0]["experiment"])):
        if not place(piece):
            for item in piece:
                if not place([item]):
                    bins.append([item])
    jobs = []
    for members in [[item] for item in alone] + [b for b in bins if b]:
        members = sorted(members, key=lambda item: item["experiment"])
        job = {"name": ", ".join(item["experiment"] for item in members),
               "members": members,
               "timeout-minutes": min(MAX_TIMEOUT, job_minutes(members))}
        job.update({tool: any(item[tool] for item in members) for tool in TOOLS})
        jobs.append(job)
    return sorted(jobs, key=lambda job: job["name"])


# What every experiment builds against or is checked with: the shared Lean libraries, the
# shared checkers, the generated crates, and the workflows (tested-claims.py reads the pinned
# versions from experiments.yml).
SHARED_DIRS = ("Evidentc", "std", "scripts", "crates", ".github")
SHARED_FILES = ("Evidentc.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json")
# What only governance/check.sh reads, which the governance job runs on every event.
POLICY_DIRS = ("governance",)
POLICY_FILES = ("AGENTS.md", "docs/placement-policy.md", "experiments/README.md")
# Documents that no check reads. (A README.md inside an experiment is not one of them: the
# lint requires its sections, and a check.sh may compare it with what it measures.) Under a
# directory of documents only a file of a document type is one: scripts/placement-collect.py
# reads every tracked lakefile.lean, lakefile.toml, lake-manifest.json, Cargo.toml,
# Cargo.lock and tested-claims.txt, wherever it is, and governance/check.sh fails on what
# it finds there; such a file selects every experiment, since one may read it too. The types
# are those that docs/ holds.
DOC_DIRS = ("docs",)
DOC_SUFFIXES = (".md", ".svg")
DOC_FILES = ("README.md", "CONTRIBUTING.md", "SECURITY.md", "LICENSE", "OUTPUT-EXCEPTION.md")
# Directories of build output, which hold no source.
OUTPUT_DIRS = (".lake", "out", "target", "__pycache__")
# A file of another experiment, named from the experiment's directory or from the root.
SIBLING = re.compile(r"\.\./([a-z0-9][a-z0-9-]*)")
ROOTED = re.compile(r"(?<![\w.-])experiments/([a-z0-9][a-z0-9-]*)")
# Text that reaches outside the experiment's directory without naming where: a sibling
# given by a variable, a pattern or a format (`../%s`); the directory of the experiments
# itself (`..` as a word that ends a command or follows an option, as in `cd ..`, `cd ../`,
# `pushd ..`, `git -C ..`, `find .. -name`, `x=..`, `cd .. # up`, `cd .. 2>/dev/null`,
# `cd ..}`; `cd ..` or `pushd ..` before a quote, as in `bash -c 'cd ..'`; `<path>/..`; a
# name followed by `/../..`, as in `../<name>/../..` and `sub/../..`, which climbs past
# where it started; `".."` as an argument; the directory of $PWD; a `dirname` of a
# `dirname`; `.parent.parent`); the root of the repository asked of git; and the directory
# experiments/ of the root without the name of an experiment after
# it. Such an experiment depends on every other one. `..` followed by another word that is
# not an option is not in this list: in prose it is a range (`x0 .. x7`).
# `../..`, the root of the repository, is not in this list: every check.sh builds the shared
# libraries there, and a path from the root into another experiment spells `experiments`.
# `../<name>/../..` also reaches the root and is reported all the same: a pattern cannot
# count how far a path climbs, so a file that means the root writes `../..`.
ANY_SIBLING = re.compile(r"\.\./[\"'$*{\[?%]")
UNRESOLVED = re.compile("|".join((
    ANY_SIBLING.pattern,
    r"(?:[\w-]+[ \t]+|=)(?:\.\./?|\"\.\./?\"|'\.\./?')(?=[ \t]*(?:[\n;&|)<>#}`\\]|\d*>|-\w|$))",
    r"-\w[\w-]*[ \t]+(?:\.\./?|\"\.\./?\"|'\.\./?')(?=[\s;&|)<>}`\\]|$)",
    r"\b(?:cd|pushd)\s+[\"']?\.\.(?![\w./])",
    r"(?<!\.\.)/\.\.(?![\w./])",
    r"[(,/=]\s*[\"']\.\.[\"']",
    r"(?<![^\s\"'=(])(?:\.\.?/)?[\w-]+/\.\./\.\.(?![\w.])",
    r"dirname\s+[\"']?\$[({]?(?:PWD|pwd)",
    r"\bdirname[\s(\"'$]+(?:os\.path\.)?dirname\b",
    r"\$\{PWD%",
    r"--show-toplevel",
    r"\.parent\.parent|\.parents\[|os\.pardir",
    r"(?<![\w.-])experiments/(?![a-z0-9])",
    r"/experiments(?![\w/-])",
    r"[\"']experiments[\"']",
    r"\bcd\s+[\"']?experiments(?![\w/-])",
)))
# The file of rules of tested claims, which scripts/tested-claims.py reads: its grammar is
# read with that script's own parser, so that the two cannot disagree.
CLAIMS_FILE = "tested-claims.txt"


ALL_DIRS = object()


class Tree:
    """What `select` reads of the repository: `dirs`, the names of the directories under
    experiments/; `checked`, those with a check.sh; `depends`, for each name of `dirs` the
    set of names it depends on (ALL_DIRS for every other one); `reads`, for each name the
    set of names of which it reads a committed record and nothing else; `wide`, for a name
    that depends on every other one because of what a file holds, that reason; `mentions`,
    for each name the names that it gives as `../<name>` or in `lake-dependencies` and that
    are not in `dirs` (a deleted experiment that it still names); `doubt`, a reason why the
    dependencies could not be read completely, or None."""

    def __init__(self, checked, dirs=None, depends=None, doubt=None, reads=None, wide=None, mentions=None):
        self.checked = sorted(checked)
        self.dirs = set(dirs if dirs is not None else checked) | set(checked)
        self.depends = {name: set() for name in self.dirs}
        for name, deps in (depends or {}).items():
            self.depends[name] = self.dirs - {name} if deps is ALL_DIRS else set(deps)
        self.reads = {name: set((reads or {}).get(name, ())) for name in self.dirs}
        self.wide = dict(wide or {})
        self.mentions = {name: set((mentions or {}).get(name, ())) for name in self.dirs}
        self.doubt = doubt


def tested_claims_parser():
    """`parse_rules` of scripts/tested-claims.py, which stands beside this script."""
    spec = importlib.util.spec_from_file_location("tested_claims", Path(__file__).resolve().parent / "tested-claims.py")
    module = importlib.util.module_from_spec(spec)
    written, sys.dont_write_bytecode = sys.dont_write_bytecode, True  # Leave no __pycache__ in the checkout.
    try:
        spec.loader.exec_module(module)
    finally:
        sys.dont_write_bytecode = written
    return module.parse_rules


def below_experiments(directory, path):
    """The parts below experiments/ of `path`, written in a file of `directory` (a path from
    the root of the repository): () for experiments/ itself, None for a path outside it."""
    parts = Path(os.path.normpath(os.path.join(directory, path))).parts
    return parts[1:] if parts[:1] == ("experiments",) else None


def read_tree(root):
    """The Tree of the working tree at `root`."""
    experiments_dir = Path(root) / "experiments"
    dirs = sorted(p.name for p in experiments_dir.iterdir() if p.is_dir()) if experiments_dir.is_dir() else []
    checked = [name for name in dirs if (experiments_dir / name / "check.sh").is_file()]
    depends, reads, wide, mentions, doubts = {}, {}, {}, {}, []
    parse_rules = None
    for name in dirs:
        here = experiments_dir / name
        deps, records, unresolved, missing = set(), set(), [], set()

        def refer(file, found, what):
            """`file` names the directory `found` under experiments/."""
            if found in dirs:
                deps.update({found} - {name})
            else:
                unresolved.append(f"experiments/{name}/{file} holds {what!r}, which is not an experiment")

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
                # The path as Lake resolves it, whatever its spelling: `../base` and
                # `../../experiments/base` are the same directory.
                parts = below_experiments(f"experiments/{name}", path)
                if parts is None:
                    continue  # A path outside experiments/ is shared, and a change to it selects everything.
                if len(parts) == 1 and parts[0] in dirs and parts[0] != name:
                    deps.add(parts[0])
                elif len(parts) == 1:
                    doubts.append(f"experiments/{name}/lakefile.toml requires the path {path!r}, "
                                  "which is not another experiment")
                else:
                    doubts.append(f"experiments/{name}/lakefile.toml requires the path {path!r}, "
                                  "inside an experiment or experiments/ itself")
        try:
            config = json.loads((here / "ci.json").read_text(encoding="utf-8"))
            listed = config.get("lake-dependencies", []) if isinstance(config, dict) else []
            deps |= {dep for dep in listed if isinstance(dep, str) and dep in dirs and dep != name}
            missing |= {dep for dep in listed if isinstance(dep, str) and dep not in dirs}
        except (OSError, ValueError):
            pass  # No ci.json; an invalid one fails the validation in main.
        # Every file is read, in every subdirectory and of every type but *.md, also in a
        # directory without check.sh: another experiment may run its scripts.
        for folder, subfolders, files in os.walk(here):
            subfolders[:] = [d for d in subfolders if d not in OUTPUT_DIRS]
            inside = Path(folder).relative_to(experiments_dir).as_posix()
            for file in sorted(files + subfolders):
                shown = f"{inside}/{file}"[len(name) + 1:]
                if (Path(folder) / file).is_symlink():
                    # Where it points is not read; os.walk does not enter a linked directory.
                    unresolved.append(f"experiments/{name}/{shown} is a symbolic link")
                    continue
                if file in subfolders or file.endswith(".md"):
                    continue
                if file == CLAIMS_FILE:
                    # A record is data: it changes only with a change to its own directory, so
                    # what that directory depends on does not reach the reader. A record
                    # among build output is written by a run, so it is an ordinary dependency.
                    # `CLAIM<TAB>@NAME` reads the rules of the experiment NAME. A template is
                    # text that is compared, never a path that is opened.
                    try:
                        parse_rules = parse_rules or tested_claims_parser()
                        recorded, rules = parse_rules(str(Path(folder) / file))
                    except (Exception, SystemExit) as error:
                        doubts.append(f"experiments/{name}/{shown} cannot be read for dependencies: {error}")
                        continue
                    for path in recorded.values():
                        parts = below_experiments("experiments", os.path.relpath(path, experiments_dir))
                        if parts is None:
                            continue
                        if not parts or parts[0] not in dirs:
                            unresolved.append(f"experiments/{name}/{shown} reads the record {'/'.join(parts)!r}, "
                                              "which is not in an experiment")
                        elif set(parts) & set(OUTPUT_DIRS):
                            deps.update({parts[0]} - {name})
                        else:
                            records.update({parts[0]} - {name})
                    for rule in rules:
                        if rule["template"].startswith("@"):
                            # As tested-claims.py resolves it: ../NAME/tested-claims.txt.
                            parts = below_experiments(f"experiments/{inside}", os.path.join("..", rule["template"][1:]))
                            if parts is not None and len(parts) == 1:
                                refer(shown, parts[0], rule["template"])
                            else:
                                unresolved.append(f"experiments/{name}/{shown} holds {rule['template']!r}, "
                                                  "which is not an experiment")
                    continue
                try:
                    text = (Path(folder) / file).read_text(encoding="utf-8", errors="replace")
                except OSError as error:
                    doubts.append(f"experiments/{name}/{shown} cannot be read: {error}")
                    continue
                if file.endswith(".lean"):
                    # The manifests of claims are Lean strings that name scripts and records
                    # in prose; of a Lean file only `../<name>` is read.
                    code, match = text, ANY_SIBLING.search(text)
                else:
                    # A line that is a comment (`#`, `//`) runs nothing.
                    code = "\n".join(line for line in text.split("\n") if not line.lstrip().startswith(("#", "//")))
                    for found in ROOTED.findall(code):
                        refer(shown, found, f"experiments/{found}")
                    match = UNRESOLVED.search(code)
                for found in SIBLING.findall(code):
                    if found in dirs:
                        deps.update({found} - {name})
                    else:
                        # Perhaps a directory of the experiment itself (`../src` from a
                        # subdirectory); it counts only when an experiment of that name is
                        # deleted, and then selecting this one too is only cautious.
                        missing.add(found)
                if match:
                    unresolved.append(f"experiments/{name}/{shown} holds {match.group(0)!r}")
        depends[name] = ALL_DIRS if unresolved else deps
        reads[name] = records - deps
        mentions[name] = missing
        if unresolved:
            wide[name] = unresolved[0]
    return Tree(checked, dirs, depends, "; ".join(doubts) or None, reads, wide, mentions)


def select(changed, tree):
    """Which experiments of `tree.checked` a change to the paths `changed` can affect.

    Returns (names, reasons): `names` is the sorted list of selected experiments, or None for
    all of them; `reasons` is a list of lines that say why. See the module documentation.
    """
    if tree.doubt:
        return None, [f"all: {tree.doubt}"]
    if not changed:
        return None, ["all: no changed path was found"]
    touched, gone, reasons = {}, {}, []
    for path in sorted(changed):
        parts = path.split("/")
        if not path or path.startswith("/") or "" in parts or "." in parts or ".." in parts:
            return None, [f"all: {path!r} is not a path inside the repository"]
        top = parts[0]
        if path in SHARED_FILES or (top in SHARED_DIRS and len(parts) > 1):
            return None, [f"all: {path!r} is shared by every experiment"]
        if path in POLICY_FILES or (top in POLICY_DIRS and len(parts) > 1):
            reasons.append(f"nothing: {path!r} is checked by the governance job on every event")
        elif top == "experiments" and len(parts) > 2:
            if parts[1] not in tree.dirs:
                gone.setdefault(parts[1], path)
            else:
                touched.setdefault(parts[1], path)
        elif top in DOC_DIRS and len(parts) > 1:
            if not path.endswith(DOC_SUFFIXES):
                return None, [f"all: {path!r} is under {top}/ and is not a document "
                              f"({', '.join(DOC_SUFFIXES)}), so a check may read it"]
            reasons.append(f"nothing: {path!r} is a document that no check reads")
        elif path in DOC_FILES:
            reasons.append(f"nothing: {path!r} is a document that no check reads")
        else:
            return None, [f"all: {path!r} is outside every classified area"]
    selected = {}
    # Every directory that reaches a touched one along the dependencies, and every reader of
    # a record of a touched one with what depends on that reader.
    reached = {name: f"{path!r} changed" for name, path in touched.items()}
    # A deleted or renamed directory: what still names it, and what may read any directory.
    for removed, path in sorted(gone.items()):
        reasons.append(f"removed: {path!r} is under experiments/{removed}, which the tree does not hold "
                       "(deleted or renamed); what still names it is selected")
        for name in sorted(tree.dirs - set(reached)):
            if removed in tree.mentions.get(name, ()):
                reached[name] = f"names experiments/{removed}, which is not in the tree"
            elif name in tree.wide:
                reached[name] = f"may read experiments/{removed}, as every experiment: {tree.wide[name]}"
    queue = sorted(reached)
    while queue:
        target = queue.pop(0)
        for name in sorted(tree.dirs - set(reached)):
            if target in tree.depends.get(name, ()):
                reached[name] = f"depends on {target}"
                if name in tree.wide:
                    reached[name] += f", as on every experiment: {tree.wide[name]}"
            elif target in touched and target in tree.reads.get(name, ()):
                reached[name] = f"reads a committed record of {target}"
            else:
                continue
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


def decide(root, event, base, head, names, scheduled=()):
    """Returns (selected names, sentence for the report, reasons for the log). The sentence
    says what is selected: it is written before any check runs. `scheduled` holds the
    experiments with exhaustive-schedule, which are all that a scheduled run selects."""
    every = f"This run selects every experiment ({len(names)})"
    if event == "schedule":
        selected = [name for name in names if name in scheduled]
        if not selected:
            return [], (f"This run selects no experiment (of {len(names)}): none runs its exhaustive checks on the "
                        "schedule."), ["none: the event is schedule"]
        return selected, (f"This run selects {len(selected)} of {len(names)} experiments, "
                          f"{'the one' if len(selected) == 1 else 'those'} whose exhaustive checks run on the "
                          f"schedule: {', '.join(selected)}."), [f"{name}: exhaustive-schedule" for name in selected]
    if event != "pull_request":
        why = f"the event is {event}" if event else "no event was given"
        return names, f"{every}: {why}.", [f"all: {why}"]
    changed, problem = changed_paths(root, base, head)
    if changed is None:
        selected, reasons = None, [f"all: {problem}"]
    else:
        tree = read_tree(root)
        selected, reasons = select(changed, tree)
        reasons.insert(0, f"{len(changed)} changed path{'' if len(changed) == 1 else 's'} between the merge base "
                          "of the pull request and its head")
        reasons[1:1] = [f"experiments/{name} is taken to depend on every experiment: {why}"
                        for name, why in sorted(tree.wide.items())]
    if selected is None:
        return names, (f"{every}: this pull request changes something that every experiment may read, or what "
                       "it changes could not be determined."), reasons
    selected = [name for name in names if name in selected]
    if not selected:
        return [], (f"This run selects no experiment (of {len(names)}): this pull request changes nothing that "
                    "one reads."), reasons
    if len(selected) == len(names):
        return selected, f"{every}: this pull request can affect each of them.", reasons
    return selected, (f"This run selects {len(selected)} of {len(names)} experiments, "
                      f"{'the one' if len(selected) == 1 else 'those'} that this pull request can affect: "
                      f"{', '.join(selected)}. The others are checked on pushes to main."), reasons


# The tree of the self-test: b requires a, c requires b, d reads a record of gpu, which has
# no check.sh and whose sources name e, and f runs a script of lib, which has no check.sh and
# runs a script of e.
TEST_TREE = dict(checked=["a", "b", "c", "d", "e", "f"],
                 dirs=["a", "b", "c", "d", "e", "f", "gpu", "lib"],
                 depends={"b": {"a"}, "c": {"b"}, "gpu": {"e"}, "f": {"lib"}, "lib": {"e"}},
                 reads={"d": {"gpu"}})
ALL = None
# (what the case shows, changed paths, selected experiments or ALL)
SELECT_CASES = [
    ("the shared library", ["Evidentc/Ir.lean"], ALL),
    ("the root module of the shared library", ["Evidentc.lean"], ALL),
    ("evident", ["std/EvidentStd/Basic.lean"], ALL),
    ("a shared checker", ["scripts/check-axioms.py"], ALL),
    ("a generated crate", ["crates/evident-kernels/src/lib.rs"], ALL),
    ("the root lakefile", ["lakefile.toml"], ALL),
    ("the root toolchain", ["lean-toolchain"], ALL),
    ("the root manifest", ["lake-manifest.json"], ALL),
    ("the workflow", [".github/workflows/experiments.yml"], ALL),
    ("another workflow", [".github/dependabot.yml"], ALL),
    ("one experiment", ["experiments/c/C.lean"], ["c"]),
    ("one experiment, two files", ["experiments/c/C.lean", "experiments/c/check.sh"], ["c"]),
    ("the README of an experiment", ["experiments/c/README.md"], ["c"]),
    ("through a directory without check.sh, and not through a record", ["experiments/e/E.lean"], ["e", "f"]),
    ("a directory without check.sh selects those that run it", ["experiments/lib/run.sh"], ["f"]),
    ("an experiment and its dependent", ["experiments/b/B.lean"], ["b", "c"]),
    ("dependents through another experiment", ["experiments/a/A.lean"], ["a", "b", "c"]),
    ("a leaf has no dependents", ["experiments/c/C.lean"], ["c"]),
    ("a record selects its readers", ["experiments/gpu/records/d.json"], ["d"]),
    ("a record and what its directory names", ["experiments/gpu/records/d.json", "experiments/a/A.lean"],
     ["a", "b", "c", "d"]),
    ("the root README", ["README.md"], []),
    ("documents", ["docs/horner-form.md", "docs/assets/overview.svg", "CONTRIBUTING.md", "SECURITY.md",
                   "LICENSE", "OUTPUT-EXCEPTION.md"], []),
    ("a lakefile under docs/, which the collector of placement facts reads", ["docs/examples/lakefile.lean"], ALL),
    ("a document and a file under docs/ that is not one", ["docs/a.md", "docs/examples/Cargo.toml"], ALL),
    ("a file under docs/ without an extension", ["docs/Makefile"], ALL),
    ("a document under docs/ in other letters", ["docs/NOTES.MD"], ALL),
    ("the machine form of the policy", ["governance/PolicyTable.lean"], []),
    ("a unit", ["governance/units/c/package.json"], []),
    ("the policy document", ["docs/placement-policy.md"], []),
    ("AGENTS.md", ["AGENTS.md"], []),
    ("the README of experiments/", ["experiments/README.md"], []),
    ("an unknown file at the top", ["Makefile"], ALL),
    ("an unknown document at the top", ["NOTES.md"], ALL),
    ("an unknown directory", ["tools/x.py"], ALL),
    (".gitignore", [".gitignore"], ALL),
    ("the hooks", [".githooks/commit-msg"], ALL),
    ("another spelling of a document", ["readme.md"], ALL),
    ("an unknown file directly under experiments/", ["experiments/Makefile"], ALL),
    ("a file named as a shared directory", ["scripts"], ALL),
    ("a deleted experiment that nothing names", ["experiments/gone/check.sh"], []),
    ("a renamed experiment", ["experiments/gone/check.sh", "experiments/c/check.sh"], ["c"]),
    ("no changed path", [], ALL),
    ("a path that leaves the repository", ["../x"], ALL),
    ("an absolute path", ["/etc/passwd"], ALL),
    ("an empty path", [""], ALL),
    ("a path that leaves the documents", ["docs/../scripts/check-axioms.py"], ALL),
    ("a path with an empty part", ["docs//x.md"], ALL),
    ("documents and an experiment", ["README.md", "experiments/c/C.lean"], ["c"]),
    ("documents, the policy and an experiment", ["docs/horner-form.md", "governance/Governance.lean",
                                                 "experiments/b/B.lean"], ["b", "c"]),
    ("two experiments", ["experiments/d/D.lean", "experiments/c/C.lean"], ["c", "d"]),
    ("an experiment and a shared file", ["experiments/c/C.lean", "scripts/required-bump"], ALL),
    ("documents and an unknown file", ["README.md", "Makefile"], ALL),
    ("documents and a deleted experiment", ["README.md", "experiments/gone/x"], []),
    ("a deleted experiment and a shared file", ["experiments/gone/x", "scripts/check-axioms.py"], ALL),
]


def self_test():
    failures, checks = [], [0]

    def check(ok, message):
        checks[0] += 1
        if not ok:
            failures.append(message)

    def expect(what, got, want):
        check(got == want, f"{what}: got {got!r}, expected {want!r}")

    for what, changed, want in SELECT_CASES:
        expect(what, select(changed, Tree(**TEST_TREE))[0], want)

    # The check jobs (group): every selected experiment in exactly one job, at most
    # MAX_MEMBERS in a job and a total timeout within MAX_TIMEOUT, an experiment with mathlib
    # alone, one job each for up to MIN_JOBS experiments and at least MIN_JOBS jobs above that,
    # a tool where a member needs it, and the same jobs for the same selection in any order.
    import random
    rng = random.Random(4)

    def made(name, timeout=15, deps=(), tools=("naga-cli",), mathlib=False, packages=False, requires=False):
        config = {"timeout-minutes": timeout, "lake-dependencies": list(deps),
                  "tools": list(tools) + (["mathlib-cache"] if mathlib else []), "cache-lake-packages": packages}
        return entry(name, config, requires)

    for n in (0, 1, 2, MIN_JOBS, MIN_JOBS + 1, 15, 40, 75, 120):
        names = [f"e{i:03d}" for i in range(n)]
        items = [made(name, timeout=rng.choice((15, 15, 30, 60, 90, 360)),
                      deps=rng.sample(names[:i], min(i, rng.choice((0, 0, 1, 2)))),
                      tools=rng.choice(((), ("naga-cli",), ("naga-cli", "rust-toolchain"))),
                      mathlib=rng.random() < 0.03, packages=rng.random() < 0.02,
                      requires=rng.random() < 0.05)
                 for i, name in enumerate(names)]
        jobs = group(items)
        members = [m["experiment"] for job in jobs for m in job["members"]]
        expect(f"group of {n}: each experiment once", sorted(members), names)
        check(all(len(job["members"]) <= MAX_MEMBERS for job in jobs), f"group of {n}: a job above MAX_MEMBERS")
        check(all(job["timeout-minutes"] == min(MAX_TIMEOUT, sum(m["timeout-minutes"] + MEMBER_SLACK
                                                                 for m in job["members"]))
                  for job in jobs), f"group of {n}: a job timeout that is not the sum of its members' and slack")
        check(all(len(job["members"]) == 1
                  or sum(m["timeout-minutes"] + MEMBER_SLACK for m in job["members"]) <= MAX_TIMEOUT
                  for job in jobs), f"group of {n}: members whose timeouts exceed the runner limit")
        check(all(len(job["members"]) == 1 for job in jobs if any(m["alone"] for m in job["members"])),
              f"group of {n}: an experiment with mathlib shares a job")
        light = [item for item in items if not item["alone"]]
        light_jobs = [job for job in jobs if not job["members"][0]["alone"]]
        expect(f"group of {n}: the number of jobs", len(light_jobs) >= min(len(light), MIN_JOBS), True)
        if len(light) <= MIN_JOBS:
            expect(f"group of {n}: one job each", len(light_jobs), len(light))
        check(all(job[tool] == any(m[tool] for m in job["members"]) for job in jobs for tool in TOOLS),
              f"group of {n}: the tools of a job")
        check(all(job["name"] == ", ".join(m["experiment"] for m in job["members"]) for job in jobs),
              f"group of {n}: the name of a job")
        shuffled = items[:]
        rng.shuffle(shuffled)
        expect(f"group of {n}: the order of the selection", group(shuffled), jobs)
    # Experiments joined by a Lake dependency share a job when they fit in one.
    items = [made("base")] + [made(f"user{i}", deps=["base"]) for i in range(2)] + [made(f"x{i:02d}") for i in range(30)]
    together = [job for job in group(items) if any(m["experiment"] == "base" for m in job["members"])]
    expect("group: a dependency and its users together",
           {"base", "user0", "user1"} <= {m["experiment"] for m in together[0]["members"]}, True)
    # The workflow has a slot (a restore and a save step) for each member of a job.
    if WORKFLOW.is_file():
        text = WORKFLOW.read_text(encoding="utf-8")
        for kind in ("restore", "save"):
            found = sorted(int(i) for i in re.findall(rf"id: lake-{kind}-(\d+)\n", text))
            expect(f"the workflow: a {kind} step for each member", found, list(range(MAX_MEMBERS)))

    # exhaustive-schedule: a boolean, and only beside exhaustive-args.
    nowhere = Path("/nonexistent")
    for what, config, want in (
            ("exhaustive-schedule with exhaustive-args", {"exhaustive-args": ["--x"], "exhaustive-schedule": True}, []),
            ("exhaustive-schedule false alone", {"exhaustive-schedule": False}, []),
            ("exhaustive-schedule without exhaustive-args", {"exhaustive-schedule": True},
             ["exhaustive-schedule needs exhaustive-args: the scheduled run would repeat the run of a push"]),
            ("exhaustive-schedule not a boolean", {"exhaustive-args": ["--x"], "exhaustive-schedule": "yes"},
             ["exhaustive-schedule must be true or false"])):
        expect(f"validate: {what}", validate("x", config, nowhere), want)
    expect("entry: exhaustive-schedule by default", entry("x", {})["exhaustive-schedule"], False)
    expect("entry: alone without mathlib", entry("x", {})["alone"], False)
    expect("entry: alone below LONG_TIMEOUT", entry("x", {"timeout-minutes": LONG_TIMEOUT - 1})["alone"], False)
    expect("entry: alone at LONG_TIMEOUT", entry("x", {"timeout-minutes": LONG_TIMEOUT})["alone"], True)
    expect("entry: alone when the manifest requires mathlib", entry("x", {}, True)["alone"], True)
    expect("entry: alone with mathlib-cache", entry("x", {"tools": ["mathlib-cache"]})["alone"], True)
    expect("entry: alone with cache-lake-packages", entry("x", {"cache-lake-packages": True})["alone"], True)

    # A file that a shared script reads wherever git tracks it is not a document, whatever
    # directory holds it: scripts/placement-collect.py reads these names in the whole tree.
    for file in ("lakefile.lean", "lakefile.toml", "lake-manifest.json", "Cargo.toml", "Cargo.lock",
                 "tested-claims.txt", "ci.json", "lean-toolchain", "Example.lean", "lib.rs", "tool.py", "run.sh"):
        expect(f"docs/examples/{file}", select([f"docs/examples/{file}"], Tree(**TEST_TREE))[0], ALL)
    # The order of the paths does not matter.
    expect("reversed order", select(["experiments/c/x", "README.md"], Tree(**TEST_TREE))[0], ["c"])
    # A new experiment is in the tree, so it is selected; its unit in governance/units/ is
    # checked by the governance job.
    new = Tree(checked=TEST_TREE["checked"] + ["new"], dirs=TEST_TREE["dirs"] + ["new"], depends=TEST_TREE["depends"])
    expect("a new experiment", select(["experiments/new/check.sh", "experiments/new/ci.json"], new)[0], ["new"])
    expect("a new experiment and its unit",
           select(["experiments/new/check.sh", "governance/units/new/package.json"], new)[0],
           ["new"])
    # Dependencies that could not be read select everything, whatever changed.
    expect("unread dependencies", select(["README.md"], Tree(**TEST_TREE, doubt="unreadable"))[0], ALL)
    # The policy selects no experiment: the governance job checks it on every event.
    expect("the reason for the policy", select(["governance/units/c/package.json"], Tree(**TEST_TREE))[1],
           ["nothing: 'governance/units/c/package.json' is checked by the governance job on every event"])
    # An experiment that depends on every other one, and the reason for it in the log.
    wide = Tree(checked=["a", "v", "w"], dirs=["a", "v", "w", "x"], depends={"v": ALL_DIRS, "w": ALL_DIRS},
                wide={"v": "check.sh holds '/experiments'", "w": "check.sh holds 'cd ..'"})
    expect("depends on every experiment", select(["experiments/x/f"], wide)[0], ["v", "w"])
    expect("the reasons for the experiments that depend on every one", select(["experiments/x/f"], wide)[1][-2:],
           ["v: depends on x, as on every experiment: check.sh holds '/experiments'",
            "w: depends on x, as on every experiment: check.sh holds 'cd ..'"])
    # A record is read by those that name it, and by what depends on them; what the directory
    # of the record depends on does not reach them.
    record = Tree(checked=["r", "s", "t"], dirs=["g", "r", "s", "t"], depends={"g": {"t"}, "s": {"r"}}, reads={"r": {"g"}})
    expect("a record: its readers and their dependents", select(["experiments/g/records/x.json"], record)[0], ["r", "s"])
    expect("a record: not through its directory", select(["experiments/t/x"], record)[0], ["t"])
    # A deleted experiment selects what still names it, what depends on every other one, and
    # what depends on those; nothing else.
    named = Tree(checked=["a", "b", "c", "v"], dirs=["a", "b", "c", "v"], depends={"b": {"a"}, "v": ALL_DIRS},
                 wide={"v": "check.sh holds 'cd ..'"}, mentions={"a": {"gone"}, "c": {"other"}})
    expect("a deleted experiment: what names it and depends on it", select(["experiments/gone/x"], named)[0],
           ["a", "b", "v"])
    expect("a deleted experiment: the reasons", select(["experiments/gone/x"], named)[1],
           ["removed: 'experiments/gone/x' is under experiments/gone, which the tree does not hold (deleted or "
            "renamed); what still names it is selected",
            "a: names experiments/gone, which is not in the tree",
            "b: depends on a",
            "v: may read experiments/gone, as every experiment: check.sh holds 'cd ..'"])
    expect("a deleted experiment: another name", select(["experiments/other/x"], named)[0], ["c", "v"])
    expect("a deleted experiment beside a changed one", select(["experiments/gone/x", "experiments/c/x"], named)[0],
           ["a", "b", "c", "v"])
    # A cycle of dependencies ends.
    cycle = Tree(checked=["a", "b"], depends={"a": {"b"}, "b": {"a"}})
    expect("a cycle", select(["experiments/a/x"], cycle)[0], ["a", "b"])
    # The reasons name the changed path and the dependency.
    reasons = select(["experiments/a/A.lean"], Tree(**TEST_TREE))[1]
    expect("reasons", [r for r in reasons if r.startswith(("a:", "c:"))],
           ["a: 'experiments/a/A.lean' changed", "c: depends on b"])
    expect("the reason for a reader of a record", select(["experiments/gpu/records/d.json"], Tree(**TEST_TREE))[1][-1],
           "d: reads a committed record of gpu")
    # The reason for everything names the kind of path, so that the log tells a shared path
    # from one that is merely unknown.
    for path, kind in (("scripts/check-axioms.py", "shared"), ("lakefile.toml", "shared"),
                       ("Makefile", "outside every classified area"), ("experiments/gone/x", "deleted or renamed"),
                       ("../x", "not a path inside the repository"),
                       ("docs/examples/lakefile.lean", "not a document")):
        got = select([path], Tree(**TEST_TREE))[1]
        check(len(got) == 1 and kind in got[0], f"the reason for {path}: got {got!r}, expected one that says {kind!r}")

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
    EVERY = "every other one"
    # read_tree: (directory, file, text, the directories it depends on). Each directory also
    # holds a check.sh that names nothing, except `records` and `lib`.
    files = [
        ("base", "check.sh", "echo ok\n", set()),
        ("exp-f32", "check.sh", "echo ok\n", set()),
        # Where a dependency is read from.
        ("lake", "lakefile.toml", 'name = "lake"\n' + require % "../base" + require % "../../std", {"base"}),
        ("toml-root", "lakefile.toml", 'name = "t"\n' + require % "../../experiments/base", {"base"}),
        # Only the TOML parser reads this path: the text does not hold `../base`.
        ("toml-escape", "lakefile.toml", 'name = "t"\n' + require % "..\\u002Fbase", {"base"}),
        ("std-only", "lakefile.toml", 'name = "s"\n' + require % "../../std" + require % "../..", set()),
        ("ci", "ci.json", '{"lake-dependencies": ["base"]}', {"base"}),
        ("script", "check.sh", "bash ../base/generate.sh\n", {"base"}),
        ("digits", "check.sh", "grep -q exp ../exp-f32/Main.lean\n", {"exp-f32"}),
        ("nested", "tools/gen/run.sh", "bash ../../../base/generate.sh\n", {"base"}),
        ("python", "gen.py", 'data = open("../base/data.json").read()\n', {"base"}),
        ("lean-file", "Main.lean", '-- # not a comment line in Lean\n# eval include_str "../base/data.json"\n', {"base"}),
        ("lean-any", "Main.lean", 'def data (name : String) := IO.FS.readFile s!"../{name}/data.json"\n', EVERY),
        ("self", "check.sh", "bash ../self/x.sh\nbash ../../experiments/self/check.sh\n", set()),
        # The rules of tested claims, in the grammar of scripts/tested-claims.py: a record is
        # read as data, `@name` reads the rules of another experiment, a template is text.
        ("claims", "tested-claims.txt", "record gpu ../records/r.json\n", set()),
        ("passthrough", "tested-claims.txt",
         "# a comment\t@lake\n\n[Section]\nclaim_x\t@base\nclaim_y\tran {gpu.count} inputs\n", {"base"}),
        ("passthrough-missing", "tested-claims.txt", "claim_x\t@nowhere\n", EVERY),
        ("generated-record", "tested-claims.txt", "record gen ../base/out/r.json\n", {"base"}),
        ("claims-text", "tested-claims.txt",
         "claim_x\texperiments/base/run.sh (by hand), see ../base/records/x.json and ../$other\n", set()),
        # Where it is not.
        ("readme", "README.md", "See [base](../base/README.md); run `cd .. && bash base/x.sh`.\n"
         "Or `pushd ..`, `cd ../`, `find ..`, `../base/../../x` and `../%s`.\n", set()),
        ("output", ".lake/packages/x.sh", "bash ../base/generate.sh\n", set()),
        ("output", "out/log.txt", "../base\n", set()),
        ("comment", "check.sh", "# cd .. && bash base/x.sh, as experiments/base does\n  // experiments/base\n"
         "# By hand: bash ../base/generate.sh\n# pushd .. && git -C .. log && cd ../\necho ok\n", set()),
        ("lean-text", "Main.lean", 'def evidence := "experiments/base/run.sh, after cd .."\n', set()),
        ("root", "check.sh", "(cd ../.. && lake build)\n(cd ../../std && lake build)\n"
         "python3 -I ../../scripts/check-axioms.py check\nrustc --out-dir ../../target x.rs\n", set()),
        # A file of another experiment, named from the root of the repository.
        ("cd-root", "check.sh", "(cd ../.. && bash experiments/base/generate.sh)\n", {"base"}),
        ("root-var", "check.sh", 'root=../..\nbash "$root/experiments/base/generate.sh"\n', {"base"}),
        # A sibling that cannot be read from the text: the experiment depends on every other one.
        ("any", "check.sh", 'for e in base lake; do bash "../$e/generate.sh"; done\n', EVERY),
        ("glob", "check.sh", "cat ../*/ci.json\n", EVERY),
        ("brace", "check.sh", "ls ../{base,lake}/check.sh\n", EVERY),
        ("quoted", "check.sh", 'e=base\nbash ../"$e"/generate.sh\n', EVERY),
        ("cd-parent", "check.sh", "cd .. && bash base/generate.sh\n", EVERY),
        ("cd-quoted", "check.sh", 'cd ".."\nbash base/generate.sh\n', EVERY),
        ("up-from-script", "check.sh", 'bash "$(dirname "$0")/.."/base/generate.sh\n', EVERY),
        ("dirname", "check.sh", 'bash "$(dirname "$PWD")/base/generate.sh"\n', EVERY),
        ("pwd-cut", "check.sh", 'bash "${PWD%/*}/base/generate.sh"\n', EVERY),
        ("py-pardir", "gen.py", 'import os\nbase = os.path.join(os.pardir, "base")\n', EVERY),
        ("toplevel", "check.sh", 'top=$(git rev-parse --show-toplevel)\n', EVERY),
        ("root-any", "check.sh", 'root=../..\nfor e in base lake; do bash "$root/experiments/$e/x.sh"; done\n', EVERY),
        ("root-list", "check.sh", 'ls "$root/experiments"\n', EVERY),
        ("root-cd", "check.sh", "cd ../..\ncd experiments\nbash base/x.sh\n", EVERY),
        ("absent", "check.sh", "bash ../../experiments/nowhere/x.sh\n", EVERY),
        ("py-parent", "gen.py", 'from pathlib import Path\nbase = Path(__file__).parent.parent / "base"\n', EVERY),
        ("py-parents", "gen.py", 'from pathlib import Path\nbase = Path(__file__).parents[1] / "base"\n', EVERY),
        ("py-join", "gen.py", 'import os\nbase = os.path.join("..", "base")\n', EVERY),
        ("py-root", "gen.py", 'base = root / "experiments" / name\n', EVERY),
        ("cd-slash", "check.sh", "cd ../ && bash base/generate.sh\n", EVERY),
        ("pushd", "check.sh", "pushd .. >/dev/null\nbash base/generate.sh\n", EVERY),
        ("cd-comment", "check.sh", "cd .. # x\nbash base/generate.sh\n", EVERY),
        ("cd-redirect", "check.sh", "cd .. 2>/dev/null\nbash base/generate.sh\n", EVERY),
        ("cd-brace", "check.sh", "cd ..}\n", EVERY),
        ("pushd-comment", "check.sh", "pushd .. # x\nbash base/generate.sh\n", EVERY),
        ("cd-in-quotes", "check.sh", "bash -c 'cd ..'\nbash base/generate.sh\n", EVERY),
        ("git-c", "check.sh", "git -C .. ls-files\n", EVERY),
        ("find-parent", "check.sh", "find .. -name check.sh\n", EVERY),
        ("realpath", "check.sh", "siblings=$(realpath ..)\n", EVERY),
        ("arg-quoted", "check.sh", 'ls ".."\n', EVERY),
        ("assign-parent", "check.sh", "siblings=..\n", EVERY),
        ("py-percent", "gen.py", 'base = "../%s/data.json" % name\n', EVERY),
        ("py-format", "gen.py", 'base = "../{}/data.json".format(name)\n', EVERY),
        ("py-fstring", "gen.py", 'base = f"../{name}/data.json"\n', EVERY),
        ("py-dirname", "gen.py", "import os\nsiblings = os.path.dirname(os.path.dirname(__file__))\n", EVERY),
        ("sh-dirname", "check.sh", 'siblings=$(dirname "$(dirname "$0")")\n', EVERY),
        # It reaches the root, which `../..` may, and is reported: the pattern cannot count.
        ("climb-to-root", "check.sh", "cat ../base/../../x\n", EVERY),
        ("climb-sub", "check.sh", "ls sub/../..\n", EVERY),
        # Look-alikes of those that stay inside or name where they go.
        ("cd-sibling", "check.sh", "cd ../base/ && bash generate.sh\ncd ../exp-f32\n", {"base", "exp-f32"}),
        ("through", "check.sh", "cat ../base/../exp-f32/x\n", {"base", "exp-f32"}),
        ("inside", "check.sh", "realpath ./src\nls sub/../src\nls a/b/../.. ...\necho done...\n", set()),
        ("py-dirname-one", "gen.py", "import os\nhere = os.path.dirname(os.path.abspath(__file__))\n", set()),
        ("rust-rest", "src/main.rs", "let s = &v[..];\nlet t = b.slice(..);\nlet Foo { a, .. } = x;\n"
         "for i in 0..n {}\nlet [a, ..] = s;\n", set()),
        ("py-rst", "gen.py", '"""Data.\n\n.. note:: read here only\n\nEach line is `s x0 .. x7`, then c0 .. c7\n"""\n', set()),
        # A directory without check.sh: the records that others read, with a script that runs
        # the output of an experiment; and a library of scripts.
        ("records", "run.sh", "cat ../readme/out/kernel.wgsl\n", {"readme"}),
        ("records", "r.json", "{}", {"readme"}),
        ("lib", "run.sh", "bash ../base/generate.sh\n", {"base"}),
        ("uses-lib", "check.sh", "bash ../lib/run.sh\n", {"lib"}),
        # An experiment that is not in the tree (deleted), named as a sibling.
        ("names-removed", "check.sh", "bash ../removed/generate.sh\n", set()),
        ("ci-removed", "ci.json", '{"lake-dependencies": ["removed"]}', set()),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        repo = Path(tmp) / "tree"
        exp = repo / "experiments"
        wants = {}
        for name, file, text, want in files:
            wants[name] = want
            if name not in ("records", "lib") and file != "check.sh":
                write(exp / name / "check.sh", "echo ok\n")
            write(exp / name / file, text)
        (exp / "link").mkdir()
        write(exp / "link" / "check.sh", "bash run.sh\n")
        os.symlink("../base/generate.sh", exp / "link" / "run.sh")
        wants["link"] = EVERY
        tree = read_tree(repo)
        others = set(tree.dirs)
        every = sorted(name for name, want in wants.items() if want == EVERY)
        expect("read_tree: no doubt", tree.doubt, None)
        expect("read_tree: directories", others, set(wants))
        expect("read_tree: checked", tree.checked, sorted(others - {"records", "lib"}))
        for name, want in sorted(wants.items()):
            expect(f"read_tree: dependencies of {name}", tree.depends[name], others - {name} if want == EVERY else want)
            expect(f"read_tree: a reason in the log for {name}", name in tree.wide, want == EVERY)
        expect("read_tree: records read", {name: sorted(read) for name, read in tree.reads.items() if read},
               {"claims": ["records"]})
        expect("read_tree: the reason names the file and what it holds", tree.wide.get("cd-parent"),
               "experiments/cd-parent/check.sh holds 'cd ..'")
        expect("read_tree: selection", select(["experiments/base/x"], tree)[0],
               sorted(set(every) | {"base", "uses-lib"} | {name for name, want in wants.items()
                                                           if want != EVERY and "base" in want and name != "lib"}))
        expect("read_tree: a record", select(["experiments/records/r.json"], tree)[0], sorted(set(every) | {"claims"}))
        expect("read_tree: not through a record", select(["experiments/readme/x"], tree)[0], sorted(set(every) | {"readme"}))
        expect("read_tree: through a directory without check.sh", select(["experiments/lib/x"], tree)[0],
               sorted(set(every) | {"uses-lib"}))
        expect("read_tree: a deleted experiment that is named", {n for n, m in tree.mentions.items() if "removed" in m},
               {"names-removed", "ci-removed"})
        expect("read_tree: a deleted experiment", select(["experiments/removed/x"], tree)[0],
               sorted(set(every) | {"names-removed", "ci-removed"}))
        # What cannot be read is a doubt.
        for what, file, text in (
                ("a lakefile that is not TOML", "lakefile.toml", "name = "),
                ("a lakefile.lean", "lakefile.lean", "import Lake\n"),
                ("a required experiment that does not exist", "lakefile.toml", require % "../missing"),
                ("a required path inside an experiment", "lakefile.toml", require % "../base/sub"),
                ("a required path that is not a string", "lakefile.toml", '[[require]]\nname = "x"\npath = 1\n'),
                ("rules of tested claims that tested-claims.py rejects", "tested-claims.txt", "claim_x @lake\n")):
            write(exp / "base" / file, text)
            tree = read_tree(repo)
            check(bool(tree.doubt), f"read_tree: {what} is not a doubt")
            expect(f"read_tree: {what} selects all", select(["README.md"], tree)[0], ALL)
            (exp / "base" / file).unlink()
        expect("read_tree: no doubt after the controls", read_tree(repo).doubt, None)

        # changed_paths and the command line, on a repository with a pull request: main has
        # moved on since the branch started, which must not count as a change of the branch.
        repo = Path(tmp) / "git"
        repo.mkdir()
        run_git(repo, "init", "-q", "-b", "main")
        for name in ("a", "b", "c", "gone"):
            write(repo / "experiments" / name / "check.sh", "echo ok\n")
        write(repo / "experiments" / "b" / "lakefile.toml", 'name = "b"\n' + require % "../a")
        write(repo / "experiments" / "c" / "old.txt", "old\n")
        write(repo / "experiments" / "c" / "ci.json", '{"exhaustive-args": ["--x"], "exhaustive-schedule": true}')
        write(repo / "README.md", "readme\n")
        write(repo / "AGENTS.md", "agents\n")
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
            check(paths is None and problem and (not what.endswith("revision") or "unknown" in what
                                                 or "no revision to compare" in problem),
                  f"changed_paths: {what} gives {paths!r} and the reason {problem!r}")
        shallow = Path(tmp) / "shallow"
        run_git(Path(tmp), "clone", "-q", "--depth", "1", "--branch", "pr", repo.as_uri(), str(shallow))
        paths, problem = changed_paths(shallow, head, head)
        check(paths is None and "shallow" in (problem or ""),
              f"changed_paths: a shallow clone gives {paths!r} and the reason {problem!r}")

        def cli(root, *args):
            result = subprocess.run([sys.executable, "-I", __file__, str(root), *args], capture_output=True, text=True)
            outputs = dict(line.split("=", 1) for line in result.stdout.splitlines())
            names = sorted(member["experiment"] for job in json.loads(outputs.get("matrix", '{"include":[]}'))["include"]
                           for member in job["members"])
            return result.returncode, names, outputs, result.stderr

        def pull_request(revision):
            return cli(repo, "--event", "pull_request", "--base", base, "--head", revision)

        everything = ["a", "b", "c", "gone"]
        for what, args, want in (
                ("no event", (), everything),
                ("a push", ("--event", "push", "--base", base, "--head", head), everything),
                ("a manual run", ("--event", "workflow_dispatch"), everything),
                ("a scheduled run", ("--event", "schedule"), ["c"]),
                ("a pull request", ("--event", "pull_request", "--base", base, "--head", head), ["a", "b", "c"]),
                ("a pull request without revisions", ("--event", "pull_request"), everything),
                ("a pull request with an unknown base", ("--event", "pull_request", "--base", "0" * 40, "--head", head),
                 everything)):
            code, names, outputs, log = cli(repo, *args)
            expect(f"command line: {what}: exit code", code, 0)
            expect(f"command line: {what}: matrix", names, want)
            expect(f"command line: {what}: count", outputs.get("count"), str(len(want)))
            expect(f"command line: {what}: total", outputs.get("total"), "4")
            check("selection:" in log and outputs.get("selection"), f"command line: {what}: no reason in the log or the outputs")
        # The sentence says what is selected, not what was checked: it is written before any
        # check runs, and it is shown also when a check failed.
        expect("command line: the sentence of a push", cli(repo, "--event", "push")[2]["selection"],
               "This run selects every experiment (4): the event is push.")
        code, names, outputs, log = cli(repo, "--event", "schedule")
        expect("command line: the sentence of a scheduled run", outputs.get("selection"),
               "This run selects 1 of 4 experiments, the one whose exhaustive checks run on the schedule: c.")
        expect("command line: the matrix says which arguments wait for the schedule",
               {item["experiment"]: item["exhaustive-schedule"] for job in json.loads(outputs["matrix"])["include"]
             for item in job["members"]},
               {"c": True})
        expect("command line: the matrix of a push",
               {item["experiment"]: item["exhaustive-schedule"]
                for job in json.loads(cli(repo, "--event", "push")[2]["matrix"])["include"] for item in job["members"]},
               {"a": False, "b": False, "c": True, "gone": False})
        expect("command line: the sentence names the selection", pull_request(head)[2]["selection"],
               "This run selects 3 of 4 experiments, those that this pull request can affect: "
               "a, b, c. The others are checked on pushes to main.")
        # A pull request of documents selects nothing, and says so.
        run_git(repo, "checkout", "-q", "-b", "docs", start)
        write(repo / "README.md", "another readme\n")
        docs = commit(repo, "documents")
        code, names, outputs, log = pull_request(docs)
        expect("command line: documents", (code, names, outputs.get("count"), outputs.get("matrix")),
               (0, [], "0", '{"include":[]}'))
        expect("command line: the sentence of documents", outputs.get("selection"),
               "This run selects no experiment (of 4): this pull request changes nothing that one reads.")
        # The policy selects no experiment: the governance job checks it.
        run_git(repo, "checkout", "-q", "-b", "policy", start)
        write(repo / "AGENTS.md", "other agents\n")
        code, names, outputs, log = pull_request(commit(repo, "the policy"))
        expect("command line: the policy", (code, names, outputs.get("count")), (0, [], "0"))
        # One selected experiment, in the singular.
        run_git(repo, "checkout", "-q", "-b", "one", start)
        write(repo / "experiments" / "gone" / "x.txt", "x\n")
        code, names, outputs, log = pull_request(commit(repo, "one experiment"))
        expect("command line: the sentence of one experiment", outputs.get("selection"),
               "This run selects 1 of 4 experiments, the one that this pull request can affect: "
               "gone. The others are checked on pushes to main.")
        # A pull request that changes a shared file selects everything, and says why.
        run_git(repo, "checkout", "-q", "-b", "shared", start)
        write(repo / "scripts" / "other.py", "pass\n")
        code, names, outputs, log = pull_request(commit(repo, "a shared file"))
        expect("command line: a shared file", (code, names), (0, everything))
        check(outputs.get("selection", "").startswith("This run selects every experiment (4): this pull request changes"),
              f"command line: a shared file: the sentence is {outputs.get('selection')!r}")
        # A pull request that can affect every experiment does not speak of the others.
        run_git(repo, "checkout", "-q", "-b", "each", start)
        for name in ("a", "c", "gone"):
            write(repo / "experiments" / name / "x.txt", "x\n")
        code, names, outputs, log = pull_request(commit(repo, "every experiment"))
        expect("command line: every experiment, one by one", (code, names, outputs.get("selection")),
               (0, everything, "This run selects every experiment (4): this pull request can affect each of them."))
        # A pull request that deletes an experiment selects what still names it, and what
        # depends on that; here a names it, and b requires a.
        run_git(repo, "checkout", "-q", "-b", "delete", start)
        run_git(repo, "rm", "-q", "-r", "experiments/gone")
        deleted = commit(repo, "delete an experiment")
        code, names, outputs, log = pull_request(deleted)
        expect("command line: a deleted experiment that nothing names", (code, names), (0, []))
        check("deleted or renamed" in log, f"command line: a deleted experiment: the log is {log!r}")
        # The same deletion after a commit in which a names it: the pull request changes only
        # experiments/gone, and a is selected for naming it.
        run_git(repo, "checkout", "-q", "-b", "named", start)
        write(repo / "experiments" / "a" / "check.sh", "cat ../gone/check.sh\n")
        naming = commit(repo, "an experiment that names another")
        run_git(repo, "rm", "-q", "-r", "experiments/gone")
        code, names, outputs, log = cli(repo, "--event", "pull_request", "--base", naming,
                                        "--head", commit(repo, "delete the named experiment"))
        expect("command line: a deleted experiment that one names", (code, names), (0, ["a", "b"]))
        check("a: names experiments/gone, which is not in the tree" in log,
              f"command line: a deleted experiment that one names: the log is {log!r}")
        # An experiment that depends on every other one is named in the log, with the reason.
        run_git(repo, "checkout", "-q", "-b", "wide", start)
        write(repo / "experiments" / "c" / "check.sh", "cd .. && bash a/check.sh\n")
        write(repo / "experiments" / "b" / "B.lean", "theorem b : True := trivial\n")
        code, names, outputs, log = pull_request(commit(repo, "an experiment that leaves its directory"))
        expect("command line: an experiment that depends on every other one", (code, names), (0, ["b", "c"]))
        check("selection: experiments/c is taken to depend on every experiment: experiments/c/check.sh holds 'cd ..'" in log,
              f"command line: an experiment that depends on every other one: the log is {log!r}")
        # A path with a line break reaches the log only, quoted, and no output.
        run_git(repo, "checkout", "-q", "-b", "odd", start)
        write(repo / "experiments" / "a" / "x\nmatrix=bad", "x\n")
        odd = commit(repo, "a path with a line break")
        code, names, outputs, log = pull_request(odd)
        expect("command line: a path with a line break", (code, names, sorted(outputs)),
               (0, ["a", "b"], ["count", "matrix", "selection", "total"]))
        # An invalid ci.json fails whatever is selected.
        write(repo / "experiments" / "c" / "ci.json", '{"unknown": 1}')
        expect("command line: an invalid ci.json", pull_request(docs)[0], 1)
        expect("command line: an unknown option", cli(repo, "--unknown")[0], 2)

    for failure in failures:
        print(f"FAIL: {failure}", file=sys.stderr)
    if failures:
        return 1
    print(f"self-test: {checks[0]} checks passed")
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
        manifest = script.parent / "lake-manifest.json"
        mathlib = manifest.is_file() and any(
            package.get("name") == "mathlib"
            for package in json.loads(manifest.read_text(encoding="utf-8")).get("packages", []))
        check.append(entry(name, config, mathlib))
    if not check:
        problems.append("no experiments/*/check.sh found")
    if problems:
        for problem in problems:
            print(f"error: {problem}", file=sys.stderr)
        return 1
    names = [item["experiment"] for item in check]
    scheduled = [item["experiment"] for item in check if item["exhaustive-schedule"]]
    selected, sentence, reasons = decide(root, options["--event"], options["--base"], options["--head"], names,
                                         scheduled)
    for reason in reasons:
        print(f"selection: {reason}", file=sys.stderr)
    print(f"selection: {sentence}", file=sys.stderr)
    # One line each: `sentence` holds validated experiment names and fixed text only, never
    # a path of the pull request, which could hold a line break.
    assert "\n" not in sentence and "\r" not in sentence
    print("matrix=" + json.dumps({"include": group([item for item in check if item["experiment"] in selected])},
                                 separators=(",", ":")))
    print(f"count={len(selected)}")
    print(f"total={len(names)}")
    print(f"selection={sentence}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
