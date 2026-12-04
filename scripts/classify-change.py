#!/usr/bin/env python3
"""Classify a change by the change classes of docs/experiment-acceptance-policy.md.

Usage: classify-change.py [--repo DIR] BASE HEAD
       classify-change.py --self-test

Prints one JSON object: the class (N, S, R or X), the reason, and every rule that fired.

Exit status: 0 when the change was classified (whatever the class; the class, not the status,
is the result). 1 on an error inside this script: it still prints the JSON object, with class
X and the reason X-input. 2 on a usage error, with no JSON. A caller treats everything other
than status 0 with a JSON object that it can parse as class X.

  N  one new experiment, and its units in governance/units.json: its package unit, and
     units of sets of its modules
  R  one inserted unit in governance/units.json for an existing experiment, and nothing else
  S  an evidence-strengthening edit of one existing experiment: not defined in this version
     of the policy, so no rule gives it
  X  anything else, and anything this script cannot read

What it reads, with git, from the repository in DIR (default: the current directory):

  git merge-base --all BASE HEAD                the revision the change is compared with;
                                                none, or more than one, is class X
  git diff --raw -z -M <merge base> HEAD        paths, statuses and file modes (the paths and
                                                statuses of `git diff --name-status -M
                                                BASE...HEAD`, with the modes)
  git ls-tree -r <merge base> experiments/      which experiments exist before the change, and
                                                their ci.json and lakefile.toml, for the
                                                experiments that others require
  git cat-file blob ...                         those files, governance/units.json before and
                                                after, and the policy at the merge base

Every git command runs with an environment of its own (no inherited GIT_* variable, no user
or system configuration) and with replace references off. A repository that is shallow or
has a grafts file is class X, because its history may not be the real one.

It reads these as data. It checks out nothing, and imports and runs nothing of either
revision. It is meant to be run from a checkout of the base, never from the head: a change
must not supply the script that classifies it.

What the class does not establish: the script reads no Lean, no check.sh, no claim and no
manifest, and runs no check. Class N says where the change is, not that the experiment
verifies anything. The policy's requirements decide that, and they are not evaluated here.

Run with `python3 -I`. Standard library only.
"""

import hashlib
import json
import os
import posixpath
import re
import subprocess
import sys
import tempfile
import traceback
import unicodedata
from pathlib import Path

SCHEMA = "takakazu.acceptance.class/1"
POLICY_VERSION = "0.2.0"
POLICY_PATH = Path(__file__).resolve().parent.parent / "docs" / "experiment-acceptance-policy.md"
FIXTURES_PATH = Path(__file__).resolve().parent / "classify-change-fixtures.json"

REGISTRY = "governance/units.json"
REGISTRY_SCHEMA = "takakazu.placement.units/1"

# Experiments that their path does not isolate, for a reason that the dependency files of the
# base do not show (the policy, "Protected experiments"). The experiments that another one
# requires are computed from the base and protected too: required_experiments.
PROTECTED = frozenset({
    "placement-policy", "evident-kernels", "integer-prng", "chip-word", "xoshiro128-output",
    "xoshiro128-state", "bounded-u32", "crc16", "gpu-conformance", "reference-realization",
    "exp-f32",
})
DESTINATIONS = frozenset({
    "evidentc-core", "evident-std-core", "shared-math", "model-kernel", "test-infrastructure",
    "external-integration", "retain",
})

EXPERIMENT_NAME = re.compile(r"[a-z0-9]+(-[a-z0-9]+)*\Z")
COMPONENT = re.compile(r"[A-Za-z0-9_][A-Za-z0-9._+-]*\Z")
UNIT_PART = re.compile(r"[a-z0-9]+(-[a-z0-9]+)*\Z")
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(\.[A-Za-z_][A-Za-z0-9_'!?]*)*\Z")
MANIFEST = re.compile(r"out/([A-Za-z0-9_][A-Za-z0-9._-]*/)*[A-Za-z0-9_][A-Za-z0-9._-]*\.json\Z")
BUILD_OUTPUT = frozenset({"out", "target"})
REGULAR_MODES = frozenset({"100644", "100755"})
ABSENT_MODE = "000000"
MAX_SCOPE = 2000
UNSAFE_CATEGORIES = frozenset({"Cc", "Cf", "Cs", "Zl", "Zp"})
POLICY_FILE = "docs/experiment-acceptance-policy.md"
REQUIRED_FILES = ("check.sh", "README.md")

# Every rule, in the order that picks the reason when several fire: the first rule of this
# list that fired and whose effect is X gives the reason. Rules with another effect only
# record what was recognized; they never outweigh an X rule.
RULES = (
    ("X-input", "X", "the revisions or the diff could not be read"),
    ("X-empty", "X", "the change has no changed path"),
    ("X-status-unknown", "X", "a path has a status this version does not know"),
    ("X-type-changed", "X", "the type of a path changed"),
    ("X-submodule", "X", "a path is a submodule"),
    ("X-symlink", "X", "a path is a symbolic link"),
    ("X-mode", "X", "a path is not a regular file"),
    ("X-renamed", "X", "a path is renamed or copied"),
    ("X-removed", "X", "a path is removed"),
    ("X-path-workflow", "X", "a path under .github/ changed"),
    ("X-path-scripts", "X", "a path under scripts/ changed"),
    ("X-path-crates", "X", "a path under crates/ changed"),
    ("X-path-core", "X", "a path of Evidentc or std/ changed"),
    ("X-path-governance", "X", "a path under governance/ other than units.json changed"),
    ("X-path-other", "X", "a path outside experiments/<name>/ changed"),
    ("X-base-dependencies", "X", "the dependencies between the experiments of the base could not be read"),
    ("X-protected", "X", "a protected experiment changed"),
    ("X-existing", "X", "an existing experiment changed (class S is not defined)"),
    ("X-path-form", "X", "a path of the new experiment has a form that is not allowed"),
    ("X-many-experiments", "X", "more than one new experiment"),
    ("X-units-status", "X", "governance/units.json is not modified in place"),
    ("X-units-base", "X", "governance/units.json of the base could not be read"),
    ("X-units-malformed", "X", "governance/units.json of the head is malformed"),
    ("X-units-format", "X", "governance/units.json of the head is not in the format of the repository"),
    ("X-units-schema", "X", "governance/units.json changed outside the list of units"),
    ("X-units-other-unit", "X", "an existing unit was changed, removed or reordered"),
    ("X-units-none", "X", "governance/units.json changed without a new unit"),
    ("X-units-many", "X", "more than one unit was inserted, and no new experiment"),
    ("X-units-field", "X", "an inserted unit has a field that is not allowed"),
    ("X-units-duplicate", "X", "an inserted unit has the name of an existing or another inserted unit"),
    ("X-units-protected", "X", "an inserted unit is of a protected experiment"),
    ("X-units-unknown-experiment", "X", "the inserted unit is of no experiment"),
    ("X-units-mismatch", "X", "the inserted units are not one package unit of the new experiment "
     "and module units of it"),
    ("X-new-unregistered", "X", "the new experiment has no inserted unit"),
    ("X-new-incomplete", "X", "the new experiment lacks check.sh or README.md"),
    ("N-new-experiment", "N", "every changed path of experiments/ is added under one new experiment"),
    ("N-registration", "N", "the inserted units are the package unit of the new experiment and "
     "module units of it"),
    ("R-registration", "R", "one inserted unit of an existing experiment, and no other change"),
)
RULE_ORDER = {rule: i for i, (rule, _, _) in enumerate(RULES)}
RULE_EFFECT = {rule: effect for rule, effect, _ in RULES}
RULE_TEXT = {rule: text for rule, _, text in RULES}

NOT_ESTABLISHED = (
    "the content of no file other than governance/units.json was read",
    "no check was run and no result of a check was read",
    "no requirement of the policy was evaluated: the class is not a merge decision",
)


class Unreadable(Exception):
    """An input that cannot be read as what it must be."""


# ---------------------------------------------------------------------------------------
# Strict JSON: what two readers could understand differently is malformed.

def _no_duplicates(pairs):
    seen = {}
    for key, value in pairs:
        if key in seen:
            raise Unreadable(f"the key {key!r} is given twice")
        seen[key] = value
    return seen


def _no_constant(text):
    raise Unreadable(f"{text} is not JSON")


def _no_float(text):
    raise Unreadable(f"the number {text[:20]} is not an integer")


def canonical(value):
    """The text of a JSON value in the format the repository keeps the registry in."""
    return json.dumps(value, indent=1, ensure_ascii=False)


class Noncanonical(Unreadable):
    """A registry that parses, and is not written in the format of the repository."""


def parse_registry(data):
    """The registry as (other top-level members, list of units), or Unreadable."""
    if data is None:
        raise Unreadable("the file does not exist")
    try:
        text = data.decode("utf-8") if isinstance(data, bytes) else data
        value = json.loads(text, object_pairs_hook=_no_duplicates, parse_constant=_no_constant,
                           parse_float=_no_float)
        formatted = canonical(value) + "\n"
    except (UnicodeError, ValueError, RecursionError) as e:
        raise Unreadable(str(e)) from e
    if not isinstance(value, dict) or set(value) != {"schema", "units"}:
        raise Unreadable('expected an object with exactly "schema" and "units"')
    units = value["units"]
    if not isinstance(units, list) or not all(isinstance(u, dict) for u in units):
        raise Unreadable('"units" must be a list of objects')
    if text != formatted:
        raise Noncanonical("not the text of json.dumps(value, indent=1, ensure_ascii=False) "
                           "and a final newline")
    return value["schema"], units


def same(a, b):
    """Equality of JSON values as texts: it keeps true and 1 apart, and the order of keys."""
    return canonical(a) == canonical(b)


def inserted_units(before, after):
    """The units of `after` that are not those of `before`, when `before` is kept whole and
    in order; None when a unit of `before` is missing, changed or moved."""
    inserted, i = [], 0
    for unit in after:
        if i < len(before) and same(before[i], unit):
            i += 1
        else:
            inserted.append(unit)
    return inserted if i == len(before) else None


def strings(value, pattern=None, allow_empty=False):
    """Whether value is a list of distinct strings, each matching pattern."""
    return (isinstance(value, list) and (allow_empty or len(value) > 0)
            and all(type(v) is str and (pattern is None or pattern.match(v)) for v in value)
            and len(set(value)) == len(value))


def all_strings(value):
    """Every string of a JSON value, keys included."""
    if isinstance(value, str):
        yield value
    elif isinstance(value, list):
        for item in value:
            yield from all_strings(item)
    elif isinstance(value, dict):
        for key, item in value.items():
            yield key
            yield from all_strings(item)


def unit_problems(unit):
    """What is not allowed in the fields of an inserted unit, as a list of texts."""
    problems = []
    if any(unicodedata.category(c) in UNSAFE_CATEGORIES for text in all_strings(unit) for c in text):
        problems.append("a string has a control, format or line-separator character")
    allowed = {"unit", "experiment", "destinations", "scope", "manifests", "modules", "theorems"}
    for key in sorted(set(unit) - allowed):
        problems.append(f"unknown field {key!r}")
    for key in ("unit", "experiment", "destinations", "scope"):
        if key not in unit:
            problems.append(f"no field {key!r}")
    experiment, name = unit.get("experiment"), unit.get("unit")
    if "experiment" in unit and not (type(experiment) is str and EXPERIMENT_NAME.match(experiment)):
        problems.append("experiment is not the name of an experiment")
        experiment = None
    if "unit" in unit:
        parts = name.split("/") if type(name) is str else []
        if len(parts) != 2 or not UNIT_PART.match(parts[1]) or parts[0] != experiment:
            problems.append("unit is not <experiment>/<name>")
        elif ("modules" in unit) == (parts[1] == "package"):
            problems.append("only the unit without modules is named <experiment>/package")
    if "destinations" in unit and not (strings(unit["destinations"])
                                       and set(unit["destinations"]) <= DESTINATIONS):
        problems.append("destinations is not a list of distinct destinations of the placement policy")
    scope = unit.get("scope")
    if "scope" in unit and not (type(scope) is str and scope.strip() and len(scope) <= MAX_SCOPE):
        problems.append(f"scope is not text, not blank, of at most {MAX_SCOPE} characters")
    if "manifests" in unit and not strings(unit["manifests"], MANIFEST, allow_empty=True):
        problems.append("manifests is not a list of distinct paths out/....json")
    if ("modules" in unit) != ("theorems" in unit):
        problems.append("modules and theorems go together")
    for key in ("modules", "theorems"):
        if key in unit and not strings(unit[key], LEAN_NAME):
            problems.append(f"{key} is not a list of distinct Lean names")
    return problems


# ---------------------------------------------------------------------------------------
# The decision. It takes data only, so that the fixtures can state every input.

def classify(changes, base_experiments, base_registry, head_registry, required=None):
    """The class of a change.

    changes: a list of dicts with status (one letter), old_mode, new_mode, path, and
    old_path for a rename or copy. base_experiments: the names of the directories under
    experiments/ at the merge base. base_registry, head_registry: the bytes or text of
    governance/units.json at each revision, None where it does not exist. required: a dict
    from each experiment that an experiment of the base requires to those that require it,
    or None when that could not be read.
    """
    fired = []

    def fire(rule, detail, path=None):
        entry = {"rule": rule, "effect": RULE_EFFECT[rule], "detail": detail}
        if path is not None:
            entry["path"] = path
        fired.append(entry)

    base_experiments = set(base_experiments)
    if required is None:
        fire("X-base-dependencies", "a ci.json or lakefile.toml of the base is not understood")
        required = {}
    protected = {name: "is in the list of the policy" for name in PROTECTED}
    for name, users in required.items():
        protected.setdefault(name, "is required by " + ", ".join(sorted(users)))
    new_paths = {}  # new experiment -> its added paths, relative to the experiment
    registry_change = None
    if not changes:
        fire("X-empty", "no path differs between the merge base and the head")
    for change in changes:
        status, path = change["status"], change["path"]
        if status not in ("A", "M", "D", "R", "C", "T"):
            fire("X-status-unknown", f"status {status!r}", path)
            continue
        if status in ("R", "C"):
            fire("X-renamed", f"{'renamed' if status == 'R' else 'copied'} from "
                 f"{change.get('old_path')}", path)
        elif status == "D":
            fire("X-removed", "removed", path)
        elif status == "T":
            fire("X-type-changed", f"mode {change['old_mode']} became {change['new_mode']}", path)
        for mode in {change["old_mode"], change["new_mode"]} - REGULAR_MODES - {ABSENT_MODE}:
            rule = {"120000": "X-symlink", "160000": "X-submodule"}.get(mode, "X-mode")
            fire(rule, f"mode {mode}", path)
        for place in ([change["old_path"]] if status in ("R", "C") else []) + [path]:
            where = locate(place, base_experiments, protected)
            if where[0] == "registry":
                registry_change = change
                if status != "M":
                    fire("X-units-status", f"status {status}", place)
                elif change["old_mode"] != change["new_mode"]:
                    fire("X-units-status", f"mode {change['old_mode']} became "
                         f"{change['new_mode']}", place)
            elif where[0] == "new":
                if status == "M":  # Not possible for a path absent at the base; never assumed.
                    fire("X-existing", "a modified path under a directory absent at the base", place)
                problem = form_problem(where[2])
                if problem:
                    fire("X-path-form", problem, place)
                new_paths.setdefault(where[1], set()).add(where[2])
            else:
                fire(where[0], where[1], place)

    new = sorted(new_paths)
    if len(new) > 1:
        fire("X-many-experiments", "new experiments: " + ", ".join(new))

    inserted = None  # The inserted units, when the edit of the registry has the allowed shape.
    if (registry_change is not None and registry_change["status"] == "M"
            and registry_change["old_mode"] == registry_change["new_mode"]):
        inserted = registry_edit(base_registry, head_registry, fire)
    if inserted is not None:
        guarded = [u for u in inserted if u["experiment"] in protected]
        for unit in guarded:
            fire("X-units-protected", f"{unit['unit']}: experiments/{unit['experiment']} "
                 f"{protected[unit['experiment']]}", REGISTRY)
        packages = [u for u in inserted if "modules" not in u]
        if not guarded and new:
            # Class N: exactly one package unit, and every inserted unit of the new experiment.
            if len(packages) != 1 or any(u["experiment"] not in new for u in inserted):
                fire("X-units-mismatch", f"{', '.join(u['unit'] for u in inserted)}: not one "
                     f"package unit of {', '.join(new)} and module units of it", REGISTRY)
        elif not guarded and len(inserted) > 1:
            fire("X-units-many", f"{len(inserted)} inserted units, and no new experiment", REGISTRY)
        elif not guarded and inserted[0]["experiment"] not in base_experiments:
            fire("X-units-unknown-experiment", f"no directory experiments/"
                 f"{inserted[0]['experiment']} at the merge base and none added", REGISTRY)
    if new and registry_change is None:
        fire("X-new-unregistered", f"{REGISTRY} is not changed")
    for name in new:
        missing = [f for f in REQUIRED_FILES if f not in new_paths[name]]
        if missing:
            fire("X-new-incomplete", f"experiments/{name} has no {' and no '.join(missing)}")

    blocking = [f for f in fired if f["effect"] == "X"]
    if not blocking and inserted is not None:
        if new:
            fire("N-new-experiment", f"experiments/{new[0]}: {len(new_paths[new[0]])} added paths")
            fire("N-registration", "units " + ", ".join(u["unit"] for u in inserted), REGISTRY)
        else:
            fire("R-registration", f"unit {inserted[0]['unit']}", REGISTRY)
    if not fired:  # No rule recognized the change: unknown is X.
        fire("X-input", "no rule applies to this change")
        blocking = fired
    fired.sort(key=lambda f: RULE_ORDER[f["rule"]])  # Stable: paths keep the order of the diff.
    first = fired[0]
    result = {
        "schema": SCHEMA,
        "policy_version": POLICY_VERSION,
        "class": first["effect"],
        "reason": {"rule": first["rule"], "text": RULE_TEXT[first["rule"]],
                   "detail": first["detail"]},
        "rules": fired,
        "not_established": list(NOT_ESTABLISHED),
    }
    if "path" in first:
        result["reason"]["path"] = first["path"]
    if first["effect"] != "X":
        result["experiment"] = inserted[0]["experiment"]
        # The package unit in class N, the one unit in class R; every inserted unit in units.
        result["unit"] = (packages[0] if new else inserted[0])["unit"]
        result["units"] = [u["unit"] for u in inserted]
    return result


def locate(path, base_experiments, protected):
    """Where a path is: ("registry",), ("new", experiment, rest) or (X rule, detail)."""
    parts = path.split("/")
    if path == REGISTRY:
        return ("registry",)
    top = parts[0]
    if top == ".github":
        return ("X-path-workflow", "under .github/")
    if top == "scripts":
        return ("X-path-scripts", "under scripts/")
    if top == "crates":
        return ("X-path-crates", "under crates/")
    if top in ("Evidentc", "std") or path == "Evidentc.lean":
        return ("X-path-core", "a shared library")
    if top == "governance":
        return ("X-path-governance", "under governance/")
    if top != "experiments" or len(parts) < 3:
        return ("X-path-other", "outside experiments/<name>/")
    name = parts[1]
    if name in protected:
        return ("X-protected", f"experiments/{name} {protected[name]}")
    if name in base_experiments:
        return ("X-existing", f"experiments/{name} exists at the merge base")
    if not EXPERIMENT_NAME.match(name):
        return ("X-path-form", f"{name!r} is not a name of an experiment")
    return ("new", name, "/".join(parts[2:]))


def form_problem(rest):
    """Why a path inside a new experiment is not allowed, or None."""
    parts = rest.split("/")
    for part in parts:
        if part != ".gitignore" and not COMPONENT.match(part):
            return f"the component {part!r} is not allowed"
        if part in BUILD_OUTPUT:
            return f"{part}/ is build output"
    return None


def registry_edit(base_registry, head_registry, fire):
    """The inserted units, in the order of the head, when the edit of the registry is the
    insertion of one or more units of the allowed shape and nothing else, else None after
    firing the rule that says why. Which units a class allows is decided by the caller."""
    try:
        base_schema, before = parse_registry(base_registry)
    except Unreadable as e:
        fire("X-units-base", str(e), REGISTRY)
        return None
    try:
        head_schema, after = parse_registry(head_registry)
    except Noncanonical as e:
        fire("X-units-format", str(e), REGISTRY)
        return None
    except Unreadable as e:
        fire("X-units-malformed", str(e), REGISTRY)
        return None
    if not same(base_schema, head_schema) or head_schema != REGISTRY_SCHEMA:
        fire("X-units-schema", f"schema {head_schema!r}", REGISTRY)
        return None
    inserted = inserted_units(before, after)
    if inserted is None:
        fire("X-units-other-unit", "the units of the base are not all kept, unchanged and in "
             "order", REGISTRY)
        return None
    if not inserted:
        fire("X-units-none", "0 inserted units", REGISTRY)
        return None
    problems = [f"{u.get('unit')!r}: {p}" if len(inserted) > 1 else p
                for u in inserted for p in unit_problems(u)]
    if problems:
        fire("X-units-field", "; ".join(problems), REGISTRY)
        return None
    names = [u.get("unit") for u in before] + [u["unit"] for u in inserted]
    twice = sorted({u["unit"] for u in inserted if names.count(u["unit"]) > 1})
    if twice:
        fire("X-units-duplicate", f"{', '.join(twice)} named twice in the registry of the head",
             REGISTRY)
        return None
    return inserted


# ---------------------------------------------------------------------------------------
# Reading a repository.

def git_environment():
    """The environment of every git command: nothing inherited that could change what git
    reads (GIT_DIR, GIT_OBJECT_DIRECTORY, GIT_CONFIG_COUNT, ...), no user or system
    configuration, and no replace references."""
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


def real_history(repo):
    """Fails unless the commits of the repository are the ones it would have when cloned in
    full: a shallow clone and a grafts file both change which commit is a parent."""
    if git(repo, "rev-parse", "--is-shallow-repository").strip() != b"false":
        raise Unreadable("the repository is shallow")
    grafts = git(repo, "rev-parse", "--path-format=absolute", "--git-path", "info/grafts")
    if os.path.lexists(os.fsdecode(grafts.rstrip(b"\n"))):
        raise Unreadable("the repository has a grafts file")


def commit(repo, revision):
    if revision.startswith("-"):
        raise Unreadable(f"{revision!r} is not a revision")
    name = git(repo, "rev-parse", "--verify", "--quiet", "--end-of-options",
               revision + "^{commit}").decode("ascii", "replace").strip()
    if not re.fullmatch(r"[0-9a-f]{40}([0-9a-f]{24})?", name):
        raise Unreadable(f"{revision!r} does not name one commit")
    return name


def read_changes(repo, base, head):
    """The records of `git diff --raw -z -M base head` as dicts."""
    raw = git(repo, "diff", "--raw", "-z", "-M", "--no-abbrev", "--no-ext-diff",
              "--no-textconv", "--ignore-submodules=none", base, head, "--")
    fields = raw.split(b"\0")
    if fields.pop() != b"":
        raise Unreadable("the diff does not end with a complete record")
    changes, i = [], 0
    while i < len(fields):
        header = re.fullmatch(rb":([0-7]{6}) ([0-7]{6}) [0-9a-f]+ [0-9a-f]+ ([A-Z])([0-9]*)",
                              fields[i])
        if not header:
            raise Unreadable(f"record {len(changes) + 1} of the diff is not understood")
        status = header.group(3).decode("ascii")
        count = 2 if status in ("R", "C") else 1
        names = fields[i + 1:i + 1 + count]
        if len(names) != count:
            raise Unreadable("the diff ends inside a record")
        try:
            names = [n.decode("utf-8") for n in names]
        except UnicodeDecodeError as e:
            raise Unreadable(f"a path is not UTF-8: {e}") from e
        change = {"status": status, "old_mode": header.group(1).decode("ascii"),
                  "new_mode": header.group(2).decode("ascii"), "path": names[-1]}
        if count == 2:
            change["old_path"] = names[0]
        changes.append(change)
        i += 1 + count
    return changes


def read_tree(repo, revision, path):
    """The entries under a path at a revision: a dict from path to (mode, type, object)."""
    entries = {}
    for entry in git(repo, "ls-tree", "-r", "-t", "-z", revision, "--", path).split(b"\0"):
        if entry:
            meta, _, name = entry.partition(b"\t")
            mode, kind, obj = meta.split()
            entries[name.decode("utf-8", "replace")] = (mode.decode(), kind.decode(), obj.decode())
    return entries


def read_blob(repo, tree, path):
    """The bytes of a regular file of a tree read by read_tree, None when it is not one."""
    mode, kind, obj = tree.get(path, (None, None, None))
    if kind != "blob" or mode not in REGULAR_MODES:
        return None
    return git(repo, "cat-file", "blob", obj)


def experiments_of(tree):
    """The names of the directories directly under experiments/ in a tree."""
    return {path.split("/")[1] for path, (_, kind, _) in tree.items()
            if kind == "tree" and path.count("/") == 1}


def required_experiments(files):
    """Which experiments are required by another one, from the ci.json (`lake-dependencies`)
    and the lakefile.toml (`path` of a `require`) of each experiment: a dict from the required
    experiment to the set of those that require it. files: a dict from experiment to a pair
    of bytes or None. Unreadable when a file is not understood."""
    try:
        import tomllib
    except ImportError as e:  # Python before 3.11.
        raise Unreadable("tomllib is not available") from e
    required = {}
    for name, (ci, lakefile) in sorted(files.items()):
        names = []
        try:
            if ci is not None:
                listed = json.loads(ci.decode("utf-8")).get("lake-dependencies", [])
                if not isinstance(listed, list) or not all(type(d) is str for d in listed):
                    raise ValueError("lake-dependencies is not a list of strings")
                names += listed
            if lakefile is not None:
                requires = tomllib.loads(lakefile.decode("utf-8")).get("require", [])
                for entry in requires:
                    path = entry.get("path")
                    if path is not None:
                        parts = posixpath.normpath(f"experiments/{name}/{path}").split("/")
                        if len(parts) >= 2 and parts[0] == "experiments":
                            names.append(parts[1])
        except (UnicodeError, ValueError, AttributeError, TypeError) as e:
            raise Unreadable(f"experiments/{name}: {e}") from e
        for other in names:
            if other != name:
                required.setdefault(other, set()).add(name)
    return required


def read_required(repo, tree):
    """required_experiments of a tree read by read_tree, None when it cannot be read."""
    files = {name: (read_blob(repo, tree, f"experiments/{name}/ci.json"),
                    read_blob(repo, tree, f"experiments/{name}/lakefile.toml"))
             for name in experiments_of(tree)}
    try:
        return required_experiments(files)
    except Unreadable:
        return None


def read_file(repo, revision, path):
    """The bytes of a regular file at a revision, None when the path is not one there."""
    return read_blob(repo, read_tree(repo, revision, path), path)


def digest(data):
    return None if data is None else "sha256:" + hashlib.sha256(data).hexdigest()


def failure(detail):
    """The result for an input that could not be read."""
    entry = {"rule": "X-input", "effect": "X", "detail": detail}
    return {"schema": SCHEMA, "policy_version": POLICY_VERSION, "class": "X",
            "reason": {"rule": "X-input", "text": RULE_TEXT["X-input"], "detail": detail},
            "rules": [entry], "not_established": list(NOT_ESTABLISHED)}


def classify_revisions(repo, base, head):
    """The class of the change from BASE to HEAD in a repository, with the commits it was
    computed for. policy_digest is the SHA-256 of the policy at the merge base, null when
    the merge base has none or was not found."""
    identity = {"base": None, "merge_base": None, "head": None, "policy_digest": None}
    try:
        real_history(repo)
        identity["base"] = commit(repo, base)
        identity["head"] = commit(repo, head)
        try:
            bases = git(repo, "merge-base", "--all", identity["base"],
                        identity["head"]).decode("ascii", "replace").split()
        except Unreadable:  # git merge-base fails when there is no common ancestor.
            bases = []
        if len(bases) != 1:
            raise Unreadable(f"{len(bases)} merge bases: the change has no single base")
        merge_base = identity["merge_base"] = bases[0]
        identity["policy_digest"] = digest(read_file(repo, merge_base, POLICY_FILE))
        tree = read_tree(repo, merge_base, "experiments/")
        result = classify(read_changes(repo, merge_base, identity["head"]),
                          experiments_of(tree),
                          read_file(repo, merge_base, REGISTRY),
                          read_file(repo, identity["head"], REGISTRY),
                          read_required(repo, tree))
    except Unreadable as e:
        result = failure(str(e))
    result.update(identity)
    return result


# ---------------------------------------------------------------------------------------
# Self-test: controls with the class and the reason expected of each.

def check_fixtures(fail):
    """The controls of classify-change-fixtures.json. A control passes only with the class
    and the reason it names; a negative control also only when no other X rule fired, so
    that a control rejected for another reason than the one it seeds fails."""
    data = json.loads(FIXTURES_PATH.read_text())
    base, seen = data["base"], set()
    for case in data["cases"]:
        registry = case.get("head_registry_text")
        if registry is None and "insert" in case:
            units = list(base["units"])
            for position, unit in case["insert"]:
                units.insert(position, unit)
            registry = canonical({"schema": REGISTRY_SCHEMA, "units": units}) + "\n"
        if registry is None and "head_units" in case:
            registry = canonical({"schema": case.get("head_schema", REGISTRY_SCHEMA),
                                  "units": case["head_units"]}) + "\n"
        changes = [{"status": c[0], "old_mode": c[1], "new_mode": c[2], "path": c[3],
                    **({"old_path": c[4]} if len(c) > 4 else {})} for c in case["changes"]]
        base_units = case.get("base_units_override", base["units"])
        base_registry = case.get("base_registry_text", canonical(
            {"schema": REGISTRY_SCHEMA, "units": base_units}) + "\n")
        required = None if case.get("required_unreadable") else base["required"]
        result = classify(changes, base["experiments"], base_registry, registry, required)
        got = (result["class"], result["reason"]["rule"])
        blocking = sorted({r["rule"] for r in result["rules"] if r["effect"] == "X"})
        want = (case["class"], case["reason"])
        if got != want:
            fail(f"fixture {case['name']}: expected {want}, got {got} ({blocking})")
        elif case["class"] == "X" and blocking != sorted(case.get("also", []) + [case["reason"]]):
            fail(f"fixture {case['name']}: rejected by {blocking}, not by {case['reason']} alone")
        seen.add(result["reason"]["rule"])
    return seen


def scratch_repository(tmp):
    """A repository with a base commit, and one branch for each control read through git."""
    repo = Path(tmp) / "repo"
    repo.mkdir()

    def run(*args):
        done = subprocess.run(["git", "-C", str(repo), "-c", "user.name=self-test",
                               "-c", "user.email=self-test@example.invalid",
                               "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null",
                               *args], check=True, capture_output=True,
                              stdin=subprocess.DEVNULL, env=git_environment())
        return done.stdout.decode().strip()

    def write(path, text):
        target = repo / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)

    def registry(*names, indent=1):
        units = [{"unit": f"{n}/package", "experiment": n, "destinations": ["retain"],
                  "scope": f"the scope of {n}"} for n in names]
        write(REGISTRY, json.dumps({"schema": REGISTRY_SCHEMA, "units": units}, indent=indent) + "\n")

    def experiment(name):
        write(f"experiments/{name}/check.sh", f"#!/usr/bin/env bash\necho {name}\n" + "true\n" * 40)
        write(f"experiments/{name}/README.md", f"# {name}\n" + "A line of text.\n" * 40)

    def beta():
        experiment("beta")
        registry("alpha", "crc16", "beta")

    def branch(name, *steps, start="base"):
        run("checkout", "-q", "-b", name, start)
        for step in steps:
            step()
        run("add", "-A")
        run("commit", "-q", "--allow-empty", "-m", name)

    run("init", "-q", "-b", "base")
    experiment("alpha")
    experiment("crc16")
    experiment("lemma")
    experiment("lemma-two")
    write("experiments/alpha/lakefile.toml", 'name = "alpha"\n\n[[require]]\nname = "evidentc"\n'
          'path = "../.."\n\n[[require]]\nname = "lemma"\npath = "../lemma"\n')
    write("experiments/alpha/ci.json", '{"lake-dependencies": ["lemma-two"]}\n')
    write("experiments/unregistered/README.md", "# no unit\n")
    write("scripts/shared.py", "print('shared')\n")
    write("README.md", "# scratch\n")
    write(POLICY_FILE, "the policy of the base\n")
    registry("alpha", "crc16")
    run("add", "-A")
    run("commit", "-q", "-m", "base")

    branch("new", beta)
    branch("registration", lambda: registry("alpha", "unregistered", "crc16"))
    branch("symlink", beta,
           lambda: os.symlink("../../scripts/shared.py", repo / "experiments/beta/shared.py"))
    branch("moved", lambda: run("mv", "experiments/alpha", "experiments/beta"),
           lambda: registry("alpha", "crc16", "beta"))
    branch("malformed", lambda: experiment("beta"),
           lambda: write(REGISTRY, '{"schema": "takakazu.placement.units/1", "units": [}\n'))
    branch("deleted-check", lambda: (repo / "experiments/alpha/check.sh").unlink())
    branch("no-change")
    branch("registry-mode", beta, lambda: os.chmod(repo / REGISTRY, 0o755))
    branch("registry-format", lambda: experiment("beta"),
           lambda: registry("alpha", "crc16", "beta", indent=2))
    branch("required-by-lakefile", lambda: write("experiments/lemma/Extra.lean", "-- more\n"))
    branch("required-by-ci-json", lambda: registry("alpha", "crc16", "lemma-two"))
    branch("policy-edit", beta, lambda: write(POLICY_FILE, "the policy of the head\n"))
    # A head whose commit is replaced, in this clone, by the commit of `new`: the root
    # lakefile.toml it adds is seen only when replace references are ignored.
    branch("replaced", beta, lambda: write("lakefile.toml", 'name = "root"\n'))
    run("replace", run("rev-parse", "replaced"), run("rev-parse", "new"))
    # Two merge bases. The target merges p1 and p2; the head also has both as parents, and
    # the tree of p1 with a new experiment, so it drops what p2 changed. Compared with p1
    # alone it would look like class N.
    branch("p1", lambda: write("README.md", "# scratch, edited\n"))
    branch("p2", lambda: write("scripts/shared.py", "print('fixed')\n"))
    run("checkout", "-q", "-b", "two-bases-target", "p1")
    run("merge", "-q", "--no-ff", "-m", "merge p2", "p2")
    branch("two-bases-tree", beta, start="p1")
    crossed = run("commit-tree", run("rev-parse", "two-bases-tree^{tree}"),
                  "-p", "p1", "-p", "p2", "-m", "a head on both parents")
    run("branch", "two-bases-head", crossed)
    # A history with no commit in common with the base.
    run("checkout", "-q", "--orphan", "unrelated")
    run("commit", "-q", "--allow-empty", "-m", "unrelated")
    # A branch that left the base before the base moved: the merge base decides, not the tip.
    run("checkout", "-q", "base")
    write("scripts/shared.py", "print('changed on the base')\n")
    run("add", "-A")
    run("commit", "-q", "-m", "the base moves")
    run("clone", "-q", "--depth", "1", "--no-single-branch", (repo / ".git").as_uri(),
        str(Path(tmp) / "shallow"))
    return repo


GIT_CONTROLS = (
    ("base", "new", "N", "N-new-experiment"),
    ("base", "registration", "R", "R-registration"),
    ("base", "symlink", "X", "X-symlink"),
    ("base", "moved", "X", "X-renamed"),
    ("base", "malformed", "X", "X-units-malformed"),
    ("base", "deleted-check", "X", "X-removed"),
    ("base", "no-change", "X", "X-empty"),
    ("base", "no-such-revision", "X", "X-input"),
    ("base", "registry-mode", "X", "X-units-status"),
    ("base", "registry-format", "X", "X-units-format"),
    ("base", "required-by-lakefile", "X", "X-protected"),
    ("base", "required-by-ci-json", "X", "X-units-protected"),
    ("base", "policy-edit", "X", "X-path-other"),
    ("base", "replaced", "X", "X-path-other"),
    ("two-bases-target", "two-bases-head", "X", "X-input"),
    ("base", "unrelated", "X", "X-input"),
)


def check_repositories(fail, seen):
    """The controls that go through git, in a repository made for the test."""
    def expect(name, result, want_class, want_rule, detail=""):
        got = (result["class"], result["reason"]["rule"])
        if got != (want_class, want_rule) or detail not in result["reason"]["detail"]:
            fail(f"repository control {name}: expected {(want_class, want_rule)} {detail!r}, "
                 f"got {got}: {result['reason']['detail']}")
        seen.add(result["reason"]["rule"])

    with tempfile.TemporaryDirectory() as tmp:
        repo = scratch_repository(tmp)
        for base, head, want_class, want_rule in GIT_CONTROLS:
            expect(head, classify_revisions(repo, base, head), want_class, want_rule)
        expect("two merge bases, by its detail",
               classify_revisions(repo, "two-bases-target", "two-bases-head"),
               "X", "X-input", "2 merge bases")
        expect("no merge base, by its detail", classify_revisions(repo, "base", "unrelated"),
               "X", "X-input", "0 merge bases")
        # The digest is of the policy at the merge base, whatever the head and the tip hold.
        want = digest(b"the policy of the base\n")
        for head in ("new", "policy-edit"):
            if classify_revisions(repo, "base", head)["policy_digest"] != want:
                fail(f"repository control {head}: the digest is not that of the base's policy")
        # Variables of the caller's environment do not choose what git reads.
        saved = dict(os.environ)
        os.environ.update(GIT_DIR=str(Path(tmp) / "nowhere"), GIT_CONFIG_COUNT="1",
                          GIT_CONFIG_KEY_0="diff.renames", GIT_CONFIG_VALUE_0="false",
                          GIT_OBJECT_DIRECTORY=str(Path(tmp) / "nowhere"), GIT_NO_REPLACE_OBJECTS="0")
        try:
            expect("inherited environment", classify_revisions(repo, "base", "new"),
                   "N", "N-new-experiment")
            expect("inherited environment, replaced head",
                   classify_revisions(repo, "base", "replaced"), "X", "X-path-other")
        finally:
            os.environ.clear()
            os.environ.update(saved)
        expect("shallow clone", classify_revisions(Path(tmp) / "shallow", "origin/base", "origin/new"),
               "X", "X-input", "shallow")
        grafts = repo / ".git" / "info" / "grafts"
        grafts.parent.mkdir(exist_ok=True)
        grafts.write_text("")
        expect("grafts file", classify_revisions(repo, "base", "new"), "X", "X-input", "grafts")
        grafts.unlink()
        expect("no repository", classify_revisions(Path(tmp), "base", "new"), "X", "X-input")


def check_dependencies(fail):
    """required_experiments on small inputs: what it reads, and that it fails closed."""
    lakefile = b'[[require]]\nname = "root"\npath = "../.."\n\n[[require]]\nname = "b"\npath = "../b"\n'
    got = required_experiments({"a": (b'{"lake-dependencies": ["c", "a"]}', lakefile),
                                "b": (None, None), "c": (b"{}", b'name = "c"\n')})
    if got != {"b": {"a"}, "c": {"a"}}:
        fail(f"required_experiments: got {got}")
    for name, files in (("ci.json that is not JSON", (b"{", None)),
                        ("lake-dependencies that is not a list", (b'{"lake-dependencies": "b"}', None)),
                        ("lakefile.toml that is not TOML", (None, b"[[require"))):
        try:
            required_experiments({"a": files})
            fail(f"required_experiments: accepted a {name}")
        except Unreadable:
            pass


def check_errors(fail):
    """An error inside the script still prints a result of class X, with status 1."""
    global classify_revisions
    real, lines = classify_revisions, []

    def broken(*_):
        raise RuntimeError("seeded error")

    classify_revisions = broken
    try:
        status = report(".", "base", "head", out=lines.append, err=lambda _: None)
    finally:
        classify_revisions = real
    result = json.loads("\n".join(lines))
    if status != 1 or (result["class"], result["reason"]["rule"]) != ("X", "X-input"):
        fail("an error inside the script does not give status 1 and class X by X-input")


def self_test():
    failures = []
    seen = check_fixtures(failures.append)
    check_repositories(failures.append, seen)
    check_dependencies(failures.append)
    check_errors(failures.append)
    for rule in sorted(set(RULE_ORDER) - seen - {"N-registration"}):
        failures.append(f"no control has the reason {rule}")
    if POLICY_PATH.is_file():
        policy = POLICY_PATH.read_text()
        if f"Version {POLICY_VERSION}" not in policy:
            failures.append(f"the policy does not say Version {POLICY_VERSION}")
        for word in sorted(PROTECTED | DESTINATIONS | set(RULE_ORDER)):
            if f"`{word}`" not in policy:
                failures.append(f"the policy does not name `{word}`")
        rows = [policy.find(f"| `{rule}` |") for rule, _, _ in RULES]
        if rows != sorted(rows):
            failures.append("the policy lists the rules in another order than this script")
    for message in failures:
        print(f"FAIL: {message}", file=sys.stderr)
    if failures:
        return 1
    print(f"OK: classify-change self-test ({len(seen)} reasons, each with a control)")
    return 0


def report(repo, base, head, out=print, err=lambda text: print(text, file=sys.stderr)):
    """Print the result for a change; the exit status."""
    try:
        result, status = classify_revisions(repo, base, head), 0
    except Exception as e:  # Unknown is X: an error here must not look like a class.
        err(traceback.format_exc())
        result, status = failure(f"error inside the classifier: {type(e).__name__}"), 1
        result.update({"base": None, "merge_base": None, "head": None, "policy_digest": None})
    out(json.dumps(result, indent=1))
    return status


def main(argv):
    if argv == ["--self-test"]:
        return self_test()
    repo = "."
    if len(argv) >= 2 and argv[0] == "--repo":
        repo, argv = argv[1], argv[2:]
    if len(argv) != 2 or argv[0].startswith("-") or argv[1].startswith("-"):
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    return report(repo, argv[0], argv[1])


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
