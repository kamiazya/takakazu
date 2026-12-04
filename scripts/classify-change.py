#!/usr/bin/env python3
"""Classify a change by the change classes of docs/experiment-acceptance-policy.md.

Usage: classify-change.py [--repo DIR] BASE HEAD
       classify-change.py --self-test

Prints one JSON object: the class (N, S, R or X), the reason, and every rule that fired.
The exit status is 0 whenever a class was printed; the class, not the status, is the result.

  N  one new experiment, and its one unit in governance/units.json
  R  one inserted unit in governance/units.json for an existing experiment, and nothing else
  S  an evidence-strengthening edit of one existing experiment: not defined in this version
     of the policy, so no rule gives it
  X  anything else, and anything this script cannot read

What it reads, with git, from the repository in DIR (default: the current directory):

  git merge-base BASE HEAD                      the revision the change is compared with
  git diff --raw -z -M <merge base> HEAD        paths, statuses and file modes (the paths and
                                                statuses of `git diff --name-status -M
                                                BASE...HEAD`, with the modes)
  git ls-tree <merge base> experiments/         which experiments exist before the change
  git show <revision>:governance/units.json     the registry before and after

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
import re
import subprocess
import sys
import tempfile
from pathlib import Path

SCHEMA = "takakazu.acceptance.class/1"
POLICY_VERSION = "0.1.0"
POLICY_PATH = Path(__file__).resolve().parent.parent / "docs" / "experiment-acceptance-policy.md"
FIXTURES_PATH = Path(__file__).resolve().parent / "classify-change-fixtures.json"

REGISTRY = "governance/units.json"
REGISTRY_SCHEMA = "takakazu.placement.units/1"

# Experiments that their path does not isolate (the policy, "Protected experiments").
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
    ("X-protected", "X", "a protected experiment changed"),
    ("X-existing", "X", "an existing experiment changed (class S is not defined)"),
    ("X-path-form", "X", "a path of the new experiment has a form that is not allowed"),
    ("X-many-experiments", "X", "more than one new experiment"),
    ("X-units-status", "X", "governance/units.json is not modified in place"),
    ("X-units-base", "X", "governance/units.json of the base could not be read"),
    ("X-units-malformed", "X", "governance/units.json of the head is malformed"),
    ("X-units-schema", "X", "governance/units.json changed outside the list of units"),
    ("X-units-other-unit", "X", "an existing unit was changed, removed or reordered"),
    ("X-units-none", "X", "governance/units.json changed without a new unit"),
    ("X-units-many", "X", "more than one unit was inserted"),
    ("X-units-field", "X", "the inserted unit has a field that is not allowed"),
    ("X-units-duplicate", "X", "the inserted unit has the name of an existing unit"),
    ("X-units-protected", "X", "the inserted unit is of a protected experiment"),
    ("X-units-unknown-experiment", "X", "the inserted unit is of no experiment"),
    ("X-units-mismatch", "X", "the inserted unit is not the package unit of the new experiment"),
    ("X-new-unregistered", "X", "the new experiment has no inserted unit"),
    ("X-new-incomplete", "X", "the new experiment lacks check.sh or README.md"),
    ("N-new-experiment", "N", "every changed path of experiments/ is added under one new experiment"),
    ("N-registration", "N", "one inserted unit is the package unit of the new experiment"),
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


def parse_registry(data):
    """The registry as (other top-level members, list of units), or Unreadable."""
    if data is None:
        raise Unreadable("the file does not exist")
    try:
        text = data.decode("utf-8") if isinstance(data, bytes) else data
        value = json.loads(text, object_pairs_hook=_no_duplicates, parse_constant=_no_constant)
    except (UnicodeDecodeError, ValueError, RecursionError) as e:
        raise Unreadable(str(e)) from e
    if not isinstance(value, dict) or set(value) != {"schema", "units"}:
        raise Unreadable('expected an object with exactly "schema" and "units"')
    units = value["units"]
    if not isinstance(units, list) or not all(isinstance(u, dict) for u in units):
        raise Unreadable('"units" must be a list of objects')
    return value["schema"], units


def same(a, b):
    """Equality of JSON values that keeps true, 1 and 1.0 apart."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return a == b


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


def unit_problems(unit):
    """What is not allowed in the fields of an inserted unit, as a list of texts."""
    problems = []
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
    if "scope" in unit and not (type(scope) is str and scope.strip() and len(scope) <= MAX_SCOPE
                                and "\n" not in scope):
        problems.append(f"scope is not one line of text of at most {MAX_SCOPE} characters")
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

def classify(changes, base_experiments, base_registry, head_registry):
    """The class of a change.

    changes: a list of dicts with status (one letter), old_mode, new_mode, path, and
    old_path for a rename or copy. base_experiments: the names of the directories under
    experiments/ at the merge base. base_registry, head_registry: the bytes or text of
    governance/units.json at each revision, None where it does not exist.
    """
    fired = []

    def fire(rule, detail, path=None):
        entry = {"rule": rule, "effect": RULE_EFFECT[rule], "detail": detail}
        if path is not None:
            entry["path"] = path
        fired.append(entry)

    base_experiments = set(base_experiments)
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
            where = locate(place, base_experiments)
            if where[0] == "registry":
                registry_change = change
                if status != "M":
                    fire("X-units-status", f"status {status}", place)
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

    inserted = None
    if registry_change is not None and registry_change["status"] == "M":
        inserted = registry_edit(base_registry, head_registry, fire)
    if inserted is not None:
        experiment = inserted["experiment"]
        if experiment in PROTECTED:
            fire("X-units-protected", f"{inserted['unit']} is of a protected experiment", REGISTRY)
        elif new:
            if experiment not in new or "modules" in inserted:
                fire("X-units-mismatch", f"{inserted['unit']} is not the package unit of "
                     f"{', '.join(new)}", REGISTRY)
        elif experiment not in base_experiments:
            fire("X-units-unknown-experiment", f"no directory experiments/{experiment} at the "
                 "merge base and none added", REGISTRY)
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
            fire("N-registration", f"unit {inserted['unit']}", REGISTRY)
        else:
            fire("R-registration", f"unit {inserted['unit']}", REGISTRY)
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
        result["experiment"] = inserted["experiment"]
        result["unit"] = inserted["unit"]
    return result


def locate(path, base_experiments):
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
    if name in PROTECTED:
        return ("X-protected", f"experiments/{name} is protected")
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
    """The one inserted unit when the edit of the registry is that and nothing else, else
    None after firing the rule that says why."""
    try:
        base_schema, before = parse_registry(base_registry)
    except Unreadable as e:
        fire("X-units-base", str(e), REGISTRY)
        return None
    try:
        head_schema, after = parse_registry(head_registry)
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
    if len(inserted) != 1:
        rule = "X-units-many" if inserted else "X-units-none"
        fire(rule, f"{len(inserted)} inserted units", REGISTRY)
        return None
    unit = inserted[0]
    problems = unit_problems(unit)
    if problems:
        fire("X-units-field", "; ".join(problems), REGISTRY)
        return None
    if any(u.get("unit") == unit["unit"] for u in before):
        fire("X-units-duplicate", f"{unit['unit']} exists at the merge base", REGISTRY)
        return None
    return unit


# ---------------------------------------------------------------------------------------
# Reading a repository.

def git(repo, *args):
    """The standard output of a git command, as bytes; Unreadable when it fails."""
    env = dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_SYSTEM=os.devnull,
               GIT_CONFIG_NOSYSTEM="1", GIT_TERMINAL_PROMPT="0", LC_ALL="C")
    for name in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_EXTERNAL_DIFF"):
        env.pop(name, None)
    try:
        done = subprocess.run(["git", "--no-pager", "-C", str(repo), *args], env=env,
                              stdin=subprocess.DEVNULL, capture_output=True, check=False)
    except OSError as e:
        raise Unreadable(f"git: {e}") from e
    if done.returncode != 0:
        message = done.stderr.decode("utf-8", "replace").strip().splitlines()
        raise Unreadable(f"git {args[0]}: {message[0] if message else done.returncode}")
    return done.stdout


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


def read_experiments(repo, revision):
    """The names of the directories under experiments/ at a revision."""
    names = set()
    for entry in git(repo, "ls-tree", "-z", revision, "experiments/").split(b"\0"):
        if entry:
            meta, _, path = entry.partition(b"\t")
            if meta.split()[1] == b"tree":
                names.add(path.decode("utf-8", "replace").split("/", 1)[1])
    return names


def read_registry(repo, revision):
    """The bytes of the registry at a revision, None when the path is not a file there."""
    listed = git(repo, "ls-tree", "-z", revision, REGISTRY)
    if not listed or listed.split()[1] != b"blob":
        return None
    return git(repo, "show", f"{revision}:{REGISTRY}")


def policy_digest():
    """SHA-256 of the policy beside this script, None when it is not there."""
    try:
        return "sha256:" + hashlib.sha256(POLICY_PATH.read_bytes()).hexdigest()
    except OSError:
        return None


def classify_revisions(repo, base, head):
    identity = {"base": None, "merge_base": None, "head": None}
    try:
        identity["base"] = commit(repo, base)
        identity["head"] = commit(repo, head)
        merge_base = git(repo, "merge-base", identity["base"],
                         identity["head"]).decode("ascii", "replace").split()
        if len(merge_base) != 1:
            raise Unreadable("no single merge base")
        identity["merge_base"] = merge_base[0]
        result = classify(read_changes(repo, merge_base[0], identity["head"]),
                          read_experiments(repo, merge_base[0]),
                          read_registry(repo, merge_base[0]),
                          read_registry(repo, identity["head"]))
    except Unreadable as e:
        entry = {"rule": "X-input", "effect": "X", "detail": str(e)}
        result = {"schema": SCHEMA, "policy_version": POLICY_VERSION, "class": "X",
                  "reason": {"rule": "X-input", "text": RULE_TEXT["X-input"], "detail": str(e)},
                  "rules": [entry], "not_established": list(NOT_ESTABLISHED)}
    result.update(identity)
    result["policy_digest"] = policy_digest()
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
            registry = json.dumps({"schema": REGISTRY_SCHEMA, "units": units})
        if registry is None and "head_units" in case:
            registry = json.dumps({"schema": case.get("head_schema", REGISTRY_SCHEMA),
                                   "units": case["head_units"]})
        changes = [{"status": c[0], "old_mode": c[1], "new_mode": c[2], "path": c[3],
                    **({"old_path": c[4]} if len(c) > 4 else {})} for c in case["changes"]]
        base_units = case.get("base_units_override", base["units"])
        base_registry = case.get("base_registry_text", json.dumps(
            {"schema": REGISTRY_SCHEMA, "units": base_units}))
        result = classify(changes, base["experiments"], base_registry, registry)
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
        subprocess.run(["git", "-C", str(repo), "-c", "user.name=self-test",
                        "-c", "user.email=self-test@example.invalid",
                        "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", *args],
                       check=True, capture_output=True, stdin=subprocess.DEVNULL,
                       env=dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull,
                                GIT_CONFIG_SYSTEM=os.devnull))

    def write(path, text):
        target = repo / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)

    def registry(*names):
        units = [{"unit": f"{n}/package", "experiment": n, "destinations": ["retain"],
                  "scope": f"the scope of {n}"} for n in names]
        write(REGISTRY, json.dumps({"schema": REGISTRY_SCHEMA, "units": units}, indent=1) + "\n")

    def experiment(name):
        write(f"experiments/{name}/check.sh", f"#!/usr/bin/env bash\necho {name}\n" + "true\n" * 40)
        write(f"experiments/{name}/README.md", f"# {name}\n" + "A line of text.\n" * 40)

    def branch(name, *steps):
        run("checkout", "-q", "-b", name, "base")
        for step in steps:
            step()
        run("add", "-A")
        run("commit", "-q", "--allow-empty", "-m", name)

    run("init", "-q", "-b", "base")
    experiment("alpha")
    experiment("crc16")
    write("experiments/unregistered/README.md", "# no unit\n")
    write("scripts/shared.py", "print('shared')\n")
    registry("alpha", "crc16")
    run("add", "-A")
    run("commit", "-q", "-m", "base")

    branch("new", lambda: experiment("beta"), lambda: registry("alpha", "crc16", "beta"))
    branch("registration", lambda: registry("alpha", "unregistered", "crc16"))
    branch("symlink", lambda: experiment("beta"), lambda: registry("alpha", "crc16", "beta"),
           lambda: os.symlink("../../scripts/shared.py", repo / "experiments/beta/shared.py"))
    branch("moved", lambda: run("mv", "experiments/alpha", "experiments/beta"),
           lambda: registry("alpha", "crc16", "beta"))
    branch("malformed", lambda: experiment("beta"),
           lambda: write(REGISTRY, '{"schema": "takakazu.placement.units/1", "units": [}\n'))
    branch("deleted-check", lambda: (repo / "experiments/alpha/check.sh").unlink())
    branch("no-change")
    # A branch that left the base before the base moved: the merge base decides, not the tip.
    run("checkout", "-q", "base")
    write("scripts/shared.py", "print('changed on the base')\n")
    run("add", "-A")
    run("commit", "-q", "-m", "the base moves")
    return repo


GIT_CONTROLS = (
    ("new", "N", "N-new-experiment"),
    ("registration", "R", "R-registration"),
    ("symlink", "X", "X-symlink"),
    ("moved", "X", "X-renamed"),
    ("malformed", "X", "X-units-malformed"),
    ("deleted-check", "X", "X-removed"),
    ("no-change", "X", "X-empty"),
    ("no-such-revision", "X", "X-input"),
)


def self_test():
    failures = []
    seen = check_fixtures(failures.append)
    with tempfile.TemporaryDirectory() as tmp:
        repo = scratch_repository(tmp)
        for head, want_class, want_rule in GIT_CONTROLS:
            result = classify_revisions(repo, "base", head)
            got = (result["class"], result["reason"]["rule"])
            if got != (want_class, want_rule):
                failures.append(f"repository control {head}: expected {(want_class, want_rule)}, "
                                f"got {got}: {result['reason']['detail']}")
            seen.add(result["reason"]["rule"])
        outside = classify_revisions(Path(tmp), "base", "new")
        if (outside["class"], outside["reason"]["rule"]) != ("X", "X-input"):
            failures.append("a directory that is no repository is not class X by X-input")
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
    for failure in failures:
        print(f"FAIL: {failure}", file=sys.stderr)
    if failures:
        return 1
    print(f"OK: classify-change self-test ({len(seen)} reasons, each with a control)")
    return 0


def main(argv):
    if argv == ["--self-test"]:
        return self_test()
    repo = "."
    if len(argv) >= 2 and argv[0] == "--repo":
        repo, argv = argv[1], argv[2:]
    if len(argv) != 2 or argv[0].startswith("-") or argv[1].startswith("-"):
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    print(json.dumps(classify_revisions(repo, argv[0], argv[1]), indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
