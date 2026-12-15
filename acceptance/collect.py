#!/usr/bin/env python3
"""Collect the facts of docs/experiment-acceptance-policy.md for one change, as data.

Usage: collect.py [--repo DIR] [--tooling REV] [--check-runs FILE] [--target-tip REV]
                  [--current-head REV] BASE HEAD
       collect.py [--repo DIR] --as-new NAME REV

Prints one facts document (JSON, schema takakazu.acceptance.facts/1) that `lake exe accept`
decides on. Exit status 0 when it printed one (whatever the facts say), 2 on a usage error.
An error inside this script still prints a document, of class X with every fact unknown.

What it does, and what it does not:

- It reads both revisions as git objects and runs nothing of the head. The tools it runs are
  read from the base (the merge base of BASE and HEAD), with `git show`, written to a
  temporary directory and run with `python3 -I`: scripts/classify-change.py on the two
  revisions, and scripts/lint-experiments.py on a copy of the head's tree (it reads files and
  runs nothing). `--tooling REV` reads those tools and the policy from REV instead of the base;
  that is a replay, not a decision, and A-revision then says so.
- It establishes a fact as met only where the policy marks it T (the trusted side, from data)
  and the data decide it: A-class (the class of the base's classifier), A-resources (ci.json
  and the size of the experiment), A-record (presence of the README and of its parts). It
  establishes a fact as unmet where the data show a violation: A-closure (a Lake, ci.json or
  Cargo dependency outside the base, a fetch in check.sh), A-license (a runtime file without
  the identifier, a new third-party package, a file with another license), A-run and A-axioms
  (findings of the base's lint), A-checks (from `--check-runs`, a saved response of the
  platform's check-runs API for the head), A-revision (from `--target-tip` and
  `--current-head`, the platform's state at merge), A-existing and A-generated (an existing
  file or a file under crates/ changed). Every other fact, and these where the data show no
  violation but do not decide the fact, is unknown with the reason: most need a trusted run of
  the head (policy, section 5, T(U)) or the platform's record (T+P), which do not exist.
- It records in `context.digests` the SHA-256 of the classifier it ran and of the evaluator
  (the tracked files of acceptance/) at the trusted revision (policy, section 5, "Decision
  record"); it does not establish that the evaluator that decides was built from those files.
- The kinds of section 6 are signals read from the files of the experiment at the head and
  the added units (in class N, the package unit and any module units of the experiment).
  A signal that needs the claims of the run (which are not committed) is unknown, and unknown
  applies.

`--as-new NAME REV` builds, in a temporary clone that shares the objects of DIR, a base that
is REV without experiments/NAME and its units (governance/units/NAME/), and a head that is
REV, and collects that
change with the tools of REV: the experiment as if it were newly added (the baseline).

Run with `python3 -I`. Standard library only.
"""

import hashlib
import json
import os
import posixpath
import re
import subprocess
import sys
import tarfile
import tempfile
import tomllib
from pathlib import Path

SCHEMA = "takakazu.acceptance.facts/1"
POLICY_VERSION = "0.3.0"
POLICY_FILE = "docs/experiment-acceptance-policy.md"
CLASSIFIER = "scripts/classify-change.py"
LINT = "scripts/lint-experiments.py"
REGISTRY = "governance/units/"
EVALUATOR = "acceptance/"
SPDX = "SPDX-License-Identifier: LicenseRef-AGPL-3.0-only-with-takakazu-output-exception"

# A-resources (policy, section 5): the keys and tools of ci.json that the base knows (AGENTS.md,
# "Adding an experiment"), and the bounds of this version.
CI_KEYS = {"timeout-minutes", "lake-dependencies", "tools", "exhaustive-args",
           "exhaustive-schedule", "cache-lake-packages"}
CI_TOOLS = {"naga-cli", "cargo-hack", "rust-toolchain", "mathlib-cache"}
MAX_TIMEOUT, DEFAULT_TIMEOUT = 60, 15
MAX_FILES, MAX_BYTES = 64, 1 << 20

# Commands in check.sh that fetch something at run time (A-closure: "a dependency added at run
# time"). Matched on lines that are not comments; a match is unmet, no match decides nothing.
FETCH = re.compile(r"\b(curl|wget|cargo install|pip3? install|npm (install|i)\b|git clone|"
                   r"git fetch|go get|cargo add|lake update)\b")

# Lint codes (scripts/lint-experiments.py) that are evidence against A-axioms; every other
# E finding of the experiment, and the W findings of a shared step that is missing, are
# evidence against A-run. Other W findings are conventions that may be intended; they are
# listed in the reason of A-run and decide nothing.
RUN_W_CODES = {"W-axioms", "W-block"}
AXIOM_CODES = {"E-source-axiom", "E-source-sorry", "E-source-unchecked", "E-source-native",
               "E-axioms-allowed", "E-axioms-native", "E-axioms-reduce"}

REQUIREMENTS = ["A-revision", "A-checks", "A-run", "A-axioms", "A-binding", "A-observed",
                "A-reproducible", "A-oracle", "A-generated", "A-closure", "A-license",
                "A-existing", "A-resources", "A-record", "A-environment"]

TRUSTED_RUN = "needs a base-defined step in a trusted run of the head, which does not exist"
NOT_ESTABLISHED = [
    "no code of the head was run; facts that need a run (T(U)) are unknown",
    "the platform's record of runs and of the merge (T+P) is read only from the files given",
    "that the objects and history of the repository are the real ones is assumed",
    "that the evaluator deciding this document is built from the sources of digests.evaluator is assumed",
]


class Unreadable(Exception):
    pass


def git_environment(extra=None):
    """As scripts/classify-change.py: nothing inherited that changes what git reads."""
    env = {"PATH": os.environ.get("PATH", os.defpath), "LC_ALL": "C",
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_SYSTEM": os.devnull,
           "GIT_CONFIG_NOSYSTEM": "1", "GIT_NO_REPLACE_OBJECTS": "1",
           "GIT_TERMINAL_PROMPT": "0", "GIT_OPTIONAL_LOCKS": "0"}
    env.update(extra or {})
    return env


def git(repo, *args, extra=None, data=None):
    try:
        done = subprocess.run(["git", "--no-pager", "--no-replace-objects", "-C", str(repo), *args],
                              env=git_environment(extra), input=data,
                              stdin=None if data is not None else subprocess.DEVNULL,
                              capture_output=True, check=False)
    except OSError as e:
        raise Unreadable(f"git: {e}") from e
    if done.returncode != 0:
        lines = done.stderr.decode("utf-8", "replace").strip().splitlines()
        raise Unreadable(f"git {args[0]}: {lines[0] if lines else done.returncode}")
    return done.stdout


def commit(repo, revision):
    if revision.startswith("-"):
        raise Unreadable(f"{revision!r} is not a revision")
    name = git(repo, "rev-parse", "--verify", "--quiet", "--end-of-options",
               revision + "^{commit}").decode("ascii", "replace").strip()
    if not re.fullmatch(r"[0-9a-f]{40}([0-9a-f]{24})?", name):
        raise Unreadable(f"{revision!r} does not name one commit")
    return name


def tree(repo, revision, path=""):
    """{path: (mode, type, object, size)} of the files under path at revision."""
    out = {}
    args = ["ls-tree", "-r", "-l", "-z", revision, "--"] + ([path] if path else [])
    for entry in git(repo, *args).split(b"\0"):
        if entry:
            meta, _, name = entry.partition(b"\t")
            mode, kind, obj, size = meta.split()
            out[name.decode("utf-8", "replace")] = (mode.decode(), kind.decode(), obj.decode(),
                                                    0 if size == b"-" else int(size))
    return out


def blob(repo, entries, path):
    entry = entries.get(path)
    if entry is None or entry[1] != "blob" or entry[0] not in ("100644", "100755"):
        return None
    return git(repo, "cat-file", "blob", entry[2])


def show(repo, revision, path):
    return blob(repo, tree(repo, revision, path), path)


def fact(status, reason):
    return {"status": status, "reason": reason}


def sha256(data):
    return "sha256:" + hashlib.sha256(data).hexdigest()


def digests(repo, trusted):
    """Policy, section 5, "Decision record": the digest of the classifier (the SHA-256 of the
    bytes run) and of the evaluator (the SHA-256 of the lines `<sha256 of the file>  <path>` of
    the tracked files of acceptance/, sorted by path), both at the trusted revision; null when
    the revision has none."""
    classifier = show(repo, trusted, CLASSIFIER)
    entries = tree(repo, trusted, EVALUATOR)
    listing = "".join(f"{sha256(blob(repo, entries, p) or b'')}  {p}\n"
                      for p in sorted(entries) if entries[p][1] == "blob")
    return {"classifier": None if classifier is None else sha256(classifier),
            "evaluator": sha256(listing.encode()) if listing else None}


# ---------------------------------------------------------------------------------------
# Tools of the trusted revision.

def run_tool(repo, tooling, path, args, cwd=None):
    """Run a script of the trusted revision, read as a blob, with python3 -I."""
    code = show(repo, tooling, path)
    if code is None:
        raise Unreadable(f"{path} does not exist at the trusted revision")
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(tmp) / Path(path).name
        script.write_bytes(code)
        done = subprocess.run([sys.executable, "-I", str(script), *args], cwd=cwd or tmp,
                              stdin=subprocess.DEVNULL, capture_output=True, check=False,
                              env={"PATH": os.environ.get("PATH", os.defpath), "LC_ALL": "C"})
    return done.returncode, done.stdout.decode("utf-8", "replace"), done.stderr


def classify(repo, tooling, base, head):
    status, out, _ = run_tool(repo, tooling, CLASSIFIER, ["--repo", str(repo), base, head])
    try:
        result = json.loads(out)
    except ValueError:
        result = None
    if status != 0 or not isinstance(result, dict) or result.get("class") not in ("N", "R", "S", "X"):
        return {"class": "X", "reason": {"rule": "X-input",
                                        "detail": f"the classifier exited with {status}"}}
    return result


def lint_findings(repo, tooling, head):
    """{experiment: [(code, message)]} by the trusted lint over a copy of the head's tree; None
    when the lint could not read it."""
    with tempfile.TemporaryDirectory() as tmp:
        archive = git(repo, "archive", "--format=tar", head)
        with tarfile.open(fileobj=__import__("io").BytesIO(archive)) as tar:
            tar.extractall(tmp, filter="data")
        status, out, _ = run_tool(repo, tooling, LINT, [tmp])
    if status != 0:
        return None
    findings = {}
    for line in out.splitlines():
        m = re.match(r"^([EW]-[a-z0-9-]+) ([A-Za-z0-9._-]+): (.*)$", line)
        if m and not m.group(3).endswith("]"):  # "[reason]": excused by the lint's ALLOWED
            findings.setdefault(m.group(2), []).append((m.group(1), m.group(3)))
    return findings


# ---------------------------------------------------------------------------------------
# The change.

def changed(repo, base, head):
    """[(status, path)] of the diff, renames as two paths."""
    raw = git(repo, "diff", "--name-status", "-z", "-M", "--no-ext-diff", base, head, "--")
    fields = [f.decode("utf-8", "replace") for f in raw.split(b"\0") if f]
    out, i = [], 0
    while i < len(fields):
        status = fields[i]
        n = 2 if status[:1] in ("R", "C") else 1
        for path in fields[i + 1:i + 1 + n]:
            out.append((status[:1], path))
        i += 1 + n
    return out


def experiment_of(changes):
    names = {p.split("/")[1] for _, p in changes if p.startswith("experiments/") and p.count("/") >= 2}
    return names.pop() if len(names) == 1 else None


def inserted_units(repo, base, head):
    """The units of the registry (one file per unit under governance/units/) at head that are
    not units of it at base, in the order of their files."""
    def units(rev):
        entries = tree(repo, rev, REGISTRY)
        found = []
        for path in sorted(entries):
            data = blob(repo, entries, path)
            try:
                found.append(json.loads(data) if data else None)
            except ValueError:
                continue
        return [u for u in found if isinstance(u, dict)]
    before = [json.dumps(u, sort_keys=True) for u in units(base)]
    return [u for u in units(head) if json.dumps(u, sort_keys=True) not in before
            and isinstance(u, dict)]


# ---------------------------------------------------------------------------------------
# Facts read from the head's files. A value of the head may be of any JSON or TOML type; one
# of another type than the base expects is a finding, never an exception.

def lake_requires(text):
    """The `require` tables of a lakefile.toml; ValueError when it is not TOML or `require` is
    not a list of tables."""
    requires = tomllib.loads(text).get("require", [])
    if not isinstance(requires, list) or not all(isinstance(r, dict) for r in requires):
        raise ValueError("`require` is not a list of tables")
    return requires


def pin(*values):
    """A key of a pin when every value is a string or null; None otherwise, which no set of
    pins holds, so that a value of another type is never taken for a pin of the base."""
    return values if all(v is None or isinstance(v, str) for v in values) else None


def strings(value):
    """True when value is a list of strings."""
    return isinstance(value, list) and all(isinstance(v, str) for v in value)


def signals(files, name, units, cls):
    """The signals of section 6, from the files of the experiment at the head and the inserted
    units of the experiment (in class N its package unit and any module units; in class R the
    one unit, and the unit is unidentified unless exactly one was inserted)."""
    units = [u for u in units if u.get("experiment") == name]
    unit = units[0] if len(units) == 1 else None
    def has(pred):
        return any(pred(p[len(name) + 13:]) for p in files)
    lakefile = files.get(f"experiments/{name}/lakefile.toml")
    requires = set()
    if lakefile is not None:
        try:
            for req in lake_requires(lakefile.decode()):
                if isinstance(req.get("path"), str):
                    requires.add(posixpath.normpath(f"experiments/{name}/{req['path']}"))
        except (UnicodeError, ValueError):
            pass
    claims = f"experiments/{name}/tested-claims.txt"
    claims_text = (files.get(claims) or b"").decode("utf-8", "replace")
    out = {}

    def put(signal, present, why_present, why_unknown):
        out[signal] = ("present", why_present) if present else ("unknown", why_unknown)

    run_claims = "the claims of the run (its manifests under out/) are not committed and were not read"
    put("proof", f"experiments/{name}/Axioms.lean" in files or any(u.get("theorems") for u in units),
        "Axioms.lean or the theorems of an inserted unit", run_claims)
    put("code-generation",
        has(lambda p: re.fullmatch(r"cost(-.*)?\.json", p) is not None
            or p.endswith((".rs", ".wgsl", ".wesl")) or p.rsplit("/", 1)[-1] == "Cargo.toml")
        or any(u.get("manifests") for u in units),
        "a cost file, Rust, WGSL, WESL, Cargo.toml or the manifests of an inserted unit", run_claims)
    put("assurance", "std" in requires and "." not in requires,
        "requires std/ and not the root package", run_claims)
    put("performance", False, "", run_claims)
    put("hardware-observation",
        bool(re.search(r"(?m)^record\s", claims_text)) or has(lambda p: p.startswith("records/")),
        "a committed record of a run", run_claims)
    put("tested-claim", claims in files, "tested-claims.txt", run_claims)
    if cls == "R" and unit is None:
        out["unit-theorems"] = ("unknown", "the inserted unit could not be identified")
    elif cls == "R":
        out["unit-theorems"] = (("present" if unit.get("theorems") else "absent"),
                                "the inserted unit's theorems")
    else:
        out["unit-theorems"] = ("absent", "concerns class R only")
    return out


def resources(repo, head, name, files, sizes):
    problems = []
    data = files.get(f"experiments/{name}/ci.json")
    if data is not None:
        try:
            ci = json.loads(data.decode("utf-8"))
            if not isinstance(ci, dict):
                raise ValueError("not an object")
        except (UnicodeError, ValueError) as e:
            return fact("unmet", f"ci.json is not a JSON object: {e}")
        for key in sorted(set(ci) - CI_KEYS):
            problems.append(f"ci.json has the key {key!r}, which the base does not know")
        timeout = ci.get("timeout-minutes", DEFAULT_TIMEOUT)
        if type(timeout) is not int or not 1 <= timeout <= MAX_TIMEOUT:
            problems.append(f"timeout-minutes is {timeout!r}, not an integer from 1 to {MAX_TIMEOUT}")
        tools = ci.get("tools", [])
        if not strings(tools) or any(t not in CI_TOOLS for t in tools):
            problems.append(f"tools {tools!r} are not among those the base knows")
        # the policy: no such key, any value
        for key in ("exhaustive-args", "exhaustive-schedule", "cache-lake-packages"):
            if key in ci:
                problems.append(f"{key} is present ({ci[key]!r})")
    if len(sizes) > MAX_FILES:
        problems.append(f"{len(sizes)} files, more than {MAX_FILES}")
    if sum(sizes) > MAX_BYTES:
        problems.append(f"{sum(sizes)} bytes, more than {MAX_BYTES}")
    if f"experiments/{name}/check.sh" not in files:
        problems.append("no check.sh, so no job")
    if problems:
        return fact("unmet", "; ".join(problems))
    return fact("met", f"ci.json keys, tools and timeout within the base's bounds; {len(sizes)} files, "
                       f"{sum(sizes)} bytes; one check.sh, one job")


def base_pins(repo, base):
    """What the base's manifests pin: Lake git packages (url, rev), the revisions they were
    asked for (url, inputRev: what a lakefile's `rev` names), Cargo packages (name, version,
    source), and the names of the experiments of the base."""
    entries = tree(repo, base)
    lake, lake_inputs, cargo, experiments = set(), set(), set(), set()
    for path in entries:
        if path.startswith("experiments/") and path.count("/") >= 2:
            experiments.add(path.split("/")[1])
        if path.endswith("lake-manifest.json"):
            try:
                for pkg in json.loads(blob(repo, entries, path) or b"{}").get("packages", []):
                    if pkg.get("type") == "git":
                        lake.add(pin(pkg.get("url"), pkg.get("rev")))
                        lake_inputs.add(pin(pkg.get("url"), pkg.get("inputRev")))
            except (ValueError, AttributeError, TypeError):
                pass
        if path.endswith("Cargo.lock"):
            try:
                for pkg in tomllib.loads((blob(repo, entries, path) or b"").decode()).get("package", []):
                    if "source" in pkg:
                        cargo.add(pin(pkg.get("name"), pkg.get("version"), pkg.get("source")))
            except (UnicodeError, ValueError, AttributeError, TypeError):
                pass
    return lake - {None}, lake_inputs - {None}, cargo - {None}, experiments


def closure_and_license(name, files, pins):
    """A-closure and A-license, as far as the data decide them."""
    lake_pins, lake_inputs, cargo_pins, base_experiments = pins
    closure, license_ = [], []
    prefix = f"experiments/{name}/"

    def allowed_path(rel, where):
        target = posixpath.normpath(posixpath.join(posixpath.dirname(where), rel))
        if target in (".", "std"):
            return True
        parts = target.split("/")
        return len(parts) == 2 and parts[0] == "experiments" and parts[1] in base_experiments \
            and parts[1] != name

    for path, data in sorted(files.items()):
        rel = path[len(prefix):]
        base_name = rel.rsplit("/", 1)[-1]
        text = data.decode("utf-8", "replace")
        if base_name == "lakefile.toml":
            try:
                for req in lake_requires(text):
                    if "path" in req and not (isinstance(req["path"], str)
                                              and allowed_path(req["path"], path)):
                        closure.append(f"{rel} requires the path {req['path']!r}, outside the root "
                                       "package, std/ and the experiments of the base")
                    if "git" in req and pin(req.get("git"), req.get("rev")) not in lake_pins | lake_inputs:
                        closure.append(f"{rel} requires {req.get('git')!r} at {req.get('rev')!r}, "
                                       "which no manifest of the base pins or was asked for")
            except ValueError as e:
                closure.append(f"{rel} is not a Lake file in TOML: {e}")
        elif base_name == "lakefile.lean":
            closure.append(f"{rel}: a Lake file in Lean is a program; its requirements are not data")
        elif base_name == "lake-manifest.json":
            try:
                packages = json.loads(text).get("packages", [])
                if not isinstance(packages, list) or not all(isinstance(p, dict) for p in packages):
                    raise ValueError("`packages` is not a list of objects")
                for pkg in packages:
                    if pkg.get("type") == "git" and pin(pkg.get("url"), pkg.get("rev")) not in lake_pins:
                        closure.append(f"{rel} pins {pkg.get('url')!r} at {pkg.get('rev')!r}, "
                                       "which no manifest of the base pins")
                        license_.append(f"new third-party package {pkg.get('name')!r}")
                    if pkg.get("type") == "path" and not (isinstance(pkg.get("dir", ""), str)
                                                          and allowed_path(pkg.get("dir", ""), path)):
                        closure.append(f"{rel} names the path {pkg.get('dir')!r}, outside")
            except (ValueError, AttributeError) as e:
                closure.append(f"{rel} is not a Lake manifest: {e}")
        elif base_name == "ci.json":
            try:
                deps = json.loads(text).get("lake-dependencies", [])
            except (ValueError, AttributeError):
                closure.append("ci.json is not a JSON object")
            else:
                if not strings(deps):
                    closure.append(f"ci.json: lake-dependencies {deps!r} is not a list of strings")
                for dep in deps if strings(deps) else []:
                    if dep not in base_experiments or dep == name:
                        closure.append(f"ci.json names {dep!r}, not an experiment of the base")
        elif base_name == "Cargo.lock":
            try:
                packages = tomllib.loads(text).get("package", [])
                if not isinstance(packages, list) or not all(isinstance(p, dict) for p in packages):
                    raise ValueError("`package` is not a list of tables")
                for pkg in packages:
                    key = pin(pkg.get("name"), pkg.get("version"), pkg.get("source"))
                    if "source" in pkg and key not in cargo_pins:
                        closure.append(f"{rel} adds the package {pkg.get('name')} {pkg.get('version')}, "
                                       "which no Cargo.lock of the base pins")
                        license_.append(f"new third-party package {pkg.get('name')} {pkg.get('version')}")
            except ValueError as e:
                closure.append(f"{rel} is not a Cargo lock file: {e}")
        elif base_name == "Cargo.toml" and posixpath.join(posixpath.dirname(path), "Cargo.lock") not in files:
            closure.append(f"{rel} has no Cargo.lock beside it: cargo would resolve at run time")
        elif base_name in ("package.json", "requirements.txt", "go.mod", "pyproject.toml"):
            closure.append(f"{rel}: a package manager that the base does not pin")
        if base_name.endswith(".sh"):
            for line in text.splitlines():
                if not line.lstrip().startswith("#") and FETCH.search(line):
                    closure.append(f"{rel} fetches at run time: {line.strip()[:80]!r}")
        if rel.startswith("runtime/") and not text.startswith(SPDX) and \
                not any(SPDX in ln for ln in text.splitlines()[:3]):
            license_.append(f"{rel} is a runtime file without the identifier {SPDX}")
        if re.fullmatch(r"(LICEN[CS]E|COPYING|NOTICE)(\..*)?", base_name, re.I):
            license_.append(f"{rel} is a license file: a file of third-party origin")
        for ident in re.findall(r"SPDX-License-Identifier:\s*(\S+)", text):
            if ident != SPDX.split(": ")[1]:
                license_.append(f"{rel} carries the license {ident}")
    closure_fact = fact("unmet", "; ".join(closure)) if closure else fact(
        "unknown", "Lake, ci.json and Cargo dependencies are inside the base and no fetch was found "
                   "in a script; dependencies that the programs of the run reach (constructed paths, "
                   "network) are not seen without a trusted run")
    license_fact = fact("unmet", "; ".join(license_)) if license_ else fact(
        "unknown", "no runtime file without the identifier and no new package was found; that no "
                   "file is of third-party origin is not decidable from its bytes")
    return closure_fact, license_fact


def record(files, name):
    """A-record, presence only: a README.md directly in the experiment with a heading for the
    question (or hypotheses), the result, the scope and the limitations."""
    data = files.get(f"experiments/{name}/README.md")
    if data is None:
        return fact("unmet", "no README.md")
    headings = [ln.lstrip("#").strip().lower() for ln in data.decode("utf-8", "replace").splitlines()
                if re.match(r"#{1,6}\s", ln)]
    parts = {"the question": r"question|hypothes", "the result": r"result|finding|conclusion",
             "the scope": r"scope", "the limitations": r"limit"}
    missing = [what for what, pattern in parts.items() if not any(re.search(pattern, h) for h in headings)]
    if missing:
        return fact("unmet", "README.md has no heading for " + ", ".join(missing))
    return fact("met", "README.md has headings for the question, the result, the scope and the "
                       "limitations; presence only, whether the record is honest is not decided")


def check_runs(path, head, name, cls):
    """A-checks from a saved response of GET /repos/{owner}/{repo}/commits/{head}/check-runs."""
    try:
        runs = json.loads(Path(path).read_text())["check_runs"]
        if not isinstance(runs, list) or not all(isinstance(r, dict) for r in runs):
            raise ValueError("check_runs is not a list of objects")
    except (OSError, ValueError, KeyError, TypeError) as e:
        return fact("unknown", f"the check runs could not be read: {e}")
    problems = []
    for run in runs:
        if run.get("head_sha") != head:
            problems.append(f"{run.get('name')!r} ran on {run.get('head_sha')!r}, not the head")
        if run.get("status") != "completed" or run.get("conclusion") != "success":
            problems.append(f"{run.get('name')!r}: {run.get('status')}, {run.get('conclusion')}")
    names = {run.get("name") for run in runs if isinstance(run.get("name"), str)}
    if "experiments" not in names:
        problems.append("no run 'experiments'")
    # The workflow checks up to eight experiments in one job, `check (<a>, <b>, ...)`, and an
    # experiment alone in `check (<name>)`.
    if cls == "N" and name and not any(n.startswith("check (") and n.endswith(")")
                                       and name in n[len("check ("):-1].split(", ") for n in names):
        problems.append(f"no run 'check ({name})' nor a check job that lists {name}")
    if problems:
        return fact("unmet", "; ".join(problems))
    return fact("unknown", "every run read concluded with success; that none that the base's workflow "
                           "defines is missing is not established (the workflow of a pull_request run "
                           "is the head's)")


def revision(args, base, head, replay):
    if replay:
        return fact("unknown", f"replay: the tools and the policy were read from {replay}, not the base")
    problems = []
    if args.get("current_head") and args["current_head"] != head:
        problems.append(f"stale head: the head is now {args['current_head']}, the facts are for {head}")
    if args.get("target_tip") and args["target_tip"] != base:
        problems.append(f"stale base: the target is at {args['target_tip']}, the facts are for "
                        f"{base} (a merge since, or a concurrent one)")
    if problems:
        return fact("unmet", "; ".join(problems))
    return fact("unknown", "that the head and the target are unchanged when the change merges needs the "
                           "platform's enforcement (H5), not established")


# ---------------------------------------------------------------------------------------

def collect(repo, base_arg, head_arg, tooling=None, options=None):
    options = options or {}
    repo = os.path.abspath(repo)
    document = {"schema": SCHEMA, "policy_version": POLICY_VERSION, "policy_digest": None,
                "base": None, "head": None, "class": "X", "signals": [], "facts": [],
                "context": {"not_established": NOT_ESTABLISHED}}
    context = document["context"]
    facts = {r: fact("unknown", "not collected") for r in REQUIREMENTS}
    try:
        head = commit(repo, head_arg)
        bases = git(repo, "merge-base", "--all", commit(repo, base_arg), head).decode().split()
        if len(bases) != 1:
            raise Unreadable(f"{len(bases)} merge bases")
        base = bases[0]
        document.update(base=base, head=head)
        trusted = commit(repo, tooling) if tooling else base
        replay = trusted if trusted != base else None
        context["tools_from"] = trusted
        context["digests"] = digests(repo, trusted)
        policy = show(repo, trusted, POLICY_FILE)
        document["policy_digest"] = None if policy is None else sha256(policy)
        if show(repo, trusted, CLASSIFIER) is None:
            result = {"class": "X", "reason": {"rule": "X-input",
                                              "detail": "the trusted revision has no classifier"}}
        else:
            result = classify(repo, trusted, base, head)
        cls = document["class"] = result["class"]
        context["classifier"] = {"reason": result.get("reason"),
                                 "rules": sorted({r["rule"] for r in result.get("rules", [])})}
        changes = changed(repo, base, head)
        name = experiment_of(changes)
        units = inserted_units(repo, base, head)
        if cls == "R" and len(units) == 1:
            name = units[0].get("experiment")
            name = name if isinstance(name, str) and re.fullmatch(r"[a-z0-9-]+", name) else None
        context["experiment"] = name
        facts["A-revision"] = revision(options, base, head, replay)
        if options.get("check_runs"):
            facts["A-checks"] = check_runs(options["check_runs"], head, name, cls)
        else:
            facts["A-checks"] = fact("unknown", "needs the platform's record of the runs for the head (T+P)")
        existing = [p for s, p in changes if s in ("M", "D", "R", "C", "T")
                    and not p.startswith(REGISTRY)]
        crates = [p for _, p in changes if p.startswith("crates/")]
        facts["A-existing"] = fact("unmet", f"an existing file changes: {existing[0]}") if existing else fact(
            "unknown", "no existing file changes; that the checks of every other experiment pass on "
                       "the evaluated revision needs the platform's record (T+P)")
        facts["A-generated"] = fact("unmet", f"a file under crates/ changes: {crates[0]}") if crates else fact(
            "unknown", "no file under crates/ or of another experiment changes in the diff; that the "
                       "generators write only what is committed " + TRUSTED_RUN)
        for r in ("A-binding", "A-observed", "A-reproducible", "A-oracle", "A-environment"):
            facts[r] = fact("unknown", TRUSTED_RUN)
        facts["A-run"] = fact("unknown", "no single experiment")
        facts["A-axioms"] = fact("unknown", TRUSTED_RUN)
        if name is None:
            for r in ("A-closure", "A-license", "A-resources", "A-record"):
                facts[r] = fact("unknown", "the change is not under a single experiment")
            sig = {s: ("unknown", "no single experiment") for s in
                   ("proof", "code-generation", "assurance", "performance", "hardware-observation",
                    "tested-claim", "unit-theorems")}
        else:
            entries = tree(repo, head, f"experiments/{name}/")
            files = {p: blob(repo, entries, p) or b"" for p, e in entries.items() if e[1] == "blob"}
            sizes = [e[3] for e in entries.values() if e[1] == "blob"]
            facts["A-resources"] = resources(repo, head, name, files, sizes)
            facts["A-closure"], facts["A-license"] = closure_and_license(name, files, base_pins(repo, base))
            facts["A-record"] = record(files, name)
            sig = signals(files, name, units, cls)
            findings = lint_findings(repo, trusted, head)
            if f"experiments/{name}/check.sh" not in files:
                facts["A-run"] = fact("unmet", "no check.sh")
            elif findings is None:
                facts["A-run"] = fact("unknown", "the base's lint could not read the head")
            else:
                mine = findings.get(name, [])
                run = [f"{c}: {m}" for c, m in mine
                       if c not in AXIOM_CODES and (c.startswith("E") or c in RUN_W_CODES)]
                other = [c for c, _ in mine if c.startswith("W") and c not in RUN_W_CODES]
                axioms = [f"{c}: {m}" for c, m in mine if c in AXIOM_CODES]
                note = f" (findings that decide nothing: {', '.join(sorted(set(other)))})" if other else ""
                facts["A-run"] = fact("unmet", "; ".join(run) + note) if run else fact(
                    "unknown", f"the base's lint finds no missing shared step{note}; that the check is started by "
                               "a base-defined step with a base-defined time limit is not established "
                               "(the workflow of a pull_request run is the head's)")
                if axioms:
                    facts["A-axioms"] = fact("unmet", "; ".join(axioms))
        document["signals"] = [{"signal": s, "value": v, "reason": w} for s, (v, w) in sig.items()]
    except Exception as e:  # noqa: BLE001 -- any failure is class X with every fact unknown
        return unreadable(document, e)
    document["facts"] = [{"requirement": r, **facts[r]} for r in REQUIREMENTS]
    return document


def unreadable(document, error):
    """The document of a collection that failed: class X, every fact unknown, no signal."""
    message = f"{type(error).__name__}: {error}"
    document.update({"class": "X", "signals": [],
                     "facts": [{"requirement": r, **fact("unknown", f"the input could not be read: {message}")}
                               for r in REQUIREMENTS]})
    document["context"]["error"] = message
    return document


def as_new(repo, name, rev):
    """Collect experiments/NAME at REV as if newly added (see the docstring)."""
    with tempfile.TemporaryDirectory() as tmp:
        clone = Path(tmp) / "clone"
        subprocess.run(["git", "clone", "--quiet", "--no-checkout", "--shared", str(repo), str(clone)],
                       env=git_environment(), check=True, capture_output=True)
        rev = commit(clone, rev)
        ident = {"GIT_AUTHOR_NAME": "baseline", "GIT_AUTHOR_EMAIL": "baseline@invalid",
                 "GIT_COMMITTER_NAME": "baseline", "GIT_COMMITTER_EMAIL": "baseline@invalid",
                 "GIT_AUTHOR_DATE": "2026-12-04T00:00:00Z", "GIT_COMMITTER_DATE": "2026-12-04T00:00:00Z",
                 "GIT_INDEX_FILE": str(Path(tmp) / "index")}
        git(clone, "read-tree", rev, extra=ident)
        git(clone, "rm", "--cached", "-r", "-q", "--ignore-unmatch", f"experiments/{name}", extra=ident)
        git(clone, "rm", "--cached", "-r", "-q", "--ignore-unmatch", f"{REGISTRY}{name}", extra=ident)
        base_tree = git(clone, "write-tree", extra=ident).decode().strip()
        base = git(clone, "commit-tree", base_tree, "-p", rev, "-m", f"without {name}",
                   extra=ident).decode().strip()
        head = git(clone, "commit-tree", rev + "^{tree}", "-p", base, "-m", f"add {name}",
                   extra=ident).decode().strip()
        document = collect(clone, base, head)
        document["context"]["as_new"] = {"experiment": name, "revision": rev}
        return document


def main(argv):
    repo, options, tooling, newname = ".", {}, None, None
    flags = {"--repo", "--tooling", "--check-runs", "--target-tip", "--current-head", "--as-new"}
    rest = []
    while argv:
        a = argv.pop(0)
        if a in flags and argv:
            v = argv.pop(0)
            if a == "--repo":
                repo = v
            elif a == "--tooling":
                tooling = v
            elif a == "--as-new":
                newname = v
            else:
                options[a[2:].replace("-", "_")] = v
        elif a.startswith("-"):
            rest = None
            break
        else:
            rest.append(a)
    if rest is None or (newname is None and len(rest) != 2) or (newname is not None and len(rest) != 1):
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    try:
        for key in ("target_tip", "current_head"):
            if key in options:
                options[key] = commit(repo, options[key])
    except Unreadable as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    try:
        document = as_new(repo, newname, rest[0]) if newname else collect(repo, rest[0], rest[1], tooling, options)
    except Exception as e:  # noqa: BLE001 -- as collect: any failure is class X, every fact unknown
        document = unreadable({"schema": SCHEMA, "policy_version": POLICY_VERSION, "policy_digest": None,
                               "base": None, "head": None, "context": {"not_established": NOT_ESTABLISHED}}, e)
    print(json.dumps(document, indent=1, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
