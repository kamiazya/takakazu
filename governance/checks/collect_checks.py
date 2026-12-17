"""Check the collector of placement facts (scripts/placement-collect.py) on the repository and
on small git repositories built for each case.

1. The repository: every Lake package is read completely, with no problem other than a change
   in the working tree; every experiment with a check.sh has a unit in governance/units/;
   and the closures that explain the hand assessments of
   governance/records/assessments-64fbd82.md come out the same through the collector:
   binary32-real/rounding and prefix-xor/reference are each forbidden for shared-math. The
   record found evident (named evident-std when it was made) and evidentc beyond what
   shared-math allowed; since policy version 4 shared-math allows evident, so exactly evidentc
   remains (prefix-xor/reference through the Lake requirement of its package, since its own
   module imports Lean core only).
2. A built repository (alpha requires beta by path, beta requires mathlib by git): the
   positive case (its edges by kind, a closure that reaches mathlib only through beta, a
   package that is allowed, a module unit whose closure includes the requirements of its
   package, a module unit whose module a package required directly by path holds and whose
   closure reaches that package and what it requires, evidence that binds to the revision) and
   negative controls, each of which must be caught for its intended reason: a stale manifest,
   a changed input, an import of no known package, a module of a unit in a package that is
   required only transitively or not at all, a module of a unit in two packages, a module of
   a unit whose file is outside the libraries of the package that has it, an unresolved import
   of a module of a unit in a required package, an unknown lakefile key (also in a
   [[lean_lib]]), a glob outside its library or of the wrong type, a lakefile.lean, a
   missing Cargo.lock, CI evidence from another commit or of a failed check, an axiom outside the
   allowed set (in an axiom report, or named in the evidence of a proven manifest claim),
   missing axiom reports (also, for a package unit with a proven shared claim, a missing or
   malformed axioms.txt, beside its report naming sorryAx and its report on the allowed
   axioms), a missing manifest, approvals from an outside author
   or on another commit, and failures of the collection itself (exit status 2), among them
   each way a unit can leave its layout: a file that holds another unit or a unit of another
   experiment, a file not in the format of the repository, one that is not JSON, a file or
   directory that is not a unit's, a governance/units.json, an owner that does not hold the unit
   (another experiment, an unknown form, a module with no file, a module prefix that only shares
   its first characters with the unit's modules, a test suite without check.sh, archive for a unit
   that was not moved out) and a unit with no experiment; and each way the provenance of
   a unit moved to an external research repository can be malformed (a short or uppercase
   commit SHA, a SHA with a final newline, a missing or unknown field, a destination other
   than retain at a commit other than its last revision or at a path other than its
   experiment's, a path that leaves its repository, a repository that is not <owner>/<name>),
   beside a well-formed one and a well-formed archived one of another destination, which are
   read.
   Axiom reports are read by the theorem each one names, not by their position: two swapped
   reports, a name reported twice and a theorem without a report are each caught. A unit of
   the library suite without theorems of its own has no list to find a deleted report
   against: deleting the report that names sorryAx must not strengthen its result.

An incomplete reading must make a closure incomplete, never allowed; every failure here is an
error (exit code 1), never a skipped check.
A manifest claim that lacks a field must weaken a result, never strengthen it: a proven claim
without evidence or with blank evidence is caught, and so is a claim without a target.
Malformed evidence (a manifest claim that is not an object, a manifest or an axiom report that
is not UTF-8) is a problem that names its file and its cause, never a traceback.

Usage: python3 collect_checks.py COLLECTOR ASSESS ROOT
"""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

collector, assess, root = sys.argv[1:4]
root = Path(root).resolve()
failures = []


def fail(message):
    failures.append(message)
    print(f"FAILED: {message}", file=sys.stderr)


def collect(*args, check=True):
    """Run the collector; return (exit, stdout, problems)."""
    p = subprocess.run([sys.executable, "-I", collector, *args], capture_output=True, text=True)
    problems = [line[len("problem: "):] for line in p.stderr.splitlines()
                if line.startswith("problem: ")]
    if check and p.returncode != 0:
        raise RuntimeError(f"collector {' '.join(args[:1])} exited {p.returncode}: "
                           f"{p.stderr.strip()}")
    return p.returncode, p.stdout, problems


def collect_raw(*args):
    """Run the collector; return (exit, stdout, stderr)."""
    p = subprocess.run([sys.executable, "-I", collector, *args], capture_output=True, text=True)
    return p.returncode, p.stdout, p.stderr


def run_assess(doc):
    p = subprocess.run([assess, "-"], input=json.dumps(doc), capture_output=True, text=True)
    if p.returncode not in (0, 1, 2) or not p.stdout.strip():
        raise RuntimeError(f"assess exited {p.returncode}: {p.stderr.strip()}")
    return json.loads(p.stdout)


def closure(repo, unit, destination):
    _, out, problems = collect("graph", str(repo), unit, destination, "--assess", assess)
    return run_assess(json.loads(out)), problems


def request(repo, evidence, unit, destination, *extra):
    _, out, problems = collect("evidence", str(repo), str(evidence), unit, destination,
                               "--assess", assess, *extra)
    return json.loads(out), problems


def claims(req):
    return {e["claim"]: e for e in req["evidence"]}


def changed(problem):
    return ": changed from " in problem


def incomplete_hint(problems, packages, nodes):
    """What to do about a closure that is incomplete through the packages `nodes`, from the
    changes that the collector reports and the packages of its facts.

    The collector counts a changed Lean or Lake file for the package of the nearest directory
    with a lakefile that git tracks: the root package for a file of a new experiment that git
    does not track yet, which `git add` ends. Any other change to such a file, a staged one
    too, stays a change until it is committed or reverted."""
    dirs = {p["dir"]: p["node"] for p in packages}
    untracked = other = False
    for problem in problems:
        m = re.match(r"(.*): changed from [0-9a-f]+ \((.*?)\);", problem)
        if not m:
            continue
        path = m[1].split(" -> ")[-1]
        name = Path(path).name
        if not (name.endswith(".lean") or name in ("lakefile.toml", "lake-manifest.json")):
            continue
        holders = [d for d in dirs if d == "." or path.startswith(d + "/")]
        if not holders or dirs[max(holders, key=len)] not in nodes:
            continue
        if m[2] == "??" and path.startswith("experiments/"):
            untracked = True
        else:
            other = True
    advice = []
    if untracked:
        advice.append("an untracked Lean or Lake file under experiments/ counts for the package "
                      "around it: `git add` the new experiment before this check")
    if other:
        advice.append("a Lean or Lake file has a change that is not committed (staging it is "
                      "not enough): commit or revert it before this check")
    return "".join(f"; {a}" for a in advice)


# 1. The repository.

_, out, problems = collect("deps", str(root))
facts = json.loads(out)
for p in problems:
    if not changed(p):
        fail(f"repository: problem: {p}")
for pkg in facts["packages"]:
    # A package with changed Lake inputs is incomplete by design; CI checks out clean.
    if not pkg["complete"] and not pkg["changed"]:
        fail(f"repository: package {pkg['node']} is not read completely")
units = [json.loads(p.read_text(encoding="utf-8"))
         for p in sorted((root / "governance" / "units").glob("*/*.json"))]
unit_experiments = {u.get("experiment") for u in units}
for check in sorted((root / "experiments").glob("*/check.sh")):
    exp = check.parent.name
    if exp not in unit_experiments:
        fail(f"governance/units/: no unit for the experiment {exp}, which has a check.sh: "
             f'add the file governance/units/{exp}/package.json with {{"unit": "{exp}/package", '
             f'"experiment": "{exp}", "destinations": [...], "scope": "..."}}, in the format of '
             "the others (json.dumps with indent 1), with the destinations of "
             "docs/placement-policy.md to assess it for (a proposal, not a decision)")
for unit in ("binary32-real/rounding", "prefix-xor/reference"):
    verdict, _ = closure(root, unit, "shared-math")
    if (verdict["verdict"], verdict["packages"]) != ("forbidden", ["evidentc"]):
        hint = (incomplete_hint(problems, facts["packages"], verdict["packages"])
                if verdict["verdict"] == "incomplete" else "")
        fail(f"{unit} → shared-math: {verdict['verdict']} {verdict['packages']}, the record "
             f"says forbidden, and under policy version 4 through evidentc only{hint}")
print(f"repository: {len(facts['packages'])} packages, {len(facts['edges'])} edges, "
      f"{len(units)} units")

# 2. A built repository.

MATHLIB_REV = "1" * 40
BATTERIES_REV = "2" * 40
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"
BATTERIES_URL = "https://github.com/leanprover-community/batteries"

FILES = {
    "lean-toolchain": "leanprover/lean4:v4.19.0\n",
    "experiments/beta/lakefile.toml": f"""name = "beta"
defaultTargets = ["Beta"]

[[require]]
name = "mathlib"
git = "{MATHLIB_URL}"
rev = "v4.19.0"

[[lean_lib]]
name = "Beta"
""",
    "experiments/beta/lake-manifest.json": json.dumps({
        "version": "1.1.0", "packagesDir": ".lake/packages", "name": "beta",
        "lakeDir": ".lake", "packages": [
            {"url": MATHLIB_URL, "type": "git", "subDir": None, "scope": "",
             "rev": MATHLIB_REV, "name": "mathlib", "manifestFile": "lake-manifest.json",
             "inputRev": "v4.19.0", "inherited": False, "configFile": "lakefile.lean"},
            {"url": BATTERIES_URL, "type": "git", "subDir": None, "scope": "",
             "rev": BATTERIES_REV, "name": "batteries", "manifestFile": "lake-manifest.json",
             "inputRev": "main", "inherited": True, "configFile": "lakefile.toml"}]}),
    "experiments/beta/Beta.lean": "import Mathlib.Data.Nat.Basic\n\ndef Beta.one : Nat := 1\n",
    "experiments/alpha/lakefile.toml": """name = "alpha"
defaultTargets = ["Alpha"]

[[require]]
name = "beta"
path = "../beta"

[[lean_lib]]
name = "Alpha"
""",
    "experiments/alpha/lake-manifest.json": json.dumps({
        "version": "1.1.0", "packagesDir": ".lake/packages", "name": "alpha",
        "lakeDir": ".lake", "packages": [
            {"type": "path", "scope": "", "name": "beta", "manifestFile": "lake-manifest.json",
             "inherited": False, "dir": "../beta", "configFile": "lakefile.toml"},
            {"url": MATHLIB_URL, "type": "git", "subDir": None, "scope": "",
             "rev": MATHLIB_REV, "name": "mathlib", "manifestFile": "lake-manifest.json",
             "inputRev": "v4.19.0", "inherited": True, "configFile": "lakefile.lean"},
            {"url": BATTERIES_URL, "type": "git", "subDir": None, "scope": "",
             "rev": BATTERIES_REV, "name": "batteries", "manifestFile": "lake-manifest.json",
             "inputRev": "main", "inherited": True, "configFile": "lakefile.toml"}]}),
    "experiments/alpha/Alpha.lean": "/- the package -/\nimport Beta\nimport Alpha.Core\n",
    "experiments/alpha/Alpha/Core.lean": "-- no imports\ntheorem Alpha.t : 1 = 1 := rfl\n",
    "experiments/alpha/Axioms.lean": "import Alpha\n#print axioms Alpha.t\n",
    "experiments/alpha/check.sh": "#!/usr/bin/env bash\nexit 0\n",
    "experiments/alpha/tested-claims.txt": "seed\t@beta\n",
    "crates/gamma/Cargo.toml": """[package]
name = "gamma"
version = "0.1.0"

[dependencies]
delta = { path = "../delta" }

[dev-dependencies]
proptest = "1"
""",
    "crates/gamma/Cargo.lock": """version = 4

[[package]]
name = "gamma"
version = "0.1.0"
dependencies = ["delta", "proptest"]

[[package]]
name = "delta"
version = "0.1.0"

[[package]]
name = "proptest"
version = "1.0.0"
""",
}


def unit_files(units):
    """The files of governance/units/ that hold `units`, one file per unit, in the format of
    the repository."""
    return {f"governance/units/{u['unit']}.json": json.dumps(u, indent=1, ensure_ascii=False) + "\n"
            for u in units}


FILES.update(unit_files([
    {"unit": "alpha/core", "experiment": "alpha", "modules": ["Alpha.Core"],
     "theorems": ["Alpha.t"], "destinations": ["shared-math", "evidentc-core"],
     "scope": "a theorem about 1"},
    {"unit": "alpha/package", "experiment": "alpha",
     "destinations": ["evidentc-core", "model-kernel"], "scope": "the package"},
    {"unit": "beta/package", "experiment": "beta", "destinations": ["shared-math"],
     "scope": "a library on mathlib"}]))
FIXTURE_UNITS = [path for path in FILES if path.startswith("governance/units/")]


def only_units(*units):
    """Edits that leave exactly `units` in governance/units/: the units of FILES removed and
    the files of `units` written."""
    return {**{path: None for path in FIXTURE_UNITS}, **unit_files(units)}


def build(tmp, edits=None, commit_edits=True):
    """A git repository with FILES; `edits` (path -> text, or None to delete) applied in a
    commit, or left in the working tree when commit_edits is False."""
    repo = Path(tmp) / "repo"
    if repo.exists():
        shutil.rmtree(repo)
    for path, text in FILES.items():
        (repo / path).parent.mkdir(parents=True, exist_ok=True)
        (repo / path).write_text(text)
    env = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@example.invalid",
           "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.invalid"}

    def g(*args):
        subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True,
                       env=env)

    g("init", "-q")
    g("add", "-A")
    g("commit", "-q", "-m", "fixture")

    def apply():
        for path, text in (edits or {}).items():
            if text is None:
                (repo / path).unlink()
            else:
                (repo / path).parent.mkdir(parents=True, exist_ok=True)
                (repo / path).write_text(text)
    if edits:
        apply()
        if commit_edits:
            g("add", "-A")
            g("commit", "-q", "-m", "edit")
    return repo


def head(repo):
    return subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"], check=True,
                          capture_output=True, text=True).stdout.strip()


def evidence(tmp, repo, outcome="success", sha=None, axioms=None, manifest=True,
             claims=None):
    where = Path(tmp) / "evidence"
    if where.exists():
        shutil.rmtree(where)
    d = where / "placement-evidence-alpha"
    (d / "out").mkdir(parents=True)
    (d / "envelope.json").write_text(json.dumps(
        {"experiment": "alpha", "outcome": outcome, "sha": sha or head(repo)}))
    (d / "axioms.txt").write_text(
        axioms if axioms is not None
        else "'Alpha.t' depends on axioms: [propext]\n")
    if manifest:
        (d / "out" / "manifest.json").write_text(json.dumps({"claims": claims or [
            {"claim": "t", "target": "shared", "status": "proven", "scope": "1 = 1",
             "evidence": "Alpha.t"},
            {"claim": "t_rust", "target": "rust", "status": "tested", "scope": "1 = 1",
             "evidence": "Alpha.t_rust"}]}))
    return where


def has_problem(problems, text):
    return any(text in p for p in problems)


def expect_problem(name, problems, text):
    if has_problem(problems, text):
        print(f"caught: {name}")
    else:
        fail(f"control {name}: no problem containing {text!r}; got {problems}")


with tempfile.TemporaryDirectory() as tmp:
    # The positive case.
    repo = build(tmp)
    _, out, problems = collect("deps", str(repo))
    facts = json.loads(out)
    if problems:
        fail(f"positive: problems {problems}")
    edges = {(e["from"], e["to"], e["kind"]) for e in facts["edges"]}
    want = {("alpha/package", "beta/package", "lake-path"),
            ("alpha/package", "beta/package", "lean-import"),
            ("beta/package", "mathlib", "lake-git"),
            ("beta/package", "mathlib", "lean-import"),
            ("alpha/package", "beta/package", "evidence-passthrough"),
            ("crate:gamma", "crate:delta", "cargo-normal"),
            ("crate:gamma", "crate:proptest", "cargo-dev")}
    for e in sorted(want - edges):
        fail(f"positive: no edge {e}")
    if ("alpha/package", "mathlib", "lean-import") in edges:
        fail("positive: alpha imports nothing of mathlib, but an import edge says so")
    verdict, _ = closure(repo, "alpha/package", "evidentc-core")
    if verdict["verdict"] != "forbidden" or not {"beta/package", "mathlib"} <= set(verdict["packages"]):
        fail(f"positive: alpha/package → evidentc-core: {verdict['verdict']} "
             f"{verdict['packages']}; mathlib is reached through beta")
    else:
        print("caught: mathlib reached only transitively, through beta")
    verdict, _ = closure(repo, "beta/package", "shared-math")
    if verdict["verdict"] != "allowed":
        fail(f"positive: beta/package → shared-math: {verdict['verdict']} {verdict['packages']}")
    req, _ = request(repo, evidence(tmp, repo), "beta/package", "shared-math")
    if claims(req).get("math.dependency-closure", {}).get("status") != "proven":
        fail(f"positive: beta/package → shared-math: closure claim {claims(req)}")
    # Alpha.Core imports nothing, but its package requires beta, which shared-math does not
    # allow: the closure of a module unit includes the requirements of its package.
    verdict, _ = closure(repo, "alpha/core", "shared-math")
    if verdict["verdict"] != "forbidden" or "beta/package" not in verdict["packages"]:
        fail(f"positive: alpha/core → shared-math: {verdict['verdict']} {verdict['packages']}; "
             "its package requires beta")
    else:
        print("caught: a module unit reaches the requirements of its package")
    ev = evidence(tmp, repo)
    req, problems = request(repo, ev, "alpha/core", "shared-math")
    c = claims(req)
    if problems:
        fail(f"positive evidence: problems {problems}")
    expected = {"common.reproducible": "tested", "common.semantic-assurance": "proven",
                "math.dependency-closure": "refuted"}
    got = {k: c[k]["status"] for k in expected if k in c}
    if got != expected or any(c[k]["validation"] != "validated" for k in got) \
            or any(c[k]["revision"]["commit"] != head(repo) for k in got):
        fail(f"positive evidence: {got}, expected {expected}, validated at HEAD")
    req, problems = request(repo, ev, "alpha/package", "model-kernel")
    c = claims(req)
    if (c.get("model.conformance", {}).get("status"), c.get("model.claim-scope", {}).get("status")) \
            != ("tested", "proven"):
        fail(f"positive evidence: model claims {c}")

    # Negative controls on the reading of the repository.
    def deps_control(name, edits, text, commit_edits=True, package=None):
        r = build(tmp, edits, commit_edits)
        _, out, problems = collect("deps", str(r))
        expect_problem(name, problems, text)
        if package:
            pkg = {p["node"]: p for p in json.loads(out)["packages"]}[package]
            if pkg["complete"]:
                fail(f"control {name}: {package} is still read as complete")
        return r

    manifest = json.loads(FILES["experiments/alpha/lake-manifest.json"])
    manifest["packages"] = [p for p in manifest["packages"] if p["name"] != "beta"]
    r = deps_control("stale manifest", {"experiments/alpha/lake-manifest.json":
                                        json.dumps(manifest)}, "stale: no direct entry for beta",
                     package="alpha/package")
    for unit, dest in (("alpha/package", "evidentc-core"), ("alpha/core", "shared-math")):
        verdict, _ = closure(r, unit, dest)
        if verdict["verdict"] != "incomplete":
            fail(f"control stale manifest: {unit} → {dest} is {verdict['verdict']}, not "
                 "incomplete")
    # A closure rule allows nodes by name, so a node name must stand for one package of the
    # repository. Here alpha requires a git package named evidentc, and the repository has
    # its own package evidentc at the root: without the check, alpha's closures would be read
    # as allowed for evidentc-core. A git requirement named like a package of the repository,
    # or two packages with one node name, make the packages involved incomplete, and so every
    # closure through them, for a package unit and for a module unit alike.
    core = {"lakefile.toml": 'name = "evidentc"\n\n[[lean_lib]]\nname = "Evidentc"\n',
            "Evidentc.lean": "-- no imports\n"}
    r = build(tmp, core)
    _, out, problems = collect("deps", str(r))
    if any("node name" in p or "from git has the name" in p for p in problems):
        fail(f"control node names: a root package evidentc alone is a problem: {problems}")
    git_core = "https://example.invalid/evidentc.git"
    impostor = {**core,
                "experiments/alpha/lakefile.toml": f"""name = "alpha"
defaultTargets = ["Alpha"]

[[require]]
name = "evidentc"
git = "{git_core}"
rev = "main"

[[lean_lib]]
name = "Alpha"
""",
                "experiments/alpha/lake-manifest.json": json.dumps({
                    "version": "1.1.0", "packagesDir": ".lake/packages", "name": "alpha",
                    "lakeDir": ".lake", "packages": [
                        {"url": git_core, "type": "git", "subDir": None, "scope": "",
                         "rev": MATHLIB_REV, "name": "evidentc",
                         "manifestFile": "lake-manifest.json", "inputRev": "main",
                         "inherited": False, "configFile": "lakefile.toml"}]}),
                "experiments/alpha/Alpha.lean": "/- the package -/\nimport Alpha.Core\n"}
    for name, edits, text, package in (
            ("git requirement named like a package of the repository", impostor,
             "require evidentc from git has the name of the package", "alpha/package"),
            ("two packages with one node name",
             {**impostor, "std/lakefile.toml": core["lakefile.toml"],
              "experiments/alpha/lakefile.toml": impostor["experiments/alpha/lakefile.toml"]
              .replace(f'git = "{git_core}"\nrev = "main"', 'path = "../../std"'),
              "experiments/alpha/lake-manifest.json": json.dumps({
                  "version": "1.1.0", "packagesDir": ".lake/packages", "name": "alpha",
                  "lakeDir": ".lake", "packages": [
                      {"type": "path", "scope": "", "name": "evidentc",
                       "manifestFile": "lake-manifest.json", "inherited": False,
                       "dir": "../../std", "configFile": "lakefile.toml"}]}),
              "std/Evidentc.lean": "-- no imports\n"},
             "share the node name evidentc", "evidentc")):
        r = deps_control(name, edits, text, package=package)
        for unit in ("alpha/package", "alpha/core"):
            verdict, _ = closure(r, unit, "evidentc-core")
            if verdict["verdict"] != "incomplete":
                fail(f"control {name}: {unit} → evidentc-core is {verdict['verdict']} "
                     f"{verdict['packages']}, not incomplete")
    # An inherited git entry of a manifest named like a package of the repository: alpha
    # requires the root package evidentc by path, and its manifest also lists a git package
    # named evident, the name of the package std/.
    std = {"std/lakefile.toml": 'name = "evident"\n\n[[lean_lib]]\nname = "EvidentStd"\n',
           "std/EvidentStd.lean": "-- no imports\n"}
    by_path = {**core, **std,
               "experiments/alpha/lakefile.toml": impostor["experiments/alpha/lakefile.toml"]
               .replace(f'git = "{git_core}"\nrev = "main"', 'path = "../.."'),
               "experiments/alpha/Alpha.lean": impostor["experiments/alpha/Alpha.lean"]}
    entries = [{"type": "path", "scope": "", "name": "evidentc",
                "manifestFile": "lake-manifest.json", "inherited": False, "dir": "../..",
                "configFile": "lakefile.toml"}]
    r = build(tmp, {**by_path, "experiments/alpha/lake-manifest.json": json.dumps({
        "version": "1.1.0", "packagesDir": ".lake/packages", "name": "alpha",
        "lakeDir": ".lake", "packages": entries})})
    for unit in ("alpha/package", "alpha/core"):
        verdict, _ = closure(r, unit, "evidentc-core")
        if verdict["verdict"] != "allowed":
            fail(f"control node names: without the git entry, {unit} → evidentc-core is "
                 f"{verdict['verdict']} {verdict['packages']}, not allowed")
    inherited = {"url": "https://example.invalid/evident.git", "type": "git",
                 "subDir": None, "scope": "", "rev": MATHLIB_REV, "name": "evident",
                 "manifestFile": "lake-manifest.json", "inputRev": "main",
                 "inherited": True, "configFile": "lakefile.toml"}
    r = deps_control("inherited git entry named like a package of the repository",
                     {**by_path, "experiments/alpha/lake-manifest.json": json.dumps({
                         "version": "1.1.0", "packagesDir": ".lake/packages", "name": "alpha",
                         "lakeDir": ".lake", "packages": entries + [inherited]})},
                     "git entry evident has the name of the package",
                     package="alpha/package")
    for unit in ("alpha/package", "alpha/core"):
        verdict, _ = closure(r, unit, "evidentc-core")
        if verdict["verdict"] != "incomplete":
            fail(f"control inherited git entry: {unit} → evidentc-core is "
                 f"{verdict['verdict']} {verdict['packages']}, not incomplete")
    deps_control("two manifest entries with one name",
                 {**by_path, "experiments/alpha/lake-manifest.json": json.dumps({
                     "version": "1.1.0", "packagesDir": ".lake/packages", "name": "alpha",
                     "lakeDir": ".lake", "packages": [{**inherited, "name": "evidentc"}]
                     + entries})},
                 "stale: two entries named evidentc", package="alpha/package")
    # A unit of an experiment may name modules of a package that the experiment requires
    # directly by path (a result promoted into the shared library keeps its experiment): the
    # module is read there, and the closure of the unit includes that package and what it
    # requires. Here the root package evidentc requires evident, alpha requires evidentc,
    # and the unit alpha/lib names Evidentc.Lib.
    def lib_units(*units):
        return only_units(*[
            {"unit": unit, "experiment": "alpha", "modules": modules, "theorems": theorems,
             "destinations": ["evidentc-core"], "scope": "a module of a required package"}
            for unit, modules, theorems in units])

    lib = {**std, **by_path,
           "lakefile.toml": 'name = "evidentc"\n\n[[require]]\nname = "evident"\n'
                            'path = "std"\n\n[[lean_lib]]\nname = "Evidentc"\n',
           "lake-manifest.json": json.dumps({
               "version": "1.1.0", "packagesDir": ".lake/packages", "name": "evidentc",
               "lakeDir": ".lake", "packages": [
                   {"type": "path", "scope": "", "name": "evident",
                    "manifestFile": "lake-manifest.json", "inherited": False, "dir": "./std",
                    "configFile": "lakefile.toml"}]}),
           "Evidentc.lean": "import Evidentc.Lib\n",
           "Evidentc/Lib.lean": "import EvidentStd\ntheorem Evidentc.Lib.t : 1 = 1 := rfl\n",
           "experiments/alpha/lake-manifest.json": json.dumps({
               "version": "1.1.0", "packagesDir": ".lake/packages", "name": "alpha",
               "lakeDir": ".lake", "packages": entries + [
                   {"type": "path", "scope": "", "name": "evident",
                    "manifestFile": "lake-manifest.json", "inherited": True,
                    "dir": "../../std", "configFile": "lakefile.toml"}]}),
           **lib_units(("alpha/lib", ["Evidentc.Lib"], ["Evidentc.Lib.t"]))}
    r = build(tmp, lib)
    _, out, problems = collect("graph", str(r), "alpha/lib", "evidentc-core")
    graph = {p["name"]: p["requires"] for p in json.loads(out)["packages"]}
    verdict, _ = closure(r, "alpha/lib", "shared-math")
    if problems or "evidentc" not in graph.get("alpha/lib", []) \
            or "evident" not in graph.get("evidentc", []) \
            or (verdict["verdict"], verdict["packages"]) != ("forbidden", ["evidentc"]):
        fail(f"positive: a module of a required package: graph {graph}, problems {problems}, "
             f"alpha/lib → shared-math {verdict['verdict']} {verdict['packages']}; the unit "
             "must reach evidentc and, through it, evident, and shared-math must forbid "
             "evidentc only (it allows evident since policy version 4)")
    else:
        print("caught: a module of a required package is read there, and its closure "
              "includes that package and what it requires")
    verdict, _ = closure(r, "alpha/lib", "evidentc-core")
    if verdict["verdict"] != "allowed":
        fail(f"positive: alpha/lib → evidentc-core: {verdict['verdict']} {verdict['packages']}")
    # Only the experiment's package and the packages it requires directly by path hold its
    # modules: evident, which alpha reaches only through evidentc, and beta, which alpha
    # does not require, hold none. A module that two of them hold is ambiguous, here one that
    # alpha also has as its own library Evidentc.
    for name, edits, text in (
            ("module of a package required only transitively",
             lib_units(("alpha/lib", ["EvidentStd"], [])),
             "module EvidentStd has no file"),
            ("module of a package not required",
             lib_units(("alpha/lib", ["Beta"], ["Beta.one"])),
             "module Beta has no file"),
            ("module held by two packages",
             {"experiments/alpha/lakefile.toml": lib["experiments/alpha/lakefile.toml"]
              + '\n[[lean_lib]]\nname = "Evidentc"\n',
              "experiments/alpha/Evidentc.lean": "import Evidentc.Lib\n",
              "experiments/alpha/Evidentc/Lib.lean": lib["Evidentc/Lib.lean"]},
             "module Evidentc.Lib is ambiguous: it is in the packages alpha, evidentc")):
        r = build(tmp, {**lib, **edits})
        verdict, problems = closure(r, "alpha/lib", "evidentc-core")
        expect_problem(name, problems, f"unit alpha/lib: {text}")
        expect_problem(f"{name} (graph)", problems, f"experiments/alpha: {text}")
        if verdict["verdict"] != "incomplete":
            fail(f"control {name}: alpha/lib → evidentc-core is {verdict['verdict']} "
                 f"{verdict['packages']}, not incomplete")
    # A file of a package is one of its modules only under one of its libraries: a stray file
    # of evidentc is no module of a unit, and a stray file of alpha with the path of a module of
    # evidentc does not make that module ambiguous.
    r = build(tmp, {**lib, "Stray/X.lean": "theorem Stray.X.t : 1 = 1 := rfl\n",
                    **lib_units(("alpha/lib", ["Stray.X"], ["Stray.X.t"]))})
    verdict, problems = closure(r, "alpha/lib", "evidentc-core")
    expect_problem("module outside the libraries of a required package", problems,
                   "unit alpha/lib: module Stray.X has no file")
    if verdict["verdict"] != "incomplete":
        fail(f"control module outside the libraries: alpha/lib → evidentc-core is "
             f"{verdict['verdict']} {verdict['packages']}, not incomplete")
    r = build(tmp, {**lib, "experiments/alpha/Evidentc/Lib.lean": lib["Evidentc/Lib.lean"]})
    verdict, problems = closure(r, "alpha/lib", "evidentc-core")
    if problems or verdict["verdict"] != "allowed":
        fail(f"control stray file of the experiment: alpha/lib → evidentc-core is "
             f"{verdict['verdict']} {verdict['packages']}, problems {problems}; a file outside "
             "alpha's libraries must not make Evidentc.Lib ambiguous")
    else:
        print("caught: a stray file of the experiment does not make a module ambiguous")
    # A module of a unit is walked in the package that holds it: an import there that resolves
    # to nothing makes the unit incomplete, even when no root of evidentc reaches the module,
    # so that evidentc itself is read completely.
    r = build(tmp, {**lib, "Evidentc.lean": "-- no imports\n",
                    "Evidentc/Lib.lean": "import Foo.Bar\ntheorem Evidentc.Lib.t : 1 = 1 := rfl\n"})
    verdict, problems = closure(r, "alpha/lib", "evidentc-core")
    expect_problem("unresolved import of a module of a required package", problems,
                   "Evidentc.Lib: imports Foo.Bar, of no known package")
    if verdict["verdict"] != "incomplete" or verdict["packages"] != ["alpha/lib"]:
        fail(f"control unresolved import of a module of a required package: alpha/lib → "
             f"evidentc-core is {verdict['verdict']} {verdict['packages']}, not incomplete "
             "through alpha/lib")
    # A result moved into a library has no experiment: its unit, owned by a module of
    # Evidentc or Evident, is read in that library's package and with the evidence of the
    # library suite tests/library (policy version 5): the outcome of its check.sh, and its
    # axiom report, read by the names it prints, since its Axioms.lean prints them from the
    # environment. The closure of an Evidentc unit includes evidentc and, through it, evident;
    # that of an Evident unit only evident.
    library = {**lib,
               "std/lakefile.toml": std["std/lakefile.toml"] + '\n[[lean_lib]]\nname = "Evident"\n',
               "std/Evident.lean": "import Evident.X\n",
               "std/Evident/X.lean": "theorem Evident.X.s : 1 = 1 := rfl\n",
               "tests/library/check.sh": "#!/usr/bin/env bash\ntrue\n",
               "tests/library/Axioms.lean": "-- prints the axioms of every theorem\n",
               **only_units(
                   {"unit": "alpha/lib", "owner": "Evidentc.Lib", "modules": ["Evidentc.Lib"],
                    "theorems": ["Evidentc.Lib.t"], "destinations": ["evidentc-core"],
                    "scope": "a module of evidentc"},
                   {"unit": "alpha/std", "owner": "Evident.X", "modules": ["Evident.X"],
                    "theorems": ["Evident.X.s"], "destinations": ["evident-std-core"],
                    "scope": "a module of evident"})}
    LIBRARY_AXIOMS = ("'Evident.X.s' depends on axioms: [propext]\n"
                      "'Evidentc.Lib.t' depends on axioms: [propext]\n"
                      "'Evidentc.Other.u' does not depend on any axioms\n")

    def library_evidence(repo, name, axioms=LIBRARY_AXIOMS, artifact=True, **envelope):
        """The evidence directory `name`: the artifact of the library suite, with `envelope`
        over its envelope; no artifact when `artifact` is False."""
        where = Path(tmp) / name
        if where.exists():
            shutil.rmtree(where)
        where.mkdir(parents=True)
        if artifact:
            d = where / "placement-evidence-tests-library"
            d.mkdir()
            (d / "envelope.json").write_text(json.dumps(
                {"suite": "library", "outcome": "success", "sha": head(repo), **envelope}))
            if axioms is not None:
                (d / "axioms.txt").write_text(axioms)
        return where

    r = build(tmp, library)
    for unit, allowed, forbidden in (("alpha/lib", "evidentc-core", "evident-std-core"),
                                     ("alpha/std", "evident-std-core", None)):
        req, problems = request(r, library_evidence(r, "lib-ok"), unit, allowed)
        got = claims(req)
        reproducible, assurance = got.get("common.reproducible"), got.get("common.semantic-assurance")
        verdict, closure_problems = closure(r, unit, allowed)
        if problems or closure_problems or not reproducible \
                or reproducible["status"] != "tested" \
                or "CI: tests/library/check.sh success" not in reproducible["source"] \
                or not assurance or assurance["status"] != "proven" \
                or verdict["verdict"] != "allowed":
            fail(f"positive: {unit}, owned by a module of a library: problems "
                 f"{problems + closure_problems}, reproducible {reproducible}, assurance "
                 f"{assurance}, {allowed} {verdict['verdict']} {verdict['packages']}")
        else:
            print(f"read: {unit}, owned by a module of a library, with the library suite")
        if forbidden:
            verdict, _ = closure(r, unit, forbidden)
            if verdict["verdict"] != "forbidden" or verdict["packages"] != ["evidentc"]:
                fail(f"positive: {unit} → {forbidden} is {verdict['verdict']} "
                     f"{verdict['packages']}, not forbidden for evidentc: the unit is part of "
                     "evidentc")
    for name, where, text, criterion, status in (
            ("no evidence of the library suite", library_evidence(r, "lib-none", artifact=False),
             "tests/library: no envelope.json in placement-evidence-tests-library", None, None),
            ("an envelope that names no suite", library_evidence(r, "lib-nosuite", suite=None),
             "placement-evidence-tests-library/envelope.json names the suite None", None, None),
            ("evidence of another suite", library_evidence(r, "lib-other", suite="other"),
             "placement-evidence-tests-library/envelope.json names the suite 'other'", None, None),
            ("evidence of another commit", library_evidence(r, "lib-commit", sha="1" * 40),
             "tests/library: the CI evidence is from 111111111111", None, None),
            ("a failed check", library_evidence(r, "lib-failed", outcome="failure"),
             None, "common.reproducible", "refuted"),
            ("a report without the unit's theorem",
             library_evidence(r, "lib-missing", axioms="'Evidentc.Other.u' does not depend on any axioms\n"),
             "unit alpha/lib: no axiom report for Evidentc.Lib.t", None, None),
            ("a theorem reported twice",
             library_evidence(r, "lib-twice", axioms=LIBRARY_AXIOMS + LIBRARY_AXIOMS.splitlines(True)[1]),
             "tests/library: axioms.txt reports no theorem, or one twice", None, None),
            ("an axiom outside the allowed set",
             library_evidence(r, "lib-native", axioms=LIBRARY_AXIOMS.replace(
                 "'Evidentc.Lib.t' depends on axioms: [propext]",
                 "'Evidentc.Lib.t' depends on axioms: [propext, Lean.ofReduceBool]")),
             None, "common.semantic-assurance", "unknown")):
        req, problems = request(r, where, "alpha/lib", "evidentc-core")
        if text is not None:
            expect_problem(f"a unit of a library, with {name}", problems, text)
        else:
            got = claims(req).get(criterion)
            if not got or got["status"] != status:
                fail(f"control a unit of a library, with {name}: {criterion} is {got}, not {status}")
            else:
                print(f"caught: a unit of a library, with {name}")
    for name, edits, text in (
            ("manifests", unit_files([{"unit": "alpha/lib", "owner": "Evidentc.Lib",
                                       "modules": ["Evidentc.Lib"], "theorems": ["Evidentc.Lib.t"],
                                       "manifests": ["out/manifest.json"],
                                       "destinations": ["evidentc-core"], "scope": "x"}]),
             "alpha/lib: the owner Evidentc.Lib has no experiment, and a unit without one reads "
             "no manifests"),
            ("no check.sh of the library suite", {"tests/library/check.sh": False},
             "alpha/lib: the owner Evidentc.Lib has no experiment, and tests/library has no "
             "check.sh")):
        files = {k: v for k, v in {**library, **edits}.items() if v is not False}
        code, _, err = collect_raw("graph", str(build(tmp, files)), "alpha/lib",
                                   "evidentc-core", "--assess", assess)
        if code != 2 or text not in err:
            fail(f"control a unit of a library with {name}: exit {code}: {err.strip()[-300:]}")
        else:
            print(f"caught: a unit of a library with {name}")
    # The library suite's axiom report is read by the names it prints, so it is no list of the
    # theorems it must cover: a unit of that suite with no theorems of its own has nothing to
    # find a deleted report against. Deleting the one report that names sorryAx must not prove
    # it, so such a unit gets no semantic assurance from the report, and a problem says why.
    suite_unit = {**library, **unit_files([
        {"unit": "library/package", "owner": "tests/library", "manifests": [],
         "destinations": ["test-infrastructure"], "scope": "the library suite"}])}
    r = build(tmp, suite_unit)
    sorry_lib = LIBRARY_AXIOMS.replace("'Evidentc.Lib.t' depends on axioms: [propext]",
                                       "'Evidentc.Lib.t' depends on axioms: [sorryAx]")
    got = {}
    for name, axioms in (("full", sorry_lib),
                         ("less", sorry_lib.replace(
                             "'Evidentc.Lib.t' depends on axioms: [sorryAx]\n", ""))):
        req, problems = request(r, library_evidence(r, "lib-suite", axioms=axioms),
                                "library/package", "test-infrastructure")
        got[name] = (claims(req).get("common.semantic-assurance", {}).get("status"), problems)
    rank = {None: 0, "unknown": 0, "assumed": 1, "tested": 2, "proven": 3}
    name = "a unit of the library suite without theorems, less one axiom report"
    if rank[got["less"][0]] > rank[got["full"][0]]:
        fail(f"control {name}: common.semantic-assurance is {got['less'][0]}, stronger than "
             f"{got['full'][0]} with the whole report")
    else:
        expect_problem(name, got["less"][1], "unit library/package: names no theorems")
    r = deps_control("changed input", {"experiments/alpha/Alpha.lean": "import Beta\n"},
                     "experiments/alpha/Alpha.lean: changed from", commit_edits=False,
                     package="alpha/package")
    verdict, _ = closure(r, "alpha/package", "evidentc-core")
    if verdict["verdict"] != "incomplete":
        fail(f"control changed input: alpha/package → evidentc-core is {verdict['verdict']}, "
             "not incomplete")
    # The advice for an incomplete closure follows the changes to the packages that make it
    # incomplete: `git add` helps only when a file under experiments/ is untracked; a change
    # to a tracked file stays a change when it is staged; and a change that makes no package
    # of the closure incomplete (here a changed and a new file of governance/units/) gets no
    # advice.
    def advice(edits, later=None):
        r = build(tmp, edits, commit_edits=later is not None)
        for path, text in (later or {}).items():
            (r / path).parent.mkdir(parents=True, exist_ok=True)
            (r / path).write_text(text)
        _, out, problems = collect("deps", str(r))
        packages = json.loads(out)["packages"]
        nodes = [p["node"] for p in packages if p["changed"]]
        return incomplete_hint(problems, packages, nodes), nodes, problems, packages

    hint, nodes, _, _ = advice({"experiments/alpha/Alpha.lean": "import Beta\n"})
    if nodes != ["alpha/package"] or "`git add`" in hint or "commit or revert" not in hint:
        fail(f"control advice for a changed tracked file: {hint!r} for {nodes} must say to "
             "commit or revert, not to `git add`")
    else:
        print("caught: a changed tracked file gets the advice to commit or revert")
    # A root package, as in the repository: an untracked file of a new experiment, which has
    # no lakefile yet that git tracks, counts for it.
    ROOT = {"lakefile.toml": 'name = "root"\n\n[[lean_lib]]\nname = "Root"\n',
            "lake-manifest.json": json.dumps({"version": "1.1.0", "packagesDir":
                                              ".lake/packages", "name": "root",
                                              "lakeDir": ".lake", "packages": []}),
            "Root.lean": "def Root.one : Nat := 1\n"}
    NEW = {"experiments/gamma/Gamma.lean": "def Gamma.one : Nat := 1\n",
           "governance/units/alpha/core.json": FILES["governance/units/alpha/core.json"] + "\n",
           **unit_files([{"unit": "gamma/package", "experiment": "gamma",
                          "destinations": ["retain"], "scope": "new"}])}
    hint, nodes, problems, _ = advice(ROOT, NEW)
    if nodes != ["root"] \
            or not has_problem(problems, "governance/units/alpha/core.json: changed from") \
            or not has_problem(problems, "governance/units/gamma/package.json: changed from") \
            or "`git add`" not in hint or "commit or revert" in hint:
        fail(f"control advice for an untracked experiment: {hint!r} for {nodes} must say to "
             f"`git add` it only; problems {problems}")
    else:
        print("caught: an untracked file of a new experiment gets the advice to git add only")
    hint, nodes, _, _ = advice(ROOT, {**NEW, "Root.lean": "def Root.one : Nat := 2\n"})
    if nodes != ["root"] or "`git add`" not in hint or "commit or revert" not in hint:
        fail(f"control advice for both kinds of change: {hint!r} for {nodes} must name both")
    else:
        print("caught: both kinds of change get both pieces of advice")
    hint, nodes, problems, packages = advice(
        ROOT, {**NEW, "experiments/alpha/Alpha.lean": "import Beta\n"})
    if sorted(nodes) != ["alpha/package", "root"] or "commit or revert" not in hint \
            or "commit or revert" in incomplete_hint(problems, packages, ["root"]):
        fail(f"control advice by package: {hint!r} for {nodes}; a change to alpha is a reason "
             "for a closure that is incomplete through alpha, not through root only")
    else:
        print("caught: a change to a package outside the closure gets no advice")
    if incomplete_hint(["experiments/alpha/lakefile.toml: stale"], [], ["alpha/package"]):
        fail("control advice without a change: a hint for a problem that is not a change")
    # A package that is read incompletely makes every closure through it incomplete, not
    # only its own: here beta, which alpha requires.
    r = deps_control("incomplete package required by another",
                     {"experiments/beta/Beta.lean": "import Foo.Bar\n"},
                     "imports Foo.Bar, of no known package", package="beta/package")
    verdict, _ = closure(r, "alpha/package", "evidentc-core")
    if verdict["verdict"] != "incomplete" or verdict["packages"] != ["beta/package"]:
        fail(f"control incomplete package required by another: alpha/package → evidentc-core "
             f"is {verdict['verdict']} {verdict['packages']}, not incomplete through beta")
    # A git package reaches the inherited git packages of the manifest: an inherited
    # package that shared-math does not allow makes the closure forbidden.
    beta_manifest = json.loads(FILES["experiments/beta/lake-manifest.json"])
    beta_manifest["packages"].append(
        {"url": "https://example.invalid/extra", "type": "git", "subDir": None, "scope": "",
         "rev": "4" * 40, "name": "extra", "manifestFile": "lake-manifest.json",
         "inputRev": "main", "inherited": True, "configFile": "lakefile.toml"})
    r = build(tmp, {"experiments/beta/lake-manifest.json": json.dumps(beta_manifest)})
    verdict, problems = closure(r, "beta/package", "shared-math")
    if problems or verdict["verdict"] != "forbidden" or verdict["packages"] != ["extra"]:
        fail(f"control inherited git package: beta/package → shared-math is "
             f"{verdict['verdict']} {verdict['packages']}, problems {problems}; mathlib "
             "reaches the inherited package extra")
    else:
        print("caught: inherited git package reached through mathlib")
    r = deps_control("import of no known package",
                     {"experiments/alpha/Alpha/Core.lean": "import Foo.Bar\ntheorem Alpha.t : "
                      "1 = 1 := rfl\n"}, "imports Foo.Bar, of no known package",
                     package="alpha/package")
    verdict, _ = closure(r, "alpha/core", "shared-math")
    if verdict["verdict"] != "incomplete":
        fail(f"control import of no known package: alpha/core → shared-math is "
             f"{verdict['verdict']}, not incomplete")
    deps_control("import of a package not required",
                 {"experiments/beta/Beta.lean": "import Alpha.Core\n"},
                 "which the package does not require", package="beta/package")
    deps_control("unknown lakefile key",
                 {"experiments/alpha/lakefile.toml": FILES["experiments/alpha/lakefile.toml"]
                  + "\n[[lean_exe]]\nname = \"x\"\nroot = \"Alpha\"\nmoreReqs = 1\n"},
                 "[[lean_exe]] with keys", package="alpha/package")
    # A library's globs over its own modules add no dependency: read as complete.
    r = build(tmp, {"experiments/alpha/lakefile.toml": FILES["experiments/alpha/lakefile.toml"]
                    + 'globs = ["Alpha", "Alpha.+"]\n'})
    _, out, problems = collect("deps", str(r))
    pkg = {p["node"]: p for p in json.loads(out)["packages"]}["alpha/package"]
    if problems or not pkg["complete"]:
        fail(f"positive control: globs of the library's own modules: problems {problems}, "
             f"complete {pkg['complete']}")
    print("accepted: globs of the library's own modules")
    # A module the globs select is built though the root does not import it, so its imports
    # are read too; without the globs Lake does not build it, and it is not read.
    loose = {"experiments/beta/Beta/Loose.lean": "import Alpha.Core\n"}
    deps_control("an import of a module only the globs select",
                 {**loose, "experiments/beta/lakefile.toml":
                  FILES["experiments/beta/lakefile.toml"] + 'globs = ["Beta", "Beta.+"]\n'},
                 "Beta.Loose: imports Alpha.Core", package="beta/package")
    r = build(tmp, loose)
    _, out, problems = collect("deps", str(r))
    if problems:
        fail(f"positive control: a module no root imports and no glob selects is read: "
             f"{problems}")
    print("accepted: a module no root imports and no glob selects is not read")
    deps_control("unknown lean_lib key",
                 {"experiments/alpha/lakefile.toml": FILES["experiments/alpha/lakefile.toml"]
                  + 'moreLeanArgs = ["-DmaxHeartbeats=0"]\n'},
                 "[[lean_lib]] with keys", package="alpha/package")
    # Each library's globs are judged against its own name: a second library of the package
    # may glob its own modules, not the first library's.
    r = build(tmp, {"experiments/alpha/lakefile.toml": FILES["experiments/alpha/lakefile.toml"]
                    + 'globs = ["Alpha.+"]\n\n[[lean_lib]]\nname = "Extra"\nglobs = ["Extra.*"]\n',
                    "experiments/alpha/Extra.lean": "def extra := 1\n"})
    _, out, problems = collect("deps", str(r))
    pkg = {p["node"]: p for p in json.loads(out)["packages"]}["alpha/package"]
    if problems or not pkg["complete"]:
        fail(f"positive control: two libraries, each with its own globs: problems {problems}")
    print("accepted: two libraries, each with globs of its own modules")
    deps_control("a library with the globs of another library of the package",
                 {"experiments/alpha/lakefile.toml": FILES["experiments/alpha/lakefile.toml"]
                  + '\n[[lean_lib]]\nname = "Extra"\nglobs = ["Alpha.+"]\n',
                  "experiments/alpha/Extra.lean": "def extra := 1\n"},
                 "[[lean_lib]] Extra with globs", package="alpha/package")
    for what, value in (("globs that is a string", '"Alpha.+"'),
                        ("a glob that is a number", '["Alpha", 1]'),
                        ("a glob that is a table", '["Alpha", {x = 1}]')):
        deps_control(what, {"experiments/alpha/lakefile.toml":
                            FILES["experiments/alpha/lakefile.toml"] + f"globs = {value}\n"},
                     "[[lean_lib]] Alpha with globs", package="alpha/package")
    deps_control("a glob outside the library",
                 {"experiments/alpha/lakefile.toml": FILES["experiments/alpha/lakefile.toml"]
                  + 'globs = ["Alpha", "Beta.+"]\n'},
                 "[[lean_lib]] Alpha with globs", package="alpha/package")
    deps_control("lakefile.lean", {"experiments/alpha/lakefile.lean": "import Lake\n"},
                 "lakefile.lean is not read")
    deps_control("missing Cargo.lock", {"crates/gamma/Cargo.lock": None},
                 "crates/gamma/Cargo.lock: stale")

    # Negative controls on the evidence.
    repo = build(tmp)

    def evidence_control(name, ev, text, unit="alpha/core", dest="shared-math", check=None):
        req, problems = request(repo, ev, unit, dest)
        if text is not None:
            expect_problem(name, problems, text)
        if check is not None:
            message = check(claims(req), req)
            if message:
                fail(f"control {name}: {message}")
            elif text is None:
                print(f"caught: {name}")

    evidence_control(
        "CI evidence from another commit", evidence(tmp, repo, sha="0" * 40),
        "the CI evidence is from 000000000000",
        check=lambda c, r: None if run_assess(r)["outcome"] == "invalid"
        else "the evidence still binds to the revision")
    evidence_control(
        "failed check", evidence(tmp, repo, outcome="failure"), None,
        check=lambda c, _: None if c.get("common.reproducible", {}).get("status") == "refuted"
        else f"common.reproducible is {c.get('common.reproducible')}")
    evidence_control(
        "axiom outside the allowed set",
        evidence(tmp, repo, axioms="'Alpha.t' depends on axioms: [propext, sorryAx]\n"), None,
        check=lambda c, _: None if c.get("common.semantic-assurance", {}).get("status") == "unknown"
        else f"common.semantic-assurance is {c.get('common.semantic-assurance')}")
    evidence_control(
        "theorem that trusts Lean.ofReduceBool",
        evidence(tmp, repo, axioms="'Alpha.t' depends on axioms: [propext, Lean.ofReduceBool]\n"),
        None,
        check=lambda c, _: None if c.get("common.semantic-assurance", {}).get("status") == "unknown"
        else f"common.semantic-assurance is {c.get('common.semantic-assurance')}")
    # A manifest may record the axioms of a proven claim only in the text of its evidence (for
    # example "trusts the Lean.ofReduceBool axiom").
    # Such a claim is not proven here, as an axiom report with that axiom is not; the same
    # claims with evidence that names no axiom stay proven.
    def proven_claims(shared_evidence, rust_evidence):
        return [{"claim": "t", "target": "shared", "status": "proven", "scope": "1 = 1",
                 "evidence": shared_evidence},
                {"claim": "t_rust", "target": "rust", "status": "proven", "scope": "1 = 1",
                 "evidence": rust_evidence}]

    def model_statuses(want):
        def check(c, _):
            got = (c.get("common.semantic-assurance", {}).get("status"),
                   c.get("model.conformance", {}).get("status"))
            return None if got == want else \
                f"common.semantic-assurance and model.conformance are {got}, not {want}"
        return check

    evidence_control(
        "manifest claims that trust Lean.ofReduceBool",
        evidence(tmp, repo, claims=proven_claims(
            "Alpha.t (bv_decide; trusts the Lean.ofReduceBool axiom)",
            "Alpha.t_rust (trusts the Lean.ofReduceBool axiom through Alpha.t)")), None,
        unit="alpha/package", dest="model-kernel",
        check=model_statuses(("unknown", "unknown")))
    evidence_control(
        "a shared manifest claim that trusts Lean.ofReduceBool",
        evidence(tmp, repo, claims=proven_claims(
            "Alpha.t (bv_decide; trusts the Lean.ofReduceBool axiom)", "Alpha.t_rust")), None,
        unit="alpha/package", dest="model-kernel",
        check=model_statuses(("unknown", "proven")))
    evidence_control(
        "a manifest claim that names sorryAx",
        evidence(tmp, repo, claims=proven_claims("Alpha.t", "Alpha.t_rust (sorryAx)")), None,
        unit="alpha/package", dest="model-kernel",
        check=model_statuses(("proven", "unknown")))
    allowed = evidence(tmp, repo, claims=proven_claims("Alpha.t", "Alpha.t_rust"))
    req, problems = request(repo, allowed, "alpha/package", "model-kernel")
    if problems:
        fail(f"positive evidence: manifest claims on the allowed axioms: problems {problems}")
    message = model_statuses(("proven", "proven"))(claims(req), req)
    if message:
        fail(f"positive evidence: manifest claims on the allowed axioms: {message}")
    # A proven claim whose evidence is absent or blank names nothing its axioms could be
    # checked against, so it is not proven here. A claim without a target weakens every result
    # it could belong to (the shared one, and the rust and wesl one when there is one), but
    # never creates one.
    no_evidence, blank_evidence = proven_claims("Alpha.t", "Alpha.t_rust"), \
        proven_claims("   ", "Alpha.t_rust")
    del no_evidence[0]["evidence"]
    untargeted = {"claim": "u", "status": "unknown", "scope": "1 = 1"}
    for name, manifest_claims, want in (
            ("a proven manifest claim without evidence", no_evidence, ("unknown", "proven")),
            ("a proven manifest claim with blank evidence", blank_evidence,
             ("unknown", "proven")),
            ("a manifest claim without a target",
             proven_claims("Alpha.t", "Alpha.t_rust") + [untargeted], ("unknown", "unknown")),
            ("a manifest claim without a target, and no rust or wesl claim",
             proven_claims("Alpha.t", "Alpha.t_rust")[:1] + [untargeted], ("unknown", None))):
        evidence_control(name, evidence(tmp, repo, claims=manifest_claims), None,
                         unit="alpha/package", dest="model-kernel", check=model_statuses(want))
    # Without Axioms.lean and without a shared claim there is no shared result, and a claim
    # without a target does not create one: it is the rust claim with its target dropped.
    r = build(tmp, {"experiments/alpha/Axioms.lean": None})
    for name, target in (("a rust claim without Axioms.lean", {"target": "rust"}),
                         ("a manifest claim without a target, and no shared result", {})):
        claim = {"claim": "t_rust", "status": "proven", "scope": "1 = 1",
                 "evidence": "Alpha.t_rust", **target}
        req, _ = request(r, evidence(tmp, r, claims=[claim]), "alpha/package", "evidentc-core")
        got = claims(req).get("common.semantic-assurance")
        if got is not None:
            fail(f"control {name}: common.semantic-assurance is {got['status']}, not absent")
        elif not target:
            print(f"caught: {name}")
    # A refuted claim stays refuted without its target: each result it could belong to is what
    # it is with the claim's target shared or rust, refuted where that result exists.
    refuted_claim = {"claim": "c", "status": "refuted", "scope": "1 = 1", "evidence": "Alpha.t"}

    def refuted_request(target):
        cl = [{**refuted_claim, **target}]
        req, _ = request(r, evidence(tmp, r, claims=cl), "alpha/package", "model-kernel")
        return req, claims(req)

    want = (refuted_request({"target": "shared"})[1].get("common.semantic-assurance", {})
            .get("status"),
            refuted_request({"target": "rust"})[1].get("model.conformance", {}).get("status"))
    req, c = refuted_request({})
    message = model_statuses(want)(c, req)
    if "refuted" not in want:
        message = f"no targeted claim gives a refuted result: {want}"
    if message:
        fail(f"control a refuted claim without a target: {message}")
    else:
        print("caught: a refuted claim without a target")
    repo = build(tmp)

    evidence_control(
        "missing axiom reports", evidence(tmp, repo, axioms="nothing\n"),
        "axioms.txt has 0 reports for 1",
        check=lambda c, _: None if "common.semantic-assurance" not in c
        else "a semantic-assurance claim without axiom reports")
    def no_axioms_txt(ev):
        (ev / "placement-evidence-alpha" / "axioms.txt").unlink()
        return ev

    evidence_control(
        "no axioms.txt", no_axioms_txt(evidence(tmp, repo)),
        "no axioms.txt in placement-evidence-alpha",
        check=lambda c, _: None if "common.semantic-assurance" not in c
        else "a semantic-assurance claim without an axiom report")
    # A package unit reads its shared claims from its manifest as well, but a proven shared
    # claim is no axiom report: without a readable report its semantic assurance stays
    # unknown, as for a unit with modules, and never stronger than with a report that names
    # sorryAx. Each case keeps the default manifest, with one proven shared claim; each
    # evidence is built when its case runs, since evidence() replaces the previous one.
    package_assurance = (
        ("package unit with axioms.txt missing", lambda: no_axioms_txt(evidence(tmp, repo)),
         "no axioms.txt in placement-evidence-alpha", None),
        ("package unit with axioms.txt malformed",
         lambda: evidence(tmp, repo, axioms="nothing\n"),
         "axioms.txt has 0 reports for 1", None),
        ("package unit with an axiom report naming sorryAx",
         lambda: evidence(tmp, repo,
                          axioms="'Alpha.t' depends on axioms: [propext, sorryAx]\n"),
         None, "unknown"),
        ("package unit with an axiom report on the allowed axioms",
         lambda: evidence(tmp, repo), None, "proven"))
    for name, ev, text, want in package_assurance:
        req, problems = request(repo, ev(), "alpha/package", "model-kernel")
        got = claims(req).get("common.semantic-assurance", {}).get("status")
        messages = []
        if text is not None and not has_problem(problems, text):
            messages.append(f"no problem containing {text!r}; got {problems}")
        if text is None and problems:
            messages.append(f"problems {problems}")
        if got != want:
            messages.append(f"common.semantic-assurance is {got}, not {want or 'absent'}")
        if messages:
            fail(f"control {name}: " + "; ".join(messages))
        else:
            print(f"{'read' if want == 'proven' else 'caught'}: {name}")
    evidence_control(
        "missing manifest", evidence(tmp, repo, manifest=False),
        "manifest out/manifest.json is missing", unit="alpha/package", dest="model-kernel",
        check=lambda c, _: None if "model.conformance" not in c and "model.claim-scope" not in c
        else "model claims without a manifest")
    # A package unit whose manifest is missing or unreadable has lost the claims that could
    # weaken its semantic assurance: the criterion stays unknown, never stronger than with
    # the manifest. The first case is the same evidence with its manifest present.
    tested_shared = [{"claim": "t", "target": "shared", "status": "tested", "scope": "1 = 1"}]

    def semantic_assurance(want):
        def check(c, _):
            got = c.get("common.semantic-assurance", {}).get("status")
            return None if got == want else \
                f"common.semantic-assurance is {got or 'absent'}, not {want or 'absent'}"
        return check

    def manifest_text(text):
        def edit(ev):
            (ev / "placement-evidence-alpha" / "out" / "manifest.json").write_text(text)
            return ev
        return edit

    evidence_control(
        "package unit with a manifest whose shared claim is tested",
        evidence(tmp, repo, claims=tested_shared), None,
        unit="alpha/package", dest="model-kernel", check=semantic_assurance("tested"))
    evidence_control(
        "package unit with out/manifest.json missing",
        evidence(tmp, repo, manifest=False), "manifest out/manifest.json is missing",
        unit="alpha/package", dest="model-kernel", check=semantic_assurance(None))
    for name, text in (("malformed (claims not a list)", "{\"claims\": 1}"),
                       ("not JSON", "{\"claims\": [")):
        evidence_control(
            f"package unit with out/manifest.json {name}",
            manifest_text(text)(evidence(tmp, repo, claims=tested_shared)),
            "manifest out/manifest.json is missing", unit="alpha/package", dest="model-kernel",
            check=semantic_assurance(None))
    # Malformed evidence is a problem that names its file and its cause, never a traceback,
    # and it drops what the file would have said, as a missing one does: a manifest with a
    # claim that is not an object, a manifest that is not UTF-8, an axiom report that is not
    # UTF-8. Each evidence is built when its case runs, since evidence() replaces the previous.
    def evidence_bytes(rel, data, **kwargs):
        def make():
            ev = evidence(tmp, repo, **kwargs)
            (ev / "placement-evidence-alpha" / rel).write_bytes(data)
            return ev
        return make

    # An envelope that is not UTF-8 is read as a missing one, which leaves the shared tested
    # claim of out/manifest.json at tested; every other case drops the result.
    for name, make, unit, dest, text, *status in (
            ("a manifest claim that is not an object",
             evidence_bytes("out/manifest.json",
                            json.dumps({"claims": tested_shared + [1]}).encode()),
             "alpha/package", "model-kernel",
             "manifest out/manifest.json has a claim that is not an object"),
            ("a manifest that is not UTF-8",
             evidence_bytes("out/manifest.json", b"{\"claims\": [\"\xff\"]}",
                            claims=tested_shared),
             "alpha/package", "model-kernel", "manifest out/manifest.json is not UTF-8 text"),
            ("an axiom report that is not UTF-8",
             evidence_bytes("axioms.txt", b"'Alpha.t' depends on axioms: [propext]\n\xff\n",
                            manifest=False),
             "alpha/core", "shared-math", "axioms.txt in placement-evidence-alpha is not UTF-8"),
            ("an envelope that is not UTF-8",
             evidence_bytes("envelope.json", b"{\"experiment\": \"\xff\"}",
                            claims=tested_shared),
             "alpha/package", "model-kernel", "envelope.json is not UTF-8 text", "tested"),
            ("a malformed manifest of a check that did not succeed",
             evidence_bytes("out/manifest.json", json.dumps({"claims": [1]}).encode(),
                            outcome="failure"),
             "alpha/package", "model-kernel",
             "manifest out/manifest.json has a claim that is not an object")):
        code, out, err = collect_raw("evidence", str(repo), str(make()), unit, dest,
                                     "--assess", assess)
        problems = [line[len("problem: "):] for line in err.splitlines()
                    if line.startswith("problem: ")]
        if code != 0:
            fail(f"control {name}: exit {code}: {err.strip().splitlines()[-1:]}")
        elif not has_problem(problems, text):
            fail(f"control {name}: no problem containing {text!r}; got {problems}")
        elif (claims(json.loads(out)).get("common.semantic-assurance", {}).get("status")
              != (status[0] if status else None)):
            fail(f"control {name}: common.semantic-assurance is "
                 f"{claims(json.loads(out)).get('common.semantic-assurance')}, not "
                 f"{status[0] if status else 'absent'}")
        else:
            print(f"caught: {name}")

    # Only an envelope binds an artifact to a commit. Without one, what is read from the artifact
    # is bound to no commit, never to the revision being assessed; and the missing envelope is
    # a problem whether or not the unit has a check.sh.
    def no_envelope():
        ev = evidence(tmp, repo, claims=tested_shared)
        (ev / "placement-evidence-alpha" / "envelope.json").unlink()
        return ev

    rev = head(repo)
    name = "an artifact without an envelope, bound to no commit"
    code, out, err = collect_raw("evidence", str(repo), str(no_envelope()), "alpha/package",
                                 "model-kernel", "--assess", assess)
    read = json.loads(out)["evidence"] if code == 0 else []
    bound = [e["claim"] for e in read
             if e["revision"]["commit"] == rev or f"at {rev[:12]}" in e["source"]]
    unsaid = [e["claim"] for e in read
              if e["source"].startswith("CI:") and "at an unknown commit" not in e["source"]]
    if code != 0:
        fail(f"control {name}: exit {code}: {err.strip().splitlines()[-1:]}")
    elif bound:
        fail(f"control {name}: {bound} bound to the assessed revision {rev[:12]}")
    elif unsaid or "common.semantic-assurance" not in [e["claim"] for e in read]:
        fail(f"control {name}: {unsaid or 'no semantic-assurance result'} do not say the "
             "commit is unknown")
    else:
        print(f"caught: {name}")
    name = "an artifact without an envelope, for a unit without a check.sh"
    check = repo / "experiments" / "alpha" / "check.sh"
    saved = check.read_bytes()
    check.unlink()
    try:
        code, out, err = collect_raw("evidence", str(repo), str(no_envelope()), "alpha/package",
                                     "model-kernel", "--assess", assess)
    finally:
        check.write_bytes(saved)
    problems = [line[len("problem: "):] for line in err.splitlines()
                if line.startswith("problem: ")]
    if code != 0:
        fail(f"control {name}: exit {code}: {err.strip().splitlines()[-1:]}")
    else:
        expect_problem(name, problems, "no envelope.json in placement-evidence-alpha")

    # Axiom reports are read by the theorem each one names, not by its position: alpha/core
    # names Alpha.t only, so a report of Alpha.u in Alpha.t's place must not prove it. A name
    # reported twice, or a theorem with no report, is a problem and proves nothing.
    two = {"experiments/alpha/Axioms.lean": "import Alpha\n#print axioms Alpha.t\n"
                                            "#print axioms Alpha.u\n"}
    clean_t, sorry_t = ("'Alpha.t' depends on axioms: [propext]\n",
                        "'Alpha.t' depends on axioms: [propext, sorryAx]\n")
    clean_u = "'Alpha.u' depends on axioms: [propext]\n"
    for name, edits, axioms, text, want in (
            ("two swapped axiom reports", two, clean_u + sorry_t, None, "unknown"),
            ("an axiom report of one name twice",
             {"experiments/alpha/Axioms.lean": two["experiments/alpha/Axioms.lean"]
              + "#print axioms Alpha.u\n"}, clean_u + sorry_t + sorry_t,
             "axioms.txt reports other theorems than Axioms.lean", None),
            ("a theorem without an axiom report", two, clean_u, "axioms.txt has 1 reports for 2",
             None)):
        r = build(tmp, edits)
        req, problems = request(r, evidence(tmp, r, axioms=axioms, manifest=False),
                                "alpha/core", "shared-math")
        got = claims(req).get("common.semantic-assurance", {}).get("status")
        if text is not None and not has_problem(problems, text):
            fail(f"control {name}: no problem containing {text!r}; got {problems}")
        elif got != want:
            fail(f"control {name}: common.semantic-assurance is {got}, not {want}")
        else:
            print(f"caught: {name}")
    r = build(tmp, two)
    req, problems = request(r, evidence(tmp, r, axioms=clean_u + clean_t, manifest=False),
                            "alpha/core", "shared-math")
    got = claims(req).get("common.semantic-assurance", {}).get("status")
    if problems or got != "proven":
        fail(f"positive evidence: axiom reports in another order than Axioms.lean: "
             f"common.semantic-assurance is {got}, problems {problems}")

    # No theorem is no evidence: neither an Axioms.lean that prints nothing, nor a module
    # unit that lists no theorem, proves anything.
    for name, edits, unit, dest, axioms in (
            ("Axioms.lean without theorems", {"experiments/alpha/Axioms.lean": "import Alpha\n"},
             "alpha/package", "model-kernel", ""),
            ("module unit without theorems", only_units(
                {"unit": "alpha/core", "experiment": "alpha", "modules": ["Alpha.Core"],
                 "theorems": [], "destinations": ["shared-math"], "scope": "nothing"}),
             "alpha/core", "shared-math", None)):
        r = build(tmp, edits)
        req, _ = request(r, evidence(tmp, r, axioms=axioms, manifest=False), unit, dest)
        if "common.semantic-assurance" in claims(req):
            fail(f"control {name}: common.semantic-assurance is "
                 f"{claims(req)['common.semantic-assurance']}")
        else:
            print(f"caught: {name}")
    # A unit that declares no manifest (manifests: []) has none to lose: its axiom report alone
    # still decides its semantic assurance.
    r = build(tmp, only_units(
        {"unit": "alpha/package", "experiment": "alpha", "manifests": [],
         "destinations": ["evidentc-core", "model-kernel"], "scope": "the package"}))
    req, problems = request(r, evidence(tmp, r, manifest=False), "alpha/package", "model-kernel")
    got = claims(req).get("common.semantic-assurance", {}).get("status")
    if got != "proven" or any("manifest" in p for p in problems):
        fail(f"positive: a unit with manifests: [] gives {got}, problems {problems}")
    else:
        print("read: a unit with manifests: [] on its axiom report")
    repo = build(tmp)

    # Approvals.
    def approval(association, commit_id=None):
        block = "\n".join(f"{k}: {v}" for k, v in (
            ("result", "alpha/core"), ("revision", head(repo)), ("destination", "shared-math"),
            ("policy-version", "0"), ("policy-digest", "x"), ("evidence-snapshot", "s"),
            ("decision", "approve")))
        item = {"body": f"```placement-approval\n{block}\n```",
                "author_association": association, "user": {"login": "someone"},
                "html_url": "https://example.invalid/review/1"}
        if commit_id:
            item["commit_id"] = commit_id
        path = Path(tmp) / "approvals.json"
        path.write_text(json.dumps([item]))
        return str(path)

    ev = evidence(tmp, repo)
    req, problems = request(repo, ev, "alpha/core", "shared-math",
                            "--approvals", approval("OWNER", head(repo)), "--authorized", "someone")
    if problems or len(req.get("approvals", [])) != 1 or req["authorizedActors"] != ["someone"]:
        fail(f"positive approval: {req.get('approvals')}, problems {problems}")
    req, problems = request(repo, ev, "alpha/core", "shared-math",
                            "--approvals", approval("CONTRIBUTOR"))
    expect_problem("approval by an outside author", problems, "is not an owner, member")
    if req.get("approvals"):
        fail("control approval by an outside author: the approval was kept")
    req, problems = request(repo, ev, "alpha/core", "shared-math",
                            "--approvals", approval("OWNER", "3" * 40))
    expect_problem("review on another commit", problems, "the review is on 333333333333")

    # Failures of the collection itself.
    def failure(name, *args):
        code, _, _ = collect(*args, check=False)
        if code != 2:
            fail(f"control {name}: exit {code}, not 2")
        else:
            print(f"caught: {name}")

    failure("not a git repository", "deps", tmp)
    failure("no assess command", "evidence", str(repo), str(Path(tmp) / "evidence"),
            "alpha/core", "shared-math", "--assess", str(Path(tmp) / "missing" / "assess"))
    failure("unknown unit", "graph", str(repo), "alpha/none", "shared-math", "--assess", assess)
    # A unit moved to an external research repository (its experiment gone) is read when its
    # provenance is well formed, and each way it can be malformed stops the collector.
    def moved_unit(destinations=("retain",), drop=(), **provenance):
        external = {"repository": "owner/research", "commit": "4" * 40,
                    "path": "results/gone", "last-revision": "5" * 40, **provenance}
        return {"unit": "gone/package", "experiment": "gone", "destinations": list(destinations),
                "scope": "a result moved out",
                "external": {k: v for k, v in external.items() if k not in drop}}

    MOVED_CONTROLS = (
        ("a short commit SHA", {"commit": "4" * 12},
         "external commit '444444444444' is not a full commit SHA"),
        ("a short last revision", {"last-revision": "5" * 7},
         "external last-revision '5555555' is not a full commit SHA"),
        ("an uppercase commit SHA", {"commit": "A" * 40}, "external commit 'AAAA"),
        ("a commit SHA with a final newline", {"commit": "4" * 40 + "\n"},
         "external commit '" + "4" * 40 + "\\n' is not a full commit SHA"),
        ("no path", {"drop": ("path",)}, "external must have exactly the keys"),
        ("no last revision", {"drop": ("last-revision",)}, "external must have exactly the keys"),
        ("an unknown provenance field", {"branch": "main"}, "external must have exactly the keys"),
        ("another destination at a commit other than its last revision",
         {"destinations": ("model-kernel",), "path": "experiments/gone"},
         "a unit with a destination other than retain is archived in this repository"),
        ("another destination at a path other than its experiment",
         {"destinations": ("model-kernel",), "commit": "5" * 40},
         "a unit with a destination other than retain is archived in this repository"),
        ("retain and another destination at an external path",
         {"destinations": ("retain", "model-kernel")},
         "a unit with a destination other than retain is archived in this repository"),
        ("a path that leaves its repository", {"path": "results/../../x"},
         "external path 'results/../../x' is not a relative path"),
        ("an absolute path", {"path": "/results/gone"},
         "external path '/results/gone' is not a relative path"),
        ("a repository that is a URL", {"repository": "https://example.invalid/owner/research"},
         "external repository 'https://example.invalid/owner/research' is not <owner>/<name>"))
    ok = build(tmp, unit_files([moved_unit()]))
    code, _, err = collect_raw("graph", str(ok), "alpha/package", "evidentc-core",
                               "--assess", assess)
    if code != 0:
        fail(f"a well-formed moved unit: exit {code}: {err.strip()}")
    else:
        print("read: a well-formed moved unit")
    # An experiment without a consumer archived in this repository: a unit of another
    # destination, at the revision where its check last passed, with its experiment's path.
    archived = build(tmp, unit_files([moved_unit(destinations=("model-kernel",),
                                                 commit="5" * 40, path="experiments/gone")]))
    code, _, err = collect_raw("graph", str(archived), "alpha/package", "evidentc-core",
                               "--assess", assess)
    if code != 0:
        fail(f"a well-formed archived unit: exit {code}: {err.strip()}")
    else:
        print("read: a well-formed archived unit")
    # An archived module unit lists modules and theorems that its experiment, gone from this
    # repository, held: they are at its pinned commit, so reading them here is no problem.
    module_archived = build(tmp, unit_files([{
        **moved_unit(destinations=("evidentc-core",), commit="5" * 40, path="experiments/gone"),
        "unit": "gone/kernel", "modules": ["Gone.Kernel"], "theorems": ["Gone.kernel_eval"]}]))
    code, _, err = collect_raw("graph", str(module_archived), "alpha/package", "evidentc-core",
                               "--assess", assess)
    stray = [line for line in err.splitlines() if "gone/kernel" in line]
    if code != 0 or stray:
        fail(f"an archived module unit: exit {code}, problems {stray}")
    else:
        print("read: an archived module unit, without reading its modules")
    # An archived unit whose destination has a closure criterion is assessed without a
    # closure: it has no package here, and the criterion stays unknown rather than met.
    core_archived = build(tmp, unit_files([moved_unit(destinations=("evidentc-core",),
                                                      commit="5" * 40,
                                                      path="experiments/gone")]))
    try:
        req, _ = request(core_archived, Path(tmp) / "no-evidence", "gone/package",
                         "evidentc-core")
    except RuntimeError as e:
        fail(f"an archived unit of evidentc-core: {e}")
    else:
        result = run_assess(req)
        gap = [g for g in result.get("gaps", []) if g["criterion"] == "core.dependency-closure"]
        if "core.dependency-closure" in claims(req) or [g["reason"] for g in gap] != ["unknown"]:
            fail("an archived unit of evidentc-core: its closure must stay unknown, "
                 f"gaps {result.get('gaps')}, evidence {sorted(claims(req))}")
        else:
            print("caught: an archived unit of evidentc-core keeps its closure unknown")

    # A unit's owner: the forms of the policy are read, and each other owner stops the
    # collector, for that reason.
    core = json.loads(FILES["governance/units/alpha/core.json"])
    package = json.loads(FILES["governance/units/alpha/package.json"])
    suite = {"tests/conformance/check.sh": "#!/usr/bin/env bash\ntrue\n"}
    for name, edits in (
            ("the unit's own experiment, named", unit_files([{**core, "owner": "experiments/alpha"}])),
            ("a test suite", {**suite, **unit_files([{**package, "owner": "tests/conformance"}])})):
        code, _, err = collect_raw("graph", str(build(tmp, edits)), "alpha/package",
                                   "evidentc-core", "--assess", assess)
        if code != 0:
            fail(f"owner {name}: exit {code}: {err.strip()}")
        else:
            print(f"read: owner {name}")
    other_module = {"Evidentc/Other.lean": "def other := 1\n"}
    OWNER_CONTROLS = (
        ("another experiment", unit_files([{**core, "owner": "experiments/beta"}]),
         "alpha/core: the owner experiments/beta is not the unit's experiment experiments/alpha"),
        ("an unknown form", unit_files([{**core, "owner": "somewhere"}]),
         "alpha/core: the owner 'somewhere' is not a module of Evident or Evidentc"),
        ("a module with no file", unit_files([{**core, "owner": "Evidentc.Nope"}]),
         "alpha/core: the owner Evidentc.Nope is not a module or module directory of Evidentc"),
        ("a module that does not hold the unit's modules",
         {**other_module, **unit_files([{**core, "owner": "Evidentc.Other"}])},
         "alpha/core: the modules ['Alpha.Core'] are not under the owner Evidentc.Other"),
        ("a module that only shares its first characters with the unit's module",
         {**other_module, **unit_files([{**core, "modules": ["Evidentc.OtherX"],
                                          "owner": "Evidentc.Other"}])},
         "alpha/core: the modules ['Evidentc.OtherX'] are not under the owner Evidentc.Other"),
        ("a module, for a unit without modules",
         {**other_module, **unit_files([{**package, "owner": "Evidentc.Other"}])},
         "alpha/package: the owner Evidentc.Other is a module, but the unit has no modules"),
        ("a test suite without a check.sh", unit_files([{**package, "owner": "tests/none"}]),
         "alpha/package: the owner tests/none is not a test suite with a check.sh"),
        ("archive, for a unit that is not external", unit_files([{**package, "owner": "archive"}]),
         "alpha/package: the owner archive goes with external"),
        ("not text", unit_files([{**package, "owner": 3}]), "alpha/package: owner is not text"),
        ("missing: a unit with neither an experiment nor an owner",
         unit_files([{k: v for k, v in package.items() if k != "experiment"}]),
         "governance/units/alpha/package.json: unit 'alpha/package' has no experiment"),
        ("an experiment, for a unit without an experiment",
         unit_files([{**{k: v for k, v in package.items() if k != "experiment"},
                      "owner": "experiments/alpha"}]),
         "governance/units/alpha/package.json: unit 'alpha/package' has no experiment"),
        ("a module, for a unit without an experiment, with no library suite",
         {**other_module, **unit_files([{**{k: v for k, v in core.items() if k != "experiment"},
                                          "modules": ["Evidentc.Other"], "owner": "Evidentc.Other"}])},
         "alpha/core: the owner Evidentc.Other has no experiment, and tests/library has no "
         "check.sh"),
        ("a test suite without a check.sh, for a unit without an experiment",
         unit_files([{**{k: v for k, v in package.items() if k != "experiment"},
                      "owner": "tests/none"}]),
         "alpha/package: the owner tests/none is not a test suite with a check.sh"))

    # A unit placed in a test suite has no experiment, and is read with the CI evidence of its
    # suite: the artifact placement-evidence-tests-<suite>, whose envelope names the suite.
    # The pull request that places it moves the experiment's package to the suite, and keeps
    # the other units.
    placed = {**{path: None for path in FILES if path.startswith("experiments/alpha/")},
              **{"tests/conformance/" + path[len("experiments/alpha/"):]:
                 text.replace('"../beta"', '"../../experiments/beta"')
                 for path, text in FILES.items() if path.startswith("experiments/alpha/")},
              **only_units(json.loads(FILES["governance/units/beta/package.json"]),
                           {**{k: v for k, v in package.items() if k != "experiment"},
                            "owner": "tests/conformance"})}
    repo = build(tmp, placed)

    def suite_evidence(name, **envelope):
        """The evidence directory `name`: the artifact of the suite, in the form of an
        experiment's, with `envelope` over its envelope; no artifact when `envelope` is empty."""
        where = Path(tmp) / name
        if where.exists():
            shutil.rmtree(where)
        if envelope:
            d = where / "placement-evidence-tests-conformance"
            (d / "out").mkdir(parents=True)
            (d / "envelope.json").write_text(json.dumps(
                {"suite": "conformance", "outcome": "success", "sha": head(repo), **envelope}))
            (d / "axioms.txt").write_text("'Alpha.t' depends on axioms: [propext]\n")
            (d / "out" / "manifest.json").write_text(json.dumps({"claims": [
                {"claim": "t", "target": "shared", "status": "proven", "scope": "1 = 1"}]}))
        else:
            where.mkdir(parents=True)
        return where

    req, problems = request(repo, suite_evidence("suite-ok", outcome="success"), "alpha/package",
                            "evidentc-core")
    reproducible = claims(req).get("common.reproducible")
    if problems or not reproducible or reproducible["status"] != "tested" \
            or "CI: tests/conformance/check.sh success" not in reproducible["source"]:
        fail(f"a unit placed in a test suite: {problems} {reproducible}")
    else:
        print("read: a unit placed in a test suite, with the evidence of its suite")
    for name, where, text in (
            ("an envelope that names another suite", suite_evidence("suite-other", suite="other"),
             "placement-evidence-tests-conformance/envelope.json names the suite 'other'"),
            ("an envelope that names an experiment, not the suite",
             suite_evidence("suite-experiment", suite=None, experiment="conformance"),
             "placement-evidence-tests-conformance/envelope.json names the suite None"),
            ("no evidence of the suite", suite_evidence("suite-none"),
             "tests/conformance: no envelope.json in placement-evidence-tests-conformance")):
        _, problems = request(repo, where, "alpha/package", "evidentc-core")
        expect_problem(f"a unit placed in a test suite, with {name}", problems, text)

    # Each way a unit can leave its layout stops the collector, for that reason.
    for name, edits, text in (
            ("a file that holds another unit",
             {"governance/units/alpha/core.json": None,
              "governance/units/alpha/other.json": FILES["governance/units/alpha/core.json"]},
             "governance/units/alpha/other.json: holds the unit 'alpha/core'"),
            ("a unit of another experiment",
             unit_files([{**core, "unit": "beta/core"}]),
             "governance/units/beta/core.json: holds the unit 'beta/core' of the experiment "
             "'alpha'"),
            ("a unit not in the format of the repository",
             {"governance/units/alpha/core.json": json.dumps(core, indent=2) + "\n"},
             "governance/units/alpha/core.json: not in the format of the repository"),
            ("a unit with a key given twice",
             {"governance/units/alpha/core.json":
              FILES["governance/units/alpha/core.json"].replace(
                  '\n "experiment"', '\n "scope": "other",\n "experiment"', 1)},
             "governance/units/alpha/core.json: not in the format of the repository"),
            ("a unit that is not JSON",
             {"governance/units/alpha/core.json": "{\n"},
             "governance/units/alpha/core.json: Expecting"),
            ("a unit that is not an object",
             {"governance/units/alpha/core.json": "[]\n"},
             "governance/units/alpha/core.json: not a JSON object"),
            ("a file of another kind among the units",
             {"governance/units/alpha/notes.txt": "notes\n"},
             "governance/units/alpha/notes.txt: not a file <name>.json"),
            ("a file directly under governance/units",
             {"governance/units/README.md": "notes\n"},
             "governance/units/README.md: not a directory of the units of a group"),
            ("a directory inside the units of an experiment",
             {"governance/units/alpha/more/x.json": "{}\n"},
             "governance/units/alpha/more: not a file <name>.json"),
            ("a governance/units.json beside governance/units/",
             {"governance/units.json": json.dumps({"schema": "takakazu.placement.units/1",
                                                   "units": [core]})},
             "governance/units.json: the units are kept one per file"),
            *((f"a moved unit with {name}", unit_files([moved_unit(**change)]),
               f"governance/units/gone/package.json: unit gone/package: {text}")
              for name, change, text in MOVED_CONTROLS),
            ("a moved unit with another owner",
             unit_files([{**moved_unit(), "owner": "experiments/gone"}]),
             "governance/units/gone/package.json: unit gone/package: the owner archive goes "
             "with external"),
            *((f"an owner that is {name}", edits, text) for name, edits, text in OWNER_CONTROLS)):
        bad = build(tmp, edits)
        code, _, err = collect_raw("graph", str(bad), "alpha/package", "evidentc-core",
                                   "--assess", assess)
        if code != 2 or text not in err:
            fail(f"control {name}: exit {code}, not 2 with {text!r}: {err.strip()}")
        else:
            print(f"caught: {name}")

    # The report: gaps do not fail it.
    repo = build(tmp)
    code, _, _ = collect("report", str(repo), str(Path(tmp) / "no-evidence"),
                         str(Path(tmp) / "report"), "--assess", assess, check=False)
    report = json.loads((Path(tmp) / "report" / "report.json").read_text()) if code == 0 else {}
    if code != 0 or not report.get("assessments") \
            or all(a["outcome"] == "eligible" for a in report["assessments"]):
        fail(f"report: exit {code}; it must succeed and record the gaps")
    else:
        print("caught: a report with gaps exits 0")

if failures:
    print(f"{len(failures)} failures", file=sys.stderr)
    sys.exit(1)
print("OK: the collector")
