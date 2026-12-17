#!/usr/bin/env python3
"""Collect the dependencies and the evidence of results, and assess them against the policy.

Usage:
  placement-collect.py deps ROOT
  placement-collect.py graph ROOT UNIT DESTINATION
  placement-collect.py evidence ROOT EVIDENCE_DIR UNIT DESTINATION [APPROVAL OPTIONS]
  placement-collect.py report ROOT EVIDENCE_DIR OUT_DIR [--assess BIN] [APPROVAL OPTIONS]

APPROVAL OPTIONS: --approvals FILE --authorized LOGIN[,LOGIN...] [--snapshot PATH]

This script reads the repository at ROOT and the artifacts that CI saved, and writes facts
for the checker of the placement policy (governance/, `lake exe assess`, documented in
docs/placement-policy.md). It never decides a placement itself: every verdict comes from
`assess`. What it can get wrong is what it reads, so every reading that is incomplete or
out of date is reported as a problem, never as the absence of an edge or of a claim.

Subcommands:

  deps    Prints the dependency facts of the repository (schema
          takakazu.placement.dependency-facts/1): the Lake packages, their requires as
          declared in lakefile.toml and as locked in lake-manifest.json, the import edges of
          their Lean modules, the dependencies of the Cargo packages, and the edges that are
          not dependencies (evidence records and passthroughs of tested claims, and the CI
          cache of ci.json). Each edge has a kind.
  graph   Prints the dependency graph of one unit for one destination (schema
          takakazu.placement.dependency-graph/1), the input of `assess` for a closure rule.
  evidence
          Prints the assessment request of one unit for one destination (schema
          takakazu.placement.assessment-request/1), with the evidence the adapters below
          derive and only for the criteria that apply to the destination.
  report  Assesses every unit of governance/units/ for each of its destinations, and
          checks the dependency closure of every Lean package of an experiment for each
          destination with a closure rule. Writes OUT_DIR/report.json and OUT_DIR/report.md.
          Gaps are the expected outcome of a baseline: the exit code is 0 whatever the
          verdicts, and 2 only when the collection itself failed.

A unit is a result that can be placed: the Lake package of an experiment
(`<experiment>/package`) or a set of modules of one (`<experiment>/<name>`), kept in the file
governance/units/<experiment>/<name>.json with the destinations it is assessed for (one file
per unit, read in the order of the units' names; LAYOUT below). Those destinations are
proposals of where to assess it, written by whoever added the unit; only the assessment of
`assess` says whether a unit meets a destination, and only a maintainer decides one. A module
of a unit is read from the one package that holds it, among the experiment's package and the
packages that package requires directly by path (a result promoted into evidentc keeps its
experiment); a module that none of them holds, or more than one, is a problem. The dependency
graph of a set of modules starts from their imports, from the packages that hold them and from
the Lake requirements of the experiment's package, so its closure is never smaller than what
that package requires. A unit owned by a test suite `tests/<suite>` has no experiment: it is
read with the suite's package and the evidence of the suite's job (`evidence_artifact`). A unit
owned by a module of Evident or Evidentc without an experiment (a result moved into the
library) is read in that library's package (std/ or the root) and with the evidence of the
library suite tests/library: the outcome of its check.sh, and its axiom report axioms.txt,
read by the names it prints (LIBRARY_SUITE).

LAYOUT. The unit <experiment>/<name> is the file governance/units/<experiment>/<name>.json,
which holds that unit alone, its `unit` and `experiment` (when it has one) agreeing with the
path, written as
json.dumps(unit, indent=1, ensure_ascii=False) and a final newline. governance/units/ holds
nothing else: a directory per experiment, and in it the files of its units. A unit therefore
cannot be listed twice, and two changes that add different units touch different files. A
file of another name or format, anything else in governance/units/, and a
governance/units.json stop the collector.

EXTERNAL. A unit whose result has moved, with its evidence, out of experiments/ into an
external research repository keeps its file, its name and its other keys, and has the key
`external` (docs/placement-policy.md, Moved to an external research repository): an object
with exactly the keys of EXTERNAL_KEYS, `repository` as <owner>/<name>, `commit` and
`last-revision` each a full commit SHA (40 lowercase hexadecimal digits), and `path` a
relative path with no empty, `.` or `..` component. A unit whose destinations are other
than the one destination retain is an archived record of an experiment without a consumer
outside this repository (ARCHIVED below). Anything else stops the collector. Whether that
commit exists and holds the result at that path, and whether last-revision is a commit of
this repository, is not read here: the external repository is not in the repository, and
the pull request that moves the result shows it.
The unit is assessed as any other; its experiment is gone, so no evidence of it is read,
its dependency closure included: a destination with a closure criterion (CLOSURE_CRITERIA)
gets no evidence for that criterion, which stays unknown.

ARCHIVED. An experiment without a consumer outside this repository may be archived in this
repository itself (docs/placement-policy.md, Archived in this repository): its units keep
their destinations,
whatever they are, and gain `external` with `repository` this repository, `commit` and
`last-revision` the same commit of main at which its check last passed, and `path`
experiments/<experiment>. For a unit of any destination other than the one destination
retain, a `commit` other than its `last-revision`, or a `path` other than
experiments/<experiment>, stops the collector. That `repository` names this repository is
not read here (the collector does not know the name of the repository it reads); the pull
request that archives the experiment shows it.

What is read, and the trust boundary of each reading (docs/placement-policy.md, Trust
boundaries):

  revision    `git rev-parse HEAD` of ROOT. Any tracked or untracked change to an input file
              (Lean, lakefile.toml, lake-manifest.json, Cargo.toml, Cargo.lock,
              tested-claims.txt, ci.json, a file under governance/units/) is a problem: the
              facts would not describe the commit. A changed Lake input (a Lean module,
              lakefile.toml, lake-manifest.json) also makes the Lake package that holds it
              incomplete, the package with the longest directory that contains it, so that
              every closure through it is incomplete. The other inputs feed no closure.
  lakefile    Only the keys name, defaultTargets, require (name, path, git, rev), lean_lib
              (name, and globs naming only the library, its submodules or both) and lean_exe
              (name, root); any other key, or a lakefile.lean, is a problem, because it could
              add a dependency that this reading misses.
  manifest    lake-manifest.json must agree with lakefile.toml: its name, its direct
              (non-inherited) entries, the paths of its inherited path entries, and the git
              packages that the path packages it reaches require. A package whose manifest
              disagrees, or is missing while it requires something, is stale: it is left out
              of every graph, which `assess` then reports as incomplete.
              The git packages of a manifest are not read (they are not in the repository):
              the package that requires one is taken to reach every inherited git package of
              the manifest, and an inherited one every other. This can only add edges, so it
              can make a closure forbidden that is allowed, never the reverse.
  names       A closure rule allows nodes by name, so a name must stand for one package of
              the repository: two packages with one node name, or a git requirement or
              manifest git entry (direct or inherited) named like a package of the
              repository, is a problem, and the packages involved are incomplete, module
              units included. Two manifest entries with one name make the manifest stale.
  imports     The header of every Lean module reachable from a library or executable root
              of the package, or from a module a library's globs select (every file under
              the library's directory, for `L.+` or `L.*`): `prelude` and `import` lines, after comments. An import whose
              first component is not a module of the package, of a path package it
              requires, of a known git package (GIT_ROOTS) it requires, or of the toolchain,
              is a problem.
  cargo       [dependencies], [dev-dependencies] and [build-dependencies] (also under
              [target.*]) of each Cargo.toml, and its Cargo.lock, which must exist and hold
              every direct dependency. Cargo edges are facts only: no closure rule reads
              them.
  CI          For each experiment, the directory placement-evidence-<experiment>/ of the
              experiments workflow (in the artifact of its check job, which the
              placement-report job moves up): envelope.json (the outcome of its check.sh,
              and the commit it ran on), axioms.txt (the output of `lake env lean
              Axioms.lean` after a successful check) and the claims manifests under out/. Their content is trusted
              as written by the workflow at the commit it names; a different commit is a
              problem, and the evidence then does not bind to the revision. A theorem
              counts as proven only on ALLOWED_AXIOMS: in axioms.txt by its report, in a
              manifest (under out/ or in the repository) by the evidence text of a proven
              claim, which is read as unknown when it is absent, not text or blank, or when
              it mentions an axiom (AXIOM_MENTION).
  approvals   Reviews and comments saved from the GitHub API (a JSON list). An approval is a
              fenced block ```placement-approval``` in the body; its actor is the author's
              login only when GitHub says the author is an owner, a member or a collaborator,
              and a review must be on the commit it approves. Whether the actor may approve is
              decided by `assess` from --authorized. Not wired yet: on a pull request the
              workflow's GITHUB_SHA, and so the revision read here, is the merge commit, not
              the head that a review approves, so an approval bound to the head would never
              be current; wiring approvals has to assess at the head or bind to the merge.
"""

import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

FACTS_SCHEMA = "takakazu.placement.dependency-facts/1"
GRAPH_SCHEMA = "takakazu.placement.dependency-graph/1"
REQUEST_SCHEMA = "takakazu.placement.assessment-request/1"
UNITS_DIR = "governance/units"
REPORT_SCHEMA = "takakazu.placement.report/1"

# The first component of the modules of each git package, as Lake names the package in
# lake-manifest.json. An import of anything else that is not in the repository is a problem.
GIT_ROOTS = {
    "Mathlib": "mathlib", "Plausible": "plausible", "LeanSearchClient": "LeanSearchClient",
    "ImportGraph": "importGraph", "ProofWidgets": "proofwidgets", "Aesop": "aesop", "Qq": "Qq",
    "Batteries": "batteries", "Cli": "Cli",
}
# Shipped with the toolchain: no package, no edge.
TOOLCHAIN = {"Init", "Std", "Lean", "Lake"}

LAKE_KEYS = {"name", "defaultTargets", "require", "lean_lib", "lean_exe"}
REQUIRE_KEYS = {"name", "path", "git", "rev"}
LIB_KEYS = {"name", "globs"}
EXE_KEYS = {"name", "root"}
CARGO_KINDS = {"dependencies": "cargo-normal", "dev-dependencies": "cargo-dev",
               "build-dependencies": "cargo-build"}
INPUT_PATHSPECS = ["*.lean", "*lakefile.toml", "*lakefile.lean", "*lake-manifest.json",
                   "*Cargo.toml", "*Cargo.lock", "*tested-claims.txt", "*ci.json",
                   UNITS_DIR]

# The axioms a proof may use and still count as proven: Lean's three standard axioms.
# Lean.ofReduceBool, the axiom of native_decide and bv_decide, trusts the compiler, so a
# theorem that depends on it is not proven here, as the experiments' own checks treat it.
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# A claims manifest has no field for the axioms of a proven claim: the generators state them in
# the text of its evidence (`trusts the Lean.ofReduceBool axiom`). Only integer-prng checks that
# the phrase is there wherever a theorem depends on the axiom (check_claim_axioms.py); the
# generators of crc16, chip-word and swar-byte-eq write it today, but no check requires it, so a
# generator that dropped it would make its claims read as proven here. A proven claim whose
# evidence has the word axiom or names Lean.ofReduceBool, sorryAx or Lean.trustCompiler is read
# as unknown. This fails closed: a mention of an allowed axiom, or a sentence that denies one,
# also lowers the claim, and nothing raises one.
AXIOM_MENTION = re.compile(r"\baxioms?\b|ofReduceBool|sorryAx|trustCompiler", re.I)
# The order of claim statuses (Evident.Verification.Assurance.Status): proven is the top, refuted
# the bottom, tested and assumed are incomparable, unknown is below both.
STATUSES = ("proven", "tested", "assumed", "unknown", "refuted")
CLOSURE_CRITERIA = {"evidentc-core": "core.dependency-closure",
                    "evident-std-core": "std.dependency-closure",
                    "shared-math": "math.dependency-closure"}
APPROVAL_FIELDS = ("result", "revision", "destination", "policy-version", "policy-digest",
                   "evidence-snapshot", "decision")
TRUSTED_ASSOCIATIONS = {"OWNER", "MEMBER", "COLLABORATOR"}
HEX40 = re.compile(r"^[0-9a-f]{40}$")
# The provenance of a unit that has moved to an external research repository (EXTERNAL).
EXTERNAL_KEYS = ("repository", "commit", "path", "last-revision")
REPOSITORY = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*/[A-Za-z0-9._-]+")


class Failure(Exception):
    """The collection itself failed (not a gap in what it collected)."""


def status_le(a, b):
    """a is at most b in the order of statuses."""
    if a == b or a == "refuted" or b == "proven":
        return True
    return a == "unknown" and b != "refuted"


def manifest_status(claim):
    """The status of a manifest claim for the report: unknown when it is not a status, or when
    it is proven and its evidence is not text, is blank or mentions an axiom (AXIOM_MENTION)."""
    status = claim.get("status") if claim.get("status") in STATUSES else "unknown"
    evidence = claim.get("evidence")
    if status == "proven" and (not isinstance(evidence, str) or not evidence.strip()
                               or AXIOM_MENTION.search(evidence)):
        return "unknown"
    return status


def meet(a, b):
    if status_le(a, b):
        return a
    if status_le(b, a):
        return b
    return "unknown"


def git(root, *args):
    try:
        out = subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True,
                             text=True)
    except (OSError, subprocess.CalledProcessError) as e:
        raise Failure(f"git {' '.join(args)}: {getattr(e, 'stderr', '') or e}") from e
    return out.stdout


def strip_guillemets(name):
    return name[1:-1] if name.startswith("«") and name.endswith("»") else name


# Lean module headers

def lean_header_imports(text):
    """The modules that a Lean file imports: the `import` lines of its header, after an
    optional `prelude`, skipping comments. Reading stops at the first other token."""
    i, n, tokens = 0, len(text), []

    def skip(i):
        while i < n:
            if text[i].isspace():
                i += 1
            elif text.startswith("--", i):
                j = text.find("\n", i)
                i = n if j < 0 else j + 1
            elif text.startswith("/-", i):
                depth, i = 1, i + 2
                while i < n and depth:
                    if text.startswith("/-", i):
                        depth, i = depth + 1, i + 2
                    elif text.startswith("-/", i):
                        depth, i = depth - 1, i + 2
                    else:
                        i += 1
            else:
                return i
        return i

    while True:
        i = skip(i)
        if i >= n:
            break
        j = i
        while j < n and not text[j].isspace() and not text.startswith("--", j) \
                and not text.startswith("/-", j):
            j += 1
        tokens.append(text[i:j])
        i = j
        if len(tokens) > 1 and tokens[-2] == "import":
            continue
        if tokens[-1] == "import" or (len(tokens) == 1 and tokens[0] == "prelude"):
            continue
        tokens.pop()
        break
    return [tokens[k + 1] for k in range(len(tokens) - 1) if tokens[k] == "import"]


def module_path(pkg_dir, module):
    return pkg_dir / (module.replace(".", "/") + ".lean")


# The repository

class Repo:
    def __init__(self, root):
        self.root = Path(root).resolve()
        self.problems = []
        self.revision = git(self.root, "rev-parse", "HEAD").strip()
        dirty = git(self.root, "status", "--porcelain", "--untracked-files=all", "--",
                    *INPUT_PATHSPECS)
        changed = []
        for line in dirty.splitlines():
            self.problem(f"{line[3:]}: changed from {self.revision[:12]} ({line[:2].strip()}); "
                         "the facts would not describe the commit")
            changed.append(line[3:].split(" -> ")[-1])
        self.tracked = git(self.root, "ls-files").splitlines()
        self.packages = {}   # dir (relative, "" for the root) -> package
        self.edges = []
        self.cargo = []
        self.read_lake()
        self.mark_changed(changed)
        self.read_imports()
        self.read_cargo()
        self.read_other_edges()

    def problem(self, message):
        self.problems.append(message)

    def mark_changed(self, paths):
        """A Lake package whose Lake inputs changed in the working tree is incomplete."""
        for path in paths:
            name = Path(path).name
            if not (name.endswith(".lean") or name in ("lakefile.toml", "lake-manifest.json")):
                continue
            holders = [d for d in self.packages if d == "" or path.startswith(d + "/")]
            if holders:
                pkg = self.packages[max(holders, key=len)]
                pkg["complete"] = False
                pkg["changed"] = True

    # Lake

    def node_of(self, rel, lake_name):
        parts = Path(rel).parts
        if len(parts) == 2 and parts[0] == "experiments":
            return f"{parts[1]}/package"
        return lake_name

    def read_lake(self):
        for f in self.tracked:
            if Path(f).name == "lakefile.lean":
                self.problem(f"{f}: lakefile.lean is not read; only lakefile.toml is")
        for f in sorted(f for f in self.tracked if Path(f).name == "lakefile.toml"):
            rel = str(Path(f).parent) if Path(f).parent != Path(".") else ""
            try:
                data = tomllib.loads((self.root / f).read_text())
            except (OSError, tomllib.TOMLDecodeError) as e:
                self.problem(f"{f}: {e}")
                continue
            pkg = {"dir": rel, "file": f, "lake": data.get("name"), "requires": [], "libs": [],
                   "exes": [], "complete": True, "manifest": None}
            for key in data:
                if key not in LAKE_KEYS:
                    self.problem(f"{f}: unknown key {key!r}; it could add a dependency")
                    pkg["complete"] = False
            if not isinstance(pkg["lake"], str):
                self.problem(f"{f}: no package name")
                continue
            for table, keys, target in (("require", REQUIRE_KEYS, "requires"),
                                        ("lean_lib", LIB_KEYS, "libs"),
                                        ("lean_exe", EXE_KEYS, "exes")):
                for entry in data.get(table, []):
                    bad = [k for k in entry if k not in keys]
                    if bad or not isinstance(entry.get("name"), str):
                        self.problem(f"{f}: [[{table}]] with keys {sorted(entry)}; "
                                     "expected a name and only " + ", ".join(sorted(keys)))
                        pkg["complete"] = False
                        continue
                    # globs selects which of the library's own modules are built; anything
                    # beyond the library's name, its submodules or both could build modules
                    # this reading does not assign to the library.
                    globs = entry.get("globs", [])
                    allowed = {entry["name"], entry["name"] + ".+", entry["name"] + ".*"}
                    if table == "lean_lib" and (not isinstance(globs, list) or any(
                            not isinstance(g, str) or g not in allowed for g in globs)):
                        self.problem(f"{f}: [[lean_lib]] {entry['name']} with globs {globs!r}; "
                                     "expected only " + ", ".join(sorted(allowed)))
                        pkg["complete"] = False
                        continue
                    pkg[target].append(entry)
            for r in pkg["requires"]:
                if ("path" in r) == ("git" in r):
                    self.problem(f"{f}: require {r['name']} needs exactly one of path, git")
                    pkg["complete"] = False
            pkg["node"] = self.node_of(rel, pkg["lake"])
            self.packages[rel] = pkg
        # A node is named after its Lake package outside experiments/, and a closure rule
        # allows nodes by that name (evidentc, evident). So the name must stand for one
        # package of this repository: two packages with one node name, or a git requirement
        # named like a package of this repository, would let another package pass as the
        # allowed one. Every package involved is read as incomplete, so a closure through it
        # is never allowed.
        by_node = self.by_node = {}
        for pkg in self.packages.values():
            by_node.setdefault(pkg["node"], []).append(pkg)
        for node, pkgs in sorted(by_node.items()):
            if len(pkgs) > 1:
                dirs = ", ".join(sorted(q["dir"] or "." for q in pkgs))
                self.problem(f"packages {dirs} share the node name {node}")
                for q in pkgs:
                    q["complete"] = False
                    q["name_clash"] = True
        for pkg in self.packages.values():
            for r in pkg["requires"]:
                if "git" in r and r["name"] in by_node:
                    self.problem(f"{pkg['file']}: require {r['name']} from git has the name of "
                                 f"the package of this repository at "
                                 f"{by_node[r['name']][0]['dir'] or '.'}")
                    pkg["complete"] = False
                    pkg["name_clash"] = True
        # Resolve path requires to packages.
        for pkg in self.packages.values():
            for r in pkg["requires"]:
                if "path" not in r:
                    continue
                target = self.rel(self.root / pkg["dir"] / r["path"])
                other = self.packages.get(target)
                if other is None:
                    self.problem(f"{pkg['file']}: require {r['name']} at {r['path']}: "
                                 "no lakefile.toml there")
                    pkg["complete"] = False
                elif other["lake"] != r["name"]:
                    self.problem(f"{pkg['file']}: require {r['name']} at {r['path']} is the "
                                 f"package {other['lake']}")
                    pkg["complete"] = False
                else:
                    r["dir"] = target
        for pkg in self.packages.values():
            self.check_manifest(pkg)
        # The same rule for the git entries of each manifest, direct or inherited: a git
        # package that Lake fetches under the name of a package of this repository could stand
        # in for it.
        for pkg in self.packages.values():
            for g in (pkg.get("manifest") or {"git": []})["git"]:
                if g["name"] in self.by_node:
                    f = f"{pkg['dir']}/lake-manifest.json" if pkg["dir"] else "lake-manifest.json"
                    self.problem(f"{f}: git entry {g['name']} has the name of the package of "
                                 f"this repository at {self.by_node[g['name']][0]['dir'] or '.'}")
                    pkg["complete"] = False
                    pkg["name_clash"] = True
        for pkg in self.packages.values():
            for r in pkg["requires"]:
                to = self.packages[r["dir"]]["node"] if "dir" in r else r["name"]
                kind = "lake-path" if "path" in r else "lake-git"
                self.edges.append({"from": pkg["node"], "to": to, "kind": kind,
                                   "detail": pkg["file"]})

    def rel(self, path):
        try:
            rel = Path(path).resolve().relative_to(self.root)
        except ValueError:
            return str(path)
        return "" if str(rel) == "." else str(rel)

    def path_closure(self, pkg):
        """The dirs of the path packages that pkg requires, transitively (pkg excluded)."""
        seen, todo = set(), [pkg]
        while todo:
            p = todo.pop()
            for r in p["requires"]:
                if "dir" in r and r["dir"] not in seen:
                    seen.add(r["dir"])
                    todo.append(self.packages[r["dir"]])
        return seen

    def check_manifest(self, pkg):
        f = f"{pkg['dir']}/lake-manifest.json" if pkg["dir"] else "lake-manifest.json"
        path = self.root / f
        stale = []
        if not path.exists():
            if pkg["requires"]:
                stale.append("missing, while the package requires something")
            pkg["manifest"] = {"git": []}
        else:
            try:
                m = json.loads(path.read_text())
            except (OSError, json.JSONDecodeError) as e:
                self.problem(f"{f}: {e}")
                pkg["complete"] = False
                return
            entries = m.get("packages", [])
            if strip_guillemets(m.get("name", "")) != pkg["lake"]:
                stale.append(f"name {m.get('name')!r}, the lakefile says {pkg['lake']!r}")
            by_name = {}
            for e in entries:
                name = strip_guillemets(e.get("name", ""))
                if name in by_name:
                    stale.append(f"two entries named {name}")
                by_name[name] = e
            direct = {r["name"] for r in pkg["requires"]}
            for r in pkg["requires"]:
                e = by_name.get(r["name"])
                if e is None or e.get("inherited"):
                    stale.append(f"no direct entry for {r['name']}")
                elif "path" in r:
                    where = self.rel(self.root / pkg["dir"] / e.get("dir", ""))
                    if e.get("type") != "path" or where != r.get("dir"):
                        stale.append(f"{r['name']} at {e.get('dir')!r}, the lakefile says "
                                     f"{r['path']!r}")
                else:
                    if e.get("type") != "git" or e.get("url") != r["git"]:
                        stale.append(f"{r['name']} from {e.get('url')!r}, the lakefile says "
                                     f"{r['git']!r}")
                    if "rev" in r and e.get("inputRev") != r["rev"]:
                        stale.append(f"{r['name']} at {e.get('inputRev')!r}, the lakefile "
                                     f"says {r['rev']!r}")
                    if not HEX40.match(str(e.get("rev", ""))):
                        stale.append(f"{r['name']} is not locked to a commit")
            closure = self.path_closure(pkg)
            for name, e in by_name.items():
                if not e.get("inherited") and name not in direct:
                    stale.append(f"direct entry {name} that the lakefile does not require")
                if e.get("inherited") and e.get("type") == "path":
                    where = self.rel(self.root / pkg["dir"] / e.get("dir", ""))
                    if where not in closure:
                        stale.append(f"inherited {name} at {e.get('dir')!r}, which no path "
                                     "package it requires reaches")
                if e.get("type") == "git" and not HEX40.match(str(e.get("rev", ""))):
                    stale.append(f"{name} is not locked to a commit")
            for d in sorted(closure):
                for r in self.packages[d]["requires"]:
                    if "git" in r and by_name.get(r["name"], {}).get("type") != "git":
                        stale.append(f"no entry for {r['name']}, which {self.packages[d]['lake']}"
                                     " requires")
            pkg["manifest"] = {"git": sorted(
                ({"name": strip_guillemets(e["name"]), "rev": e.get("rev"),
                  "inherited": bool(e.get("inherited"))}
                 for e in entries if e.get("type") == "git"), key=lambda g: g["name"])}
        for s in stale:
            self.problem(f"{f}: stale: {s}")
        if stale:
            pkg["complete"] = False

    # Lean imports

    def read_imports(self):
        lib_owner = {}
        for pkg in self.packages.values():
            for lib in pkg["libs"]:
                lib_owner.setdefault(lib["name"], []).append(pkg["dir"])
        self.lib_owner = lib_owner
        self.module_imports = {}  # (dir, module) -> [(module, target node or None)]
        for pkg in self.packages.values():
            pkg["imports"] = {}  # target node -> first importing module
            roots = [lib["name"] for lib in pkg["libs"]] + \
                    [exe.get("root", exe["name"]) for exe in pkg["exes"]] + \
                    self.glob_modules(pkg)
            self.walk(pkg, roots, pkg["imports"])
            for to, module in sorted(pkg["imports"].items()):
                self.edges.append({"from": pkg["node"], "to": to, "kind": "lean-import",
                                   "detail": module})

    def glob_modules(self, pkg):
        """The modules a library's globs `L.+` or `L.*` select: every tracked file under the
        library's directory, which Lake builds whether or not the root imports it."""
        prefix = f"{pkg['dir']}/" if pkg["dir"] else ""
        found = []
        for lib in pkg["libs"]:
            name = lib["name"]
            if not {name + ".+", name + ".*"} & set(lib.get("globs", [])):
                continue
            under = prefix + name.replace(".", "/") + "/"
            found += sorted(f[len(prefix):-len(".lean")].replace("/", ".")
                            for f in self.tracked
                            if f.startswith(under) and f.endswith(".lean"))
        return found

    def own_tops(self, pkg):
        return {lib["name"] for lib in pkg["libs"]} | \
               {exe.get("root", exe["name"]).split(".")[0] for exe in pkg["exes"]}

    def resolve_import(self, pkg, module, importer):
        """The node an import of `module` in package pkg reaches: None for the package itself
        or the toolchain. Records a problem and returns False when it cannot be resolved."""
        top = module.split(".")[0]
        where = f"{pkg['dir'] or '.'}/{importer}"
        if top in self.own_tops(pkg):
            if not module_path(self.root / pkg["dir"], module).exists():
                self.problem(f"{where}: imports {module}, which has no file")
                return False
            return None
        if top in TOOLCHAIN:
            return None
        closure = self.path_closure(pkg)
        owners = [d for d in self.lib_owner.get(top, []) if d != pkg["dir"]]
        if owners:
            reach = [d for d in owners if d in closure]
            if not reach:
                self.problem(f"{where}: imports {module} of {self.packages[owners[0]]['lake']}, "
                             "which the package does not require")
                return False
            other = self.packages[reach[0]]
            if not module_path(self.root / other["dir"], module).exists():
                self.problem(f"{where}: imports {module}, which has no file in {other['lake']}")
                return False
            return other["node"]
        if top in GIT_ROOTS:
            name = GIT_ROOTS[top]
            reachable = {r["name"] for d in closure | {pkg["dir"]}
                         for r in self.packages[d]["requires"] if "git" in r}
            reachable |= {g["name"] for g in (pkg["manifest"] or {"git": []})["git"]}
            if name not in reachable:
                self.problem(f"{where}: imports {module} of {name}, which the package does "
                             "not require")
                return False
            return name
        self.problem(f"{where}: imports {module}, of no known package")
        return False

    def walk(self, pkg, roots, found, problems_complete=True):
        """Walk the modules of pkg from roots; add to `found` each other package reached
        (node -> first importing module). Returns False when something was not resolved."""
        complete, seen, todo = True, set(), list(roots)
        base = self.root / pkg["dir"]
        while todo:
            module = todo.pop()
            if module in seen:
                continue
            seen.add(module)
            path = module_path(base, module)
            try:
                text = path.read_text()
            except OSError:
                self.problem(f"{pkg['dir'] or '.'}: module {module} has no file")
                complete = False
                continue
            for imported in lean_header_imports(text):
                target = self.resolve_import(pkg, imported, module)
                if target is False:
                    complete = False
                elif target is None:
                    if imported.split(".")[0] in self.own_tops(pkg):
                        todo.append(imported)
                else:
                    found.setdefault(target, module)
        if not complete and problems_complete:
            pkg["complete"] = False
        return complete

    # Cargo

    def read_cargo(self):
        for f in sorted(f for f in self.tracked if Path(f).name == "Cargo.toml"):
            try:
                data = tomllib.loads((self.root / f).read_text())
            except (OSError, tomllib.TOMLDecodeError) as e:
                self.problem(f"{f}: {e}")
                continue
            name = data.get("package", {}).get("name")
            if not isinstance(name, str):
                self.problem(f"{f}: no [package] name")
                continue
            node = f"crate:{name}"
            tables = [(data, "")]
            tables += [(t, f"target.{k}.") for k, t in data.get("target", {}).items()]
            direct = []
            for table, prefix in tables:
                for section, kind in CARGO_KINDS.items():
                    for key, spec in table.get(section, {}).items():
                        actual = spec.get("package", key) if isinstance(spec, dict) else key
                        dep = {"name": actual, "kind": kind,
                               "optional": bool(isinstance(spec, dict) and spec.get("optional"))}
                        if isinstance(spec, dict) and "path" in spec:
                            dep["path"] = spec["path"]
                        direct.append(dep)
                        self.edges.append({"from": node, "to": f"crate:{actual}", "kind": kind,
                                           "detail": f"{f} [{prefix}{section}]"})
            lock_file = str(Path(f).parent / "Cargo.lock")
            lock = {}
            try:
                for p in tomllib.loads((self.root / lock_file).read_text()).get("package", []):
                    lock.setdefault(p["name"], set()).update(
                        d.split(" ")[0] for d in p.get("dependencies", []))
            except (OSError, tomllib.TOMLDecodeError) as e:
                self.problem(f"{lock_file}: stale: {e}")
            for dep in direct:
                if lock and dep["name"] not in lock:
                    self.problem(f"{lock_file}: stale: no entry for {dep['name']}, a dependency "
                                 f"of {name}")
            self.cargo.append({"package": node, "manifest": f, "lock": lock_file,
                               "dependencies": direct,
                               "locked": {k: sorted(v) for k, v in sorted(lock.items())}})

    # Edges that are not dependencies

    def read_other_edges(self):
        for f in sorted(f for f in self.tracked if Path(f).name == "tested-claims.txt"):
            exp = Path(f).parent
            node = f"{exp.name}/package" if exp.parent == Path("experiments") else str(exp)
            for line in (self.root / f).read_text().splitlines():
                if line.startswith("record "):
                    parts = line.split()
                    if len(parts) == 3:
                        self.edges.append({"from": node, "to": self.rel(self.root / exp / parts[2]),
                                           "kind": "evidence-record", "detail": f})
                elif "\t@" in line:
                    claim, other = line.split("\t", 1)
                    self.edges.append({"from": node, "to": f"{other[1:].strip()}/package",
                                       "kind": "evidence-passthrough",
                                       "detail": f"{f} ({claim})"})
        for f in sorted(f for f in self.tracked
                        if Path(f).name == "ci.json" and Path(f).parent.parent == Path("experiments")):
            exp = Path(f).parent.name
            try:
                deps = json.loads((self.root / f).read_text()).get("lake-dependencies", [])
            except (OSError, json.JSONDecodeError) as e:
                self.problem(f"{f}: {e}")
                continue
            for d in deps:
                self.edges.append({"from": f"{exp}/package", "to": f"{d}/package",
                                   "kind": "ci-cache", "detail": f})

    def facts(self):
        return {
            "schema": FACTS_SCHEMA,
            "revision": self.revision,
            "packages": [{
                "node": p["node"], "dir": p["dir"] or ".", "lake": p["lake"],
                "complete": p["complete"], "changed": p.get("changed", False),
                "libs": [lib["name"] for lib in p["libs"]],
                "exes": [e["name"] for e in p["exes"]],
                "git": (p["manifest"] or {"git": []})["git"],
            } for _, p in sorted(self.packages.items())],
            "edges": sorted(self.edges, key=lambda e: (e["from"], e["kind"], e["to"])),
            "cargo": self.cargo,
            "problems": self.problems,
        }

    # Units and graphs

    def package_by_node(self, node):
        for p in self.packages.values():
            if p["node"] == node:
                return p
        return None

    def require_nodes(self, pkg):
        return sorted(self.packages[r["dir"]]["node"] if "dir" in r else r["name"]
                      for r in pkg["requires"])

    def graph(self, unit, destination):
        """The dependency graph of a unit (a dict read from governance/units/) for a
        destination."""
        home = package_of(unit)
        pkg = self.packages.get(home)
        if pkg is None:
            raise Failure(f"unit {unit['unit']}: no Lake package {home}")
        entries = {}
        if "modules" in unit:
            found, holders, complete = {}, {}, True
            for module in unit["modules"]:
                holder, why = self.unit_module_holder(pkg, module)
                if holder is None:
                    self.problem(f"{pkg['dir']}: module {module} {why}")
                    complete = False
                else:
                    holders.setdefault(holder["dir"], []).append(module)
            # Each module is walked in the package that holds it, so that its imports resolve
            # against that package's own modules and requirements.
            for d, modules in holders.items():
                complete &= self.walk(self.packages[d], modules, found, problems_complete=False)
            # A module held by another package (a shared library such as evidentc) puts that
            # package in the closure, and through it what it requires: it is a direct
            # requirement of pkg, so require_nodes(pkg) below names it.
            # A module unit is read through its own imports, not through the completeness of
            # its package, except for a clash of node names (read_lake): the names its
            # package requires could then stand for another package.
            if complete and pkg["manifest"] is not None and self.manifest_ok(pkg) \
                    and not pkg.get("name_clash"):
                # The closure of a unit is that of its source imports and of the Lake
                # requirements of the experiment's package (docs/placement-policy.md,
                # Criteria): a unit that imports less than its package still builds only
                # with what the package requires.
                own = {pkg["node"]} if library_of(unit) is not None else set()
                # A unit of a library is part of that library's package, which is therefore in
                # its closure (its own imports name no package).
                entries[unit["unit"]] = sorted(set(found) | own | set(self.require_nodes(pkg)))
            todo = list(entries.get(unit["unit"], []))
        else:
            if pkg["complete"]:
                entries[pkg["node"]] = self.require_nodes(pkg)
            todo = list(entries.get(pkg["node"], []))
        git = {g["name"]: g for g in (pkg["manifest"] or {"git": []})["git"]}
        inherited = sorted(n for n, g in git.items() if g["inherited"])
        include_git = pkg["complete"] or ("modules" in unit and self.manifest_ok(pkg))
        while todo:
            node = todo.pop()
            if node in entries:
                continue
            other = self.package_by_node(node)
            if other is not None:
                if other["complete"]:
                    entries[node] = self.require_nodes(other)
                    todo.extend(entries[node])
            elif node in git and include_git:
                entries[node] = [n for n in inherited if n != node]
                todo.extend(entries[node])
        root = unit["unit"] if "modules" in unit else pkg["node"]
        return {"schema": GRAPH_SCHEMA, "destination": destination, "roots": [root],
                "packages": [{"name": n, "requires": r} for n, r in sorted(entries.items())]}

    def unit_module_holder(self, pkg, module):
        """The package that holds a module of a unit of pkg's experiment: the one package,
        among pkg and the packages that pkg requires directly by path, of which the module's
        first component is a library or executable root and which has its file. Returns
        (package, None), or (None, why) when none or more than one does."""
        candidates = {pkg["dir"]: pkg}
        candidates.update({r["dir"]: self.packages[r["dir"]]
                           for r in pkg["requires"] if "dir" in r})
        holders = [p for p in candidates.values()
                   if module.split(".")[0] in self.own_tops(p)
                   and module_path(self.root / p["dir"], module).exists()]
        if len(holders) == 1:
            return holders[0], None
        if not holders:
            return None, "has no file"
        return None, ("is ambiguous: it is in the packages "
                      + ", ".join(sorted(p["lake"] for p in holders)))

    def manifest_ok(self, pkg):
        """The manifest of pkg agrees with its lakefile (no stale problem recorded for it)."""
        f = f"{pkg['dir']}/lake-manifest.json" if pkg["dir"] else "lake-manifest.json"
        return not any(p.startswith(f"{f}: stale") for p in self.problems)


def unit_text(unit):
    """The text of a unit's file: json.dumps with indent 1, characters outside ASCII as
    themselves, and a final newline."""
    return json.dumps(unit, indent=1, ensure_ascii=False) + "\n"


def read_unit_files(root):
    """The units of governance/units/ (LAYOUT), in the order of their names, as pairs of the
    path of the file and the unit. Fails on anything in governance/units/ that is not the file
    of the unit it holds, and on a governance/units.json, the registry's former place."""
    if (root / "governance" / "units.json").exists():
        raise Failure("governance/units.json: the units are kept one per file, "
                      f"{UNITS_DIR}/<group>/<name>.json; move each unit to its file")
    top = root / UNITS_DIR
    if not top.is_dir() or top.is_symlink():
        raise Failure(f"{UNITS_DIR}/: not a directory")
    found = []
    for d in sorted(top.iterdir()):
        if not d.is_dir() or d.is_symlink():
            raise Failure(f"{UNITS_DIR}/{d.name}: not a directory of the units of a group")
        for f in sorted(d.iterdir()):
            rel = f"{UNITS_DIR}/{d.name}/{f.name}"
            if not f.is_file() or f.is_symlink() or f.suffix != ".json":
                raise Failure(f"{rel}: not a file <name>.json")
            try:
                text = f.read_text(encoding="utf-8")
                u = json.loads(text)
            except (OSError, ValueError) as e:
                raise Failure(f"{rel}: {e}") from e
            if not isinstance(u, dict):
                raise Failure(f"{rel}: not a JSON object")
            owner = u.get("owner")
            if "experiment" not in u and not (type(owner) is str and owner.startswith("tests/")) \
                    and library_of(u) is None:
                raise Failure(f"{rel}: unit {u.get('unit')!r} has no experiment; a unit without "
                              "one is read only when a test suite tests/<suite> or a module of "
                              "Evident or Evidentc owns it, with the evidence of that suite or "
                              "of the library suite tests/library")
            if u.get("unit") != f"{d.name}/{f.stem}" or u.get("experiment", d.name) != d.name:
                raise Failure(f"{rel}: holds the unit {u.get('unit')!r} of the experiment "
                              f"{u.get('experiment')!r}; the unit <group>/<name> (for a unit of "
                              f"an experiment, <group> is the experiment) is the file "
                              f"{UNITS_DIR}/<group>/<name>.json")
            if text != unit_text(u):
                raise Failure(f"{rel}: not in the format of the repository (json.dumps with "
                              "indent 1 and ensure_ascii=False, and a final newline)")
            found.append((rel, u))
    return sorted(found, key=lambda pair: pair[1]["unit"])


LEAN_LIBRARIES = {"Evident": "std", "Evidentc": "."}
# The test suite whose evidence is that of a unit owned by a module of Evident or Evidentc
# without an experiment: the outcome of its check.sh, which builds both libraries and compares
# the axioms of all their theorems with the committed shards in tests/library/axioms/, and the
# axiom report it then generates from them, tests/library/axioms.txt.
LIBRARY_SUITE = "tests/library"


def library_of(unit):
    """The directory of the library package (`std`, or `""` for the root) that holds a unit
    owned by a module of Evident or Evidentc without an experiment, or None for any other
    unit."""
    owner = unit.get("owner")
    if "experiment" in unit or "external" in unit or type(owner) is not str:
        return None
    lib = LEAN_LIBRARIES.get(owner.split(".")[0])
    return None if lib is None else ("" if lib == "." else lib)


def owner_of(unit):
    """The owner of a unit: its key `owner`, or, without it, `archive` for an external unit and
    `experiments/<experiment>` for any other (docs/placement-policy.md, Result units)."""
    if "owner" in unit:
        return unit["owner"]
    return "archive" if "external" in unit else f"experiments/{unit['experiment']}"


def home_of(unit):
    """The directory whose package, check, axioms and manifests are the unit's evidence:
    `experiments/<experiment>` for a unit of an experiment, and otherwise the test suite
    `tests/<suite>` that owns it, or the library suite for a unit owned by a module of a library
    (read_unit_files reads no other unit)."""
    if "experiment" in unit:
        return f"experiments/{unit['experiment']}"
    return LIBRARY_SUITE if library_of(unit) is not None else unit["owner"]


def package_of(unit):
    """The directory of the Lake package a unit is read in: its library's for a unit owned by
    a module of a library without an experiment, and otherwise that of its home."""
    lib = library_of(unit)
    return lib if lib is not None else home_of(unit)


def evidence_artifact(unit):
    """The CI artifact of a unit's evidence, and the key and value that its envelope.json must
    hold: placement-evidence-<experiment> for a unit of an experiment, and
    placement-evidence-tests-<suite> for a unit of the test suite tests/<suite>, and
    placement-evidence-tests-library for a unit owned by a module of a library."""
    if "experiment" in unit:
        return f"placement-evidence-{unit['experiment']}", "experiment", unit["experiment"]
    suite = home_of(unit)[len("tests/"):]
    return f"placement-evidence-tests-{suite}", "suite", suite


def owner_problem(root, unit):
    """Why the owner of a unit is not one of the forms of the policy, or None when it is.

    A module owner (`Evident...`, `Evidentc...`) names a module file or a module directory of
    that library, and every module of the unit is that module or lies under it; a test suite
    `tests/<suite>` has its `check.sh`; `experiments/<name>` names the unit's own experiment;
    `archive` goes with the key `external`, and an external unit has no other owner."""
    owner = owner_of(unit)
    if type(owner) is not str:
        return "owner is not text"
    if ("external" in unit) != (owner == "archive"):
        return "the owner archive goes with external, and an external unit has the owner archive"
    if owner == "archive":
        return None
    if owner.startswith("experiments/"):
        if "experiment" not in unit:
            return f"the owner {owner} is an experiment, but the unit has none"
        return (None if owner == f"experiments/{unit['experiment']}"
                else f"the owner {owner} is not the unit's experiment experiments/{unit['experiment']}")
    if owner.startswith("tests/"):
        suite = owner[len("tests/"):]
        if not re.fullmatch(r"[a-z0-9][a-z0-9-]*", suite) or not (root / owner / "check.sh").is_file():
            return f"the owner {owner} is not a test suite with a check.sh"
        return None
    parts = owner.split(".")
    if parts[0] in LEAN_LIBRARIES and all(re.fullmatch(r"[A-Z][A-Za-z0-9_]*", p) for p in parts):
        base = root / LEAN_LIBRARIES[parts[0]] / Path(*parts)
        if not (base.with_suffix(".lean").is_file() or base.is_dir()):
            return f"the owner {owner} is not a module or module directory of {parts[0]}"
        if "modules" not in unit:
            return f"the owner {owner} is a module, but the unit has no modules"
        outside = [m for m in unit["modules"] if m != owner and not m.startswith(owner + ".")]
        if outside:
            return f"the modules {outside} are not under the owner {owner}"
        if library_of(unit) is not None:
            if "manifests" in unit:
                return (f"the owner {owner} has no experiment, and a unit without one reads no "
                        "manifests")
            if not (root / LIBRARY_SUITE / "check.sh").is_file():
                return f"the owner {owner} has no experiment, and {LIBRARY_SUITE} has no check.sh"
        return None
    return (f"the owner {owner!r} is not a module of Evident or Evidentc, tests/<suite>, "
            "experiments/<name> or archive")


def external_problem(unit):
    """Why the `external` key of a unit is not the provenance of a moved result (EXTERNAL), or
    None when it is."""
    e = unit["external"]
    if not isinstance(e, dict) or set(e) != set(EXTERNAL_KEYS):
        return "external must have exactly the keys " + ", ".join(EXTERNAL_KEYS)
    if not isinstance(e["repository"], str) or not REPOSITORY.fullmatch(e["repository"]):
        return f"external repository {e['repository']!r} is not <owner>/<name>"
    for key in ("commit", "last-revision"):
        if not isinstance(e[key], str) or not HEX40.fullmatch(e[key]):
            return (f"external {key} {e[key]!r} is not a full commit SHA "
                    "(40 lowercase hexadecimal digits)")
    path = e["path"]
    if not isinstance(path, str) or not path or path.startswith("/") or "\\" in path \
            or any(part in ("", ".", "..") for part in path.split("/")):
        return f"external path {path!r} is not a relative path with no empty, . or .. component"
    # A unit of any other destination is archived only in this repository, at the revision
    # where its check last passed (ARCHIVED).
    if unit["destinations"] != ["retain"] and (
            e["commit"] != e["last-revision"] or path != f"experiments/{unit.get('experiment')}"):
        return ("a unit with a destination other than retain is archived in this repository: "
                "its commit is its last-revision and its path is experiments/<experiment>")
    return None


def load_units(repo):
    keys = {"unit", "experiment", "owner", "modules", "theorems", "manifests", "destinations",
            "scope", "external"}
    units = []
    for rel, u in read_unit_files(repo.root):
        if not set(u) <= keys or not {"unit", "destinations", "scope"} <= set(u):
            raise Failure(f"{rel}: unit {u.get('unit')!r} has keys {sorted(u)}")
        if ("modules" in u) != ("theorems" in u):
            raise Failure(f"{rel}: unit {u['unit']}: modules and theorems go together")
        problem = (external_problem(u) if "external" in u else None) or owner_problem(repo.root, u)
        if problem:
            raise Failure(f"{rel}: unit {u['unit']}: {problem}")
        group = u["unit"].split("/")[0]
        expected = f"{group}/package" if "modules" not in u else None
        if expected and u["unit"] != expected:
            raise Failure(f"{rel}: the package unit of {group} is named {expected}")
        units.append(u)
    names = [u["unit"] for u in units]
    if len(set(names)) != len(names):
        raise Failure(f"{UNITS_DIR}: a unit is listed twice")
    for u in units:
        # An external unit's modules are at its pinned commit, not at the revision: its
        # experiment is gone from this repository, so there is nothing here to read.
        if "theorems" in u and "external" not in u:
            check_theorems(repo, u)
    return units


DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|instance)\s+([^\s:({\[]+)", re.M)


def check_theorems(repo, unit):
    """Each theorem of a module unit is declared in one of its modules (by its last name
    component, the only part a declaration inside a namespace shows), each read in the package
    that holds it (Repo.unit_module_holder)."""
    pkg = repo.packages.get(package_of(unit))
    declared = set()
    for m in unit["modules"]:
        holder, why = repo.unit_module_holder(pkg, m) if pkg else (None, "has no file")
        try:
            text = module_path(repo.root / holder["dir"], m).read_text() if holder else None
        except OSError:
            text = None
        if text is None:
            repo.problem(f"unit {unit['unit']}: module {m} {why or 'has no file'}")
            continue
        declared |= {d.split(".")[-1] for d in DECL.findall(text)}
    for t in unit["theorems"]:
        if t.split(".")[-1] not in declared:
            repo.problem(f"unit {unit['unit']}: theorem {t} is not declared in its modules")


def find_unit(units, name):
    for u in units:
        if u["unit"] == name:
            return u
    raise Failure(f"no unit {name} in {UNITS_DIR}/")


# Evidence adapters

AXIOM_REPORT = re.compile(r"(?m)^'([^\n]+?)' (?:does not depend on any axioms"
                          r"|depends on axioms: \[([^\]]*)\])")


def read_json(path):
    try:
        return json.loads(Path(path).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None


def policy_table(assess):
    """The criteria that apply to each destination, from the policy-table command next to
    assess."""
    table = Path(assess).parent / "policy-table"
    try:
        out = subprocess.run([str(table)], check=True, capture_output=True, text=True).stdout
    except (OSError, subprocess.CalledProcessError) as e:
        raise Failure(f"{table}: {e}") from e
    applies = {}
    for line in out.splitlines():
        parts = line.split("\t")
        if parts[0] == "applies" and parts[3] == "R":
            applies.setdefault(parts[1], []).append(parts[2])
    return applies


def axiom_note(claims):
    """Which proven claims manifest_status reads as unknown, for the source of the evidence."""
    lowered = [c.get("claim", "?") for c in claims
               if c.get("status") == "proven" and manifest_status(c) == "unknown"]
    return f" (proven, but the evidence names an axiom, so read as unknown: " \
        f"{', '.join(lowered)})" if lowered else ""


class Evidence:
    """The evidence of one unit, derived from the CI artifacts and the repository."""

    def __init__(self, repo, evidence_dir, unit):
        self.repo, self.unit = repo, unit
        exp = self.home = home_of(unit)
        artifact, key, name = evidence_artifact(unit)
        self.where = Path(evidence_dir) / artifact
        self.items = []
        self.has_check = (repo.root / exp / "check.sh").exists()
        self.ran = False
        # Only an envelope says which commit the artifact's files come from. Without a readable
        # one the commit is unknown, never the revision being assessed, as for an envelope that
        # names no commit. A missing one is reported when the unit has a check.sh or its artifact
        # exists.
        self.commit = ""
        try:
            self.envelope, undecoded = read_json(self.where / "envelope.json"), None
        except UnicodeDecodeError as e:
            self.envelope, undecoded = None, e
        if undecoded is not None:
            repo.problem(f"{self.where.name}/envelope.json is not UTF-8 text ({undecoded}); the "
                         f"CI outcome of the check of {exp} and its commit are unknown")
        elif self.envelope is None:
            if self.has_check or self.where.exists():
                repo.problem(f"{exp}: no envelope.json in {self.where.name}; the CI outcome of "
                             "its check and its commit are unknown")
        else:
            self.commit = str(self.envelope.get("sha", ""))
            if self.envelope.get(key) != name:
                repo.problem(f"{self.where.name}/envelope.json names the {key} "
                             f"{self.envelope.get(key)!r}")
                self.commit = ""
            if self.commit != repo.revision:
                repo.problem(f"{exp}: the CI evidence is from {self.commit[:12] or 'no commit'}, "
                             f"not {repo.revision[:12]}")
            self.ran = self.envelope.get("outcome") == "success"

    def at(self):
        return f"at {self.commit[:12]}" if self.commit else "at an unknown commit"

    def add(self, claim, cls, direction, status, source, validation=None, revision=None):
        self.items.append({
            "id": f"{claim}#{len(self.items) + 1}", "subject": self.unit["unit"],
            "revision": {"commit": revision or self.commit}, "claim": claim, "class": cls,
            "direction": direction, "status": status, "scope": self.unit["scope"],
            "source": source,
            "validation": validation or ("validated" if self.ran else "unverified"),
        })

    def from_status(self, claim, status, source, revision=None, validation=None):
        cls = "mechanical" if status == "proven" else "empirical"
        direction = "opposes" if status == "refuted" else "supports"
        self.add(claim, cls, direction, status, source, validation, revision)

    def reproducible(self):
        if self.envelope is None:
            return
        outcome = self.envelope.get("outcome")
        source = f"CI: {self.home}/check.sh {outcome} at {self.commit[:12]}"
        if outcome == "success":
            self.add("common.reproducible", "empirical", "supports", "tested", source)
        elif outcome == "failure":
            self.add("common.reproducible", "empirical", "opposes", "refuted", source,
                     validation="validated")
        else:
            self.add("common.reproducible", "empirical", "supports", "unknown", source,
                     validation="invalid")

    def axioms_status(self):
        """proven when every listed theorem depends only on ALLOWED_AXIOMS, unknown when one
        depends on another axiom (sorryAx or Lean.ofReduceBool, for two); None when it cannot
        be read or lists no theorem."""
        exp = self.home
        axioms_lean = self.repo.root / exp / "Axioms.lean"
        if not axioms_lean.exists():
            return None, "no Axioms.lean"
        printed = re.findall(r"(?m)^#print axioms (\S+)", axioms_lean.read_text())
        if exp == LIBRARY_SUITE:
            # The library suite prints its reports from the environment, not by #print axioms
            # lines, and check.sh compares them with the committed shards before it writes
            # axioms.txt, their aggregate: its reports are read by the names they print.
            printed = None
        try:
            text = (self.where / "axioms.txt").read_text(encoding="utf-8")
        except OSError:
            if self.ran:
                self.repo.problem(f"{exp}: no axioms.txt in {self.where.name}")
            return None, "no axioms.txt"
        except UnicodeDecodeError as e:
            self.repo.problem(f"{exp}: axioms.txt in {self.where.name} is not UTF-8 text ({e})")
            return None, "axioms.txt is not UTF-8 text"
        reports = AXIOM_REPORT.findall(text)
        if printed is None:
            names = [r[0] for r in reports]
            if not names or len(set(names)) != len(names):
                self.repo.problem(f"{exp}: axioms.txt reports no theorem, or one twice")
                return None, "axiom reports are not one per theorem"
            if "theorems" not in self.unit:
                # The names the report prints are no list of what it must cover: a deleted
                # report would go unnoticed and could only strengthen the result.
                self.repo.problem(f"unit {self.unit['unit']}: names no theorems, and the axiom "
                                  f"report of {exp} is no list of the theorems it must cover")
                return None, "no theorems to read the axiom report for"
            printed = names
        if len(reports) != len(printed):
            self.repo.problem(f"{exp}: axioms.txt has {len(reports)} reports for "
                              f"{len(printed)} #print axioms lines")
            return None, "axiom reports do not match Axioms.lean"
        # A report counts for the theorem it names, never for the line at its position.
        report = {r[0]: r[1] for r in reports}
        if len(report) != len(reports) or set(report) != set(printed):
            self.repo.problem(f"{exp}: axioms.txt reports other theorems than Axioms.lean")
            return None, "axiom reports do not match Axioms.lean"
        wanted = self.unit.get("theorems", printed)
        if not wanted:
            # No theorem is evidence of nothing, not a proof of everything.
            return None, "no theorems"
        missing = [t for t in wanted if t not in report]
        if missing:
            self.repo.problem(f"unit {self.unit['unit']}: no axiom report for {', '.join(missing)}")
            return None, "theorems without an axiom report"
        extra = sorted({a.strip() for t in wanted for a in report[t].split(",") if a.strip()}
                       - ALLOWED_AXIOMS)
        if extra:
            return "unknown", f"{len(wanted)} theorems; axioms outside the allowed set: " + \
                ", ".join(extra)
        return "proven", f"{len(wanted)} theorems on the allowed axioms only"

    def manifests(self):
        """The claims of the unit's manifests: under out/ from the CI artifact, elsewhere from
        the repository at the revision; and each manifest that gives none, with why."""
        exp = self.home
        paths = self.unit.get("manifests", ["out/manifest.json"] if "modules" not in self.unit
                              else [])
        claims, missing = [], []
        for p in paths:
            path = self.where / p if p.startswith("out/") else self.repo.root / exp / p
            try:
                data = read_json(path)
            except UnicodeDecodeError as e:
                missing.append((p, f"is not UTF-8 text ({e})"))
                continue
            if not isinstance(data, dict) or not isinstance(data.get("claims"), list):
                missing.append((p, "is missing or has no claims"))
                continue
            if not all(isinstance(c, dict) for c in data["claims"]):
                missing.append((p, "has a claim that is not an object"))
                continue
            for c in data["claims"]:
                claims.append((p, c))
        return claims, missing

    def assurance_and_model(self, required):
        exp = self.home
        axioms, axioms_note = self.axioms_status()
        claims, missing = self.manifests()
        for p, why in missing:
            # A manifest under out/ may be absent when the check did not succeed, but one that
            # exists and is malformed is reported whatever the outcome.
            if self.ran or not p.startswith("out/") or (self.where / p).exists():
                self.repo.problem(f"{exp}: manifest {p} {why}")
        if missing:
            claims = []  # A partial set of claims would overstate the assurance.
        shared = [c for _, c in claims if c.get("target") == "shared"]
        # A claim whose target is missing or unknown lowers every result it could belong to. It
        # creates a model.conformance result only when it is refuted, so that result can only be
        # refuted; common.semantic-assurance is reported only with an axiom report (below), so
        # there it can only lower a result.
        loose = [c for _, c in claims if c.get("target") not in ("shared", "rust", "wesl")]
        refuted = any(manifest_status(c) == "refuted" for c in loose)
        if shared or axioms is not None or refuted:
            shared += loose
        status, notes = None, []
        if axioms is not None:
            status, notes = axioms, [axioms_note]
        if shared:
            s = "proven"
            for c in shared:
                s = meet(s, manifest_status(c))
            status = s if status is None else meet(status, s)
            notes.append(f"{len(shared)} shared claims" + axiom_note(shared))
        # Without a readable axiom report the criterion stays unknown for every unit, a package
        # unit too: a proven shared claim is no report of the axioms its theorems trust. A missing
        # manifest drops claims that could only weaken the result, so it stays unknown then too.
        if "common.semantic-assurance" in required and axioms is not None and not missing:
            self.from_status("common.semantic-assurance", status,
                             "CI: " + "; ".join(notes) + f" {self.at()}")
        model = [c for _, c in claims if c.get("target") in ("rust", "wesl")]
        if model or refuted:
            model += loose
        if "model.conformance" in required and model:
            s = "proven"
            for c in model:
                s = meet(s, manifest_status(c))
            self.from_status("model.conformance", s,
                             f"CI: {len(model)} rust and wesl claims{axiom_note(model)} {self.at()}")
        if "model.claim-scope" in required and claims:
            bad = [c.get("claim", "?") for _, c in claims
                   if not c.get("scope") or c.get("target") not in ("shared", "rust", "wesl")]
            source = f"manifests: {len(claims)} claims, each with a scope and a target"
            if bad:
                self.add("model.claim-scope", "mechanical", "opposes", "refuted",
                         f"manifests: without a scope or a known target: {', '.join(bad)}")
            else:
                self.add("model.claim-scope", "mechanical", "supports", "proven", source)

    def closure(self, criterion, verdict, destination):
        source = f"assess: dependency closure for {destination}: {verdict['verdict']}"
        if verdict["packages"]:
            source += " (" + ", ".join(verdict["packages"]) + ")"
        rev = self.repo.revision
        if verdict["verdict"] == "allowed":
            self.add(criterion, "mechanical", "supports", "proven", source, "validated", rev)
        elif verdict["verdict"] == "forbidden":
            self.add(criterion, "mechanical", "opposes", "refuted", source, "validated", rev)
        else:
            self.add(criterion, "mechanical", "supports", "unknown", source, "validated", rev)


def run_assess(assess, document):
    try:
        out = subprocess.run([str(assess), "-"], input=json.dumps(document), text=True,
                             capture_output=True)
    except OSError as e:
        raise Failure(f"{assess}: {e}") from e
    if out.returncode not in (0, 1, 2) or not out.stdout.strip():
        raise Failure(f"{assess} exited {out.returncode}: {out.stderr.strip()}")
    try:
        return json.loads(out.stdout), out.returncode
    except json.JSONDecodeError as e:
        raise Failure(f"{assess}: output is not JSON: {e}") from e


def parse_approvals(repo, path, revision):
    """The approvals in GitHub reviews and comments saved as a JSON list."""
    if path is None:
        return []
    data = read_json(path)
    if not isinstance(data, list):
        raise Failure(f"{path}: expected a JSON list of reviews and comments")
    approvals = []
    for item in data:
        body = item.get("body") or ""
        for block in re.findall(r"```placement-approval\n(.*?)```", body, re.S):
            fields = {}
            for line in block.splitlines():
                if ":" in line:
                    k, v = line.split(":", 1)
                    fields[k.strip()] = v.strip()
            reference = item.get("html_url", "")
            if set(fields) != set(APPROVAL_FIELDS):
                repo.problem(f"{reference}: an approval block needs exactly "
                             + ", ".join(APPROVAL_FIELDS))
                continue
            if not re.fullmatch(r"[0-9]+", fields["policy-version"]):
                repo.problem(f"{reference}: the policy version is not a natural number")
                continue
            if item.get("author_association") not in TRUSTED_ASSOCIATIONS:
                repo.problem(f"{reference}: the author is not an owner, member or collaborator")
                continue
            if "commit_id" in item and item["commit_id"] != fields["revision"]:
                repo.problem(f"{reference}: the review is on {item['commit_id'][:12]}, the "
                             f"approval names {fields['revision'][:12]}")
                continue
            approvals.append({
                "result": fields["result"], "revision": {"commit": fields["revision"]},
                "destination": fields["destination"],
                "policyVersion": int(fields["policy-version"]),
                "policyDigest": fields["policy-digest"],
                "evidenceSnapshot": fields["evidence-snapshot"],
                "actor": (item.get("user") or {}).get("login", ""),
                "decision": fields["decision"], "reference": reference,
            })
    return approvals


class Collector:
    def __init__(self, root, evidence_dir=None, assess=None, approvals=None, authorized=None,
                 snapshot=None):
        self.repo = Repo(root)
        self.evidence_dir = evidence_dir
        self.assess = assess or self.repo.root / "governance" / ".lake" / "build" / "bin" / "assess"
        self.units = load_units(self.repo)
        self.snapshot = snapshot or f"governance/records/baseline-{self.repo.revision[:7]}.md"
        self.approvals = parse_approvals(self.repo, approvals, self.repo.revision)
        self.authorized = authorized or []
        self._applies = None

    def applies(self):
        if self._applies is None:
            self._applies = policy_table(self.assess)
        return self._applies

    def closure(self, unit, destination):
        graph = self.repo.graph(unit, destination)
        verdict, _ = run_assess(self.assess, graph)
        return graph, verdict

    def request(self, unit, destination):
        required = self.applies().get(destination)
        if required is None:
            raise Failure(f"no destination {destination} in the policy")
        ev = Evidence(self.repo, self.evidence_dir, unit)
        if "common.reproducible" in required:
            ev.reproducible()
        ev.assurance_and_model(required)
        criterion = CLOSURE_CRITERIA.get(destination)
        closure = None
        # An external unit has no package in this repository to walk (EXTERNAL): its closure
        # criterion gets no evidence, so it stays unknown, never met.
        if criterion in required and "external" not in unit:
            _, closure = self.closure(unit, destination)
            ev.closure(criterion, closure, destination)
        request = {
            "schema": REQUEST_SCHEMA, "result": unit["unit"],
            "revision": {"commit": self.repo.revision}, "destination": destination,
            "scope": unit["scope"], "evidenceSnapshot": self.snapshot,
            "evidence": [e for e in ev.items if e["claim"] in required],
            "observations": [],
        }
        approvals = [a for a in self.approvals
                     if a["result"] == unit["unit"] and a["destination"] == destination]
        if approvals:
            request["approvals"] = approvals
            request["authorizedActors"] = self.authorized
        return request, closure

    def report(self):
        assessments = []
        for unit in self.units:
            for destination in unit["destinations"]:
                request, closure = self.request(unit, destination)
                result, _ = run_assess(self.assess, request)
                assessments.append({"unit": unit["unit"], "destination": destination,
                                    "outcome": result["outcome"],
                                    "closure": closure, "assessment": result,
                                    "request": request})
        closures = []
        for pkg in sorted(self.repo.packages.values(), key=lambda p: p["node"]):
            if not pkg["node"].endswith("/package"):
                continue
            unit = {"unit": pkg["node"], "experiment": pkg["node"].split("/")[0]}
            for destination in CLOSURE_CRITERIA:
                _, verdict = self.closure(unit, destination)
                closures.append({"package": pkg["node"], "destination": destination,
                                 "verdict": verdict["verdict"], "packages": verdict["packages"]})
        return {"schema": REPORT_SCHEMA, "revision": self.repo.revision,
                "evidenceSnapshot": self.snapshot, "assessments": assessments,
                "closures": closures, "problems": self.repo.problems}


def markdown(report):
    rev = report["revision"]
    versions = sorted({str(a["assessment"].get("policy", {}).get("version", "?"))
                       for a in report["assessments"]}) or ["?"]
    lines = [f"# Placement baseline at `{rev[:7]}`", "",
             f"Generated by `scripts/placement-collect.py report` from commit `{rev}` and the "
             "artifacts of the experiments workflow at that commit. Every verdict is that of "
             f"`lake exe assess` (governance/) under policy version {', '.join(versions)}. "
             "A gap is the expected state of a baseline: this record says what the evidence "
             "shows, not what to do about it.", "", "## Assessments", "",
             "| Unit | Destination | Outcome | Gaps |", "|---|---|---|---|"]
    for a in report["assessments"]:
        gaps = a["assessment"].get("gaps", [])
        text = "; ".join(f"{g['criterion']} {g['reason']}" for g in gaps) or "none"
        lines.append(f"| `{a['unit']}` | {a['destination']} | {a['outcome']} | {text} |")
    lines += ["", "## Dependency closures", "",
              "Each Lean package of an experiment, against each destination with a closure "
              "rule. `forbidden` lists the packages it reaches that the destination does not "
              "allow; `incomplete` those it reaches without knowing what they require.", "",
              "| Package | evidentc-core | evident-std-core | shared-math |", "|---|---|---|---|"]
    by_pkg = {}
    for c in report["closures"]:
        cell = c["verdict"] + (f" ({', '.join(c['packages'])})" if c["packages"] else "")
        by_pkg.setdefault(c["package"], {})[c["destination"]] = cell
    for pkg, cells in by_pkg.items():
        lines.append(f"| `{pkg}` | " + " | ".join(cells.get(d, "") for d in CLOSURE_CRITERIA) + " |")
    lines += ["", "## Problems", "",
              "What the collection could not read, or read as out of date. Each one leaves the "
              "facts it concerns unknown, never absent.", ""]
    lines += [f"- {p}" for p in report["problems"]] or ["None."]
    return "\n".join(lines) + "\n"


def options(args, names):
    found, rest = {}, []
    it = iter(args)
    for a in it:
        if a in names:
            try:
                found[a] = next(it)
            except StopIteration:
                raise Failure(f"{a} needs a value") from None
        else:
            rest.append(a)
    return found, rest


def main(argv):
    opts, args = options(argv[1:], {"--assess", "--approvals", "--authorized", "--snapshot"})
    kwargs = {"assess": opts.get("--assess"), "approvals": opts.get("--approvals"),
              "authorized": [a for a in opts.get("--authorized", "").split(",") if a],
              "snapshot": opts.get("--snapshot")}
    if not args:
        raise Failure(__doc__.split("\n\n")[1])
    command, args = args[0], args[1:]
    if command == "deps" and len(args) == 1:
        repo = Repo(args[0])
        print(json.dumps(repo.facts(), indent=1, ensure_ascii=False))
        report_problems(repo)
    elif command == "graph" and len(args) == 3:
        c = Collector(args[0], **kwargs)
        print(json.dumps(c.repo.graph(find_unit(c.units, args[1]), args[2]), indent=1))
        report_problems(c.repo)
    elif command == "evidence" and len(args) == 4:
        c = Collector(args[0], evidence_dir=args[1], **kwargs)
        request, _ = c.request(find_unit(c.units, args[2]), args[3])
        print(json.dumps(request, indent=1, ensure_ascii=False))
        report_problems(c.repo)
    elif command == "report" and len(args) == 3:
        c = Collector(args[0], evidence_dir=args[1], **kwargs)
        report = c.report()
        out = Path(args[2])
        out.mkdir(parents=True, exist_ok=True)
        (out / "report.json").write_text(json.dumps(report, indent=1, ensure_ascii=False) + "\n")
        (out / "report.md").write_text(markdown(report))
        report_problems(c.repo)
    else:
        raise Failure("usage: " + __doc__.split("\n\n")[1].replace("Usage:\n", ""))
    return 0


def report_problems(repo):
    for p in repo.problems:
        print(f"problem: {p}", file=sys.stderr)


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except Failure as e:
        print(f"error: {e}", file=sys.stderr)
        sys.exit(2)
