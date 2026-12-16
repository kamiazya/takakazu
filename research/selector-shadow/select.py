#!/usr/bin/env python3
"""Report-only selector of the jobs of .github/workflows/experiments.yml that a change can affect.

Usage:
  select.py [--repo DIR] [--mode precise|strict] [--drop-transitive] BASE HEAD
  select.py self-test

It reads two commits of the repository (never the working tree), computes the paths changed
between the merge base of BASE and HEAD and HEAD (a rename is its two paths), builds a
dependency graph on the merge-base tree and on the head tree, and selects, on each graph, every
job that reaches a changed path; the result is the union, restricted to the jobs of the head
tree. It prints one JSON object. It changes nothing and decides nothing.

Jobs: `check:<name>` for experiments/<name>/check.sh, and the suite jobs of experiments.yml
(`library`, `governance`, `ir-fuzz`, ... , each found as the directory whose check.sh the job
runs). `discover`, `placement-report`, `experiments` and `governance` are always selected (the
first three have no check of their own; governance reads every tracked lakefile, manifest,
unit and experiment, so it is cheaper to keep it than to model it).

Edges (job -> path it reads):
  E1 own directory: every tracked file under the job's directory.
  E2 Lake path requires: the whole directory of a required experiment/test package, and, for
     the root package (evidentc) and std (evident), the Lean modules reached by E3.
  E3 Lean imports: the reverse-transitive closure of `import` lines of every .lean file the
     job reaches, resolved package by package along the requires (own package first).
  E4 Textual references in every non-binary file the job reaches: `../`-relative paths,
     root-relative paths (scripts/, tests/, experiments/, std/, Evidentc/, governance/,
     acceptance/, docs/), and bare names of files in scripts/ inside a reached script.
  E5 Whole-library build: a check.sh that runs `lake build` in the repository root or in std/
     builds every module of Evidentc and evident (the globs of the root lakefile). In --mode
     strict every such job reads every module. In --mode precise only the `library` job does,
     and the others rely on assumption A1: a failure of that build is a failure of the library
     job, which runs the same command on the same tree and is always selected for it.
  W  Wide: text that reaches outside its directory without naming where (the UNRESOLVED
     patterns of scripts/experiments-matrix.py, plus `scripts/$x`-style references), an
     import that resolves nowhere, or a lakefile.lean: the job reads everything.

Changed paths, in order:
  G  global (select everything): toolchain, root and std lakefile/manifest/toolchain,
     .github/**, .gitignore, .gitattributes, a script that the workflow itself runs, and any
     path that is not a plain relative path.
  R  read by a job (an edge above reaches it): those jobs (and `library` for an Evidentc/std
     module in precise mode, by E5).
  D  document no check reads: docs/**.md|svg, README.md, CONTRIBUTING.md, SECURITY.md,
     LICENSE, OUTPUT-EXCEPTION.md, AGENTS.md, experiments/README.md, docs/placement-policy.md
     (the last three are read by governance, which is always selected).
  O  read only by another workflow: acceptance/**, tests/gpu-conformance/**,
     docs/experiment-acceptance-policy.md (when no job of experiments.yml reaches them).
  U  anything else is unclassified: select everything.
"""
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile
import time
import tomllib
from pathlib import Path

ALWAYS = ("discover", "placement-report", "experiments", "governance")
GLOBAL_FILES = {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "lakefile.lean",
                "std/lean-toolchain", "std/lakefile.toml", "std/lake-manifest.json",
                ".gitignore", ".gitattributes"}
GLOBAL_DIRS = (".github/",)
DOC_FILES = {"README.md", "CONTRIBUTING.md", "SECURITY.md", "LICENSE", "OUTPUT-EXCEPTION.md",
             "AGENTS.md", "experiments/README.md", "docs/placement-policy.md"}
DOC_DIRS = ("docs/",)
DOC_SUFFIXES = (".md", ".svg")
OTHER_WORKFLOW = ("acceptance/", "tests/gpu-conformance/", "docs/experiment-acceptance-policy.md")
EXTERNAL_MODULE_ROOTS = {"Init", "Lean", "Std", "Lake", "Mathlib", "Batteries", "Aesop", "Qq",
                         "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient", "Cli"}
ROOT_PKG, STD_PKG = "", "std"
# Deliberate faults for the liveness controls (controls.py); empty in every real use.
#   unclassified_nothing: rule U selects nothing instead of everything.
#   head_only: the merge-base graph is not built (deleted and renamed paths lose their readers).
FAULTS = set()
SHARED_LEAN_PREFIXES = ("Evidentc/", "Evidentc.lean", "std/Evident", "std/EvidentStd")

RELATIVE = re.compile(r"(?<![\w./$-])((?:\.\./)+[\w.+-]*(?:/[\w.+-]+)*)")
ROOTED = re.compile(r"(?<![\w.-])((?:scripts|tests|experiments|std|Evidentc|governance|acceptance|docs)"
                    r"/[\w.+-]+(?:/[\w.+-]+)*)")
SCRIPTS_WILD = re.compile(r"(?<![\w.-])scripts/[$*{\[?%(]")
# Shared scripts whose reach-anywhere text was read and bounded by hand: tested-claims.py
# climbs only to .github/workflows/experiments.yml (a global path) and otherwise opens the
# paths given to it, which the caller's text and the `record`/`@NAME` lines of
# tested-claims.txt name (both edges below).
# tests/library/axioms_shards.py climbs to the root only to run scripts/check-axioms.py.
BOUNDED_SCRIPTS = {"scripts/tested-claims.py": [".github/workflows/experiments.yml"],
                   "tests/library/axioms_shards.py": ["scripts/check-axioms.py"]}
CLAIM_TEMPLATE = re.compile(r"\t@([a-z0-9][a-z0-9-]*)\s*$", re.M)
ROOT_BUILD = re.compile(r"cd\s+\.\./\.\.\s*(?:&&|;|\n)\s*(?:\$\w+\s+)*lake\s+build|"
                        r"cd\s+\"?\$root\"?\s*&&\s*lake\s+build|"
                        r"cd\s+\.\./\.\./std\s*(?:&&|;)\s*lake\s+build|"
                        r"lake\s+build\b[^\n]*(?:-d|--dir)\s+\.\./\.\.")


def load_unresolved(matrix_path):
    """UNRESOLVED and ANY_SIBLING of scripts/experiments-matrix.py (read, never edited)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("experiments_matrix", matrix_path)
    module = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(module)
    return module.UNRESOLVED, module.ANY_SIBLING


def git(repo, *args):
    return subprocess.run(["git", "-C", repo, *args], check=True, capture_output=True).stdout


def materialize(repo, rev, dest):
    """The tracked tree of `rev` under `dest` (git archive; no working tree is touched)."""
    data = git(repo, "archive", "--format=tar", rev)
    with tempfile.TemporaryFile() as handle:
        handle.write(data)
        handle.seek(0)
        with tarfile.open(fileobj=handle) as tar:
            tar.extractall(dest, filter="data")
    files = [p.decode() for p in git(repo, "ls-tree", "-r", "--name-only", "-z", rev).split(b"\0") if p]
    return set(files)


def strip_lean(src):
    """Lean source without comments (nested block comments, line comments)."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = n if j < 0 else j; continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1]); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)


def lean_imports(src):
    """The modules of the header's import lines (comments removed; stops at the first command)."""
    mods = []
    for line in strip_lean(src).split("\n"):
        t = line.strip()
        if not t or t in ("module", "prelude"):
            continue
        m = re.match(r"(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)$", t)
        if not m:
            break
        mods += m.group(1).split()
    return mods


def python_code(src):
    """Python source without comments and docstrings (ast.unparse), or the text if it does not parse."""
    import ast
    try:
        tree = ast.parse(src)
    except (SyntaxError, ValueError):
        return src
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            body = node.body
            if body and isinstance(body[0], ast.Expr) and isinstance(getattr(body[0], "value", None), ast.Constant) \
                    and isinstance(body[0].value.value, str):
                body[0] = ast.Pass()
    return ast.unparse(tree)


class Graph:
    """File-level dependency graph of one tree. Nodes are tracked paths, `dir:<d>` (every file
    under d, and the packages its lakefile requires), `WIDE:<reason>` and `SHARED` (every
    module of Evidentc and evident)."""

    def __init__(self, root, files, mode, unresolved, any_sibling, drop_transitive=False):
        self.root, self.files, self.mode = Path(root), set(files), mode
        self.unresolved, self.any_sibling = unresolved, any_sibling
        self.drop_transitive = drop_transitive
        self.dirs, self.children = set(), {}
        for f in self.files:
            parts = f.split("/")
            for i in range(1, len(parts)):
                d = "/".join(parts[:i])
                self.dirs.add(d)
                self.children.setdefault(d, []).append(f)
        self.text_cache = {}
        self.packages = self._packages()
        self.jobs = self._jobs()
        self.workflow_scripts = self._workflow_scripts()
        self.shared = sorted(f for f in self.files if f.endswith(".lean") and f.startswith(SHARED_LEAN_PREFIXES))
        self.edge_cache = {}
        self.deps, self.wide, self.parent = {}, {}, {}
        for job, directory in self.jobs.items():
            self.deps[job], self.wide[job], self.parent[job] = self._closure(job, directory)

    def text(self, path):
        if path not in self.text_cache:
            try:
                raw = (self.root / path).read_bytes()
                self.text_cache[path] = None if b"\0" in raw[:8192] else raw.decode("utf-8", "replace")
            except OSError:
                self.text_cache[path] = None
        return self.text_cache[path]

    def _packages(self):
        """dir -> list of required path-package dirs; None for an unreadable lakefile."""
        packages = {}
        for f in self.files:
            name = f.rsplit("/", 1)[-1]
            if name not in ("lakefile.toml", "lakefile.lean"):
                continue
            directory = f.rsplit("/", 1)[0] if "/" in f else ""
            if name == "lakefile.lean":
                packages[directory] = None
                continue
            try:
                requires = tomllib.loads(self.text(f) or "").get("require", [])
            except (tomllib.TOMLDecodeError, TypeError):
                packages[directory] = None
                continue
            reqs = []
            for r in requires:
                if "path" in r:
                    q = os.path.normpath(os.path.join(directory, r["path"]))
                    reqs.append("" if q == "." else q)
            if directory not in packages:
                packages[directory] = reqs
        return packages

    def _jobs(self):
        jobs = {}
        for f in self.files:
            m = re.fullmatch(r"experiments/([^/]+)/check\.sh", f)
            if m:
                jobs[f"check:{m.group(1)}"] = f"experiments/{m.group(1)}"
        workflow = self.text(".github/workflows/experiments.yml") or ""
        for block in re.split(r"\n(?=  [a-z][\w-]*:\s*\n)", workflow):
            head = re.match(r"\s*([a-z][\w-]*):", block)
            if not head or head.group(1) in ("check", "discover", "placement-report", "experiments"):
                continue
            suite = re.search(r"SUITE_DIR:\s*(\S+)", block)
            run = re.search(r"bash\s+(?:\"?\$SUITE_DIR\"?|([\w./-]+))/check\.sh", block)
            directory = suite.group(1) if suite else (run.group(1) if run and run.group(1) else None)
            if directory and f"{directory}/check.sh" in self.files:
                jobs[head.group(1)] = directory
        return jobs

    def _workflow_scripts(self):
        workflow = self.text(".github/workflows/experiments.yml") or ""
        return {s for s in ROOTED.findall(workflow) if s.startswith("scripts/") and s in self.files}

    def package_of(self, path):
        best = None
        for directory in self.packages:
            if directory == "" or path.startswith(directory + "/"):
                if best is None or len(directory) > len(best):
                    best = directory
        return best

    def package_closure(self, pkg):
        seen, queue = [], [pkg]
        while queue:
            p = queue.pop(0)
            if p in seen:
                continue
            seen.append(p)
            queue += self.packages.get(p) or []
        return seen

    def resolve_import(self, module, from_file):
        pkg = self.package_of(from_file)
        rel = module.replace("\u00ab", "").replace("\u00bb", "").replace(".", "/") + ".lean"
        for p in (self.package_closure(pkg) if pkg is not None else []):
            candidate = f"{p}/{rel}" if p else rel
            if candidate in self.files:
                return candidate
        if module.split(".")[0] in EXTERNAL_MODULE_ROOTS:
            return "external"
        return None

    # --- edges --------------------------------------------------------------------------
    def edges(self, node):
        if node not in self.edge_cache:
            self.edge_cache[node] = self._edges(node)
        return self.edge_cache[node]

    def _edges(self, node):
        out = []
        if node.startswith("WIDE:"):
            return out
        if node == "SHARED":
            return list(self.shared)
        if node.startswith("dir:"):
            d = node[4:]
            out += sorted(self.children.get(d, []))
            if self.packages.get(d, []) is None:
                out.append(f"WIDE:{d}/lakefile.lean cannot be read for dependencies")
            for req in self.packages.get(d) or []:
                if req in (ROOT_PKG, STD_PKG):
                    continue  # the shared packages: reached module by module (E3), or by E5
                out.append(f"dir:{req}")
            return out
        f = node
        if f in GLOBAL_FILES or f.startswith(GLOBAL_DIRS):
            return out  # a change to it selects everything (rule G); what it reads is not followed
        src = self.text(f)
        if f.endswith(".lean") and src is not None:
            if not (self.drop_transitive and f.startswith(SHARED_LEAN_PREFIXES)):
                for module in lean_imports(src):
                    target = self.resolve_import(module, f)
                    if target is None:
                        out.append(f"WIDE:{f} imports {module}, which resolves to no file")
                    elif target != "external":
                        out.append(target)
        if src is None or f.endswith(".md"):
            return out
        here = f.rsplit("/", 1)[0] if "/" in f else ""
        if f.endswith(".lean"):
            code = strip_lean(src)
            strings = "\n".join(re.findall(r'"((?:[^"\\]|\\.)*)"', code))
            hit = self.any_sibling.search(code)
        else:
            code = python_code(src) if f.endswith(".py") else src
            code = "\n".join(line for line in code.split("\n") if not line.lstrip().startswith(("#", "//")))
            strings = code
            hit = self.unresolved.search(code)
        if hit and f not in BOUNDED_SCRIPTS:
            out.append(f"WIDE:{f} holds {hit.group(0)!r}")
        out += [p for p in BOUNDED_SCRIPTS.get(f, []) if p in self.files]
        if f.endswith("tested-claims.txt"):
            for name in CLAIM_TEMPLATE.findall(src):
                target = os.path.normpath(os.path.join(here, "..", name, "tested-claims.txt"))
                out.append(target if target in self.files else f"WIDE:{f} names @{name}, which is not a file")
        if SCRIPTS_WILD.search(strings):
            out.append("dir:scripts")

        def take(path):
            path = os.path.normpath(path)
            if path.startswith("..") or path.startswith("/") or path == ".":
                return
            if path in self.files:
                out.append(path)
            elif path in self.dirs and path not in ("experiments", "tests", "std", "Evidentc", "scripts",
                                                     "governance", "acceptance", "docs"):
                out.append(f"dir:{path}")

        for rel in RELATIVE.findall(strings):
            take(os.path.join(here, rel))
        for rooted in ROOTED.findall(strings):
            take(rooted)
            take(os.path.join(here, rooted))
        if f.startswith("scripts/"):
            for other in self.children.get("scripts", []):
                if other != f:
                    name = other.split("/", 1)[1]
                    if re.search(r"(?<![\w.-])" + re.escape(name) + r"(?![\w-])", strings):
                        out.append(other)
        return out

    def _closure(self, job, directory):
        start = [f"dir:{directory}"]
        check = self.text(f"{directory}/check.sh") or ""
        builds_root = bool(ROOT_BUILD.search(check)) or job == "library"
        if builds_root and (self.mode == "strict" or job == "library"):
            start.append("SHARED")  # E5
        parent = {n: None for n in start}
        queue = list(start)
        while queue:
            n = queue.pop()
            for m in self.edges(n):
                if m not in parent:
                    parent[m] = n
                    queue.append(m)
        deps = {n for n in parent if not n.startswith(("dir:", "WIDE:")) and n != "SHARED"}
        wide = sorted(n[5:] for n in parent if n.startswith("WIDE:"))
        return deps, wide, parent

    def why(self, job, node):
        chain, n = [], node
        while n is not None:
            chain.append(n)
            n = self.parent[job].get(n)
        return list(reversed(chain))

    def readers(self, path):
        return {job for job, deps in self.deps.items() if path in deps}


def classify(path, graphs):
    """(rule, jobs or None for everything, reason)."""
    parts = path.split("/")
    if not path or path.startswith("/") or "" in parts or "." in parts or ".." in parts:
        return "G", None, "not a plain relative path"
    if path in GLOBAL_FILES or path.startswith(GLOBAL_DIRS):
        return "G", None, "toolchain, root/std Lake configuration or workflow"
    for g in graphs:
        if path in g.workflow_scripts:
            return "G", None, "a script that the workflow itself runs"
    jobs = set()
    for g in graphs:
        jobs |= g.readers(path)
        if g.mode == "precise" and path.endswith(".lean") and path.startswith(SHARED_LEAN_PREFIXES):
            if "library" in g.jobs:
                jobs.add("library")
    if jobs:
        return "R", jobs, "read by " + ", ".join(sorted(jobs))
    if path in DOC_FILES or (path.startswith(DOC_DIRS) and path.endswith(DOC_SUFFIXES)):
        return "D", set(), "a document no check reads"
    if path.startswith(OTHER_WORKFLOW):
        return "O", set(), "read only by another workflow"
    if "unclassified_nothing" in FAULTS:
        return "U", set(), "unclassified (FAULT: selects nothing)"
    return "U", None, "unclassified"


def changed_paths(repo, base, head):
    mb = git(repo, "merge-base", base, head).decode().strip()
    listing = git(repo, "diff", "--name-only", "--no-renames", "-z", mb, head)
    return mb, sorted(p.decode() for p in listing.split(b"\0") if p)


def run(repo, base, head, modes=("precise",), drop_transitive=False, matrix=None, changed=None):
    """One result per mode (dict mode -> result). `changed`, when given, replaces the diff and
    `base` is then used as the merge base."""
    t0 = time.monotonic()
    matrix = matrix or str(Path(__file__).resolve().parents[2] / "scripts" / "experiments-matrix.py")
    unresolved, any_sibling = load_unresolved(matrix)
    if changed is None:
        mb, changed = changed_paths(repo, base, head)
    else:
        mb = base
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        trees = []
        for label, rev in (("base", mb), ("head", head)):
            d = os.path.join(tmp, label)
            os.mkdir(d)
            trees.append((d, materialize(repo, rev, d)))
        setup = time.monotonic() - t0
        for mode in modes:
            t1 = time.monotonic()
            graphs = [Graph(d, files, mode, unresolved, any_sibling, drop_transitive) for d, files in trees
                      if not ("head_only" in FAULTS and d.endswith("base"))]
            if len(graphs) == 1:
                graphs = [graphs[0], graphs[0]]
            results[mode] = decide_selection(base, head, mb, mode, drop_transitive, changed, graphs)
            results[mode]["seconds"] = round(setup + time.monotonic() - t1, 2)
    return results


def decide_selection(base, head, mb, mode, drop_transitive, changed, graphs):
    head_graph = graphs[1]
    universe = set(head_graph.jobs) | set(ALWAYS)
    selected, everything, reasons = set(ALWAYS), False, []
    for path in changed:
        rule, jobs, why = classify(path, graphs)
        reasons.append({"path": path, "rule": rule, "why": why})
        if jobs is None:
            everything = True
        else:
            selected |= jobs
    wide = {j: w[0] for j, w in head_graph.wide.items() if w}
    if changed and not everything:
        selected |= set(wide)  # a job that reads everything is selected by any change
    if not changed:
        everything, reasons = True, [{"path": None, "rule": "U", "why": "no changed path"}]
    final = universe if everything else (selected & universe)
    return {"base": base, "head": head, "merge_base": mb, "mode": mode, "drop_transitive": drop_transitive,
            "changed": len(changed), "everything": everything, "selected": sorted(final),
            "universe": sorted(universe), "wide": wide, "reasons": reasons}


def main(argv):
    args = argv[1:]
    repo, mode, drop = ".", "precise", False
    rest = []
    while args:
        a = args.pop(0)
        if a == "--repo":
            repo = args.pop(0)
        elif a == "--mode":
            mode = args.pop(0)
        elif a == "--drop-transitive":
            drop = True
        else:
            rest.append(a)
    if len(rest) != 2 or mode not in ("precise", "strict"):
        print(__doc__, file=sys.stderr)
        return 2
    print(json.dumps(run(repo, rest[0], rest[1], (mode,), drop)[mode], indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
