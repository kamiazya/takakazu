#!/usr/bin/env python3
"""Injected changes (negative controls) for select.py, on scratch commits that no branch holds.

Usage: python3 -P research/selector-shadow/controls.py [BASE]     (default HEAD)

Each control writes a commit whose parent is BASE with `git commit-tree` and a temporary index
(GIT_INDEX_FILE), so the working tree, the index and every branch stay as they are; only loose
objects are added to the object store. For each control the oracle states which jobs a full run
would exercise with the change, computed independently of select.py:
  * Lean import edges from Lean's own header parser (`lean --deps-json`, which elaborates and
    builds nothing), module -> file by the package directories of the lakefile.toml requires;
  * the jobs whose check.sh runs `lake build` at the repository root (strict semantics only);
  * for scripts, the jobs whose own directory names the script (grep, documents *.md excluded);
  * for a Lake manifest/toolchain of a package, the packages that require it, transitively;
  * the rule "unknown path, toolchain, root Lake file: everything".
A false negative is an oracle job that the selector does not select. Each control is run with
the real selector (precise, strict) and with three deliberately broken ones, which must miss
at least one oracle job on at least one control (the controls are live).
Writes data/controls.json.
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

HERE = Path(__file__).resolve().parent
REPO = str(HERE.parents[1])
spec = importlib.util.spec_from_file_location("selector", HERE / "select.py")
selector = importlib.util.module_from_spec(spec)
spec.loader.exec_module(selector)


def git(*args, env=None, input=None):
    return subprocess.run(["git", "-C", REPO, *args], check=True, capture_output=True,
                          env=env, input=input).stdout.decode().strip()


def scratch_commit(base, edits, message):
    """edits: {path: bytes | None (delete)}; returns the sha of a commit not on any branch."""
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, GIT_INDEX_FILE=os.path.join(tmp, "index"))
        git("read-tree", base, env=env)
        for path, data in edits.items():
            if data is None:
                git("update-index", "--force-remove", path, env=env)
            else:
                blob = subprocess.run(["git", "-C", REPO, "hash-object", "-w", "--stdin"], input=data,
                                      capture_output=True, check=True).stdout.decode().strip()
                git("update-index", "--add", "--cacheinfo", f"100644,{blob},{path}", env=env)
        tree = git("write-tree", env=env)
    env = dict(os.environ, GIT_AUTHOR_NAME="control", GIT_AUTHOR_EMAIL="control@invalid",
               GIT_COMMITTER_NAME="control", GIT_COMMITTER_EMAIL="control@invalid",
               GIT_AUTHOR_DATE="2026-12-16T00:00:00Z", GIT_COMMITTER_DATE="2026-12-16T00:00:00Z")
    return git("commit-tree", tree, "-p", base, "-m", message, env=env)


def show(rev, path):
    return subprocess.run(["git", "-C", REPO, "show", f"{rev}:{path}"], capture_output=True, check=True).stdout


# --- the oracle ------------------------------------------------------------------------------
class Oracle:
    def __init__(self, rev):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        data = subprocess.run(["git", "-C", REPO, "archive", "--format=tar", rev], capture_output=True,
                              check=True).stdout
        subprocess.run(["tar", "-x", "-C", str(self.root)], input=data, check=True)
        self.files = set(git("ls-tree", "-r", "--name-only", rev).splitlines())
        self.jobs = {}
        for f in self.files:
            m = re.fullmatch(r"experiments/([^/]+)/check\.sh", f)
            if m:
                self.jobs[f"check:{m.group(1)}"] = f"experiments/{m.group(1)}"
        wf = (self.root / ".github/workflows/experiments.yml").read_text()
        for job, body in re.findall(r"\n  ([a-z][\w-]*):\n((?:    .*\n|\s*\n)+)", wf):
            d = re.search(r"SUITE_DIR: (\S+)", body) or re.search(r"bash ([\w/.-]+)/check\.sh", body)
            if d and job != "check":
                self.jobs[job] = d.group(1)
        self.requires = {}
        for f in self.files:
            if f.endswith("lakefile.toml"):
                d = os.path.dirname(f)
                reqs = tomllib.loads((self.root / f).read_text()).get("require", [])
                paths = [os.path.normpath(os.path.join(d, r["path"])) for r in reqs if "path" in r]
                self.requires[d] = ["" if q == "." else q for q in paths]
        self.deps_cache = {}

    def package(self, f):
        return max((d for d in self.requires if d == "" or f.startswith(d + "/")), key=len)

    def search(self, pkg):
        out, todo = [], [pkg]
        while todo:
            p = todo.pop(0)
            if p not in out:
                out.append(p)
                todo += self.requires.get(p, [])
        return out

    def imports(self, f):
        if f not in self.deps_cache:
            p = subprocess.run(["lean", "--deps-json", str(self.root / f)], capture_output=True, text=True,
                               env=dict(os.environ, MALLOC_ARENA_MAX="2"))
            mods = [i["module"] for e in json.loads(p.stdout)["imports"] for i in e["result"]["imports"]]
            out = []
            for m in mods:
                rel = m.replace(".", "/") + ".lean"
                for pkg in self.search(self.package(f)):
                    cand = f"{pkg}/{rel}" if pkg else rel
                    if cand in self.files:
                        out.append(cand)
                        break
                else:
                    if m.split(".")[0] not in ("Init", "Lean", "Std", "Lake", "Mathlib", "Batteries", "Aesop",
                                               "Qq", "Plausible"):
                        out.append("UNRESOLVED:" + m)
            self.deps_cache[f] = out
        return self.deps_cache[f]

    def lean_closure(self, job):
        d = self.jobs[job]
        todo = [f for f in self.files if f.startswith(d + "/") and f.endswith(".lean")]
        seen = set()
        while todo:
            f = todo.pop()
            if f in seen:
                continue
            seen.add(f)
            if not f.startswith("UNRESOLVED:"):
                todo += self.imports(f)
        return seen

    def root_builders(self):
        out = {"library"}
        for job, d in self.jobs.items():
            text = (self.root / d / "check.sh").read_text()
            if re.search(r"cd \.\./\.\.(/std)? && (\$\w+ )*lake build", text):
                out.add(job)
        return out

    def package_dependents(self, d):
        return {job for job, jd in self.jobs.items() if d in self.search(jd)}


def lean_change_oracle(oracle, path, strict):
    """Jobs that compile `path` (by imports) or own it; library for a shared module; in strict mode
    every root builder."""
    jobs = {j for j in oracle.jobs if path in oracle.lean_closure(j)}
    if path.startswith(("Evidentc", "std/")):
        jobs.add("library")
        if strict:
            jobs |= oracle.root_builders()
    return jobs


def main(argv):
    base = git("rev-parse", argv[1] if len(argv) > 1 else "HEAD")
    oracle = Oracle(base)
    everything = set(oracle.jobs) | set(selector.ALWAYS)
    controls = []

    def control(name, edits, oracle_precise, oracle_strict, note):
        sha = scratch_commit(base, edits, f"control: {name}")
        controls.append({"name": name, "commit": sha, "edits": sorted(edits), "note": note,
                         "oracle": {"precise": sorted(oracle_precise), "strict": sorted(oracle_strict)}})

    # C1: an axiom and a changed theorem in a module that experiments reach only transitively.
    for path in ("Evidentc/Ir/Rename.lean", "std/Evident/Verification/Assurance.lean"):
        text = show(base, path) + b"\n\naxiom controlInjectedAxiom : (1 : Nat) = 2\n" \
            b"theorem controlUsesAxiom : (1 : Nat) = 2 := controlInjectedAxiom\n"
        control(f"axiom injected into {path}", {path: text},
                lean_change_oracle(oracle, path, False), lean_change_oracle(oracle, path, True),
                "a new axiom and a theorem that depends on it; every job that compiles the module "
                "reports changed axioms")
    # C2: stale manifests.
    m = json.loads(show(base, "lake-manifest.json"))
    m["packages"] = m["packages"] + [{"type": "path", "scope": "", "name": "stale", "manifestFile":
                                      "lake-manifest.json", "inherited": False, "dir": "./stale",
                                      "configFile": "lakefile.toml"}]
    control("stale root lake-manifest.json", {"lake-manifest.json": json.dumps(m).encode()},
            everything, everything, "the root manifest names a package the lakefile does not")
    p = "experiments/two-sum/lake-manifest.json"
    m = json.loads(show(base, p))
    m["packages"][0]["dir"] = "./../../stale"
    deps = oracle.package_dependents("experiments/two-sum")
    control("stale experiment lake-manifest.json", {p: json.dumps(m).encode()}, deps, deps,
            "two-sum's manifest points evidentc elsewhere; two-sum and every package requiring it read it")
    # C3: toolchain bumps.
    control("lean-toolchain bump", {"lean-toolchain": b"leanprover/lean4:v4.37.0\n"}, everything, everything,
            "the root toolchain")
    p = "experiments/fixed-point/lean-toolchain"
    deps = oracle.package_dependents("experiments/fixed-point")
    control("experiment lean-toolchain bump", {p: b"leanprover/lean4:v4.37.0\n"}, deps, deps,
            "fixed-point's toolchain; its dependents build it")
    # C4: unclassified paths.
    for p in ("weird/place/odd.cfg", ".agents/notes.txt", "experiments/stray.txt", "Evidentc/notes.txt"):
        control(f"new unclassified file {p}", {p: b"x = 1\n"}, everything, everything,
                "no rule classifies it: everything")
    # C5: shared scripts.
    for script in ("scripts/cost-check.py", "scripts/f32_results.rs", "scripts/check-generated.sh",
                   "scripts/check-axioms.py"):
        named = {job for job, d in oracle.jobs.items()
                 if subprocess.run(["grep", "-rqF", "--exclude=*.md", script.split("/")[1], str(oracle.root / d)]).returncode == 0}
        text = show(base, script) + b"\n# control\n"
        control(f"shared script {script} changed", {script: text}, named, named,
                "the jobs whose directory names the script")
    # C6: renamed and deleted modules (importers break).
    old, new = "Evidentc/Ir/Rename.lean", "Evidentc/Ir/Rename2.lean"
    control(f"module renamed {old} -> {new} (importers not updated)", {old: None, new: show(base, old)},
            lean_change_oracle(oracle, old, False), lean_change_oracle(oracle, old, True),
            "every job that imports the old module fails to build")
    p = "std/Evident/Verification/Contract.lean"
    control(f"module deleted {p}", {p: None}, lean_change_oracle(oracle, p, False),
            lean_change_oracle(oracle, p, True), "every job that imports it fails to build")
    # C7, C8: local changes.
    p = "tests/library/axioms/Evidentc.Claim.txt"
    if p in oracle.files:
        control("library axiom shard edited", {p: show(base, p) + b"'X' does not depend on any axioms\n"},
                {"library"}, {"library"}, "only the library job reads its shards")
    p = "experiments/two-sum/check_vectors.py"
    named = {job for job, d in oracle.jobs.items() if d == "experiments/two-sum"
             or subprocess.run(["grep", "-rqE", "--exclude=*.md", r"\.\./two-sum|experiments/two-sum", str(oracle.root / d)]).returncode == 0}
    control("experiment-local script changed", {p: show(base, p) + b"\n# control\n"}, named, named,
            "two-sum, and the experiments whose files name ../two-sum")

    variants = [("precise", set(), False), ("strict", set(), False),
                ("precise", set(), True), ("precise", {"unclassified_nothing"}, False),
                ("precise", {"head_only"}, False)]
    for c in controls:
        c["results"] = []
        for mode, faults, drop in variants:
            selector.FAULTS.clear()
            selector.FAULTS.update(faults)
            r = selector.run(REPO, base, c["commit"], modes=(mode,), drop_transitive=drop)[mode]
            want = set(c["oracle"][mode])
            got = set(r["selected"])
            label = mode + ("+drop_transitive" if drop else "") + "".join("+" + f for f in sorted(faults))
            c["results"].append({"selector": label, "selected": len(got), "everything": r["everything"],
                                 "missed": sorted(want - got), "extra": sorted(got - want - set(selector.ALWAYS)),
                                 "seconds": r["seconds"]})
        selector.FAULTS.clear()
        print(c["name"])
        for res in c["results"]:
            print(f"   {res['selector']:38s} selected={res['selected']:3d} missed={res['missed']} "
                  f"extra={len(res['extra'])}")
    out = {"base": base, "universe": sorted(everything), "controls": controls}
    (HERE / "data" / "controls.json").write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main(sys.argv)
