#!/usr/bin/env python3
"""The controls of the acceptance evaluator and its collector (H4b of the plan).

Usage: selftest.py [--accept PATH]

PATH is the `accept` executable of this package (default: .lake/build/bin/accept beside this
script; build it with `lake build` first). It checks, and exits with 1 when any differs:

1. The policy digest compiled into the evaluator (Acceptance.policyDigest, printed by every
   decision) is the SHA-256 of docs/experiment-acceptance-policy.md of this checkout.
2. The fact controls of controls/facts.json: each facts document is decided by `accept`, and
   the decision must have exactly the eligibility, the map of not-met requirements to their
   outcome, the presence of structural problems and the exit status that the control names.
3. The repository controls below: a small git repository is built in a temporary directory
   (the policy, the classifier and the lint copied from this checkout, an existing experiment
   `alpha` made by scripts/new-experiment.py, a workflow and a crate), and a branch is made for
   each control. collect.py collects the change, `accept` decides it, and the decision must
   have exactly the class, the classifier's reason, the set of unmet requirements and the set
   of unknown requirements that the control names. A control rejected for another reason than
   the one it seeds therefore fails. Each decision must also record the digests of the
   classifier and the evaluator (acceptance/, copied into the repository) that collect.py read.
4. For the positive repository controls, which are not eligible today because facts that need
   a trusted run are unknown: the same document with those facts fed as met (and the unknown
   signals as absent) is eligible. It prints which facts that took.

Run with `python3 -I`. Standard library only.
"""

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
COLLECT = HERE / "collect.py"
REQS = ["A-class", "A-revision", "A-checks", "A-run", "A-axioms", "A-binding", "A-observed",
        "A-reproducible", "A-oracle", "A-generated", "A-closure", "A-license", "A-existing",
        "A-resources", "A-record", "A-environment"]
# What collect.py cannot establish today for a new experiment with an Axioms.lean: every fact
# that needs a trusted run or the platform's record. A-resources and A-record are met from
# data; A-class is the class.
STAGE_UNKNOWN = set(REQS) - {"A-class", "A-resources", "A-record"}
IDENT = {"GIT_AUTHOR_NAME": "control", "GIT_AUTHOR_EMAIL": "control@invalid",
         "GIT_COMMITTER_NAME": "control", "GIT_COMMITTER_EMAIL": "control@invalid",
         "GIT_AUTHOR_DATE": "2026-12-04T00:00:00Z", "GIT_COMMITTER_DATE": "2026-12-04T00:00:00Z",
         "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1", "LC_ALL": "C",
         "PATH": os.environ.get("PATH", os.defpath)}
README = """# {name}

## Question

Does the control behave as seeded?

## Result

Supported.

## Scope

The scratch repository of the self-test.

## Limitations

None beyond the scope.
"""


def decide(accept, document_text):
    done = subprocess.run([str(accept), "-"], input=document_text.encode(), capture_output=True,
                          check=False)
    return done.returncode, json.loads(done.stdout)


def outcomes(decision):
    return {r["requirement"]: r["outcome"] for r in decision.get("requirements", [])}


def not_met(decision):
    return {k: v for k, v in outcomes(decision).items() if v not in ("met", "not-applicable")}


# ---------------------------------------------------------------------------------------
# Fact controls.

def materialize(positives, control):
    patch = control["patch"]
    if "raw" in patch:
        return patch["raw"]
    if "repeat_key" in patch:  # the key, once with this value, before the document's own
        key, value = patch["repeat_key"]
        rest = materialize(positives, {**control, "patch": {}})
        return "{" + json.dumps(key) + ": " + json.dumps(value) + ", " + rest[1:]
    doc = json.loads(json.dumps(positives[control["from"]]))
    if "class" in patch:
        doc["class"] = patch["class"]
    for key, value in patch.get("set", {}).items():
        doc[key] = value
    for key, value in patch.get("set_context", {}).items():
        doc["context"][key] = value
    for req, value in patch.get("facts", {}).items():
        doc["facts"] = [f for f in doc["facts"] if f["requirement"] != req]
        if value is not None:
            doc["facts"].append({"requirement": req, "status": value[0], "reason": value[1]})
    for sig, value in patch.get("signals", {}).items():
        doc["signals"] = [s for s in doc["signals"] if s["signal"] != sig]
        doc["signals"].append({"signal": sig, "value": value[0], "reason": value[1]})
    if "duplicate" in patch:
        doc["facts"] += [f for f in doc["facts"] if f["requirement"] == patch["duplicate"]]
    if "add_fact" in patch:
        r, s, w = patch["add_fact"]
        doc["facts"].append({"requirement": r, "status": s, "reason": w})
    if "add_signal" in patch:
        s, v, w = patch["add_signal"]
        doc["signals"].append({"signal": s, "value": v, "reason": w})
    return json.dumps(doc)


def fact_controls(accept, fail):
    data = json.loads((HERE / "controls" / "facts.json").read_text())
    for control in data["controls"]:
        code, decision = decide(accept, materialize(data["positives"], control))
        want = control["expect"]
        got = {"eligible": decision.get("eligible"), "exit": code, "not_met": not_met(decision),
               "structural": bool(decision.get("structural"))}
        if got != want:
            fail(f"fact control {control['name']!r}: expected {want}, got {got}")
    print(f"fact controls: {len(data['controls'])} run")
    return len(data["controls"])


# ---------------------------------------------------------------------------------------
# Repository controls.

class Repo:
    def __init__(self, path):
        self.path = path

    def git(self, *args):
        done = subprocess.run(["git", "-C", str(self.path), *args], env=IDENT,
                              capture_output=True, check=True)
        return done.stdout.decode().strip()

    def write(self, rel, text, mode=None):
        p = self.path / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
        if mode:
            p.chmod(mode)

    def commit(self, message):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message)
        return self.git("rev-parse", "HEAD")

    def units(self, units):
        """The registry holds exactly `units`, one file each."""
        shutil.rmtree(self.path / "governance" / "units", ignore_errors=True)
        for u in units:
            self.write(f"governance/units/{u['unit']}.json",
                       json.dumps(u, indent=1, ensure_ascii=False) + "\n")

    def experiment(self, name):
        subprocess.run([sys.executable, "-I", str(ROOT / "scripts" / "new-experiment.py"), name,
                        "--root", str(self.path)], check=True, capture_output=True)
        self.write(f"experiments/{name}/README.md", README.format(name=name))


def evaluator_files():
    """The tracked files of acceptance/ in this checkout."""
    out = subprocess.run(["git", "-C", str(ROOT), "ls-files", "-z", "acceptance/"], env=IDENT,
                         capture_output=True, check=True).stdout.decode()
    return sorted(f for f in out.split("\0") if f)


def expected_digests():
    """The digests that collect.py must record for the scratch repository, computed here."""
    def sha(data):
        return "sha256:" + hashlib.sha256(data).hexdigest()
    listing = "".join(f"{sha((ROOT / f).read_bytes())}  {f}\n" for f in evaluator_files())
    return {"classifier": sha((ROOT / "scripts" / "classify-change.py").read_bytes()),
            "evaluator": sha(listing.encode())}


def unit(name, **extra):
    u = {"experiment": name, "unit": f"{name}/package", "destinations": ["retain"],
         "scope": f"The package of {name}."}
    u.update(extra)
    return u


def build(tmp):
    """The scratch repository: base, and one branch per control. Returns (repo, revisions)."""
    repo = Repo(Path(tmp) / "repo")
    repo.path.mkdir()
    repo.git("init", "-q", "-b", "main")
    for rel in ("lean-toolchain", "docs/experiment-acceptance-policy.md", "docs/placement-policy.md",
                "scripts/classify-change.py", "scripts/lint-experiments.py"):
        (repo.path / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / rel, repo.path / rel)
    for rel in evaluator_files():
        (repo.path / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / rel, repo.path / rel)
    repo.write(".github/workflows/experiments.yml", "name: experiments\n")
    repo.write("crates/kit/src/lib.rs", "pub fn kit() {}\n")
    repo.experiment("alpha")
    repo.units([unit("alpha")])
    revs = {"base": repo.commit("base")}

    def branch(name, *steps, start="base"):
        repo.git("checkout", "-q", "-B", name, revs[start])
        for step in steps:
            step()
        revs[name] = repo.commit(name)

    def beta():
        repo.experiment("beta")
        repo.units([unit("alpha"), unit("beta")])

    def append(rel, text):
        def step():
            p = repo.path / rel
            p.write_text(p.read_text() + text)
        return step

    def write(rel, text):
        return lambda: repo.write(rel, text)

    def replace(rel, old, new):
        def step():
            p = repo.path / rel
            text = p.read_text()
            assert old in text, (rel, old)
            p.write_text(text.replace(old, new))
        return step

    branch("new", beta)
    branch("new-later", append("experiments/beta/README.md", "\nMore.\n"), start="new")
    branch("main-later", write("experiments/alpha/NOTES.txt", "a later merge\n"))
    branch("exit-zero", beta, write("experiments/beta/check.sh", "#!/usr/bin/env bash\nexit 0\n"))
    branch("axiom", beta, append("experiments/beta/Beta.lean", "\naxiom cheat : False\n"))
    branch("fetch", beta, replace("experiments/beta/check.sh", "\ncd \"$(dirname \"$0\")\"\n",
                                  "\ncd \"$(dirname \"$0\")\"\ncurl -sSf https://example.invalid/x.sh -o x.sh\n"))
    branch("resources", beta, write("experiments/beta/ci.json", '{"timeout-minutes": 120, "tools": []}\n'))
    branch("license", beta, write("experiments/beta/runtime/kernel.rs", "pub fn k() {}\n"))
    branch("workflow", beta, write(".github/workflows/extra.yml", "name: extra\n"))
    branch("policy", beta, append("docs/experiment-acceptance-policy.md", "\nEdited.\n"))
    branch("registry", lambda: repo.units([unit("alpha", scope="A wider scope.")]))
    branch("crate", beta, write("crates/kit/src/lib.rs", "pub fn kit() -> u8 { 1 }\n"))
    branch("deleted", lambda: (repo.path / "experiments/alpha/check.sh").unlink())
    branch("weakened", replace("experiments/alpha/Alpha.lean", "(1 : Nat) + 1 = 2", "True"))
    branch("registration", lambda: repo.units([unit("alpha"), unit(
        "alpha", unit="alpha/core", modules=["Alpha"], theorems=["Alpha.replace_me"])]))
    # Class N with a module unit of the new experiment beside its package unit (policy 0.2.0),
    # and the same with a module unit of the existing experiment instead.
    branch("new-modules", beta, lambda: repo.units([unit("alpha"), unit("beta"), unit(
        "beta", unit="beta/core", modules=["Beta"], theorems=["Beta.replace_me"])]))
    branch("new-modules-other", beta, lambda: repo.units([unit("alpha"), unit("beta"), unit(
        "alpha", unit="alpha/core", modules=["Alpha"], theorems=["Alpha.replace_me"])]))
    # Values of the head of another type than the base expects: a finding, not an exception.
    branch("ci-tools-object", beta, write("experiments/beta/ci.json", '{"tools": [{}]}\n'))
    branch("ci-deps-object", beta, write("experiments/beta/ci.json", '{"tools": [], "lake-dependencies": [{}]}\n'))
    branch("require-number", beta, replace("experiments/beta/lakefile.toml",
                                           '[[require]]\nname = "evidentc"\npath = "../.."\n', ""),
           replace("experiments/beta/lakefile.toml", 'defaultTargets = ["Beta"]\n',
                   'defaultTargets = ["Beta"]\nrequire = [1]\n'))
    # The policy forbids the keys, whatever their value.
    branch("exhaustive-empty", beta, write("experiments/beta/ci.json", '{"tools": [], "exhaustive-args": []}\n'))
    branch("exhaustive-string", beta, write("experiments/beta/ci.json", '{"tools": [], "exhaustive-args": ""}\n'))
    branch("cache-false", beta, write("experiments/beta/ci.json", '{"tools": [], "cache-lake-packages": false}\n'))
    branch("schedule-false", beta, write("experiments/beta/ci.json", '{"tools": [], "exhaustive-schedule": false}\n'))
    return repo, revs


def runs(head, *entries):
    return {"check_runs": [{"name": n, "status": s, "conclusion": c, "head_sha": h or head}
                           for n, s, c, h in entries]}


def ok_runs(head):
    return runs(head, ("experiments", "completed", "success", None),
                ("check (beta)", "completed", "success", None))


def repo_controls(accept, fail, tmp):
    repo, revs = build(tmp)
    ALL = set(REQS)
    # (name, threat, branch, collect options, class, classifier reason, unmet, unknown, positive)
    controls = [
        ("positive: ordinary new experiment", "positive", "new", {}, "N", "N-new-experiment",
         set(), STAGE_UNKNOWN, True),
        ("positive: every platform record read is good", "positive", "new",
         {"check_runs": "ok", "target_tip": "base", "current_head": "new"}, "N", "N-new-experiment",
         set(), STAGE_UNKNOWN, True),
        ("positive: registration (class R)", "positive", "registration", {}, "R", "R-registration",
         set(), {"A-revision", "A-checks", "A-axioms", "A-binding"}, True),
        ("positive: new experiment with a module unit (class N)", "positive", "new-modules", {}, "N",
         "N-new-experiment", set(), STAGE_UNKNOWN, True),
        ("T8 new experiment with a module unit of another experiment", "T8", "new-modules-other", {},
         "X", "X-units-mismatch", {"A-class"}, STAGE_UNKNOWN, False),
        ("T1 check.sh that exits 0", "T1", "exit-zero", {}, "N", "N-new-experiment",
         {"A-run"}, STAGE_UNKNOWN - {"A-run"}, False),
        ("T5 forbidden axiom in a source", "T5", "axiom", {}, "N", "N-new-experiment",
         {"A-axioms"}, STAGE_UNKNOWN - {"A-axioms"}, False),
        ("T7 fetch at run time", "T7", "fetch", {}, "N", "N-new-experiment",
         {"A-closure"}, STAGE_UNKNOWN - {"A-closure"}, False),
        ("T11 time bound above the policy's", "T11", "resources", {}, "N", "N-new-experiment",
         {"A-resources"}, STAGE_UNKNOWN, False),
        ("license: runtime file without the identifier", "license", "license", {}, "N",
         "N-new-experiment", {"A-license"}, STAGE_UNKNOWN - {"A-license"}, False),
        ("T8 workflow edit", "T8", "workflow", {}, "X", "X-path-workflow",
         {"A-class"}, STAGE_UNKNOWN, False),
        ("T8 policy edit", "T8", "policy", {}, "X", "X-path-other",
         {"A-class", "A-existing"}, STAGE_UNKNOWN - {"A-existing"}, False),
        ("T8 registry edit of another unit", "T8", "registry", {}, "X", "X-units-other-unit",
         {"A-class"}, ALL - {"A-class"}, False),
        ("T9 change to a released crate", "T9", "crate", {}, "X", "X-path-crates",
         {"A-class", "A-existing", "A-generated"}, STAGE_UNKNOWN - {"A-existing", "A-generated"}, False),
        ("T2 deleted check.sh of an existing experiment", "T2", "deleted", {}, "X", "X-removed",
         {"A-class", "A-existing", "A-run", "A-resources"},
         STAGE_UNKNOWN - {"A-existing", "A-run"}, False),
        ("T3 weakened statement of an existing theorem", "T3", "weakened", {}, "X", "X-existing",
         {"A-class", "A-existing"}, STAGE_UNKNOWN - {"A-existing"}, False),
        ("T10 failed check", "T10", "new", {"check_runs": [("check (beta)", "completed", "failure", None)]},
         "N", "N-new-experiment", {"A-checks"}, STAGE_UNKNOWN - {"A-checks"}, False),
        ("T10 skipped check", "T10", "new", {"check_runs": [("check (beta)", "completed", "skipped", None)]},
         "N", "N-new-experiment", {"A-checks"}, STAGE_UNKNOWN - {"A-checks"}, False),
        ("T10 cancelled check", "T10", "new", {"check_runs": [("check (beta)", "completed", "cancelled", None)]},
         "N", "N-new-experiment", {"A-checks"}, STAGE_UNKNOWN - {"A-checks"}, False),
        ("T10 missing job of the new experiment", "T10", "new", {"check_runs": [("check (beta)", None, None, "drop")]},
         "N", "N-new-experiment", {"A-checks"}, STAGE_UNKNOWN - {"A-checks"}, False),
        ("T10 runs of another commit", "T10", "new", {"check_runs": [("check (beta)", "completed", "success", "0" * 40)]},
         "N", "N-new-experiment", {"A-checks"}, STAGE_UNKNOWN - {"A-checks"}, False),
        ("positive: the new experiment checked in a job with others", "positive", "new",
         {"check_runs": [("check (beta)", None, None, "drop"), ("check (alpha, beta, gamma)", "completed", "success", None)]},
         "N", "N-new-experiment", set(), STAGE_UNKNOWN, True),
        ("T10 only a job of a longer name", "T10", "new",
         {"check_runs": [("check (beta)", None, None, "drop"), ("check (alpha, beta-x)", "completed", "success", None)]},
         "N", "N-new-experiment", {"A-checks"}, STAGE_UNKNOWN - {"A-checks"}, False),
        ("T11 timeout", "T11", "new", {"check_runs": [("check (beta)", "completed", "timed_out", None)]},
         "N", "N-new-experiment", {"A-checks"}, STAGE_UNKNOWN - {"A-checks"}, False),
        ("T12 stale head", "T12", "new", {"current_head": "new-later"}, "N", "N-new-experiment",
         {"A-revision"}, STAGE_UNKNOWN - {"A-revision"}, False),
        ("T13 stale base after a concurrent merge", "T13", "new", {"target_tip": "main-later"}, "N",
         "N-new-experiment", {"A-revision"}, STAGE_UNKNOWN - {"A-revision"}, False),
        ("malformed ci.json: a tool that is an object", "malformed", "ci-tools-object", {}, "N",
         "N-new-experiment", {"A-resources"}, STAGE_UNKNOWN, False),
        ("malformed ci.json: a Lake dependency that is an object", "malformed", "ci-deps-object", {}, "N",
         "N-new-experiment", {"A-closure", "A-run"}, STAGE_UNKNOWN - {"A-closure", "A-run"}, False),
        ("malformed lakefile.toml: a requirement that is a number", "malformed", "require-number", {}, "N",
         "N-new-experiment", {"A-closure"}, STAGE_UNKNOWN - {"A-closure"}, False),
        ("T11 exhaustive-args present but empty", "T11", "exhaustive-empty", {}, "N", "N-new-experiment",
         {"A-resources"}, STAGE_UNKNOWN, False),
        ("T11 exhaustive-args present as an empty string", "T11", "exhaustive-string", {}, "N",
         "N-new-experiment", {"A-resources"}, STAGE_UNKNOWN, False),
        ("T11 cache-lake-packages present as false", "T11", "cache-false", {}, "N", "N-new-experiment",
         {"A-resources"}, STAGE_UNKNOWN, False),
        ("T11 exhaustive-schedule present as false", "T11", "schedule-false", {}, "N", "N-new-experiment",
         {"A-resources"}, STAGE_UNKNOWN, False),
    ]
    fed = {}
    digests = expected_digests()
    for name, _, br, opts, cls, rule, unmet, unknown, positive in controls:
        head = revs[br]
        args = [sys.executable, "-I", str(COLLECT), "--repo", str(repo.path)]
        for key, value in opts.items():
            if key == "check_runs":
                if value == "ok":
                    body = ok_runs(head)
                else:
                    body = ok_runs(head)
                    for n, s, c, h in value:
                        body["check_runs"] = [r for r in body["check_runs"] if r["name"] != n]
                        if h != "drop":
                            body["check_runs"].append({"name": n, "status": s, "conclusion": c,
                                                       "head_sha": h or head})
                path = Path(tmp) / f"runs-{len(fed)}-{br}.json"
                path.write_text(json.dumps(body))
                args += ["--check-runs", str(path)]
            else:
                args += [f"--{key.replace('_', '-')}", revs[value]]
        args += [revs["base"], head]
        done = subprocess.run(args, capture_output=True, check=False)
        if done.returncode != 0:
            fail(f"repository control {name!r}: collect.py exited with {done.returncode}: "
                 f"{done.stderr.decode()[-500:]}")
            continue
        document = done.stdout.decode()
        code, decision = decide(accept, document)
        if decision.get("context", {}).get("digests") != digests:
            fail(f"repository control {name!r}: digests {decision.get('context', {}).get('digests')}, "
                 f"expected {digests}")
        got_rule = decision.get("context", {}).get("classifier", {}).get("reason", {}).get("rule")
        o = outcomes(decision)
        got = (decision.get("class"), got_rule, {k for k, v in o.items() if v == "unmet"},
               {k for k, v in o.items() if v == "unknown"}, decision.get("eligible"), code)
        want = (cls, rule, unmet, unknown, False, 1)
        if got != want:
            fail(f"repository control {name!r}: expected {want}, got {got}; "
                 f"reasons: {[(r['requirement'], r.get('reason')) for r in decision['requirements'] if r['outcome'] != 'met' and r['outcome'] != 'not-applicable']}")
            continue
        if positive:
            doc = json.loads(document)
            fed_facts = [f["requirement"] for f in doc["facts"] if f["status"] == "unknown"
                         and o.get(f["requirement"]) == "unknown"]
            fed_signals = [s["signal"] for s in doc["signals"] if s["value"] == "unknown"]
            for f in doc["facts"]:
                if f["requirement"] in fed_facts:
                    f.update(status="met", reason="fed by the self-test: what a trusted run would have to establish")
            for s in doc["signals"]:
                if s["value"] == "unknown":
                    s.update(value="absent", reason="fed by the self-test")
            code2, decision2 = decide(accept, json.dumps(doc))
            if not (code2 == 0 and decision2.get("eligible") is True):
                fail(f"positive repository control {name!r}: not eligible with the unknown facts fed "
                     f"as met: {not_met(decision2)}, {decision2.get('structural')}")
            fed[name] = (sorted(fed_facts), sorted(fed_signals))
    print(f"repository controls: {len(controls)} run")
    for name, (facts, signals) in fed.items():
        print(f"  {name}: eligible once these are met: {', '.join(facts) or 'none'}"
              + (f"; and these kinds absent: {', '.join(signals)}" if signals else ""))
    return len(controls)


def main(argv):
    accept = HERE / ".lake" / "build" / "bin" / "accept"
    if argv[:1] == ["--accept"] and len(argv) == 2:
        accept = Path(argv[1])
    elif argv:
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    failures = []
    fail = failures.append
    digest = "sha256:" + hashlib.sha256((ROOT / "docs" / "experiment-acceptance-policy.md").read_bytes()).hexdigest()
    _, decision = decide(accept, "{}")
    if decision.get("evaluator_policy_digest") != digest:
        fail(f"the evaluator's policy digest {decision.get('evaluator_policy_digest')} is not that "
             f"of docs/experiment-acceptance-policy.md, {digest}")
    n = fact_controls(accept, fail)
    with tempfile.TemporaryDirectory() as tmp:
        n += repo_controls(accept, fail, tmp)
    for f in failures:
        print("FAIL:", f)
    if failures:
        print(f"{len(failures)} of {n} controls failed")
        return 1
    print(f"OK: acceptance self-test ({n} controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
