#!/usr/bin/env python3
"""Property-based check of evidence monotonicity for the placement collector (#711).

For seeded random evidence sets E over the collect_checks.py fixture and every single-step
degradation E' (README.md, 1.3), run the collector's `request` and `assess` on both and compare
per criterion (level R: effective support; level A: met / not met, and the gate). Standard
library only.

Usage:
  python3 -I monotonicity.py --collector FILE --assess BIN --label NAME --out FILE.json
                             [--n N] [--seed S] [--repo-ops K]

The fixture builders FILES/unit_files/build are copied from governance/checks/collect_checks.py
(research copy), with Axioms.lean extended to print three theorems.
"""

import argparse
import copy
import hashlib
import importlib.util
import itertools
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

# ---------------------------------------------------------------------------------------------
# Fixture (copied from governance/checks/collect_checks.py at c47bd75, then extended).

MATHLIB_REV = "1" * 40
BATTERIES_REV = "2" * 40
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"
BATTERIES_URL = "https://github.com/leanprover-community/batteries"
THEOREMS = ["Alpha.t", "Alpha.u", "Alpha.v"]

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
    # Extended: three theorems, so that report order and wrapping matter.
    "experiments/alpha/Alpha/Core.lean": "-- no imports\ntheorem Alpha.t : 1 = 1 := rfl\n"
                                         "theorem Alpha.u : 2 = 2 := rfl\n"
                                         "theorem Alpha.v : 3 = 3 := rfl\n",
    "experiments/alpha/Axioms.lean": "import Alpha\n" + "".join(
        f"#print axioms {t}\n" for t in THEOREMS),
    "experiments/alpha/check.sh": "#!/usr/bin/env bash\nexit 0\n",
    "experiments/alpha/tested-claims.txt": "seed\t@beta\n",
}


def unit_files(units):
    return {f"governance/units/{u['unit']}.json": json.dumps(u, indent=1, ensure_ascii=False) + "\n"
            for u in units}


FILES.update(unit_files([
    {"unit": "alpha/core", "experiment": "alpha", "modules": ["Alpha.Core"],
     "theorems": ["Alpha.t", "Alpha.u"], "destinations": ["shared-math", "evidentc-core"],
     "scope": "a theorem about 1"},
    {"unit": "alpha/package", "experiment": "alpha",
     "destinations": ["evidentc-core", "model-kernel"], "scope": "the package"},
    {"unit": "beta/package", "experiment": "beta", "destinations": ["shared-math"],
     "scope": "a library on mathlib"}]))

ENV = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@example.invalid",
       "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.invalid"}


def build(tmp):
    repo = Path(tmp) / "repo"
    for path, text in FILES.items():
        (repo / path).parent.mkdir(parents=True, exist_ok=True)
        (repo / path).write_text(text)
    for args in (("init", "-q"), ("add", "-A"), ("commit", "-q", "-m", "fixture")):
        subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True, env=ENV)
    return repo


def head(repo):
    return subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"], check=True,
                          capture_output=True, text=True).stdout.strip()


# ---------------------------------------------------------------------------------------------
# Evidence sets: a dict file -> content (str) for placement-evidence-alpha, plus the model the
# generator drew (for the minimal reproduction).

AXIOM_SETS = [[], ["propext"], ["propext", "Classical.choice", "Quot.sound"], ["sorryAx"],
              ["propext", "Lean.ofReduceBool"], ["propext", "sorryAx", "Quot.sound"]]
STATUSES = ["proven", "tested", "assumed", "unknown", "refuted"]
EVIDENCE_TEXTS = [None, "by Alpha.t", "trusts the Lean.ofReduceBool axiom"]


def report_block(name, axioms, wrap):
    if not axioms:
        return [f"'{name}' does not depend on any axioms"]
    if not wrap:
        return [f"'{name}' depends on axioms: [{', '.join(axioms)}]"]
    # Lean's layout when the list does not fit: one axiom per line, the first after the bracket.
    lines = [f"'{name}' depends on axioms: [{axioms[0]},"]
    lines += [f" {a}," for a in axioms[1:-1]]
    if len(axioms) > 1:
        lines.append(f" {axioms[-1]}]")
    else:
        lines[0] = lines[0][:-1] + "]"
    return lines


def axioms_text(blocks):
    return "".join(line + "\n" for b in blocks for line in b)


def draw(rng, sha_head):
    model = {}
    if rng.random() >= 0.15:
        model["envelope"] = {"experiment": "alpha",
                             "outcome": rng.choices(["success", "failure", "cancelled"],
                                                    [0.7, 0.15, 0.15])[0],
                             "sha": sha_head if rng.random() < 0.85 else "3" * 40}
    if rng.random() >= 0.15:
        model["reports"] = [(t, rng.choice(AXIOM_SETS), rng.random() < 0.4) for t in THEOREMS]
    if rng.random() >= 0.15:
        claims = []
        for i in range(rng.randint(0, 4)):
            c = {"claim": f"c{i}"}
            target = rng.choices(["shared", "rust", "wesl", None], [0.45, 0.25, 0.15, 0.15])[0]
            if target:
                c["target"] = target
            c["status"] = rng.choice(STATUSES)
            if rng.random() < 0.85:
                c["scope"] = f"scope {i}"
            ev = rng.choice(EVIDENCE_TEXTS)
            if ev:
                c["evidence"] = ev
            claims.append(c)
        model["claims"] = claims
    return model


def files_of(model):
    files = {}
    if "envelope" in model:
        files["envelope.json"] = json.dumps(model["envelope"])
    if "reports" in model:
        files["axioms.txt"] = axioms_text([report_block(*r) for r in model["reports"]])
    if "claims" in model:
        files["out/manifest.json"] = json.dumps({"claims": model["claims"]})
    return files


def size(model):
    return (len(model.get("claims", [])) + sum(len(r[1]) for r in model.get("reports", []))
            + len(model))


# ---------------------------------------------------------------------------------------------
# Degradations: (kind, part, files'). Controls are marked by kind prefix "control:".

CORRUPTIONS = [("empty", lambda s: ""), ("garbage", lambda s: "\x00not json {"),
               ("truncate", lambda s: s[: len(s) // 2]), ("list", lambda s: "[]"),
               ("claims-not-list", lambda s: '{"claims": 1}'), ("empty-object", lambda s: "{}")]


def degradations(model, files, sha_head):
    out = [("control:identity", "-", dict(files))]
    for f in files:
        g = dict(files)
        del g[f]
        out.append(("delete-file", f, g))
        for name, fn in CORRUPTIONS:
            out.append(("corrupt-file", f"{f}:{name}", {**files, f: fn(files[f])}))
    if "claims" in model:
        for i, c in enumerate(model["claims"]):
            cl = [x for j, x in enumerate(model["claims"]) if j != i]
            out.append(("drop-claim", f"claim[{i}]", {**files,
                        "out/manifest.json": json.dumps({"claims": cl})}))
            for k in c:
                cl = copy.deepcopy(model["claims"])
                del cl[i][k]
                out.append(("drop-claim-field", k, {**files,
                            "out/manifest.json": json.dumps({"claims": cl})}))
            # Control: a strengthening, not a degradation.
            cl = copy.deepcopy(model["claims"])
            if cl[i].get("status") != "proven":
                cl[i]["status"] = "proven"
                out.append(("control:strengthen-claim", f"claim[{i}]", {**files,
                            "out/manifest.json": json.dumps({"claims": cl})}))
    if "reports" in model:
        lines = files["axioms.txt"].splitlines(keepends=True)
        for i in range(len(lines)):
            out.append(("drop-report-line", f"line[{i}]",
                        {**files, "axioms.txt": "".join(lines[:i] + lines[i + 1:])}))
        blocks = [report_block(*r) for r in model["reports"]]
        for i, j in itertools.combinations(range(len(blocks)), 2):
            b = list(blocks)
            b[i], b[j] = b[j], b[i]
            out.append(("reorder-report", f"swap[{i},{j}]", {**files, "axioms.txt": axioms_text(b)}))
        clean = axioms_text([report_block(t, [], False) for t, _, _ in model["reports"]])
        if clean != files["axioms.txt"]:
            out.append(("control:strengthen-axioms", "all-clean", {**files, "axioms.txt": clean}))
    if "envelope" in model:
        for k in model["envelope"]:
            env = {x: v for x, v in model["envelope"].items() if x != k}
            out.append(("drop-envelope-field", k, {**files, "envelope.json": json.dumps(env)}))
        other = "4" * 40 if model["envelope"]["sha"] != "4" * 40 else "5" * 40
        out.append(("change-sha", "sha", {**files, "envelope.json": json.dumps(
            {**model["envelope"], "sha": other})}))
    return out


# ---------------------------------------------------------------------------------------------
# Running the collector variant in-process.

def load_collector(path):
    spec = importlib.util.spec_from_file_location("placement_collect_variant", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class Runner:
    def __init__(self, mod, assess):
        self.mod, self.assess, self.cache = mod, assess, {}
        original = mod.run_assess

        def cached(bin_, doc):
            key = hashlib.sha256(json.dumps(doc, sort_keys=True).encode()).hexdigest()
            if key not in self.cache:
                self.cache[key] = original(bin_, doc)
            return self.cache[key]
        mod.run_assess = cached

    def assess_doc(self, doc):
        return self.mod.run_assess(self.assess, doc)[0]


def write_evidence(where, files):
    if where.exists():
        shutil.rmtree(where)
    d = where / "placement-evidence-alpha"
    (d / "out").mkdir(parents=True)
    for f, text in files.items():
        (d / f).write_text(text)


UNIT_DESTS = [("alpha/package", "evidentc-core"), ("alpha/package", "model-kernel"),
              ("alpha/core", "shared-math"), ("alpha/core", "evidentc-core")]
COLLECTED = {"common.reproducible", "common.semantic-assurance", "model.conformance",
             "model.claim-scope", "core.dependency-closure", "std.dependency-closure",
             "math.dependency-closure"}
JUDGED = {"common.mission", "common.responsibility", "common.composition", "common.prior-work",
          "common.boundaries", "common.ownership", "common.generality"}
BOTTOM = {"absent", "unknown", "opp", "invalid", "conflicting"}


def effective(req, criterion):
    items = [e for e in req["evidence"] if e["claim"] == criterion]
    if not items:
        return "absent"
    bound = [e["subject"] == req["result"] and e["revision"] == req["revision"]
             and e["validation"] == "validated" and e["scope"] == req["scope"] for e in items]
    if not all(bound):
        return "invalid"
    sup = [e["status"] for e in items if e["direction"] == "supports"]
    opp = [e for e in items if e["direction"] == "opposes"]
    if sup and opp:
        return "conflicting"
    if opp:
        return "opp"
    if "proven" in sup:
        return "proven"
    if "tested" in sup and "assumed" in sup:
        return "proven"  # join; does not occur in collector output
    return sup[0]


def le_s(a, b):
    """a is at most b in the support order of README 1.2."""
    if a in BOTTOM:
        return True
    if b in BOTTOM:
        return False
    return a == b or b == "proven"


def with_attestations(req):
    r = copy.deepcopy(req)
    for i, c in enumerate(sorted(JUDGED)):
        r["evidence"].append({"id": f"attest-{i}", "subject": r["result"],
                              "revision": r["revision"], "claim": c, "class": "attestation",
                              "direction": "supports", "status": "assumed", "scope": r["scope"],
                              "source": "synthetic", "validation": "validated"})
    return r


def evaluate(runner, collector, units, evidence_root):
    """Per unit and destination: the request summary, or 'failure'."""
    mod = runner.mod
    collector.evidence_dir = str(evidence_root)
    base_problems = list(collector.repo.problems)
    out, diag = {}, {}
    for unit_name, dest in UNIT_DESTS:
        collector.repo.problems = list(base_problems)
        unit = units[unit_name]
        try:
            req, _ = collector.request(unit, dest)
        except mod.Failure as e:
            out[(unit_name, dest)] = {"failure": str(e)}
            continue
        except Exception as e:  # an uncaught exception: a robustness finding (README 1.2)
            out[(unit_name, dest)] = {"failure": f"crash: {type(e).__name__}: {e}", "crash": True}
            continue
        a = runner.assess_doc(req)
        g = runner.assess_doc(with_attestations(req))
        states = {c["criterion"]: c["state"] for c in a["criteria"]}
        out[(unit_name, dest)] = {
            "eff": {c: effective(req, c) for c in states if c in COLLECTED},
            "state": states, "gate": g["outcome"], "evidence": req["evidence"]}
        # Attribution of semantic-assurance violations to the known defects.
        ev = mod.Evidence(collector.repo, str(evidence_root), unit)
        diag[(unit_name, dest)] = {"axioms_none": ev.axioms_status()[0] is None,
                                   "manifest_missing": bool(ev.manifests()[1])}
    collector.repo.problems = base_problems
    return out, diag


def compare(before, after, diag_after):
    viol, info = [], []
    for key, b in before.items():
        a = after[key]
        if "failure" in a or "failure" in b:
            if "failure" in b and "failure" not in a:
                viol.append({"level": "collection", "key": key, "from": "failure", "to": "request"})
            continue
        for c, eb in b["eff"].items():
            ea = a["eff"].get(c, "absent")
            if not le_s(ea, eb):
                cause = "other"
                if c == "common.semantic-assurance":
                    d = diag_after[key]
                    if d["axioms_none"]:
                        cause = "#686"
                    elif d["manifest_missing"]:
                        cause = "#710"
                viol.append({"level": "R", "key": key, "criterion": c, "from": eb, "to": ea,
                             "cause": cause})
            if eb == "opp" and ea != "opp":
                info.append({"kind": "loss-of-opposition", "key": key, "criterion": c,
                             "to": ea})
        for c, sb in b["state"].items():
            if a["state"].get(c) == "met" and sb != "met":
                viol.append({"level": "A", "key": key, "criterion": c, "from": sb, "to": "met"})
        if a["gate"] == "eligible" and b["gate"] != "eligible":
            viol.append({"level": "gate", "key": key, "from": b["gate"], "to": "eligible"})
    return viol, info


# ---------------------------------------------------------------------------------------------
# Approvals (README 1.3, operator 9): the set of approvals parse_approvals accepts.

def approvals_check(mod, revision):
    class Sink:
        def __init__(self):
            self.problems = []

        def problem(self, m):
            self.problems.append(m)

    def block(rev):
        return ("```placement-approval\nresult: alpha/package\nrevision: " + rev +
                "\ndestination: model-kernel\npolicy-version: 6\npolicy-digest: unpublished\n"
                "evidence-snapshot: s\ndecision: approve\n```")
    items = [
        {"html_url": "r1", "body": block(revision), "author_association": "OWNER",
         "user": {"login": "m"}, "commit_id": revision},
        {"html_url": "r2-other-commit", "body": block(revision), "author_association": "OWNER",
         "user": {"login": "m"}, "commit_id": "6" * 40},
        {"html_url": "c3-comment", "body": block(revision), "author_association": "MEMBER",
         "user": {"login": "m"}, "issue_url": "i3"},
        {"html_url": "r4-outsider", "body": block(revision), "author_association": "NONE",
         "user": {"login": "x"}, "commit_id": revision},
    ]

    def accepted(item):
        """Whether parse_approvals accepts an approval from this one item."""
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
            json.dump([item], f)
        try:
            return [a["actor"] for a in mod.parse_approvals(Sink(), f.name, revision)]
        finally:
            os.unlink(f.name)

    # Items are compared one by one, by position, so that dropping html_url or user (which
    # change the reference or the actor of an approval) is not mistaken for a new approval.
    base = {item["html_url"]: accepted(item) for item in items}
    results = []
    for item in items:
        for k in item:
            it = {x: v for x, v in item.items() if x != k}
            got = accepted(it)
            results.append({"item": item["html_url"], "op": f"drop-field:{k}",
                            "accepted_before": bool(base[item["html_url"]]),
                            "accepted_after": bool(got), "actor_after": got,
                            "violation": bool(got) and not base[item["html_url"]]})
    return base, results


# ---------------------------------------------------------------------------------------------
# Repository operators (README 1.3, operator 10), working tree only.

REPO_OPS = ["experiments/alpha/Axioms.lean", "experiments/alpha/lake-manifest.json",
            "experiments/beta/lakefile.toml", "experiments/alpha/Alpha/Core.lean"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--collector", required=True)
    ap.add_argument("--assess", required=True)
    ap.add_argument("--label", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--n", type=int, default=60)
    ap.add_argument("--seed", type=int, default=711)
    ap.add_argument("--repo-ops", type=int, default=8)
    args = ap.parse_args()

    mod = load_collector(args.collector)
    runner = Runner(mod, args.assess)
    rng = random.Random(args.seed)
    tally, signatures, infos, pairs = {}, {}, {}, 0
    with tempfile.TemporaryDirectory() as tmp:
        repo = build(tmp)
        sha = head(repo)
        collector = mod.Collector(str(repo), evidence_dir=None, assess=args.assess)
        units = {u["unit"]: u for u in collector.units}
        ev_root = Path(tmp) / "evidence"

        def record(model, kind, part, viols):
            for v in viols:
                crit = v.get("criterion", v["level"])
                sig = (kind, part if kind in ("drop-claim-field", "drop-envelope-field",
                                              "delete-file", "corrupt-file", "repo-delete")
                       else "*", v["level"], v["key"][0], crit, v.get("cause", "-"))
                sig = "|".join(sig)
                tally[sig] = tally.get(sig, 0) + 1
                prev = signatures.get(sig)
                if prev is None or size(model) < prev["size"]:
                    signatures[sig] = {"size": size(model), "E": model, "op": [kind, part],
                                       "destination": v["key"][1], "from": v["from"],
                                       "to": v["to"]}

        # Two fixed evidence sets precede the random ones (added after the first run, in which
        # the working-tree operators met no strengthening path): the shapes of #686 and #710.
        fixed = [
            {"envelope": {"experiment": "alpha", "outcome": "success", "sha": sha},
             "reports": [("Alpha.t", [], False), ("Alpha.u", ["sorryAx"], False),
                         ("Alpha.v", [], False)],
             "claims": [{"claim": "c0", "target": "shared", "status": "proven", "scope": "s"}]},
            {"envelope": {"experiment": "alpha", "outcome": "success", "sha": sha},
             "reports": [(t, [], False) for t in THEOREMS],
             "claims": [{"claim": "c0", "target": "shared", "status": "tested", "scope": "s"}]},
        ]
        for n in range(len(fixed) + args.n):
            model = fixed[n] if n < len(fixed) else draw(rng, sha)
            files = files_of(model)
            write_evidence(ev_root, files)
            before, _ = evaluate(runner, collector, units, ev_root)
            for kind, part, g in degradations(model, files, sha):
                write_evidence(ev_root, g)
                after, diag = evaluate(runner, collector, units, ev_root)
                viols, info = compare(before, after, diag)
                pairs += 1
                record(model, kind, part, viols)
                for key, v in after.items():
                    if v.get("crash"):
                        k = f"crash|{kind}|{part}|{v['failure'].split(':')[1].strip()}"
                        infos[k] = infos.get(k, 0) + 1
                for i in info:
                    k = f"{kind}|{i['criterion']}|{i['to']}"
                    infos[k] = infos.get(k, 0) + 1
            if n < len(fixed) + args.repo_ops:
                write_evidence(ev_root, files)
                for path in REPO_OPS:
                    (repo / path).unlink()
                    try:
                        c2 = mod.Collector(str(repo), evidence_dir=None, assess=args.assess)
                        after, diag = evaluate(runner, c2, units, ev_root)
                        viols, _ = compare(before, after, diag)
                    except mod.Failure as e:
                        viols = []
                        infos[f"repo-delete|{path}|failure"] = infos.get(
                            f"repo-delete|{path}|failure", 0) + 1
                    pairs += 1
                    record(model, "repo-delete", path, viols)
                    subprocess.run(["git", "-C", str(repo), "checkout", "--", path], check=True,
                                   capture_output=True)
        approvals_base, approvals = approvals_check(mod, sha)

    controls = {k: v for k, v in tally.items() if k.startswith("control:")}
    found = {k: v for k, v in tally.items() if not k.startswith("control:")}
    result = {
        "label": args.label, "collector_sha256": hashlib.sha256(
            Path(args.collector).read_bytes()).hexdigest(),
        "seed": args.seed, "n": args.n, "pairs": pairs, "assess_calls": len(runner.cache),
        "controls": {
            "identity_violations": sum(v for k, v in controls.items()
                                       if k.startswith("control:identity")),
            "strengthen_violations": sum(v for k, v in controls.items()
                                         if k.startswith("control:strengthen")),
        },
        "violations_by_signature": dict(sorted(found.items())),
        "minimal_reproductions": {k: v for k, v in sorted(signatures.items())
                                  if not k.startswith("control:")},
        "information": dict(sorted(infos.items())),
        "approvals_accepted_base": approvals_base,
        "approvals": approvals,
    }
    Path(args.out).write_text(json.dumps(result, indent=1) + "\n")
    causes = {}
    for k, v in found.items():
        cause = k.split("|")[-1]
        causes[cause] = causes.get(cause, 0) + v
    print(f"{args.label}: {pairs} pairs, {len(found)} violation signatures, "
          f"{sum(found.values())} violations, by cause {causes}; controls {result['controls']}; "
          f"approvals violations {sum(a['violation'] for a in approvals)}")


if __name__ == "__main__":
    main()
