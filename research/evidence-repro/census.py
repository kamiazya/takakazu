#!/usr/bin/env python3
"""Reproducibility census of the CI placement evidence (issue #661).

Usage (run with python3 -I; downloaded data is untrusted and lives in data/):

  python3 -I census.py fetch RUN_ID...          download and unzip every artifact of the runs
  python3 -I census.py compare RUN_A RUN_B      compare two runs, unit by unit, file by file
  python3 -I census.py controls RUN             negative controls N2 (perturbation) and N3 (self)
  python3 -I census.py all                      the pairs recorded in README.md, as JSON lines
  python3 -I census.py meta [PAGES]             metadata census of every experiments run on main
                                                (artifact names, sizes, digests; no download)
  python3 -I census.py rates [NAME...]          per-kind chance size agreement (needs data/meta.json)
  python3 -I census.py reader                   perturbations fed to the real reader
                                                (scripts/placement-collect.py, class Evidence)
  python3 -I census.py selftest                 negative controls of this script's differ on
                                                synthetic files (N2, N3), needing no download

Artifacts are normalised to one key per evidence file, so that a check.<job-index> artifact
(whose name depends on the matrix order) and a tests-<suite> artifact compare by the unit
directory they hold: placement-evidence-<unit>/<path> and placement-report/<path>.
"""
import hashlib
import io
import json
import subprocess
import sys
import zipfile
from pathlib import Path

REPO = "kamiazya/takakazu"
HERE = Path(__file__).resolve().parent
DATA = HERE / "data"

# The pairs of the census: (label, run A, run B).
PAIRS = [
    ("same-sha f21848b push vs schedule", "49817633830", "49818079979"),
    ("same-sha 6b76a42 push vs schedule", "49627730951", "49669093365"),
    ("docs-only f21848b -> 298993e", "49817633830", "49832112219"),
    ("inputs-changed 72b0559 -> f21848b", "49798226774", "49817633830"),
]


def gh(*args, binary=False):
    out = subprocess.run(["gh", "api", *args], check=True, capture_output=True).stdout
    return out if binary else json.loads(out)


def safe_extract(blob, dest):
    with zipfile.ZipFile(io.BytesIO(blob)) as z:
        for info in z.infolist():
            target = (dest / info.filename).resolve()
            if not str(target).startswith(str(dest.resolve()) + "/"):
                raise SystemExit(f"refusing path outside {dest}: {info.filename}")
            if info.is_dir():
                target.mkdir(parents=True, exist_ok=True)
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(z.read(info))


def fetch(runs):
    for run in runs:
        meta = gh(f"repos/{REPO}/actions/runs/{run}")
        rdir = DATA / run
        rdir.mkdir(parents=True, exist_ok=True)
        arts = gh(f"repos/{REPO}/actions/runs/{run}/artifacts?per_page=100")["artifacts"]
        index = {"run": run, "event": meta["event"], "head_sha": meta["head_sha"],
                 "run_attempt": meta["run_attempt"], "created_at": meta["created_at"],
                 "artifacts": []}
        for a in arts:
            entry = {k: a[k] for k in ("id", "name", "size_in_bytes", "expired", "digest")}
            index["artifacts"].append(entry)
            if a["expired"]:
                continue
            dest = rdir / a["name"]
            if dest.exists():
                continue
            blob = gh(f"repos/{REPO}/actions/artifacts/{a['id']}/zip", binary=True)
            dest.mkdir(parents=True)
            safe_extract(blob, dest)
        (rdir / "index.json").write_text(json.dumps(index, indent=1, sort_keys=True))
        print(f"{run}: {meta['event']} {meta['head_sha'][:7]} {len(arts)} artifacts")


def files_of(run):
    """{normalised key: bytes} for every evidence file of a run."""
    out = {}
    rdir = DATA / run
    for art in sorted(p for p in rdir.iterdir() if p.is_dir()):
        for f in sorted(p for p in art.rglob("*") if p.is_file()):
            rel = f.relative_to(art)
            if art.name.startswith("placement-evidence-check."):
                key = str(rel)  # already placement-evidence-<experiment>/...
            else:
                key = f"{art.name}/{rel}"
            out[key] = f.read_bytes()
    return out


def json_diff(a, b, path=""):
    """Paths whose values differ between two JSON values."""
    if type(a) is not type(b):
        return [path or "$"]
    if isinstance(a, dict):
        diffs = []
        for k in sorted(set(a) | set(b)):
            if k not in a or k not in b:
                diffs.append(f"{path}.{k}")
            else:
                diffs += json_diff(a[k], b[k], f"{path}.{k}")
        return diffs
    if isinstance(a, list):
        if len(a) != len(b):
            if sorted(map(json.dumps, a)) == sorted(map(json.dumps, b)):
                return [f"{path}[order]"]
            return [f"{path}[len {len(a)}!={len(b)}]"]
        if a != b and sorted(map(lambda x: json.dumps(x, sort_keys=True), a)) == \
                sorted(map(lambda x: json.dumps(x, sort_keys=True), b)):
            return [f"{path}[order]"]
        diffs = []
        for i, (x, y) in enumerate(zip(a, b)):
            diffs += json_diff(x, y, f"{path}[{i}]")
        return diffs
    return [] if a == b else [path or "$"]


def generalise(p):
    """A JSON path with list indices folded, for a summary of which fields vary."""
    import re
    return re.sub(r"\[\d+\]", "[]", p)


def text_diff(a, b):
    la, lb = a.decode(errors="replace").splitlines(), b.decode(errors="replace").splitlines()
    if sorted(la) == sorted(lb):
        return ["<line order only>"]
    only_a = [line for line in la if line not in set(lb)]
    only_b = [line for line in lb if line not in set(la)]
    return [f"-{x[:160]}" for x in only_a[:5]] + [f"+{x[:160]}" for x in only_b[:5]]


def compare_files(fa, fb):
    """One record per key: identical / differs (with fields) / only-a / only-b."""
    rows = []
    for key in sorted(set(fa) | set(fb)):
        if key not in fa or key not in fb:
            rows.append({"key": key, "result": "only-a" if key in fa else "only-b"})
            continue
        a, b = fa[key], fb[key]
        if a == b:
            rows.append({"key": key, "result": "identical",
                         "sha256": hashlib.sha256(a).hexdigest()[:16]})
            continue
        row = {"key": key, "result": "differs"}
        try:
            ja, jb = json.loads(a), json.loads(b)
            d = json_diff(ja, jb)
            row["json_fields"] = sorted({generalise(p) for p in d})
            row["json_paths"] = len(d)
        except (json.JSONDecodeError, UnicodeDecodeError):
            row["text"] = text_diff(a, b)
        rows.append(row)
    return rows


def unit_of(key):
    return key.split("/", 1)[0]


def summarise(rows):
    by_unit = {}
    for r in rows:
        u = by_unit.setdefault(unit_of(r["key"]), {"identical": 0, "differs": 0,
                                                    "only-a": 0, "only-b": 0})
        u[r["result"]] += 1
    return by_unit


def compare(run_a, run_b, label=None, quiet=False):
    rows = compare_files(files_of(run_a), files_of(run_b))
    result = {"label": label or f"{run_a} vs {run_b}", "a": run_a, "b": run_b,
              "rows": rows, "units": summarise(rows)}
    if not quiet:
        print(json.dumps(result, indent=1))
    return result


def controls(run):
    fa = files_of(run)
    # N3: an artifact compared with itself reports nothing.
    self_rows = compare_files(fa, dict(fa))
    n3 = all(r["result"] == "identical" for r in self_rows)
    # N2: perturb one field of one envelope and one claim of one manifest; each must be found.
    results = {"N3_self_identical": n3}
    env_key = next(k for k in sorted(fa) if k.endswith("envelope.json"))
    env = json.loads(fa[env_key])
    env["sha"] = "0" * 40
    fb = dict(fa)
    fb[env_key] = json.dumps(env).encode()
    found = [r for r in compare_files(fa, fb) if r["result"] != "identical"]
    results["N2_envelope_sha"] = {"key": env_key, "found": found}
    man_key = next((k for k in sorted(fa) if k.endswith("manifest.json")), None)
    if man_key:
        man = json.loads(fa[man_key])
        claim = man["claims"][0]
        claim["status"] = "refuted" if claim.get("status") != "refuted" else "tested"
        fc = dict(fa)
        fc[man_key] = json.dumps(man, indent=2).encode()
        found = [r for r in compare_files(fa, fc) if r["result"] != "identical"]
        results["N2_manifest_status"] = {"key": man_key, "found": found}
    print(json.dumps(results, indent=1))
    return results


def meta(pages=3):
    """Artifact metadata of every experiments run on main, grouped by head sha. Content cannot
    be compared from metadata; what can: whether the artifact digest (sha256 of the zip that
    GitHub records) is ever equal between two runs, and whether sizes agree at one sha."""
    runs = []
    for page in range(1, pages + 1):
        got = gh(f"repos/{REPO}/actions/workflows/experiments.yml/runs?branch=main"
                 f"&per_page=100&page={page}")["workflow_runs"]
        runs += got
        if len(got) < 100:
            break
    by_sha, out = {}, {"runs": [], "same_sha": []}
    for r in runs:
        try:
            arts = gh(f"repos/{REPO}/actions/runs/{r['id']}/artifacts?per_page=100")["artifacts"]
        except subprocess.CalledProcessError:
            arts = None
        rec = {"run": r["id"], "event": r["event"], "sha": r["head_sha"],
               "attempt": r["run_attempt"], "conclusion": r["conclusion"],
               "artifacts": None if arts is None else
               {a["name"]: {"id": a["id"], "size": a["size_in_bytes"], "expired": a["expired"],
                            "digest": a["digest"]} for a in arts}}
        out["runs"].append(rec)
        by_sha.setdefault(r["head_sha"], []).append(rec)
    digests = {}
    for rec in out["runs"]:
        for name, a in (rec["artifacts"] or {}).items():
            if a["digest"]:
                digests.setdefault(a["digest"], []).append((rec["run"], name))
    out["repeated_digests"] = {d: v for d, v in digests.items() if len(v) > 1}
    for sha, recs in by_sha.items():
        if len(recs) < 2:
            continue
        for i in range(len(recs)):
            for j in range(i + 1, len(recs)):
                a, b = recs[i]["artifacts"] or {}, recs[j]["artifacts"] or {}
                common = sorted(set(a) & set(b))
                out["same_sha"].append({
                    "sha": sha, "a": [recs[i]["run"], recs[i]["event"]],
                    "b": [recs[j]["run"], recs[j]["event"]],
                    "only_a": sorted(set(a) - set(b)), "only_b": sorted(set(b) - set(a)),
                    "common": {n: {"size": [a[n]["size"], b[n]["size"]],
                                   "same_size": a[n]["size"] == b[n]["size"],
                                   "same_digest": a[n]["digest"] == b[n]["digest"]}
                               for n in common}})
    DATA.mkdir(parents=True, exist_ok=True)
    (DATA / "meta.json").write_text(json.dumps(out, indent=1))
    summary = meta_summary(out)
    print(json.dumps(summary, indent=1))
    return summary


def meta_summary(out):
    """The compact result: same-sha pairs, and the base rate at which an artifact's zip size
    is equal between consecutive runs at DIFFERENT commits (the chance agreement of the size
    proxy)."""
    runs = [r for r in out["runs"] if r["artifacts"]]
    same, total = 0, 0
    for newer, older in zip(runs, runs[1:]):
        if newer["sha"] == older["sha"]:
            continue
        for n in set(newer["artifacts"]) & set(older["artifacts"]):
            a, b = newer["artifacts"][n], older["artifacts"][n]
            if a["expired"] or b["expired"]:
                continue
            total += 1
            same += a["size"] == b["size"]
    return {
        "runs": len(out["runs"]),
        "events": {e: sum(1 for r in out["runs"] if r["event"] == e)
                   for e in sorted({r["event"] for r in out["runs"]})},
        "reruns": [r["run"] for r in out["runs"] if r["attempt"] > 1],
        "artifacts": sum(len(r["artifacts"] or {}) for r in out["runs"]),
        "expired": sum(a["expired"] for r in out["runs"] for a in (r["artifacts"] or {}).values()),
        "repeated_digests": len(out["repeated_digests"]),
        "size_equal_across_different_commits": {"pairs": total, "equal": same,
                                                "rate": round(same / total, 3) if total else None},
        "same_sha": [{"sha": p["sha"][:12], "a": p["a"], "b": p["b"],
                      "only_in_b": len(p["only_b"]), "only_in_a": len(p["only_a"]),
                      "common": p["common"]} for p in out["same_sha"]],
    }


def rates(names=None):
    """Per artifact kind, how often the zip size is equal between consecutive runs at
    DIFFERENT commits (chance agreement of the size proxy), and the product of the rates of
    the kinds equal in size at f21848b (an inference that assumes independence)."""
    out = json.loads((DATA / "meta.json").read_text())
    runs = [r for r in out["runs"] if r["artifacts"]]
    count = {}
    for newer, older in zip(runs, runs[1:]):
        if newer["sha"] == older["sha"]:
            continue
        for n in set(newer["artifacts"]) & set(older["artifacts"]):
            c = count.setdefault(n, [0, 0])
            c[1] += 1
            c[0] += newer["artifacts"][n]["size"] == older["artifacts"][n]["size"]
    names = names or sorted(n for n in count if n.startswith("placement-evidence-tests-"))
    rows = {n: {"equal": count[n][0], "pairs": count[n][1],
                "rate": round(count[n][0] / count[n][1], 3)} for n in names if n in count}
    product = 1.0
    for n in rows:
        product *= rows[n]["equal"] / rows[n]["pairs"]
    result = {"kinds": rows, "product_assuming_independence": float(f"{product:.2g}")}
    print(json.dumps(result, indent=1))
    return result


def load_reader():
    import importlib.util
    path = HERE.parent.parent / "scripts" / "placement-collect.py"
    spec = importlib.util.spec_from_file_location("placement_collect", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def reader():
    """Feed the real reader (class Evidence of scripts/placement-collect.py, unchanged) a
    synthetic evidence directory for one unit, then perturbed copies of it, and record what
    the reader reports. Synthetic, because the artifacts could not be downloaded here; the
    files have the shapes that the workflow writes (envelope.json, out/manifest.json,
    axioms.txt)."""
    import re
    import shutil
    import tempfile
    pc = load_reader()
    root = HERE.parent.parent
    repo = pc.Repo(root)
    unit = pc.find_unit(pc.load_units(repo), "two-sum/package")
    printed = re.findall(r"(?m)^#print axioms (\S+)",
                         (root / "experiments/two-sum/Axioms.lean").read_text())
    base = {
        "envelope.json": json.dumps({"experiment": "two-sum", "outcome": "success",
                                     "sha": repo.revision}),
        "out/manifest.json": json.dumps({"claims": [
            {"claim": "c1", "status": "proven", "target": "shared", "scope": "s",
             "evidence": "e"},
            {"claim": "c2", "status": "tested", "target": "rust", "scope": "s",
             "evidence": "with rustc 1.97.1 on x86_64 Linux"}]}),
        "axioms.txt": "".join(f"'{t}' depends on axioms: [propext]\n" for t in printed),
    }

    def edit(path, fn):
        def apply(files):
            files = dict(files)
            files[path] = fn(files[path])
            return files
        return apply

    def env(**kw):
        return edit("envelope.json", lambda t: json.dumps({**json.loads(t), **kw}))

    def claim(i, **kw):
        def f(t):
            m = json.loads(t)
            m["claims"][i].update(kw)
            return json.dumps(m)
        return edit("out/manifest.json", f)

    cases = [
        ("baseline", lambda f: f),
        ("envelope sha of another commit", env(sha="f21848b" + "0" * 33)),
        ("envelope names another experiment", env(experiment="splitmix64")),
        ("envelope outcome failure", env(outcome="failure")),
        ("manifest claim proven -> refuted", claim(0, status="refuted")),
        ("manifest claim tested text: other rustc", claim(1, evidence="with rustc 1.80.0 on x86_64 Linux")),
        ("manifest from another commit (one claim dropped)",
         edit("out/manifest.json", lambda t: json.dumps(
             {"claims": json.loads(t)["claims"][:1]}))),
        ("axioms.txt adds sorryAx to one theorem",
         edit("axioms.txt", lambda t: t.replace("[propext]", "[propext, sorryAx]", 1))),
        ("axioms.txt missing", lambda f: {k: v for k, v in f.items() if k != "axioms.txt"}),
    ]
    required = ["common.reproducible", "common.semantic-assurance", "model.conformance",
                "model.claim-scope"]
    results = []
    for label, fn in cases:
        files = fn(base)
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp) / "placement-evidence-two-sum"
            for rel, text in files.items():
                (d / rel).parent.mkdir(parents=True, exist_ok=True)
                (d / rel).write_text(text)
            before = len(repo.problems)
            ev = pc.Evidence(repo, tmp, unit)
            ev.reproducible()
            ev.assurance_and_model(required)
            problems = repo.problems[before:]
            del repo.problems[before:]
        results.append({"case": label,
                        "evidence": {e["claim"]: [e["status"], e["validation"],
                                                  e["revision"]["commit"][:7]]
                                     for e in ev.items},
                        "problems": problems})
    base_ev = results[0]["evidence"]
    for r in results:
        r["status_changed"] = r["evidence"] != base_ev
        r["problem_reported"] = bool(r["problems"])
    print(json.dumps({"revision": repo.revision, "results": results}, indent=1))
    return results


def selftest():
    """N3 and N2 for the differ itself, on synthetic files."""
    fa = {"placement-evidence-x/envelope.json": b'{"experiment": "x", "outcome": "success", "sha": "a"}',
          "placement-evidence-x/out/manifest.json": b'{"claims": [{"claim": "c", "status": "proven"}]}',
          "placement-evidence-x/axioms.txt": b"'T' depends on axioms: [propext]\n"}
    n3 = all(r["result"] == "identical" for r in compare_files(fa, dict(fa)))
    perturbed = [
        ("envelope sha", "placement-evidence-x/envelope.json",
         b'{"experiment": "x", "outcome": "success", "sha": "b"}'),
        ("manifest status", "placement-evidence-x/out/manifest.json",
         b'{"claims": [{"claim": "c", "status": "tested"}]}'),
        ("key order only", "placement-evidence-x/envelope.json",
         b'{"sha": "a", "outcome": "success", "experiment": "x"}'),
        ("axioms line", "placement-evidence-x/axioms.txt",
         b"'T' depends on axioms: [propext, sorryAx]\n"),
    ]
    rows = []
    for label, key, new in perturbed:
        fb = dict(fa)
        fb[key] = new
        diff = [r for r in compare_files(fa, fb) if r["result"] != "identical"]
        rows.append({"case": label, "found": diff})
    print(json.dumps({"N3_self_identical": n3, "N2": rows}, indent=1))


def main(argv):
    if not argv:
        raise SystemExit(__doc__)
    cmd, args = argv[0], argv[1:]
    if cmd == "fetch":
        fetch(args or sorted({r for _, a, b in PAIRS for r in (a, b)}))
    elif cmd == "compare":
        compare(*args)
    elif cmd == "controls":
        controls(args[0])
    elif cmd == "meta":
        meta(int(args[0]) if args else 2)
    elif cmd == "meta-summary":
        print(json.dumps(meta_summary(json.loads((DATA / "meta.json").read_text())), indent=1))
    elif cmd == "rates":
        rates(args or None)
    elif cmd == "reader":
        reader()
    elif cmd == "selftest":
        selftest()
    elif cmd == "all":
        for label, a, b in PAIRS:
            res = compare(a, b, label, quiet=True)
            diff = [r for r in res["rows"] if r["result"] != "identical"]
            print(json.dumps({"label": label, "a": a, "b": b,
                              "files": len(res["rows"]),
                              "identical": len(res["rows"]) - len(diff),
                              "not_identical": diff}))
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
