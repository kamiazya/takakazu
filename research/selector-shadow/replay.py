#!/usr/bin/env python3
"""Shadow replay of select.py over recorded pull-request runs of the experiments workflow.

Usage: python3 -P research/selector-shadow/replay.py [--repo DIR] [--limit N] [--shard I/N]

Reads data/raw/runs.tsv, data/raw/jobs/<run>.json and data/raw/discover/<run>.log (fetched by
fetch.sh), and for every pull-request run whose discover job succeeded:
  (a) the selection that scripts/experiments-matrix.py made in CI (parsed from the discover
      log), and the same script re-run read-only on the head tree (git archive; GIT_DIR points
      at the repository, so its `git merge-base`/`git diff` read commits only);
  (b) select.py in --mode precise and --mode strict;
  (c) the jobs of the run, with conclusion and runner seconds.
Writes data/replay.jsonl (one line per run). summarize.py computes the tables.
"""
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
RAW = HERE / "data" / "raw"
sys.path.insert(0, str(HERE))
import importlib.util  # noqa: E402

spec = importlib.util.spec_from_file_location("selector", HERE / "select.py")
selector = importlib.util.module_from_spec(spec)
spec.loader.exec_module(selector)


def jobs_of(run_id):
    out = []
    path = RAW / "jobs" / f"{run_id}.json"
    if not path.exists():
        return None
    for line in path.read_text().splitlines():
        try:
            o = json.loads(line)
        except ValueError:
            continue
        if "name" not in o or "run_id" not in o:
            continue
        secs = None
        if o.get("started_at") and o.get("completed_at") and o.get("runner_name"):
            from datetime import datetime
            a = datetime.fromisoformat(o["started_at"].replace("Z", "+00:00"))
            b = datetime.fromisoformat(o["completed_at"].replace("Z", "+00:00"))
            secs = max(0, (b - a).total_seconds())
        out.append({"id": o["id"], "name": o["name"], "conclusion": o["conclusion"], "seconds": secs})
    return out


def job_ids(name):
    """The selector ids a CI job covers."""
    m = re.fullmatch(r"check \((.*)\)", name)
    if m:
        return [f"check:{x.strip()}" for x in m.group(1).split(",")]
    return [{"discover experiments": "discover", "placement report": "placement-report"}.get(name, name)]


def parse_discover(log):
    text = log.read_text(errors="replace")
    base = re.search(r"\s BASE: ([0-9a-f]{40})", text)
    head = re.search(r"\s HEAD: ([0-9a-f]{40})", text)
    count = re.search(r"Z count=(\d+)", text)
    total = re.search(r"Z total=(\d+)", text)
    matrix = re.search(r"Z matrix=(\{.*\})\s*$", text, re.M)
    names = None
    if matrix:
        try:
            names = sorted(m["experiment"] for job in json.loads(matrix.group(1))["include"] for m in job.get("members", [job]))
        except (ValueError, KeyError, TypeError):
            names = None
    reasons = re.findall(r"Z selection: (.*)", text)
    return {"base": base and base.group(1), "head": head and head.group(1),
            "count": count and int(count.group(1)), "total": total and int(total.group(1)),
            "matrix_names": names, "matrix_reasons": reasons}


def rerun_matrix(repo, base, head):
    """scripts/experiments-matrix.py of the head commit, on the head tree, read-only."""
    gitdir = subprocess.run(["git", "-C", repo, "rev-parse", "--git-common-dir"], capture_output=True,
                            text=True, check=True).stdout.strip()
    gitdir = str((Path(repo) / gitdir).resolve())
    with tempfile.TemporaryDirectory() as tmp:
        data = subprocess.run(["git", "-C", repo, "archive", "--format=tar", head], capture_output=True,
                              check=True).stdout
        tar_path = os.path.join(tmp, "t.tar")
        Path(tar_path).write_bytes(data)
        tree = os.path.join(tmp, "tree")
        os.mkdir(tree)
        with tarfile.open(tar_path) as tar:
            tar.extractall(tree, filter="data")
        env = dict(os.environ, GIT_DIR=gitdir, GIT_WORK_TREE=tree, PYTHONDONTWRITEBYTECODE="1")
        p = subprocess.run([sys.executable, "scripts/experiments-matrix.py", ".", "--event", "pull_request",
                            "--base", base, "--head", head], cwd=tree, env=env, capture_output=True, text=True)
    if p.returncode != 0:
        return {"error": p.stderr[-500:]}
    out = dict(line.split("=", 1) for line in p.stdout.splitlines() if "=" in line)
    names = sorted(m["experiment"] for job in json.loads(out["matrix"])["include"] for m in job.get("members", [job]))
    return {"names": names, "total": int(out["total"])}


def main(argv):
    repo = str(HERE.parents[1])
    limit = None
    if "--repo" in argv:
        repo = argv[argv.index("--repo") + 1]
    if "--limit" in argv:
        limit = int(argv[argv.index("--limit") + 1])
    runs = [line.rstrip("\n").split("\t") for line in (RAW / "runs.tsv").read_text().splitlines()]
    shard, shards = 0, 1
    if "--shard" in argv:
        shard, shards = map(int, argv[argv.index("--shard") + 1].split("/"))
    out_path = HERE / "data" / (f"replay.{shard}.jsonl" if shards > 1 else "replay.jsonl")
    done = set()
    if out_path.exists():
        done = {json.loads(line)["run_id"] for line in out_path.read_text().splitlines()}
    cache = {}
    n = 0
    with out_path.open("a") as out:
        for run_id, event, head_sha, branch, status, conclusion, attempt, created, updated, started in runs:
            if event != "pull_request" or run_id in done or int(run_id) % shards != shard:
                continue
            log = RAW / "discover" / f"{run_id}.log"
            if not log.exists() or log.stat().st_size < 1000:
                continue
            d = parse_discover(log)
            if not d["base"] or d["head"] != head_sha:
                continue
            key = (d["base"], d["head"])
            if key not in cache:
                t = time.monotonic()
                try:
                    res = selector.run(repo, d["base"], d["head"], modes=("precise", "strict"))
                except subprocess.CalledProcessError as error:
                    res = {"error": str(error)}
                try:
                    mx = rerun_matrix(repo, d["base"], d["head"])
                except subprocess.CalledProcessError as error:
                    mx = {"error": str(error)}
                cache[key] = (res, mx, round(time.monotonic() - t, 2))
            res, mx, _ = cache[key]
            record = {"run_id": run_id, "branch": branch, "created": created, "conclusion": conclusion,
                      "attempt": int(attempt), "discover": d, "matrix_rerun": mx, "jobs": jobs_of(run_id)}
            if "error" in res:
                record["selector_error"] = res["error"]
            else:
                for mode in ("precise", "strict"):
                    r = res[mode]
                    record[mode] = {k: r[k] for k in ("merge_base", "changed", "everything", "selected",
                                                      "universe", "wide", "seconds")}
                    record[mode]["rules"] = sorted({x["rule"] for x in r["reasons"]})
                    record[mode]["unclassified"] = [x["path"] for x in r["reasons"] if x["rule"] in ("U", "G")][:5]
            out.write(json.dumps(record) + "\n")
            out.flush()
            n += 1
            if limit and n >= limit:
                break
    print(f"replayed {n} runs", file=sys.stderr)


if __name__ == "__main__":
    main(sys.argv)
