#!/usr/bin/env python3
"""Tables of the shadow replay (data/replay*.jsonl) -> data/summary.json and data/per_run.csv.

Usage: python3 -P research/selector-shadow/summarize.py

Cost model (an estimate, stated in the README): the runner seconds of a job are
completed_at - started_at. A `check (a, b, ...)` group's seconds are split evenly among its
members. A job that a variant would run but that did not run in this CI run is costed at the
median of that id over every replayed run of the same era (before/after check groups, #631,
2026-12-15T13:55Z); an id never observed gets the era median of all check members.
"""
import csv
import json
import re
import statistics
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
GROUPS_MERGED = "2026-12-15T13:55:00Z"
SUITES = ("library", "governance", "ir-fuzz", "graph-generators", "reference-realization",
          "conformance-harness", "generation")
ALWAYS = ("discover", "placement-report", "experiments", "governance")


def ids_of(name):
    if "${{" in name:
        return []  # a matrix job that was skipped (no experiment selected): it never ran
    m = re.fullmatch(r"check \((.*)\)", name)
    if m:
        return [f"check:{x.strip()}" for x in m.group(1).split(",")]
    return [{"discover experiments": "discover", "placement report": "placement-report"}.get(name, name)]


def load():
    rows = []
    import gzip
    for path in sorted(HERE.glob("data/replay*.jsonl*")):
        text = gzip.decompress(path.read_bytes()).decode() if path.suffix == ".gz" else path.read_text()
        rows += [json.loads(line) for line in text.splitlines() if line.strip()]
    return rows


def main():
    rows = load()
    # Per-id observed costs, by era.
    observed = defaultdict(list)
    for r in rows:
        era = "groups" if r["created"] >= GROUPS_MERGED else "single"
        for j in r["jobs"] or []:
            if j["seconds"] is None or j["conclusion"] not in ("success", "failure"):
                continue
            ids = ids_of(j["name"])
            for i in ids:
                observed[(era, i)].append(j["seconds"] / len(ids))
    median = {k: statistics.median(v) for k, v in observed.items()}
    member_median = {era: statistics.median([x for (e, i), v in observed.items() if e == era and i.startswith("check:")
                                             for x in v] or [0]) for era in ("single", "groups")}

    per_run, fn, failures = [], [], []
    matrix_disagree = []
    for r in rows:
        if "precise" not in r:
            continue
        era = "groups" if r["created"] >= GROUPS_MERGED else "single"
        actual = {}
        unmodelled = set()
        universe = set(r["precise"]["universe"])
        for j in r["jobs"] or []:
            ids = ids_of(j["name"])
            for i in ids:
                if j["seconds"] is not None:
                    actual[i] = actual.get(i, 0) + j["seconds"] / len(ids)
                if i not in universe:
                    unmodelled.add(i)
            if j["conclusion"] == "failure":
                for i in ids:
                    failures.append({"run": r["run_id"], "branch": r["branch"], "job": j["name"], "job_id": j["id"],
                                     "id": i, "group_size": len(ids),
                                     "precise": i in r["precise"]["selected"] or i in unmodelled,
                                     "strict": i in r["strict"]["selected"] or i in unmodelled,
                                     "matrix": True})

        def cost(i):
            if i in actual:
                return actual[i]
            return median.get((era, i), member_median[era] if i.startswith("check:") else 0.0)

        d = r["discover"]
        matrix_names = d["matrix_names"] or []
        matrix_ids = {f"check:{n}" for n in matrix_names} | set(SUITES) | set(ALWAYS)
        if r["matrix_rerun"].get("names") is not None and sorted(r["matrix_rerun"]["names"]) != sorted(matrix_names):
            matrix_disagree.append(r["run_id"])
        full = universe | unmodelled
        sets = {"full": full, "matrix": (matrix_ids & full) | unmodelled,
                "strict": set(r["strict"]["selected"]) | unmodelled,
                "precise": set(r["precise"]["selected"]) | unmodelled}
        costs = {k: sum(cost(i) for i in v) for k, v in sets.items()}
        suite_cost = {k: sum(cost(i) for i in v if i in SUITES) for k, v in sets.items()}
        n_exp = len([i for i in universe if i.startswith("check:")])
        alls = [x for x in d["matrix_reasons"] if x.startswith("all:")]
        if alls:
            m = re.search(r"'([^']*)'", alls[0])
            path = m.group(1) if m else alls[0][:40]
            reason = "all: " + (path.split("/")[0] + "/" if "/" in path else path)
            if "which the tree does not hold" in alls[0]:
                reason = "all: deleted experiment directory"
        else:
            reason = "some or none"
        per_run.append({
            "run_id": r["run_id"], "branch": r["branch"], "created": r["created"], "era": era,
            "conclusion": r["conclusion"], "changed": r["precise"]["changed"],
            "experiments": n_exp, "matrix_count": d["count"],
            "strict_count": len([i for i in sets["strict"] if i.startswith("check:")]),
            "precise_count": len([i for i in sets["precise"] if i.startswith("check:")]),
            "precise_suites": len([i for i in sets["precise"] if i in SUITES]),
            "precise_everything": r["precise"]["everything"], "rules": "".join(r["precise"]["rules"]),
            "first_global_or_unclassified": (r["precise"]["unclassified"] or [""])[0],
            **{f"cost_{k}": round(v) for k, v in costs.items()},
            **{f"suitecost_{k}": round(v) for k, v in suite_cost.items()},
            "matrix_reason": reason,
            "selector_seconds": r["precise"]["seconds"], "unmodelled": " ".join(sorted(unmodelled)),
        })
    for f in failures:
        if not f["precise"] or not f["strict"]:
            fn.append(f)

    completed = [p for p in per_run if p["conclusion"] in ("success", "failure")]

    def share(rows_, a, b):
        tot_a = sum(p[f"cost_{a}"] for p in rows_)
        tot_b = sum(p[f"cost_{b}"] for p in rows_)
        per = [1 - p[f"cost_{b}"] / p[f"cost_{a}"] for p in rows_ if p[f"cost_{a}"]]
        return {"total_saving_share": round(1 - tot_b / tot_a, 4) if tot_a else None,
                "median_saving_share": round(statistics.median(per), 4) if per else None,
                "mean_saving_share": round(statistics.mean(per), 4) if per else None,
                "runs_with_any_saving": sum(1 for x in per if x > 1e-9),
                "total_saved_job_minutes": round((tot_a - tot_b) / 60, 1)}

    summary = {"runs_replayed": len(per_run), "runs_completed": len(completed),
               "distinct_heads": len({p['run_id'] for p in per_run}),
               "matrix_rerun_disagreements": matrix_disagree,
               "failed_job_ids": len(failures), "failed_runs": len({f['run'] for f in failures}),
               "fn_candidates": fn,
               "precise_selects_everything": sum(p["precise_everything"] for p in completed),
               "strict_selects_everything": None,
               "cost_job_minutes_total": {k: round(sum(p[f"cost_{k}"] for p in completed) / 60, 1)
                                          for k in ("full", "matrix", "strict", "precise")},
               "saving": {f"{b}_vs_{a}": share(completed, a, b) for a, b in
                          (("full", "matrix"), ("full", "precise"), ("matrix", "precise"), ("matrix", "strict"),
                           ("full", "strict"))},
               "by_era": {era: {f"{b}_vs_{a}": share([p for p in completed if p["era"] == era], a, b)
                                for a, b in (("matrix", "precise"), ("full", "precise"), ("full", "matrix"))}
                          for era in ("single", "groups")},
               "selector_seconds": {"median": statistics.median([p["selector_seconds"] for p in per_run]),
                                    "max": max(p["selector_seconds"] for p in per_run)},
               "unmodelled_jobs": sorted({u for p in per_run for u in p["unmodelled"].split()})}
    from collections import Counter
    causes = Counter()
    for p in completed:
        if p["precise_everything"]:
            path = p["first_global_or_unclassified"]
            causes[path if path.count("/") < 1 else path.split("/")[0] + "/" + (path.split("/")[1] if path.startswith(".github") else "*")] += 1
    summary["precise_everything_first_cause"] = causes.most_common()
    # Where the saving of precise over the matrix comes from: suite jobs vs experiment checks.
    tot = lambda k: sum(p[k] for p in completed)
    summary["precise_vs_matrix_decomposition_job_minutes"] = {
        "suites": round((tot("suitecost_matrix") - tot("suitecost_precise")) / 60, 1),
        "experiments_and_always": round(((tot("cost_matrix") - tot("suitecost_matrix")) -
                                         (tot("cost_precise") - tot("suitecost_precise"))) / 60, 1),
        "strict_minus_precise": round((tot("cost_strict") - tot("cost_precise")) / 60, 1)}
    windows = {"before #658 window (2026-12-12)": ("", "2026-12-13T00:00:00Z"),
               "#658 baseline window": ("2026-12-13T00:00:00Z", "2026-12-16T04:08:16Z"),
               "after the #658 pin": ("2026-12-16T04:08:16Z", "9999")}
    summary["by_window"] = {}
    for name, (lo, hi) in windows.items():
        sel = [p for p in completed if lo <= p["created"] < hi]
        summary["by_window"][name] = {
            "completed_runs": len(sel), "branches": len({p["branch"] for p in sel}),
            "job_minutes": {k: round(sum(p[f"cost_{k}"] for p in sel) / 60, 1) for k in ("full", "matrix", "strict", "precise")},
            "precise_vs_matrix": share(sel, "matrix", "precise") if sel else None,
            "precise_vs_full": share(sel, "full", "precise") if sel else None}
    by_reason = defaultdict(lambda: [0, 0, 0])
    for p in completed:
        b = by_reason[p["matrix_reason"]]
        b[0] += 1
        b[1] += p["cost_matrix"]
        b[2] += p["cost_matrix"] - p["cost_precise"]
    summary["precise_vs_matrix_by_matrix_reason"] = {
        k: {"runs": n, "matrix_job_minutes": round(c / 60, 1), "saved_job_minutes": round(v / 60, 1)}
        for k, (n, c, v) in sorted(by_reason.items(), key=lambda kv: -kv[1][2])}
    summary["replayed_runs_all_conclusions"] = len(per_run)
    summary["branches"] = len({p["branch"] for p in per_run})
    # How often each selector picks fewer experiments than the matrix.
    summary["precise_fewer_experiments_than_matrix"] = sum(1 for p in completed if p["precise_count"] < (p["matrix_count"] or 0))
    summary["precise_more_experiments_than_matrix"] = sum(1 for p in completed if p["precise_count"] > (p["matrix_count"] or 0))
    summary["precise_fewer_suites"] = sum(1 for p in completed if p["precise_suites"] < len(SUITES))
    (HERE / "data" / "summary.json").write_text(json.dumps(summary, indent=1) + "\n")
    with (HERE / "data" / "per_run.csv").open("w", newline="") as handle:
        w = csv.DictWriter(handle, fieldnames=list(per_run[0]))
        w.writeheader()
        w.writerows(sorted(per_run, key=lambda p: p["created"]))
    print(json.dumps({k: v for k, v in summary.items() if k != "fn_candidates"}, indent=1))
    print("fn candidates:", len(fn))
    for f in fn:
        print("  ", f)


if __name__ == "__main__":
    main()
