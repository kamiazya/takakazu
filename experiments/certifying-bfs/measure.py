"""Measure the Rust BFS and the Rust checker by hand, and write records/timing.json.

Not run by check.sh or CI: times on a shared machine are observations, and no check has a time
threshold. Builds bfs_cert.rs and bench.rs with rustc -O (release optimisation), runs the bench
with REPETITIONS repetitions (default 11) and records, for each timing graph of
PREREGISTRATION.md (section 7) and each measure (bfs, digest, core, check), the least, the median
and the greatest time in milliseconds, and the ratios of the medians core/bfs and check/bfs,
with the machine, the operating system, rustc and the date. The record is a flat JSON object of
strings, read by scripts/tested-claims.py (`record timing records/timing.json` in
tested-claims.txt).

Usage: python3 measure.py [REPETITIONS]   (run in this directory, after `check.sh` or alone)
"""
import datetime
import json
import os
import platform
import statistics
import subprocess
import sys


def run(*cmd):
    return subprocess.run(cmd, check=True, capture_output=True, text=True).stdout


def cpu_model():
    with open("/proc/cpuinfo") as f:
        for line in f:
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    return platform.processor() or "unknown"


def main():
    reps = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    os.makedirs("out", exist_ok=True)
    run("rustc", "--edition=2021", "--crate-type", "lib", "-Dwarnings", "-O", "bfs_cert.rs",
        "-o", "out/libbfs_cert.rlib")
    run("rustc", "--edition=2021", "-Dwarnings", "-O", "bench.rs", "--extern",
        "bfs_cert=out/libbfs_cert.rlib", "-o", "out/bench")
    out = run("./out/bench", str(reps))
    rec = {
        "date": datetime.date.today().isoformat(),
        "rustc": run("rustc", "--version").split()[1],
        "host": f"{platform.machine()} {platform.system()}",
        "cpu": cpu_model(),
        "cores": str(os.cpu_count()),
        "repetitions": str(reps),
    }
    medians = {}
    for line in out.splitlines():
        f = line.split()
        if f[0] == "graph":
            name = f[1]
            rec[f"{name}.n"], rec[f"{name}.m"], rec[f"{name}.reached"] = f[3], f[5], f[7]
        elif f[0] == "accepted":
            rec[f"{f[1]}.accepted"] = "yes"
        else:
            name, measure, times = f[0], f[1], [float(x) for x in f[2:]]
            med = statistics.median(times)
            medians[(name, measure)] = med
            for k, v in (("min", min(times)), ("median", med), ("max", max(times))):
                rec[f"{name}.{measure}.{k}"] = f"{v:.1f}"
    names = sorted({k[0] for k in medians})
    for name in names:
        for m in ("core", "check"):
            rec[f"{name}.ratio_{m}"] = f"{medians[(name, m)] / medians[(name, 'bfs')]:.2f}"
    for m in ("core", "check"):
        rec[f"max.ratio_{m}"] = f"{max(medians[(n, m)] / medians[(n, 'bfs')] for n in names):.2f}"
    os.makedirs("records", exist_ok=True)
    with open("records/timing.json", "w") as f:
        json.dump(rec, f, indent=2, sort_keys=True)
        f.write("\n")
    print(json.dumps(rec, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
