#!/usr/bin/env bash
# The timing of PREREGISTRATION.md, section 10 (H12), run once by hand on a machine that is not
# dedicated (other processes may run; no CPU pinning or frequency control); CI does not time
# anything. Runs bench.rs (one warm-up, then 31 timed runs interleaved across the realizations),
# adds the machine (CPU model, logical CPUs, operating system and kernel, rustc version and
# flags) and the date to records/timing-raw.json, then applies the decision rule of section 10 and
# writes records/timing.json, a flat object of strings read by scripts/tested-claims.py.
#
# Usage: bash experiments/semiring-graph/measure.sh             (measure, then convert)
#        bash experiments/semiring-graph/measure.sh --convert RAW  (convert a raw record only)
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p out records
raw=records/timing-raw.json
if [ "${1:-}" = "--convert" ]; then
  raw="$2"
else
  rustc --edition=2021 --crate-type lib -Dwarnings -O ../certifying-bfs/bfs_cert.rs -o out/libbfs_cert.rlib
  rustc --edition=2021 --crate-type lib -Dwarnings -C opt-level=3 semiring_graph.rs -o out/libsemiring_graph.rlib
  rustc --edition=2021 -Dwarnings -C opt-level=3 bench.rs --extern bfs_cert=out/libbfs_cert.rlib \
    --extern semiring_graph=out/libsemiring_graph.rlib -o out/bench
  ./out/bench 31 > out/bench.json
  python3 - out/bench.json "$raw" <<'PY'
import datetime, json, os, platform, subprocess, sys
r = json.load(open(sys.argv[1]))
cpu = next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo")
            if l.startswith("model name")), "unknown")
r["machine"] = {
    "label": "shared development container", "cpu": cpu, "logical_cpus": os.cpu_count(),
    "os": f"{platform.system()} {platform.release()}",
    "rustc": subprocess.check_output(["rustc", "--version"], text=True).split()[1],
    "flags": "--edition=2021 -C opt-level=3", "dedicated": False,
}
r["date"] = datetime.date.today().isoformat()
json.dump(r, open(sys.argv[2], "w"), indent=1, sort_keys=True)
PY
fi
python3 - "$raw" <<'PY'
import json, sys

r = json.load(open(sys.argv[1]))
names = ["bool_bfs", "bool_csr", "bool_dense", "minplus_csr", "minplus_dense"]
rec = {k: str(r[k]) for k in ("n", "m", "k", "runs", "date")}
for nm in names:
    for q in ("min", "median", "max", "iqr"):
        rec[f"{nm}.{q}"] = f"{r[nm][q]:.3f}"


def order(fast, slow):
    """Section 10: two realizations are separated when their [min, max] ranges do not overlap."""
    if r[fast]["max"] < r[slow]["min"]:
        return "faster"
    if r[slow]["max"] < r[fast]["min"]:
        return "slower"
    return "overlap"


a, b = order("bool_bfs", "bool_csr"), order("bool_csr", "bool_dense")
rec["t1"] = ("supported" if a == b == "faster" else
             "refuted" if "slower" in (a, b) else "not decided")
c = order("minplus_csr", "minplus_dense")
rec["t2"] = {"faster": "supported", "slower": "refuted"}.get(c, "not decided")
ratio = r["minplus_dense"]["median"] / r["minplus_csr"]["median"]
rec["ratio"] = f"{ratio:.1f}"
rec["t3"] = "supported" if 64 <= ratio <= 1024 else "refuted"
mach = r["machine"]
rec.update({"machine": mach["label"] + " (not dedicated; no CPU pinning or frequency control)",
            "cpu": mach["cpu"], "cores": str(mach["logical_cpus"]), "os": mach["os"],
            "rustc": mach["rustc"], "flags": mach["flags"]})
with open("records/timing.json", "w") as f:
    json.dump(rec, f, indent=2, sort_keys=True)
    f.write("\n")
print(json.dumps(rec, indent=2, sort_keys=True))
PY
