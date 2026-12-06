#!/usr/bin/env bash
# Time the realizations of conv-cost-model on the CPU (bench_cpu.rs bench), as pre-registered in
# PREREGISTRATION.md (section 9), and write the records records/timing.json (the values that the
# manifest's claim cpu_timing must state) and records/runs.json (every configuration: minimum,
# quartiles, median and maximum of the 31 runs of each plan). Run by hand, not in CI: the times
# depend on the machine and on what else runs on it.
#
# Steps: build and generate the emitted conv8 and the model costs; compile bench_cpu.rs with
# rustc -C opt-level=3 (the optimization level of Cargo's release profile); check it against
# the vectors; run it; read the crossovers as section 8 of the pre-registration defines them
# (summarize.py below); record the tools, the CPU, the date.
#
# Usage: bash experiments/conv-cost-model/bench.sh
set -euo pipefail

case "${1:-}" in
  "") ;;
  *) echo "usage: bench.sh" >&2; exit 2 ;;
esac

cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
for tool in lake rustc python3; do
  command -v "$tool" >/dev/null || { echo "required tool not found: $tool" >&2; exit 127; }
done

tc=../../scripts/tested-claims.py
mkdir -p out records
lake build
lake exe generate rust > out/conv8.rs
lake exe generate model > out/model.txt
lake exe generate vectors > out/vectors.txt
rustc --edition=2021 --crate-type lib -Dwarnings -C opt-level=3 --crate-name conv8 out/conv8.rs -o out/libconv8.rlib
rustc --edition=2021 -Dwarnings -C opt-level=3 bench_cpu.rs --extern conv8=out/libconv8.rlib -o out/bench_cpu_bench
./out/bench_cpu_bench check out/vectors.txt
./out/bench_cpu_bench bench | tee out/bench.log

rec=records/timing.json
rm -f "$rec"
python3 "$tc" set "$rec" date "$(date -u +%Y-%m-%d)"
python3 "$tc" set "$rec" rustc "$(rustc --version)"
python3 "$tc" set "$rec" cpu "$(sed -n 's/^model name[[:space:]]*: //p' /proc/cpuinfo | head -1)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s) $(uname -r | cut -d- -f1), $(nproc) logical CPUs, not dedicated"
python3 -I - out/bench.log out/model.txt records/runs.json "$rec" <<'PY'
import json, statistics, sys

log, model_path, runs_path, rec_path = sys.argv[1:]
times = {}
for line in open(log):
    w = line.split()
    if w and w[0] == "time":
        config, n, plan, reps = w[1], int(w[2]), w[3], int(w[4])
        ts = sorted(float(v) for v in w[5:])
        q = statistics.quantiles(ts, n=4)
        times[(config, n, plan)] = dict(reps=reps, min=ts[0], q1=q[0], median=statistics.median(ts),
                                        q3=q[2], max=ts[-1])
json.dump({f"{c} {n} {p}": v for (c, n, p), v in sorted(times.items())}, open(runs_path, "w"),
          indent=1, sort_keys=True)

def separated_faster(config, n, a, b):
    """a is faster than b at n with the ranges [min, max] of their runs not overlapping."""
    ta, tb = times[(config, n, a)], times[(config, n, b)]
    return ta["max"] < tb["min"]

rec = json.load(open(rec_path))
def put(k, v):
    rec[k] = str(v)

def crossover(config, ns, fast, slow):
    """n_lo: the largest n at which slow is separated and faster; n_hi: the smallest n from
    which fast is separated and faster at that n and every larger one."""
    lo = max([n for n in ns if separated_faster(config, n, slow, fast)], default=0)
    hi = 0
    for n in sorted(ns, reverse=True):
        if separated_faster(config, n, fast, slow):
            hi = n
        else:
            break
    return lo, hi

ns = sorted({n for (c, n, _) in times if c == "cyclic-k1"})
for k in (1, 16):
    config = f"cyclic-k{k}"
    lo, hi = crossover(config, ns, "radix2Fused", "directCombined")
    put(f"p1.k{k}.n_lo", lo)
    put(f"p1.k{k}.n_hi", hi if hi else "none")
    if hi and hi <= 8 or lo >= 32 or not hi:
        verdict = "refuted"
    elif lo >= 8 and hi <= 32:
        verdict = "supported"
    else:
        verdict = "not decided"
    put(f"p1.k{k}.verdict", verdict)
    # Not a pre-registered reading: the smallest n from which the median of radix2Fused is below
    # that of directCombined at that n and every larger one.
    med = 0
    for n in sorted(ns, reverse=True):
        if times[(config, n, "radix2Fused")]["median"] < times[(config, n, "directCombined")]["median"]:
            med = n
        else:
            break
    put(f"median_crossover.k{k}", med if med else "none")
    # P3: the quadratic plans never separated and faster than combining first, n <= 512.
    p3 = [n for n in ns if n <= 512 and any(
        separated_faster(config, n, q, "directCombined") for q in ("nttStaged", "nttFused"))]
    put(f"p3.k{k}", "supported" if not p3 else "refuted at n = " + ", ".join(map(str, p3)))
    for n in (8, 16, 32, 2048):
        for plan in ("directCombined", "radix2Fused"):
            put(f"median.{config}.{n}.{plan}", f"{times[(config, n, plan)]['median']:.0f}")
las = sorted({n for (c, n, _) in times if c == "linear-l3-k16"})
p4 = [la for la in las if not separated_faster("linear-l3-k16", la, "direct", "radix2Fused")]
put("p4", "supported" if not p4 else "refuted at la = " + ", ".join(map(str, p4)))
put("p5", "supported" if separated_faster("conv8-k16", 8, "directCombined", "conv8") else "refuted")
for plan in ("directCombined", "conv8"):
    put(f"median.conv8-k16.{plan}", f"{times[('conv8-k16', 8, plan)]['median']:.0f}")
# The model crossovers at the measured lengths, from `generate model`.
model = {}
for line in open(model_path):
    w = line.split()
    model[(w[1], int(w[2]), int(w[4]), w[5])] = (int(w[6]), int(w[7]))
for k in (1, 16):
    for i, name in ((0, "mul"), (1, "ops")):
        first = min(n for n in ns if model[("cyclic", n, k, "radix2Fused")][i] <
                    model[("cyclic", n, k, "directCombined")][i])
        put(f"model.k{k}.{name}", first)
json.dump(rec, open(rec_path, "w"), indent=1, sort_keys=True)
open(rec_path, "a").write("\n")
PY
cat "$rec"
