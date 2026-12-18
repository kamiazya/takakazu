#!/usr/bin/env python3
"""F1 H1.5: elaboration time and peak memory of A vs C' (and B, for information) on the whole
corpus.

Usage: python3 -I tools/measure_cost.py [RUNS]

Writes out/whole/<ap>.lean (the approach's imports, then every corpus file with its markers
turned into frontend commands) and out/whole/<ap>-base.lean (the same imports and corpus, with
no frontend command). Runs `lean --tstack=8192` on each, RUNS times (default 5), interleaved,
with RLIMIT_AS = 8 GiB and LEAN_NUM_THREADS=1. /usr/bin/time is not installed here, so wall time
comes from time.monotonic() and peak memory from the child's ru_maxrss (os.wait4), the value
/usr/bin/time -v reports as "Maximum resident set size". Results: out/cost-runs.tsv (every run)
and out/cost-summary.tsv (medians and ratios).
"""
import os
import resource
import statistics
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from run_corpus import APPROACHES, F1, LEAN, MARK, lean_path  # noqa: E402

LIMIT = 8388608 * 1024


def whole(ap, with_cmds):
    cmd, imports = APPROACHES[ap]
    out = [f"import {m}" for m in imports]
    for f in sorted(os.listdir(os.path.join(F1, "corpus"))):
        if not f.endswith(".lean"):
            continue
        for l in open(os.path.join(F1, "corpus", f)).read().splitlines():
            m = MARK.match(l)
            if m and with_cmds:
                out.append(f"{cmd} {m.group(2)} from {m.group(3)}")
            elif not m:
                out.append(l)
    d = os.path.join(F1, "out", "whole")
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, f"{ap}{'' if with_cmds else '-base'}.lean")
    open(path, "w").write("\n".join(out) + "\n")
    return path


def limit():
    resource.setrlimit(resource.RLIMIT_AS, (LIMIT, LIMIT))


def once(path, lp):
    env = dict(os.environ, LEAN_PATH=lp, LEAN_NUM_THREADS="1", MALLOC_ARENA_MAX="2")
    t0 = time.monotonic()
    p = subprocess.Popen([LEAN, "--tstack=8192", path], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                         env=env, cwd=F1, preexec_fn=limit)
    _, status, ru = os.wait4(p.pid, 0)
    t = time.monotonic() - t0
    return t, ru.ru_maxrss, os.waitstatus_to_exitcode(status)


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    lp = lean_path()
    configs = [(ap, w) for ap in ["A", "Cp", "B"] for w in (True, False)]
    paths = {c: whole(*c) for c in configs}
    rows = []
    for r in range(runs):
        for c in configs:
            t, rss, code = once(paths[c], lp)
            name = c[0] + ("" if c[1] else "-base")
            rows.append((r, name, t, rss, code))
            print(r, name, f"{t:.3f}s", f"{rss} KiB", f"exit={code}", flush=True)
    with open(os.path.join(F1, "out", "cost-runs.tsv"), "w") as f:
        f.write("run\tconfig\twall_s\tmaxrss_kib\texit\n")
        for r in rows:
            f.write("\t".join(map(str, r)) + "\n")
    med = {}
    for name in sorted({r[1] for r in rows}):
        ts = [r[2] for r in rows if r[1] == name]
        ms = [r[3] for r in rows if r[1] == name]
        med[name] = (statistics.median(ts), statistics.median(ms), min(ts), max(ts))
    with open(os.path.join(F1, "out", "cost-summary.tsv"), "w") as f:
        f.write("config\tmedian_wall_s\tmedian_maxrss_kib\tmin_wall_s\tmax_wall_s\n")
        for k, v in med.items():
            f.write(f"{k}\t{v[0]:.3f}\t{v[1]}\t{v[2]:.3f}\t{v[3]:.3f}\n")
        for ap in ["Cp", "B"]:
            tot_t = med[ap][0] / med["A"][0]
            tot_m = med[ap][1] / med["A"][1]
            net_a = med["A"][0] - med["A-base"][0]
            net_x = med[ap][0] - med[ap + "-base"][0]
            net = net_x / net_a if net_a > 0 else float("nan")
            f.write(f"ratio {ap}/A\twall_total={tot_t:.3f}\tmaxrss_total={tot_m:.3f}\t"
                    f"wall_net_of_base={net:.3f} (net A {net_a:.3f}s, net {ap} {net_x:.3f}s)\t\n")
    print(open(os.path.join(F1, "out", "cost-summary.tsv")).read())


if __name__ == "__main__":
    main()
