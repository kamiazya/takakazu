#!/usr/bin/env python3
"""Measure compilation and run time of the generic and the emitted Rust, and write a record.

Usage: measure.py RECORD.json   (from experiments/monoid-scan, after check.sh, which leaves the
generated files in out/; run by hand, not in CI)

Compilation, REPEAT times each, wall-clock time of one rustc process:
* generic-lib: generic/monoid_generic.rs with the lawful implementations, as a library;
* generic-use: probe_generic.rs, which instantiates the generic scan at the three instances
  and four elements, against that library;
* emitted-lib: the emitted Rust (three concrete functions), as a library.
All with --edition=2021 --crate-type lib -C opt-level=3 -C codegen-units=1.

Run time, REPEAT runs of bench.rs (-C opt-level=3, both libraries built with -C opt-level=3):
for each instance, 2^26 blocks of four words through the generic function and through the
emitted one, in one process, the generic one first.

The record holds, for each measurement, the least, the median and the greatest time, with the
rustc version, the host, the number of CPUs and the date. Times depend on the machine and on
what else runs on it: the record is an observation of one run. Nothing compares the times with
a threshold, and no ordering between generic and emitted code is assumed.
"""
import datetime
import json
import os
import platform
import statistics
import subprocess
import sys
import time

REPEAT = 10
BASE = ["rustc", "--edition=2021", "-C", "opt-level=3", "-C", "codegen-units=1"]
LIB = BASE + ["--crate-type", "lib"]
GENERIC = "--extern=monoid_generic=out/measure/libmonoid_generic.rlib"
EMITTED = "--extern=monoid_scan=out/measure/libmonoid_scan.rlib"
COMPILE = {
    "generic-lib": LIB + ["--crate-name", "monoid_generic", "out/monoid_generic.rs",
                          "-o", "out/measure/libmonoid_generic.rlib"],
    "generic-use": LIB + ["--crate-name", "probe_generic", "probe_generic.rs", GENERIC,
                          "-o", "out/measure/libprobe_generic.rlib"],
    "emitted-lib": LIB + ["--crate-name", "monoid_scan", "out/monoid_scan.rs",
                          "-o", "out/measure/libmonoid_scan.rlib"],
}


def spread(values):
    return {"min": min(values), "median": statistics.median(values), "max": max(values)}


def main(argv):
    if len(argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    os.makedirs("out/measure", exist_ok=True)
    compile_ms = {}
    for name, command in COMPILE.items():
        times = []
        for _ in range(REPEAT):
            start = time.perf_counter()
            subprocess.run(command, check=True)
            times.append(round((time.perf_counter() - start) * 1000, 1))
        compile_ms[name] = spread(times)
    subprocess.run(BASE + ["bench.rs", GENERIC, EMITTED, "-o", "out/measure/bench"], check=True)
    runs, sums = {}, {}
    for _ in range(REPEAT):
        out = subprocess.run(["out/measure/bench"], check=True, capture_output=True, text=True).stdout
        for line in out.splitlines():
            name, kind, nanos, checksum = line.split()
            runs.setdefault(f"{name}.{kind}", []).append(round(int(nanos) / 1e6, 1))
            sums.setdefault(name, set()).add(checksum)
    if any(len(s) != 1 for s in sums.values()):
        print(f"the generic and the emitted function differ: {sums}", file=sys.stderr)
        return 1
    record = {
        "date": datetime.date.today().isoformat(),
        "rustc": subprocess.run(["rustc", "--version"], check=True, capture_output=True,
                                text=True).stdout.split()[1],
        "host": f"{platform.machine()} {platform.system()}",
        "cpus": os.cpu_count(),
        "repetitions": REPEAT,
        "blocks_per_run": 2 ** 26,
        "note": "one run on a machine shared with other work; times in milliseconds; an "
                "observation, not a tested claim, and no ordering is assumed",
        "compile_ms": compile_ms,
        "run_ms": {k: spread(v) for k, v in runs.items()},
    }
    with open(argv[0], "w", encoding="utf-8") as f:
        json.dump(record, f, indent=1)
        f.write("\n")
    print(json.dumps(record, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
