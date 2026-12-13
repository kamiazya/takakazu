#!/usr/bin/env python3
"""Run one build command and record its cost in a JSON file.

Usage: measure.py RECORD PACKAGE DIR -- COMMAND...

Runs COMMAND in DIR and writes, under the key PACKAGE (with `-`, the `name` of DIR's
lakefile.toml) of the JSON object in RECORD (other keys are kept): the command, the wall-clock time in seconds, the peak resident set size in
KiB, the method of that measurement, the exit code, the Lean toolchain of DIR, the CPU model,
the number of logical CPUs, the date (UTC) and the revision (the environment variable
REVISION or GITHUB_SHA; null with the reason otherwise). GNU time is not used: the peak
resident set size is `ru_maxrss` of `getrusage(RUSAGE_CHILDREN)` after the command ends, the
largest peak of one process among the command and its waited descendants (Linux, KiB).
Exits with the command's exit code.
"""
import datetime
import json
import os
import resource
import subprocess
import sys
import time


def cpu_model():
    try:
        with open("/proc/cpuinfo", encoding="utf-8") as f:
            for line in f:
                if line.startswith("model name"):
                    return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return None


def main(argv):
    if len(argv) < 5 or argv[3] != "--":
        print(__doc__, file=sys.stderr)
        return 2
    record, package, cwd, cmd = argv[0], argv[1], argv[2], argv[4:]
    if package == "-":  # the package name of DIR's lakefile.toml
        with open(os.path.join(cwd, "lakefile.toml"), encoding="utf-8") as f:
            package = next(line.split('"')[1] for line in f if line.startswith("name = "))
    start = time.monotonic()
    code = subprocess.call(cmd, cwd=cwd)
    wall = time.monotonic() - start
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    try:
        with open(os.path.join(cwd, "lean-toolchain"), encoding="utf-8") as f:
            toolchain = f.read().strip()
    except OSError:
        toolchain = None
    rev = os.environ.get("REVISION") or os.environ.get("GITHUB_SHA")
    entry = {
        "command": " ".join(cmd),
        "wall_seconds": round(wall, 1),
        "peak_rss_kib": rss,
        "peak_rss_method": "ru_maxrss of getrusage(RUSAGE_CHILDREN), Linux, KiB",
        "exit_code": code,
        "toolchain": toolchain,
        "cpu_model": cpu_model(),
        "logical_cpus": os.cpu_count(),
        "date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "revision": rev,
    }
    if rev is None:
        entry["revision_note"] = "not recorded: neither REVISION nor GITHUB_SHA was set"
    data = {}
    if os.path.exists(record):
        with open(record, encoding="utf-8") as f:
            data = json.load(f)
    data[package] = entry
    with open(record, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=1, ensure_ascii=False, sort_keys=True)
        f.write("\n")
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
