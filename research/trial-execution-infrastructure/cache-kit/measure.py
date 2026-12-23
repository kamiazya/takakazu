#!/usr/bin/env python3
"""Run one phase of the before/after comparison and measure it (`/usr/bin/time` is not installed).

Usage: measure.py NAME LOG CWD -- COMMAND...

Runs COMMAND in CWD with stdout and stderr to LOG, and prints one tab-separated line:
  NAME  exit  wall_s  user_s  sys_s  peak_rss_mib  built  replayed
user and sys are the CPU times of all waited-for descendants (getrusage RUSAGE_CHILDREN).
peak_rss is the largest resident set of any single one of them (ru_maxrss), not a sum.
built and replayed count the `] Built ` and `] Replayed ` lines of LOG (Lake's job lines).
Exits with COMMAND's exit code.
"""
import re
import resource
import subprocess
import sys
import time


def main(argv):
    if len(argv) < 6 or argv[4] != "--":
        print(__doc__, file=sys.stderr)
        return 2
    name, log, cwd, cmd = argv[1], argv[2], argv[3], argv[5:]
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    t = time.monotonic()
    with open(log, "wb") as f:
        rc = subprocess.run(cmd, cwd=cwd, stdout=f, stderr=subprocess.STDOUT).returncode
    wall = time.monotonic() - t
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    text = open(log, encoding="utf-8", errors="replace").read()
    built = len(re.findall(r"\] Built ", text))
    replayed = len(re.findall(r"\] Replayed ", text))
    print(f"{name}\t{rc}\t{wall:.1f}\t{after.ru_utime - before.ru_utime:.1f}\t"
          f"{after.ru_stime - before.ru_stime:.1f}\t{after.ru_maxrss // 1024}\t{built}\t{replayed}")
    return rc


if __name__ == "__main__":
    sys.exit(main(sys.argv))
