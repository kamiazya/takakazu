#!/usr/bin/env python3
"""Compile the Rust and validate the WGSL that the fuzz wrote, and classify the rejections.

Usage:
  compile.py check DIR      every .rs and .wgsl in DIR must pass, except for the allowances
                            below; exit code 1 otherwise, with each rejection listed.
  compile.py teeth DIR      every .rs and every .wgsl in DIR must be rejected (rustc with an
                            error other than an allowance, naga with any error).

The programs are concatenated into batches (each function has its own name), so that rustc
runs once per batch: rustc --edition=2021 --crate-type lib -D warnings, a full build as
scripts/check-generated.sh does, and naga --input-kind wgsl. Rejections are mapped back to the
program by line. A WGSL batch that naga rejects is validated again program by program, since
naga stops at the first error.

Allowances: rustc's unused_variables lint on a parameter (the line of `pub fn`, or, in an
in-place program `inpl_*` or its rewrite `rw_inpl_*`, the `let p = state[k];` that reads the
parameter from the state) or a
loop counter (a `for` line). The checks do not reject a parameter or a loop counter that nothing
reads (see Ir.Program.checked and Ir.ArrayProgram.inPlaceChecked); every other rustc error, and
every naga error, is a rejection.
"""

import concurrent.futures
import os
import re
import subprocess
import sys

BATCH = 50
JOBS = os.cpu_count() or 2

STATE_LET = re.compile(r"^let [a-z_0-9]+ = state\[\d+\];$")
ERROR = re.compile(r"^(error(?:\[E\d+\])?: [^\n]*)\n\s*--> ([^:\n]+):(\d+):", re.M)


def programs(directory, ext):
    names = sorted(f[: -len(ext)] for f in os.listdir(directory) if f.endswith(ext))
    return [(n, open(os.path.join(directory, n + ext)).read()) for n in names]


def write_batch(directory, stem, ext, progs):
    """Concatenate the programs; return the path and, per program, its first line (1-based)."""
    path = os.path.join(directory, stem + ext)
    starts, text, line = [], "", 1
    for name, src in progs:
        starts.append((line, name))
        text += src
        line += src.count("\n")
    with open(path, "w") as f:
        f.write(text)
    return path, starts


def owner(starts, line):
    name = starts[0][1]
    for start, n in starts:
        if start <= line:
            name = n
    return name


def rust_batch(work, index, progs):
    """Return the rejections [(program, message)] and the number of allowances."""
    path, starts = write_batch(work, f"batch_{index}", ".rs", progs)
    lines = open(path).read().split("\n")
    r = subprocess.run(
        ["rustc", "--edition=2021", "--crate-type", "lib", "-Dwarnings", "--crate-name",
         f"batch_{index}", path, "-o", os.path.join(work, f"libbatch_{index}.rlib")],
        capture_output=True, text=True)
    rejected, allowed = [], 0
    if r.returncode == 0:
        return rejected, allowed
    found = ERROR.findall(r.stderr)
    for msg, _, line in found:
        src = lines[int(line) - 1].strip()
        name = owner(starts, int(line))
        param = src.startswith("pub fn ") or (
            name.startswith(("inpl_", "rw_inpl_")) and STATE_LET.match(src))
        if msg.startswith("error: unused variable") and (param or src.startswith("for ")):
            allowed += 1
            continue
        rejected.append((name, msg))
    if not found:
        rejected.append((progs[0][0] + "..", "rustc failed: " + r.stderr.strip()[:300]))
    return rejected, allowed


def naga(path):
    r = subprocess.run(["naga", "--input-kind", "wgsl", path], capture_output=True, text=True)
    return r.returncode == 0, (r.stdout + r.stderr).strip()


def wgsl_batch(work, index, progs):
    path, _ = write_batch(work, f"batch_{index}", ".wgsl", progs)
    ok, _ = naga(path)
    if ok:
        return []
    rejected = []
    for name, src in progs:
        one = os.path.join(work, name + ".wgsl")
        with open(one, "w") as f:
            f.write(src)
        ok, out = naga(one)
        if not ok:
            first = next((l for l in out.split("\n") if "error" in l.lower()), out[:200])
            rejected.append((name, first.strip()))
    return rejected


def main():
    if len(sys.argv) != 3 or sys.argv[1] not in ("check", "teeth"):
        print(__doc__, file=sys.stderr)
        return 2
    mode, directory = sys.argv[1], sys.argv[2]
    work = os.path.join(directory, "build")
    os.makedirs(work, exist_ok=True)
    rs, wgsl = programs(directory, ".rs"), programs(directory, ".wgsl")
    if mode == "teeth":
        rs_batches = [[p] for p in rs]
        wgsl_batches = [[p] for p in wgsl]
    else:
        rs_batches = [rs[i:i + BATCH] for i in range(0, len(rs), BATCH)]
        wgsl_batches = [wgsl[i:i + BATCH] for i in range(0, len(wgsl), BATCH)]
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        rust = list(pool.map(lambda a: rust_batch(work, *a), enumerate(rs_batches)))
        naga_out = list(pool.map(lambda a: wgsl_batch(work, *a), enumerate(wgsl_batches)))
    rust_rejected = [r for rej, _ in rust for r in rej]
    allowed = sum(a for _, a in rust)
    wgsl_rejected = [r for rej in naga_out for r in rej]
    print(f"rust: {len(rs)} programs in {len(rs_batches)} batches, {len(rust_rejected)} rejections, "
          f"{allowed} allowed (unread parameter or loop counter)")
    print(f"wgsl: {len(wgsl)} programs in {len(wgsl_batches)} batches, {len(wgsl_rejected)} rejections")
    if mode == "teeth":
        missed = sorted({n for n, _ in rs} - {n for n, _ in rust_rejected}) + \
            sorted({n + ".wgsl" for n, _ in wgsl} - {n + ".wgsl" for n, _ in wgsl_rejected})
        for name, msg in rust_rejected + wgsl_rejected:
            print(f"  rejected as expected: {name}: {msg}")
        if missed or not rs or not wgsl:
            print("not rejected: " + ", ".join(missed), file=sys.stderr)
            return 1
        return 0
    for name, msg in rust_rejected:
        print(f"  rustc rejected {name}: {msg}", file=sys.stderr)
    for name, msg in wgsl_rejected:
        print(f"  naga rejected {name}: {msg}", file=sys.stderr)
    if not rs or not wgsl:
        print("no programs to check", file=sys.stderr)
        return 1
    return 1 if rust_rejected or wgsl_rejected else 0


if __name__ == "__main__":
    sys.exit(main())
