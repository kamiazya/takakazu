#!/usr/bin/env python3
"""Which names naga and rustc accept as the name of a parameter, against the lists of
`Evidentc.Target.Identifier`.

The lists `wgslKeywords`, `wgslReserved`, `rustKeywords` and `rustWeakKeywords` are read from
Evidentc/Target/Identifier.lean. Every word of every list, a few names that the rule rejects for
other reasons (`OTHER`), and a sample of names that the rule accepts (`SAMPLE`, the same names
as the last `#guard` of that file) are each put as the name of a parameter (and, for naga, of a
`var`) in a small function, in the forms that the printers emit:

    naga --input-kind wgsl:  fn f(NAME: u32) -> u32 { return NAME; }
                             fn f(input: u32) -> u32 { var NAME = input; return NAME; }
    rustc --crate-type lib -Dwarnings --edition=E (E = 2021 and 2024):
                             pub fn f(NAME: u32) -> u32 { let x = NAME; x }

The output is one line per list and check: the number of names accepted and rejected, and the
names in the minority (the rejected names when most are accepted, and the other way round).
Rerun with

    python3 scripts/identifier-check.py > scripts/identifier-check.txt

and compare with the committed file (`git diff`). Requires naga-cli and rustc on PATH (the
recorded file is from naga 30.0.2 and rustc 1.97.1).

Exit code 0 means every function was run and the expectations hold: naga rejects every WGSL
keyword and reserved word in both forms, rustc rejects every Rust strict and reserved keyword
(`gen` excepted under the 2021 edition, where it is not yet reserved), and both accept every
name of `SAMPLE` in every form. Exit code 1 means an expectation failed; 127 means a tool is
missing. The other lines (Rust words in naga, WGSL words in rustc, weak keywords, `OTHER`) are
recorded, not checked.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "Evidentc", "Target", "Identifier.lean")

LISTS = ["wgslKeywords", "wgslReserved", "rustKeywords", "rustWeakKeywords"]

# Rejected by `validName` for reasons other than the lists: not lower snake case ASCII, or a
# Rust prelude variant, or `_`/`__` rules.
OTHER = ["_", "__x", "a__b", "x__", "1a", "A", "Foo", "aB", "None", "Some", "Ok", "Err", "δ"]

# Accepted by `validName` (the last `#guard` of Evidentc/Target/Identifier.lean).
SAMPLE = ["a", "x", "s0", "s1", "i", "j", "state", "seed", "_a", "a_", "_0", "a_b", "x_1_y",
          "wavelength_nm", "centre", "prev", "next", "old"]

NAGA_FORMS = [
    ("naga param", "fn f(NAME: u32) -> u32 {\n    return NAME;\n}\n"),
    ("naga var", "fn f(input: u32) -> u32 {\n    var NAME = input;\n    return NAME;\n}\n"),
]
RUST_FORM = "pub fn f(NAME: u32) -> u32 {\n    let x = NAME;\n    x\n}\n"
EDITIONS = ["2021", "2024"]


def lists():
    text = open(LEAN, encoding="utf-8").read()
    out = {}
    for name in LISTS:
        m = re.search(r"def " + name + r" : List String := \[(.*?)\]", text, re.S)
        if m is None:
            sys.exit(f"could not find {name} in {LEAN}")
        body = "\n".join(line.split("--", 1)[0] for line in m.group(1).splitlines())
        found = re.findall(r'"([^"]+)"', body)
        if not found or len(found) != len(set(found)):
            sys.exit(f"could not read a list of distinct names {name} from {LEAN}")
        out[name] = found
    return out


def run(cmd):
    return subprocess.run(cmd, capture_output=True).returncode == 0


def main():
    for tool in ["naga", "rustc"]:
        if shutil.which(tool) is None:
            print(f"{tool} not found on PATH", file=sys.stderr)
            sys.exit(127)
    naga_v = subprocess.run(["naga", "--version"], capture_output=True, text=True).stdout.strip()
    rustc_v = subprocess.run(["rustc", "--version"], capture_output=True, text=True).stdout.strip()
    groups = dict(lists())
    groups["OTHER"] = OTHER
    groups["SAMPLE"] = SAMPLE
    checks = [c for c, _ in NAGA_FORMS] + [f"rustc {e}" for e in EDITIONS]
    with tempfile.TemporaryDirectory() as tmp:
        jobs = []
        k = 0
        for group, ns in groups.items():
            for n in ns:
                for check, src in NAGA_FORMS:
                    path = os.path.join(tmp, f"{k}.wgsl")
                    k += 1
                    with open(path, "w", encoding="utf-8") as f:
                        f.write(src.replace("NAME", n))
                    jobs.append((group, n, check, ["naga", "--input-kind", "wgsl", path]))
                for e in EDITIONS:
                    path = os.path.join(tmp, f"{k}.rs")
                    k += 1
                    with open(path, "w", encoding="utf-8") as f:
                        f.write(RUST_FORM.replace("NAME", n))
                    cmd = ["rustc", f"--edition={e}", "--crate-type", "lib", "-Dwarnings",
                           "--crate-name", f"c{k}", "--emit=metadata", "-o",
                           os.path.join(tmp, f"{k}.rmeta"), path]
                    jobs.append((group, n, f"rustc {e}", cmd))
        with ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as pool:
            results = list(pool.map(lambda j: run(j[3]), jobs))
    print(f"# naga {naga_v}; {rustc_v}; lists from Evidentc/Target/Identifier.lean")
    print("# list, check: accepted rejected: the minority (accepted: ... or rejected: ...)")
    status = 0
    for group in groups:
        for check in checks:
            rows = [(n, ok) for (g, n, c, _), ok in zip(jobs, results) if g == group and c == check]
            acc = [n for n, ok in rows if ok]
            rej = [n for n, ok in rows if not ok]
            minority = f"accepted: {' '.join(acc)}" if len(acc) <= len(rej) else f"rejected: {' '.join(rej)}"
            print(f"{group}, {check}: {len(acc)} {len(rej)}: {minority}")
            expect_rejected = (
                (group in ("wgslKeywords", "wgslReserved") and check.startswith("naga"))
                or (group == "rustKeywords" and check.startswith("rustc")))
            if expect_rejected:
                allowed = {"gen"} if check == "rustc 2021" else set()
                bad = [n for n in acc if n not in allowed]
                if bad:
                    print(f"expected rejection, accepted by {check}: {bad}", file=sys.stderr)
                    status = 1
            if group == "SAMPLE" and rej:
                print(f"expected acceptance, rejected by {check}: {rej}", file=sys.stderr)
                status = 1
    sys.exit(status)


if __name__ == "__main__":
    main()
