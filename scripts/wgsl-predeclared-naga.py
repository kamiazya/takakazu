#!/usr/bin/env python3
"""Which WGSL predeclared names naga accepts as the name of a parameter or declaration.

For every name in `Evidentc.Wgsl.predeclared` (read from Evidentc/Target/WgslPredeclared.lean)
and every context below, write a small shader in the forms that the WGSL printers of evidentc
emit (Evidentc/Target/Wgsl*.lean), with the name in place of NAME, and run
`naga --input-kind wgsl` on it. The contexts are of two kinds:

* declaration only: the name is a parameter, a `var`, a `let`, a loop counter or the pointer
  parameter of an in-place function, and the function body names no predeclared object after
  the declaration (the types in the function header are outside the parameters' scope, and the
  type of a `let` is before the scope of the `let`: WGSL § 5 Declaration and Scope, § 7);
* declaration, then a use: after the declaration, the body names a predeclared object that the
  printers emit in a body: `select(...)`, `f32(...)` or `array<u32, 1>(...)`.

The output is one line per context: the context, the number of names that naga accepted and
rejected, and the rejected names. Rerun with

    python3 scripts/wgsl-predeclared-naga.py > scripts/wgsl-predeclared-naga.txt

and compare with the committed file (`git diff`). Requires naga-cli on PATH (the recorded file
is from naga 30.0.2). Exit code 0 means every shader was run, whatever naga decided; a missing
naga is exit code 127.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIST = os.path.join(ROOT, "Evidentc", "Target", "WgslPredeclared.lean")

# Each context is a whole WGSL module; NAME is replaced by the name under test.
CONTEXTS = [
    # Declaration only.
    ("param", "fn f(NAME: u32) -> u32 {\n    return NAME;\n}\n"),
    ("var", "fn f(a: u32) -> u32 {\n    var NAME = a;\n    return NAME;\n}\n"),
    ("let-f32", "fn f(a: f32) -> f32 {\n    let NAME: f32 = a;\n    return NAME;\n}\n"),
    ("counter", "fn f(a: u32) -> u32 {\n    var s = a;\n    for (var NAME = 0u; NAME < 2u; NAME++) {\n"
     "        s = s ^ NAME;\n    }\n    return s;\n}\n"),
    ("ptr-param", "fn f(NAME: ptr<function, array<u32, 1>>) {\n    let x = (*NAME)[0u];\n"
     "    (*NAME)[0u] = x;\n}\n"),
    ("ptr-param-then-ptr-param", "fn f(NAME: ptr<function, array<f32, 1>>, b: ptr<function, array<f32, 1>>) {\n"
     "    let x = (*NAME)[0u];\n    (*b)[0u] = x;\n}\n"),
    ("load", "fn f(s: ptr<function, array<u32, 1>>) {\n    let NAME = (*s)[0u];\n    (*s)[0u] = NAME;\n}\n"),
    # Declaration, then a use of a predeclared object.
    ("param-then-select", "fn f(NAME: u32, b: u32) -> u32 {\n    return select(0u, 1u, NAME < b);\n}\n"),
    ("var-then-select", "fn f(a: u32, b: u32) -> u32 {\n    var NAME = a;\n"
     "    return select(0u, 1u, NAME < b);\n}\n"),
    ("param-then-f32", "fn f(NAME: u32) -> f32 {\n    return f32(NAME);\n}\n"),
    ("var-then-f32", "fn f(a: u32) -> f32 {\n    var NAME = a;\n    return f32(NAME);\n}\n"),
    ("param-then-array", "fn f(NAME: u32) -> array<u32, 1> {\n    return array<u32, 1>(NAME);\n}\n"),
    ("var-then-array", "fn f(a: u32) -> array<u32, 1> {\n    var NAME = a;\n"
     "    return array<u32, 1>(NAME);\n}\n"),
    ("ptr-param-then-array", "fn f(NAME: ptr<function, array<u32, 1>>) {\n    let x = (*NAME)[0u];\n"
     "    *NAME = array<u32, 1>(x);\n}\n"),
]


def names():
    text = open(LIST, encoding="utf-8").read()
    body = text.split("def predeclared : List String := [", 1)[1].split("]", 1)[0]
    body = "\n".join(line.split("--", 1)[0] for line in body.splitlines())
    found = re.findall(r'"([^"]+)"', body)
    if len(found) != len(set(found)) or not found:
        sys.exit("could not read a list of distinct names from " + LIST)
    return found


def accepts(path):
    run = subprocess.run(["naga", "--input-kind", "wgsl", path], capture_output=True)
    return run.returncode == 0


def main():
    if shutil.which("naga") is None:
        print("naga not found on PATH", file=sys.stderr)
        sys.exit(127)
    version = subprocess.run(["naga", "--version"], capture_output=True, text=True).stdout.strip()
    ns = names()
    with tempfile.TemporaryDirectory() as tmp:
        # A control: every context with an ordinary name must be accepted.
        jobs = []
        for ctx, src in CONTEXTS:
            for n in ["control_name"] + ns:
                path = os.path.join(tmp, f"{ctx}.{n}.wgsl")
                with open(path, "w", encoding="utf-8") as f:
                    f.write(src.replace("NAME", n))
                jobs.append((ctx, n, path))
        with ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as pool:
            results = list(pool.map(lambda j: accepts(j[2]), jobs))
    print(f"# {version}; {len(ns)} predeclared names from Evidentc/Target/WgslPredeclared.lean")
    print("# context: accepted rejected: rejected names")
    status = 0
    for ctx, _ in CONTEXTS:
        rows = [(n, ok) for (c, n, _), ok in zip(jobs, results) if c == ctx]
        if not dict(rows)["control_name"]:
            print(f"control rejected in context {ctx}", file=sys.stderr)
            status = 1
        rows = [(n, ok) for n, ok in rows if n != "control_name"]
        rejected = [n for n, ok in rows if not ok]
        print(f"{ctx}: {len(rows) - len(rejected)} {len(rejected)}: {' '.join(rejected)}")
    sys.exit(status)


if __name__ == "__main__":
    main()
