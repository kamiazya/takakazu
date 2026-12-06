#!/usr/bin/env python3
"""Controls 1 and 3 of PREREGISTRATION.md, on the emitted text: the assumed operations that the
manifest of a choice lists against the calls in the code printed for that choice.

Usage: check_manifest.py MANIFEST.json EMITTED_FILE

The calls are found in the text: `.exp()` in Rust (a file ending in .rs), `exp(` as a function in
WGSL (otherwise). The check fails (exit code 1) when the operations of `assumed_operations` are
not exactly the operations called, or when the request of the choice was proven-only and the
code calls an assumed operation; it prints "manifest agrees with the text: N assumed operations
(...)" otherwise. Exit code 2 on an input error.
"""
import json
import re
import sys


def main(argv):
    if len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    try:
        m = json.load(open(argv[0]))
        text = open(argv[1]).read()
    except (OSError, ValueError) as e:
        print(f"cannot read the input: {e}", file=sys.stderr)
        return 2
    code = "\n".join(l for l in text.splitlines() if not l.lstrip().startswith("/"))
    pattern = r"\.exp\(\)" if argv[1].endswith(".rs") else r"(?<![\w.])exp\("
    called = {"exp"} if re.search(pattern, code) else set()
    listed = {o["operation"] for o in m["assumed_operations"]}
    target = m["realization"]["target"]
    bad = [o for o in m["assumed_operations"] if o["target"] != target]
    errors = []
    if listed != called:
        errors.append(f"assumed_operations lists {sorted(listed)}, the code calls {sorted(called)}")
    if bad:
        errors.append(f"assumed_operations names another target than {target}")
    if m["realization"]["request"].get("trust") == "proven-only" and called:
        errors.append(f"the request is proven-only, and the code calls {sorted(called)}")
    for e in errors:
        print(f"{argv[0]}: {e}")
    if errors:
        return 1
    print(f"manifest agrees with the text: {len(listed)} assumed operations ({', '.join(sorted(listed))})")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
