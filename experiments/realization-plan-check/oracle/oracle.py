#!/usr/bin/env python3
"""Oracle for scale(x) = floor(7x/10) on the need 0 <= x < 65536. See SPEC.md."""
import sys

NEED = 65536
LINES = NEED + 1
U32_MAX = 2**32 - 1
DIGITS = "0123456789"


def scale(x):
    return (7 * x) // 10


def usage(msg):
    sys.stderr.write("usage: oracle.py --accuracy exact|within:<d> --name <label> < output.txt\n")
    sys.stderr.write("error: " + msg + "\n")
    sys.exit(2)


def parse_args(argv):
    opts = {}
    i = 0
    while i < len(argv):
        key = argv[i]
        if key not in ("--accuracy", "--name") or key in opts or i + 1 >= len(argv):
            usage("bad argument: " + key)
        opts[key] = argv[i + 1]
        i += 2
    if "--accuracy" not in opts or "--name" not in opts:
        usage("--accuracy and --name are required")
    acc = opts["--accuracy"]
    if acc == "exact":
        d = 0
    elif acc.startswith("within:") and is_decimal(acc[len("within:"):]):
        d = int(acc[len("within:"):])
    else:
        usage("bad accuracy: " + acc)
    return acc, d, opts["--name"]


def is_decimal(tok):
    if tok == "" or any(c not in DIGITS for c in tok):
        return False
    return tok == "0" or tok[0] != "0"


def parse_line(line):
    """Return (x, y) or an error string."""
    parts = line.split(" ")
    if len(parts) != 2:
        return "not two tokens separated by one space"
    if not is_decimal(parts[0]) or not is_decimal(parts[1]):
        return "non-decimal token"
    return int(parts[0]), int(parts[1])


def main():
    acc, d, label = parse_args(sys.argv[1:])
    data = sys.stdin.buffer.read()
    problems = []
    try:
        text = data.decode("ascii")
    except UnicodeDecodeError:
        text = None
        problems.append("input is not ASCII")
    lines = []
    if text is not None and text != "":
        lines = text.split("\n")
        if lines[-1] == "":
            lines.pop()
    k = 0
    format_ok = text is not None
    if len(lines) < LINES:
        format_ok = False
        problems.append("missing lines: %d of %d" % (len(lines), LINES))
    if len(lines) > LINES:
        format_ok = False
        problems.append("extra lines: %d of %d" % (len(lines), LINES))
    last = None
    for i, line in enumerate(lines[:LINES]):
        r = parse_line(line)
        if isinstance(r, str):
            problems.append("line %d: %s" % (i, r))
            format_ok = False
            continue
        x, y = r
        if x != i:
            problems.append("line %d: x=%d, expected %d" % (i, x, i))
            format_ok = False
            continue
        if y > U32_MAX:
            problems.append("line %d: y=%d outside u32" % (i, y))
            format_ok = False
            continue
        if i == NEED:
            last = y
        elif abs(y - scale(x)) <= d:
            k += 1
        else:
            problems.append("line %d: y=%d, scale=%d, not %s" % (i, y, scale(x), acc))
    print("%s: %d of %d inputs of the need meet %s" % (label, k, NEED, acc))
    if last is None:
        print("%s: x=65536 missing or malformed" % label)
    else:
        eq = "equal" if last == scale(NEED) else "differs"
        print("%s: x=65536 y=%d (scale(65536)=%d, %s) -- outside the need, not judged"
              % (label, last, scale(NEED), eq))
    ok = format_ok and k == NEED
    for p in problems[:10]:
        print("%s: FAIL %s" % (label, p))
    print("%s: %s" % (label, "PASS" if ok else "FAIL"))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
