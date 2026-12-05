#!/usr/bin/env python3
"""Verify a record of a conformance run against the files it names and against itself.

A run of the conformance runner (runner/harness.rs) is recorded with scripts/tested-claims.py,
as flat keys under a prefix P (for example `two-sum.rust.`):

  P sha256.NAME           the SHA-256 of each file that the run used (specification, vectors,
                          oracle, emitted source, runner sources)
  P op.OP.contract        the contract of each operation, and its counts of cases:
  P op.OP.cases           .passed .failed .unsupported .skipped .unavailable
  P cases                 all cases
  P verdict               pass, fail or incomplete

This script rejects a record

  * whose digest of a named file differs from the file now (a stale record, or a record of
    other files);
  * whose operations or contracts differ from the specification (a missing operation, a
    changed comparator);
  * whose counts do not add up, or that has no case;
  * whose verdict differs from the verdict of its counts, by the rule of
    ConformanceHarness.verdict with every operation of the specification required: fail when a
    case failed; pass when every operation has a passed case and none is unsupported, skipped
    or unavailable; incomplete otherwise;
  * with --require-pass, whose verdict is not pass.

It cannot tell a fabricated record whose counts are consistent from a real one: that needs a
rerun (`tested-claims.py same` against a fresh record) or the committed record of the run.

Usage: verify_record.py RECORD PREFIX SPEC --file NAME=PATH... [--require-pass]
--file is required once for each of spec, vectors, oracle, artifact, harness and adapter, so that
no digest goes unchecked. Exit code 0 when the record is verified, 1 when it is rejected (each
reason printed), 2 on a usage error (a missing or repeated --file among them).
"""
import hashlib
import json
import sys

OUTCOMES = ["passed", "failed", "unsupported", "skipped", "unavailable"]
# The files whose digests every record must name, each given once with --file.
REQUIRED_FILES = ["spec", "vectors", "oracle", "artifact", "harness", "adapter"]


def spec_ops(path):
    ops = {}
    with open(path, encoding="utf-8") as f:
        for line in f:
            w = line.split("#", 1)[0].split()
            if w and w[0] == "op":
                ops[w[1]] = w[2]
    return ops


def sha256(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def main(argv):
    if len(argv) < 4:
        print("usage: verify_record.py RECORD PREFIX SPEC --file NAME=PATH... [--require-pass]", file=sys.stderr)
        return 2
    record_path, p, spec = argv[1], argv[2], argv[3]
    require_pass = False
    args, files = argv[4:], []
    i = 0
    while i < len(args):
        if args[i] == "--require-pass":
            require_pass = True
            i += 1
        elif args[i] == "--file" and i + 1 < len(args) and "=" in args[i + 1]:
            files.append(args[i + 1])
            i += 2
        else:
            print(f"usage error at {args[i]!r}", file=sys.stderr)
            return 2
    names = [nf.split("=", 1)[0] for nf in files]
    if sorted(names) != sorted(REQUIRED_FILES):
        print(f"usage error: --file must name each of {', '.join(REQUIRED_FILES)} once; given: {', '.join(names) or 'none'}",
              file=sys.stderr)
        return 2
    with open(record_path, encoding="utf-8") as f:
        rec = json.load(f)
    errors = []

    def get(key):
        if p + key not in rec:
            errors.append(f"missing key {p + key}")
            return None
        return rec[p + key]

    for nf in files:
        name, path = nf.split("=", 1)
        want = get("sha256." + name)
        if want is not None and want != sha256(path):
            errors.append(f"stale: the digest of {name} differs from {path} now")

    ops = spec_ops(spec)
    recorded = sorted({k[len(p) + 3:].rsplit(".", 1)[0] for k in rec
                       if k.startswith(p + "op.") and k.endswith(".cases")} - {"total"})
    if not ops:
        errors.append(f"{spec}: no operation")
    if sorted(ops) != recorded:
        errors.append(f"operations: the record has {recorded}, the specification {sorted(ops)}")
    total, any_failed, all_pass = 0, False, bool(ops)
    for op, contract in sorted(ops.items()):
        c = get(f"op.{op}.contract")
        if c is not None and c != contract:
            errors.append(f"comparator: {op} recorded with {c}, the specification has {contract}")
        n = get(f"op.{op}.cases")
        counts = {o: get(f"op.{op}.{o}") for o in OUTCOMES}
        if n is None or None in counts.values():
            all_pass = False
            continue
        n, counts = int(n), {o: int(v) for o, v in counts.items()}
        if sum(counts.values()) != n:
            errors.append(f"counts: {op} has {n} cases and {sum(counts.values())} outcomes")
        total += n
        any_failed |= counts["failed"] > 0
        all_pass &= counts["passed"] > 0 and counts["unsupported"] + counts["skipped"] + counts["unavailable"] == 0
    cases = get("cases")
    if cases is not None and int(cases) != total:
        errors.append(f"counts: {cases} cases recorded, {total} in the operations")
    if total == 0:
        errors.append("coverage: no case")
    verdict = "fail" if any_failed else "pass" if all_pass and total > 0 else "incomplete"
    got = get("verdict")
    if got is not None and got != verdict:
        errors.append(f"verdict: recorded {got}, the counts give {verdict}")
    if require_pass and got != "pass":
        errors.append(f"verdict: {got}, pass required")
    for e in errors:
        print(f"{record_path} {p}: {e}")
    if errors:
        return 1
    print(f"{record_path} {p}: verified ({total} cases, verdict {verdict})")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
