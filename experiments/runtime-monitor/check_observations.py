#!/usr/bin/env python3
"""Check the observation records of the adapter (monitor_cpu.rs observe).

Each record is one line of `key=value` fields separated by spaces:

    run contract artifact toolchain target policy call a b y outcome

What is checked of every record, with no code shared with the Lean definitions or the adapter:

* binding: `artifact` is the SHA-256 of ARTIFACT_FILE, computed here with hashlib, and
  `toolchain` and `target` are the strings given on the command line;
* the calls of a run are numbered from 0 in order;
* `y` is the midpoint `((a + b) mod 2^32) div 2`;
* `outcome` is the outcome expected: `unsupported` if CONTRACTS_FILE says the contract is
  unsupported; else `unchecked` if the policy does not check the call (`off`: none; `always`:
  all; `every:N`: the calls whose index is a multiple of N, none for N = 0); else `success` or
  `violation` by the contract on (a, b, y), computed with Python's int (between: `a <= y <= b`
  or `b <= y <= a`; near: `|a - b| > 32` or `|y - a| <= 16`).

A record that fails any of these is one mismatch, reported with its line number. Then, for each
run, the finding from its records that passed: `refuted at call K` for the first violation, or
the number of successes and the number of calls that observed nothing (unchecked or
unsupported). A finding is about the calls that were run. It is never a statement about other
inputs.

Usage: check_observations.py OBSERVATIONS ARTIFACT_FILE TOOLCHAIN TARGET CONTRACTS_FILE.
Exit code 0 if every record passes, 1 otherwise, 2 on a usage or input error.
"""
import hashlib
import sys

WORD = 2**32
FIELDS = ["run", "contract", "artifact", "toolchain", "target", "policy", "call", "a", "b", "y",
          "outcome"]
PREDICATES = {
    "between": lambda a, b, y: a <= y <= b or b <= y <= a,
    "near": lambda a, b, y: abs(a - b) > 32 or abs(y - a) <= 16,
}


def checks(policy, call):
    if policy == "off":
        return False
    if policy == "always":
        return True
    kind, _, n = policy.partition(":")
    if kind != "every" or not n.isdigit():
        raise ValueError(f"unknown policy {policy}")
    return int(n) != 0 and call % int(n) == 0


def main():
    if len(sys.argv) != 6:
        print("usage: check_observations.py OBSERVATIONS ARTIFACT_FILE TOOLCHAIN TARGET CONTRACTS_FILE",
              file=sys.stderr)
        return 2
    path, artifact_file, toolchain, target, contracts_file = sys.argv[1:]
    with open(artifact_file, "rb") as f:
        artifact = hashlib.sha256(f.read()).hexdigest()
    supported = {}
    with open(contracts_file) as f:
        for line in f:
            ident, status = line.split()
            if status not in ("supported", "unsupported"):
                print(f"{contracts_file}: unknown status {status}", file=sys.stderr)
                return 2
            supported[ident] = status == "supported"
    count = mismatches = 0
    next_call = {}
    findings = {}
    order = []
    with open(path) as f:
        for number, line in enumerate(f, 1):
            parts = [p.partition("=") for p in line.split()]
            if [p[0] for p in parts] != FIELDS or any(not p[1] for p in parts):
                print(f"line {number}: expected the fields {' '.join(FIELDS)}", file=sys.stderr)
                return 2
            r = {k: v for k, _, v in parts}
            try:
                call, a, b, y = (int(r[k]) for k in ("call", "a", "b", "y"))
                checked = checks(r["policy"], call)
            except ValueError as e:
                print(f"line {number}: {e}", file=sys.stderr)
                return 2
            if r["contract"] not in supported or any(not 0 <= x < WORD for x in (a, b, y)):
                print(f"line {number}: unknown contract or a word that is not a u32", file=sys.stderr)
                return 2
            count += 1
            run = r["run"]
            if run not in findings:
                findings[run] = {"refuted": None, "successes": 0, "not_observed": 0}
                order.append(run)
            problems = []
            if r["artifact"] != artifact:
                problems.append(f"artifact {r['artifact']}, the file has {artifact}")
            if r["toolchain"] != toolchain or r["target"] != target:
                problems.append(f"context {r['toolchain']} {r['target']}, expected {toolchain} {target}")
            if call != next_call.get(run, 0):
                problems.append(f"call {call}, expected {next_call.get(run, 0)}")
            next_call[run] = call + 1
            if y != ((a + b) % WORD) // 2:
                problems.append(f"output {y}, Python {((a + b) % WORD) // 2}")
            if not supported[r["contract"]]:
                want = "unsupported"
            elif not checked:
                want = "unchecked"
            else:
                want = "success" if PREDICATES[r["contract"]](a, b, y) else "violation"
            if r["outcome"] != want:
                problems.append(f"outcome {r['outcome']}, Python {want}")
            if problems:
                mismatches += 1
                print(f"line {number}: run {run} call {call}: {'; '.join(problems)}")
                continue
            f_run = findings[run]
            if want == "violation" and f_run["refuted"] is None:
                f_run["refuted"] = call
            elif want == "success":
                f_run["successes"] += 1
            elif want in ("unchecked", "unsupported"):
                f_run["not_observed"] += 1
    if count == 0:
        print("no records", file=sys.stderr)
        return 2
    print(f"records compared with the artifact, the context and Python's int: {count}, {mismatches} mismatches")
    for run in order:
        f_run = findings[run]
        if f_run["refuted"] is not None:
            print(f"finding {run}: refuted at call {f_run['refuted']}")
        else:
            print(f"finding {run}: {f_run['successes']} successes, {f_run['not_observed']} not observed")
    return 1 if mismatches else 0


if __name__ == "__main__":
    sys.exit(main())
