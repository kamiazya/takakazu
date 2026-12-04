#!/usr/bin/env python3
"""Check the vectors of `lake exe generate vectors`, and the identity of the reports of the
Rust harness, with a computation on Python's int.

Usage:
  check_vectors.py vectors VECTORS_FILE
  check_vectors.py identity HARNESS_LOG RUST_FILE BUILD

`vectors`. Each line is `MODE R BOUND FUEL K = OUTCOME`, numbers in decimal. The expected
outcome is computed here from the statement of the experiment, with integers of any size; it
shares no code with the Lean definitions:

* the subject returns the value `R mod D`, where `D` is `(BOUND + 1) mod 2^32`, or 1 when
  that is 0;
* the precondition of the contract is `BOUND != 0`, and the subject fails when its value is
  not below BOUND;
* the candidates of a word `w` are 0, `w // 2` and `w - 1`, those below `w`, in this order
  (0 has none);
  the candidates of a pair replace R first, then BOUND;
* a shrinker moves to the first candidate that it accepts, at most FUEL times, and stops with
  `local-minimum` when it accepts no candidate, or `fuel-exhausted` when the fuel is used up
  and it would still accept one;
* the oracle of a mode says whether the failure is observed in the run with a given index:
  always (`checked`, `fails-only`, `pre-only`, `constant`), in the runs 0, 1 and 2 only
  (`fading`), in the runs with an even index only (`alternating`). The verdict of K runs is
  reproduced when K > 0 and all fail, flaky when some fail and some do not, and not
  reproduced otherwise;
* `checked`, `constant`, `fading` and `alternating` accept an input that satisfies the
  precondition and is reproduced; `fails-only` ignores the precondition and `pre-only` the
  failure;
* the outcome for the input is `outside-domain` when the mode checks the precondition and
  the input violates it, `flaky` when the mode checks the failure and the verdict is flaky,
  `not-reproduced` when it checks the failure and the verdict is not reproduced, and
  otherwise `shrunk R' BOUND' STEPS STOP RUNS PRE FAILS`, where RUNS is K, and PRE and FAILS
  say (1 or 0) whether the result satisfies the precondition and whether the subject fails on
  it.

It also requires that the vectors cover what the modes distinguish: every outcome, both
reasons to stop, a `fails-only` result outside the precondition, a `pre-only` result on
which the subject does not fail, and a `checked` result that takes at least ten steps.

`identity`. Every line `report ...` of the log of the harness must end with
`target=sha256:<the SHA-256 of RUST_FILE> build=<BUILD>`, and there must be at least one.

Exit code 0 if every line agrees and the coverage is complete, 1 otherwise, 2 on a usage or
input error.
"""
import hashlib
import sys

WORD = 2**32
MODES = ("checked", "fails-only", "pre-only", "constant", "fading", "alternating")


def value(r, bound):
    d = (bound + 1) % WORD
    return r % (d if d != 0 else 1)


def in_domain(x):
    return x[1] != 0


def subject_fails(x):
    return not value(*x) < x[1]


def observed(mode, x, run):
    if not subject_fails(x):
        return False
    if mode == "fading":
        return run < 3
    if mode == "alternating":
        return run % 2 == 0
    return True


def verdict(mode, k, x):
    runs = [observed(mode, x, i) for i in range(k)]
    if k > 0 and all(runs):
        return "reproduced"
    return "flaky" if any(runs) else "not-reproduced"


def word_candidates(w):
    return [c for c in (0, w // 2, (w - 1) % WORD) if c < w]


def candidates(x):
    r, bound = x
    return [(c, bound) for c in word_candidates(r)] + [(r, c) for c in word_candidates(bound)]


def expected(mode, x, fuel, k):
    checks_pre = mode != "fails-only"
    checks_failure = mode != "pre-only"

    def accepts(c):
        return (not checks_pre or in_domain(c)) and \
            (not checks_failure or verdict(mode, k, c) == "reproduced")

    if checks_pre and not in_domain(x):
        return "outside-domain"
    if checks_failure and verdict(mode, k, x) != "reproduced":
        return verdict(mode, k, x)
    steps = 0
    while True:
        step = next((c for c in candidates(x) if accepts(c)), None)
        if step is None:
            stop = "local-minimum"
            break
        if steps == fuel:
            stop = "fuel-exhausted"
            break
        x, steps = step, steps + 1
    return f"shrunk {x[0]} {x[1]} {steps} {stop} {k} {int(in_domain(x))} {int(subject_fails(x))}"


def check_vectors(path):
    count, bad, seen = 0, 0, set()
    with open(path) as f:
        for n, line in enumerate(f, 1):
            line = line.rstrip("\n")
            try:
                head, got = line.split(" = ")
                mode, *numbers = head.split(" ")
                r, bound, fuel, k = (int(t) for t in numbers)
                if mode not in MODES or not (0 <= r < WORD and 0 <= bound < WORD):
                    raise ValueError
            except ValueError:
                print(f"line {n}: expected 'MODE R BOUND FUEL K = OUTCOME': {line}", file=sys.stderr)
                return 2
            want = expected(mode, (r, bound), fuel, k)
            count += 1
            if got != want:
                bad += 1
                print(f"line {n}: {mode}({r}, {bound}) fuel {fuel} runs {k}: vector {got}, expected {want}")
                continue
            words = want.split(" ")
            seen.add((mode, words[0]))
            if words[0] == "shrunk":
                seen.add(("stop", words[4]))
                if mode == "fails-only" and words[6] == "0":
                    seen.add("fails-only leaves the domain")
                if mode == "pre-only" and words[7] == "0":
                    seen.add("pre-only loses the violation")
                if mode == "checked" and int(words[3]) >= 10:
                    seen.add("checked with ten steps")
    print(f"Lean vectors compared with Python's int: {count}, {bad} mismatches")
    needed = [(m, "shrunk") for m in MODES] + [
        ("checked", "outside-domain"), ("checked", "not-reproduced"),
        ("constant", "not-reproduced"), ("fading", "flaky"), ("alternating", "flaky"),
        ("stop", "local-minimum"), ("stop", "fuel-exhausted"),
        "fails-only leaves the domain", "pre-only loses the violation", "checked with ten steps"]
    missing = [c for c in needed if c not in seen]
    if missing and not bad:
        print(f"the vectors do not cover: {missing}")
    return 1 if bad or missing or count == 0 else 0


def check_identity(log, rust_file, build):
    with open(rust_file, "rb") as f:
        tail = f" target=sha256:{hashlib.sha256(f.read()).hexdigest()} build={build}"
    count, bad = 0, 0
    with open(log) as f:
        for n, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line.startswith("report "):
                continue
            count += 1
            if not line.endswith(tail):
                bad += 1
                if bad <= 5:
                    print(f"line {n}: the report does not carry the identity of {rust_file}: {line}")
    print(f"reports with the identity of the run: {count}, {bad} mismatches")
    return 1 if bad or count == 0 else 0


def main(argv):
    if len(argv) == 3 and argv[1] == "vectors":
        return check_vectors(argv[2])
    if len(argv) == 5 and argv[1] == "identity":
        return check_identity(*argv[2:])
    print(__doc__.split("\n\n")[1], file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
