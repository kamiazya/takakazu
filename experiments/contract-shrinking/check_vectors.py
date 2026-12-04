#!/usr/bin/env python3
"""Check the vectors of `lake exe generate vectors`, and the identity of the reports of the
Rust harness, with a computation on Python's int.

Usage:
  check_vectors.py vectors VECTORS_FILE
  check_vectors.py reports HARNESS_LOG VECTORS_FILE RUST_FILE BUILD

`vectors`. Each line is `MODE R BOUND FUEL K = OUTCOME`, numbers in decimal. The expected
outcome is computed here from the statement of the experiment, with integers of any size; it
shares no code with the Lean definitions:

* the subject returns the value `R mod D`, where `D` is `(BOUND + 1) mod 2^32`, or 1 when
  that is 0;
* the precondition of the contract is `BOUND != 0`, and the subject fails when its value is
  not below BOUND; in the mode `exact`, which has a second contract with the same
  precondition, it fails when its value is not the value of the reference, `R mod BOUND`
  (0 for a BOUND below 2); the second word of the subject is that of the reference and is
  not computed here;
* the candidates of a word `w` are 0, `w // 2` and `w - 1`, those below `w`, in this order
  (0 has none);
  the candidates of a pair replace R first, then BOUND;
* a shrinker moves to the first candidate that it accepts, at most FUEL times, and stops with
  `local-minimum` when it accepts no candidate, or `fuel-exhausted` when the fuel is used up
  and it would still accept one;
* the oracle of a mode says whether the failure is observed in the run with a given index:
  always (`checked`, `fails-only`, `pre-only`, `constant`, `exact`), in the runs 0, 1 and 2
  only (`fading`), in the runs with an even index only (`alternating`), in every run when R
  is odd and in run 0 only when R is even (`parity`). The verdict of K runs is
  reproduced when K > 0 and all fail, flaky when some fail and some do not, and not
  reproduced otherwise;
* `checked`, `constant`, `fading`, `alternating`, `exact` and `parity` accept an input that
  satisfies the precondition and is reproduced; `fails-only` ignores the precondition and `pre-only` the
  failure;
* the outcome for the input is `outside-domain` when the mode checks the precondition and
  the input violates it, `flaky` when the mode checks the failure and the verdict is flaky,
  `not-reproduced` when it checks the failure and the verdict is not reproduced, and
  otherwise `shrunk R' BOUND' STEPS STOP RUNS PRE FAILS`, where RUNS is K, and PRE and FAILS
  say (1 or 0) whether the result satisfies the precondition and whether the subject fails on
  it.

It also requires that the vectors cover what the modes distinguish: every outcome, both
reasons to stop, a `fails-only` result outside the precondition, a `pre-only` result on
which the subject does not fail, a `checked` result that takes at least ten steps, and a
`parity` input whose runs disagree.

`reports`. The lines `report ...` of the log of the harness must be, in order and as whole
lines, the reports of the vectors: for each line of VECTORS_FILE of the mode `checked` whose
fuel is R + BOUND and whose outcome is a shrink,
`report original=(R, BOUND) shrunk=(R', BOUND') steps=STEPS stop=STOP runs=RUNS
target=sha256:<the SHA-256 of RUST_FILE> build=<BUILD>` on one line. There must be at least
one.

Exit code 0 if every line agrees and the coverage is complete, 1 otherwise, 2 on a usage or
input error.
"""
import hashlib
import sys

WORD = 2**32
MODES = ("checked", "fails-only", "pre-only", "constant", "fading", "alternating", "exact",
         "parity")


def value(r, bound):
    d = (bound + 1) % WORD
    return r % (d if d != 0 else 1)


def in_domain(x):
    return x[1] != 0


def reference_value(r, bound):
    return 0 if bound < 2 else r % bound


def subject_fails(mode, x):
    if mode == "exact":
        return value(*x) != reference_value(*x)
    return not value(*x) < x[1]


def observed(mode, x, run):
    if not subject_fails(mode, x):
        return False
    if mode == "fading":
        return run < 3
    if mode == "alternating":
        return run % 2 == 0
    if mode == "parity":
        return run == 0 or x[0] % 2 == 1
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
    return f"shrunk {x[0]} {x[1]} {steps} {stop} {k} {int(in_domain(x))} {int(subject_fails(mode, x))}"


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
        ("parity", "flaky"),
        ("stop", "local-minimum"), ("stop", "fuel-exhausted"),
        "fails-only leaves the domain", "pre-only loses the violation", "checked with ten steps"]
    missing = [c for c in needed if c not in seen]
    if missing and not bad:
        print(f"the vectors do not cover: {missing}")
    return 1 if bad or missing or count == 0 else 0


def check_reports(log, vectors, rust_file, build):
    with open(rust_file, "rb") as f:
        tail = f"target=sha256:{hashlib.sha256(f.read()).hexdigest()} build={build}"
    want = []
    with open(vectors) as f:
        for line in f:
            head, outcome = line.rstrip("\n").split(" = ")
            mode, r, bound, fuel, _ = head.split(" ")
            words = outcome.split(" ")
            if mode == "checked" and int(fuel) == int(r) + int(bound) and words[0] == "shrunk":
                want.append(f"report original=({r}, {bound}) shrunk=({words[1]}, {words[2]}) "
                            f"steps={words[3]} stop={words[4]} runs={words[5]} {tail}")
    with open(log) as f:
        got = [(n, line.rstrip("\n")) for n, line in enumerate(f, 1) if line.startswith("report ")]
    bad = 0
    for i in range(max(len(want), len(got))):
        n, line = got[i] if i < len(got) else ("-", "no report")
        expected = want[i] if i < len(want) else "no report"
        if line != expected:
            bad += 1
            if bad <= 5:
                print(f"line {n}: report {i + 1}: {line}, expected {expected}")
    print(f"reports compared with the vectors and the identity of the run: {len(got)}, {bad} mismatches")
    return 1 if bad or not got else 0


def main(argv):
    if len(argv) == 3 and argv[1] == "vectors":
        return check_vectors(argv[2])
    if len(argv) == 6 and argv[1] == "reports":
        return check_reports(*argv[2:])
    print(__doc__.split("\n\n")[1], file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
