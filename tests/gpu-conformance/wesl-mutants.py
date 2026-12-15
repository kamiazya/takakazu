#!/usr/bin/env python3
"""Mutation testing of the GPU test of the reference crate (tests/generation/expected).

Each mutant is a copy of the crate whose WESL module src/shaders/random/xorshift32.wesl has one
change in the body of `xorshift32_step`. The mutants come in classes, each with a fixed,
expected count, and each class has the outcome that it must have:

semantic classes (the module stays valid WGSL; the change alters the value on some input):

* xor-op:      each `^` replaced by `|` and by `&` (3 sites, 6 mutants);
* shift-dir:   each `<<` replaced by `>>` and `>>` by `<<` (3 mutants);
* shift-amt:   each shift amount n replaced by n - 1 and by n + 1 (6 mutants);
* drop-update: each of the three statements `x = x ^ (...)` removed (3 mutants);
* return:      `return x;` replaced by `return state;` (1 mutant).

Each semantic mutant must be detected ON EXECUTION: the crate builds (the build script of the
crate links and validates the WESL package with wesl and naga), the test
`random_xorshift32_tests::wesl_module_links_and_validates` passes, every Rust test passes, and
the only failing test is `random_xorshift32_tests::wesl_on_gpu_matches_lean_vectors`, failing
with the assertion that compares a GPU output word with the Lean vectors (`xorshift32_step on
the GPU`). A failure for another reason (no adapter, a device error, a link or naga error in the
test) is an error of this script, not a detection.

rejection classes (controls: the module is not valid WESL/WGSL):

* reject-syntax: the `;` of the first update removed (1 mutant);
* reject-type:   the first shift amount `13u` written `13i`, a signed shift amount (1 mutant);
* reject-name:   the first `x ^` written `y ^`, an undeclared name (1 mutant).

Each rejection mutant must be rejected, at the stage given for its class, and never on
execution:

* at build (reject-syntax): cargo fails with the message of the build script, "a WESL module
  in src/shaders is not valid", and no test runs. The build script parses the package; it
  does not resolve names or types;
* at link (reject-type, reject-name): the crate builds, and the test
  `random_xorshift32_tests::wesl_module_links_and_validates` fails because naga rejects the
  linked WGSL ("naga cannot parse the linked WGSL" or "naga rejects the linked WGSL"); the GPU
  test, which links the same entry first, fails too, without the vector-mismatch assertion.

A rejection mutant is never counted as detected, and a semantic mutant that is rejected is an
error.

Before the mutants, the unmutated copy must pass every test with the WESL function run on the
GPU (no SKIPPED line). Everything runs `cargo test --locked --features gpu-test --no-fail-fast
-- --test-threads=1` (RUSTFLAGS=-Dwarnings), so it needs a Vulkan adapter (run.sh makes
lavapipe the only one).

The output has one line per mutant, then per class `  CLASS MUTANTS DETECTED REJECTED`, then
`total MUTANTS DETECTED REJECTED`. The exit code is 0 only if every count equals the expected
one in EXPECTED and every mutant had the outcome of its class.

Usage: wesl-mutants.py --crate DIR --work DIR --target-dir DIR
       wesl-mutants.py --crate DIR --list
"""
import argparse
import os
import re
import shutil
import subprocess
import sys

WESL = "src/shaders/random/xorshift32.wesl"
GPU_TEST = "random_xorshift32_tests::wesl_on_gpu_matches_lean_vectors"
LINK_TEST = "random_xorshift32_tests::wesl_module_links_and_validates"
MISMATCH = "xorshift32_step on the GPU ("
NAGA = ("naga cannot parse the linked WGSL", "naga rejects the linked WGSL")
BUILD_REJECT = "a WESL module in src/shaders is not valid"
RAN = re.compile(r"generation-reference gpu-test: random::xorshift32::xorshift32_step matched (\d+) vectors")

# The body this script was written against. A change of the printed kernel must update the
# mutants (and EXPECTED) here, not silently mutate a different text.
BODY = [
    "    var x = state;",
    "    x = x ^ (x << 13u);",
    "    x = x ^ (x >> 17u);",
    "    x = x ^ (x << 5u);",
    "    return x;",
]

SEMANTIC = ["xor-op", "shift-dir", "shift-amt", "drop-update", "return"]
REJECT = {"reject-syntax": "rejected-build", "reject-type": "rejected-link", "reject-name": "rejected-link"}
EXPECTED = {"xor-op": 6, "shift-dir": 3, "shift-amt": 6, "drop-update": 3, "return": 1,
            "reject-syntax": 1, "reject-type": 1, "reject-name": 1}


def mutants():
    """(class, line index in BODY, mutated line or None for a removed line), in a fixed order."""
    out = []
    updates = [1, 2, 3]
    for i in updates:
        for rep in ("|", "&"):
            out.append(("xor-op", i, BODY[i].replace("x ^ (", f"x {rep} (", 1)))
    for i in updates:
        line = BODY[i]
        out.append(("shift-dir", i, line.replace("<<", ">>") if "<<" in line else line.replace(">>", "<<")))
    for i in updates:
        n = int(re.search(r"(\d+)u\)", BODY[i]).group(1))
        for m in (n - 1, n + 1):
            out.append(("shift-amt", i, BODY[i].replace(f" {n}u)", f" {m}u)")))
    for i in updates:
        out.append(("drop-update", i, None))
    out.append(("return", 4, "    return state;"))
    out.append(("reject-syntax", 1, BODY[1].rstrip(";")))
    out.append(("reject-type", 1, BODY[1].replace("13u", "13i")))
    out.append(("reject-name", 1, BODY[1].replace("= x ^", "= y ^")))
    for cls, i, line in out:
        assert line != BODY[i], (cls, i)
    return out


def apply(text, i, line):
    start = text.index("\n".join(BODY))
    lines = list(BODY)
    if line is None:
        del lines[i]
    else:
        lines[i] = line
    return text[:start] + "\n".join(lines) + text[start + len("\n".join(BODY)):]


def cargo_test(work, target_dir):
    env = dict(os.environ)
    env["RUSTFLAGS"] = "-Dwarnings"
    cmd = ["cargo", "test", "--locked", "--manifest-path", os.path.join(work, "Cargo.toml"),
           "--target-dir", target_dir, "--features", "gpu-test", "--no-fail-fast",
           "--", "--test-threads=1"]
    p = subprocess.run(cmd, env=env, capture_output=True, text=True)
    failed = re.findall(r"^test (\S+) \.\.\. FAILED$", p.stdout, re.M)
    passed = re.findall(r"^test (\S+) \.\.\. ok$", p.stdout, re.M)
    return p, failed, passed


def outcome(p, failed, passed):
    """'detected', 'rejected' or a string that says why it is neither."""
    out = p.stdout + p.stderr
    if "gpu-test: SKIPPED" in out:
        return "error: the GPU test skipped (no Vulkan adapter)"
    if p.returncode != 0 and not failed and not passed:
        if BUILD_REJECT in p.stderr:
            return "rejected-build"
        return f"error: cargo failed (exit {p.returncode}) without running tests or the build-script message"
    if p.returncode == 0:
        return "survived"
    if sorted(failed) == sorted([LINK_TEST, GPU_TEST]) and any(n in out for n in NAGA):
        if MISMATCH in out:
            return "error: a link rejection that also reports a vector mismatch"
        return "rejected-link"
    if failed != [GPU_TEST]:
        return f"error: failed tests {failed}, expected only {GPU_TEST}"
    if LINK_TEST not in passed:
        return f"error: {LINK_TEST} did not pass"
    if MISMATCH not in out:
        return "error: the GPU test failed without the vector-mismatch assertion"
    return "detected"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--crate", required=True)
    ap.add_argument("--work")
    ap.add_argument("--target-dir")
    ap.add_argument("--list", action="store_true")
    a = ap.parse_args()
    original = open(os.path.join(a.crate, WESL)).read()
    if "\n".join(BODY) not in original:
        sys.exit(f"{WESL}: the body of xorshift32_step is not the one this script mutates")
    ms = mutants()
    counts = {c: sum(m[0] == c for m in ms) for c in EXPECTED}
    if counts != EXPECTED:
        sys.exit(f"mutant counts {counts} differ from EXPECTED {EXPECTED}")
    if a.list:
        for k, (cls, i, line) in enumerate(ms):
            print(f"mutant {k} {cls}: {BODY[i].strip()} -> {'(removed)' if line is None else line.strip()}")
        return 0
    if a.work is None or a.target_dir is None:
        ap.error("--work and --target-dir are required unless --list is given")

    shutil.rmtree(a.work, ignore_errors=True)
    shutil.copytree(a.crate, a.work, ignore=shutil.ignore_patterns("target"))
    path = os.path.join(a.work, WESL)
    # The copy keeps the modification times of the crate, older than artifacts that an earlier
    # run (of a mutant) may have left in the target directory, which cargo would take for up to
    # date.
    subprocess.run(["cargo", "clean", "--locked", "--manifest-path", os.path.join(a.work, "Cargo.toml"),
                    "--target-dir", a.target_dir, "-p", "generation-reference", "--quiet"], check=True)

    p, failed, passed = cargo_test(a.work, a.target_dir)
    if "Compiling generation-reference" not in p.stderr:
        sys.stdout.write(p.stderr)
        sys.exit("cargo did not compile the unmutated copy")
    ran = RAN.search(p.stdout + p.stderr)
    if p.returncode != 0 or failed or GPU_TEST not in passed or not ran:
        sys.stdout.write(p.stdout + p.stderr)
        sys.exit("the unmutated copy does not pass with the WESL function run on the GPU")
    print(f"unmutated copy passes, GPU test matched {ran.group(1)} vectors; {len(ms)} mutants")

    detected = {c: 0 for c in EXPECTED}
    rejected = {c: 0 for c in EXPECTED}
    errors = []
    for k, (cls, i, line) in enumerate(ms):
        with open(path, "w") as f:
            f.write(apply(original, i, line))
        p, failed, passed = cargo_test(a.work, a.target_dir)
        with open(path, "w") as f:
            f.write(original)
        o = outcome(p, failed, passed)
        what = f"{BODY[i].strip()} -> {'(removed)' if line is None else line.strip()}"
        print(f"mutant {k} {cls}: {o}: {what}")
        want = REJECT.get(cls, "detected")
        if o == "detected":
            detected[cls] += 1
        elif o.startswith("rejected"):
            rejected[cls] += 1
        if o != want:
            errors.append(f"mutant {k} {cls} ({what}): {o}, expected {want}")
            if o.startswith("error"):
                sys.stderr.write((p.stdout + p.stderr)[-4000:])
    for c in EXPECTED:
        print(f"  {c} {EXPECTED[c]} {detected[c]} {rejected[c]}")
    print(f"total {len(ms)} {sum(detected.values())} {sum(rejected.values())}")
    for e in errors:
        print(e, file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
