#!/usr/bin/env python3
"""Mutation testing of the GPU tests of the reference crate (tests/generation/expected).

Each mutant is a copy of the crate with one change in one generated WESL module. The mutants
come in classes, each with a fixed, expected count, each about one module and one compiler
construct, so that a detection names the construct it is about. Each class has the outcome
that it must have.

Module src/shaders/random/xorshift32.wesl (`xorshift32_step`), semantic classes:

* xor-op:      each `^` replaced by `|` and by `&` (3 sites, 6 mutants);
* shift-dir:   each `<<` replaced by `>>` and `>>` by `<<` (3 mutants);
* shift-amt:   each shift amount n replaced by n - 1 and by n + 1 (6 mutants);
* drop-update: each of the three statements `x = x ^ (...)` removed (3 mutants);
* return:      `return x;` replaced by `return state;` (1 mutant).

Module src/shaders/fixture/array_state.wesl, semantic classes:

* array-return-order: in the array that `array_state_next` returns, the elements 0 and 1, and
  the elements 2 and 3, swapped (2 mutants);
* array-return-elem:  its element 3 written as element 2 (1 mutant);
* array-store-drop:   the whole-array store `*state = array<u32, 4>(...)` of
  `array_state_advance` removed, so the array keeps its input (1 mutant);
* array-store-part:   that store replaced by a store of element 0 alone, through the pointer
  (1 mutant);
* array-store-order:  the elements 0 and 1 of the stored array swapped (1 mutant);
* array-load-index:   the load of element 1 through the pointer reads element 2 (1 mutant).

Module src/shaders/fixture/guarded_div.wesl (`guarded_div_rem`, nine parameters), semantic
classes:

* guard-value:  the value that replaces a zero divisor, 1u, written 2u in the division and in
  the remainder (2 mutants); the vectors have zero divisors with quotients of 2 or more and
  odd remainders, on which these differ;
* guard-swap:   the guard's operands swapped, `select(1u, d, d == 0u)`, in the division
  (1 mutant);
* div-rem:      the division written as a remainder, and the remainder as a division
  (2 mutants);
* param-order:  the parameters a2 and a3 swapped in the signature (a2 - a3 is not symmetric),
  and the last two, a7 and d (2 mutants);
* param-op:     `a2 - a3` written `a2 + a3` (1 mutant).

equivalent (expected to survive, as controls of the classes above): the guard removed in the
division (`t / d`) and in the remainder (`t % d`), and the parameters a0 and a1 swapped (in
a0 + a1) (3 mutants). WGSL defines u32 division by zero as e1 and remainder by zero as 0,
the values the guard gives (t / 1 = t, t % 1 = 0), and + is commutative, so each is
equivalent on every input. Each must survive: every test passes. That a guard removal
survives is why the guard classes above change the guarded value and its operands instead.

Each semantic mutant must be detected ON EXECUTION: the crate builds (its build script parses
the WESL package), the link-and-validate test of the module passes, every Rust test passes, and
the only failing test is the one GPU test of the mutated function, failing with the assertion
that compares the GPU output with the Lean vectors (`<function> on the GPU (`). A failure for
another reason (no adapter, a device error, a link or naga error, another test) is an error of
this script, not a detection.

Rejection classes (controls, in xorshift32.wesl: the module is not valid WESL/WGSL):

* reject-syntax: the `;` of the first update removed (1 mutant);
* reject-type:   the first shift amount `13u` written `13i`, a signed shift amount (1 mutant);
* reject-name:   the first `x ^` written `y ^`, an undeclared name (1 mutant).

Each rejection mutant must be rejected, at the stage given for its class, and never on
execution:

* at build (reject-syntax): cargo fails with the message of the build script, "a WESL module
  in src/shaders is not valid", and no test runs. The build script parses the package; it
  does not resolve names or types;
* at link (reject-type, reject-name): the crate builds, and the module's link-and-validate test
  fails, its own output saying that naga rejects the linked WGSL ("naga cannot parse the linked WGSL" or "naga
  rejects the linked WGSL"); the module's GPU test, which links the same entry first, fails
  too, without the vector-mismatch assertion.

A rejection mutant is never counted as detected, and a semantic mutant that is rejected is an
error. A skipped GPU test (no Vulkan adapter) is an error of every mutant, never an outcome, and
so is a mutant that cargo did not recompile (an outcome would then be that of an earlier build);
a survivor counts only if every GPU test reported its `matched` line.

Before the mutants, the unmutated copy must pass every test with every WESL function run on
the GPU (no SKIPPED line, one `matched` line per GPU test). Everything runs `cargo test --locked
--features gpu-test --no-fail-fast -- --test-threads=1 --show-output` (RUSTFLAGS=-Dwarnings;
the test lines go through the harness capture, which --show-output prints), so it needs a
Vulkan adapter (run.sh makes lavapipe the only one).

The output has one line per mutant, then per class `  CLASS MUTANTS DETECTED REJECTED`, then
`total MUTANTS DETECTED REJECTED` (a class's survivors are MUTANTS - DETECTED - REJECTED). The exit code is 0 only if every count equals the expected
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

BUILD_REJECT = "a WESL module in src/shaders is not valid"
NAGA = ("naga cannot parse the linked WGSL", "naga rejects the linked WGSL")
MATCHED = re.compile(r"generation-reference gpu-test: (\S+) matched (\d+) vectors")

# Per module: the WESL file, its link-and-validate test, and its GPU tests by function.
MODULES = {
    "xorshift32": dict(
        path="src/shaders/random/xorshift32.wesl",
        link="random_xorshift32_tests::wesl_module_links_and_validates",
        gpu={"xorshift32_step": "random_xorshift32_tests::wesl_on_gpu_matches_lean_vectors"}),
    "array_state": dict(
        path="src/shaders/fixture/array_state.wesl",
        link="fixture_array_state_tests::wesl_module_links_and_validates",
        gpu={"array_state_next": "fixture_array_state_tests::wesl_next_on_gpu_matches_lean_vectors",
             "array_state_advance": "fixture_array_state_tests::wesl_advance_on_gpu_matches_lean_vectors"}),
    "guarded_div": dict(
        path="src/shaders/fixture/guarded_div.wesl",
        link="fixture_guarded_div_tests::wesl_module_links_and_validates",
        gpu={"guarded_div_rem": "fixture_guarded_div_tests::wesl_on_gpu_matches_lean_vectors"}),
}

# The body of xorshift32_step this script was written against.
XS = [
    "    var x = state;",
    "    x = x ^ (x << 13u);",
    "    x = x ^ (x >> 17u);",
    "    x = x ^ (x << 5u);",
    "    return x;",
]
NEXT_RET = "    return array<u32, 4>(a0, a1, a2, a3);"
STORE = "    *state = array<u32, 4>(a0, a1, a2, a3);"
LOAD1 = "    let s1 = (*state)[1u];"
SIG = "a0: u32, a1: u32, a2: u32, a3: u32, a4: u32, a5: u32, a6: u32, a7: u32, d: u32"
DIV = "t / select(d, 1u, d == 0u)"
REM = "t % select(d, 1u, d == 0u)"
MIX = "((a0 + a1) ^ (a2 - a3))"

REJECT = {"equivalent": "survived", "reject-syntax": "rejected-build", "reject-type": "rejected-link",
          "reject-name": "rejected-link"}
EXPECTED = {"xor-op": 6, "shift-dir": 3, "shift-amt": 6, "drop-update": 3, "return": 1,
            "array-return-order": 2, "array-return-elem": 1, "array-store-drop": 1,
            "array-store-part": 1, "array-store-order": 1, "array-load-index": 1,
            "guard-value": 2, "guard-swap": 1, "div-rem": 2, "param-order": 2, "param-op": 1,
            "equivalent": 3,
            "reject-syntax": 1, "reject-type": 1, "reject-name": 1}


def mutants():
    """(class, module, function whose GPU test must fail, old text, new text), in a fixed
    order. Each old text must occur exactly once in the module."""
    out = []
    xs = "xorshift32_step"
    for i in (1, 2, 3):
        for rep in ("|", "&"):
            out.append(("xor-op", "xorshift32", xs, XS[i], XS[i].replace("x ^ (", f"x {rep} (", 1)))
    for i in (1, 2, 3):
        line = XS[i]
        out.append(("shift-dir", "xorshift32", xs, line,
                    line.replace("<<", ">>") if "<<" in line else line.replace(">>", "<<")))
    for i in (1, 2, 3):
        n = int(re.search(r"(\d+)u\)", XS[i]).group(1))
        for m in (n - 1, n + 1):
            out.append(("shift-amt", "xorshift32", xs, XS[i], XS[i].replace(f" {n}u)", f" {m}u)")))
    for i in (1, 2, 3):
        out.append(("drop-update", "xorshift32", xs, XS[i] + "\n", ""))
    out.append(("return", "xorshift32", xs, XS[4], "    return state;"))

    nx, adv = "array_state_next", "array_state_advance"
    out.append(("array-return-order", "array_state", nx, NEXT_RET, NEXT_RET.replace("(a0, a1, a2, a3)", "(a1, a0, a2, a3)")))
    out.append(("array-return-order", "array_state", nx, NEXT_RET, NEXT_RET.replace("(a0, a1, a2, a3)", "(a0, a1, a3, a2)")))
    out.append(("array-return-elem", "array_state", nx, NEXT_RET, NEXT_RET.replace("(a0, a1, a2, a3)", "(a0, a1, a2, a2)")))
    out.append(("array-store-drop", "array_state", adv, STORE + "\n", ""))
    out.append(("array-store-part", "array_state", adv, STORE, "    (*state)[0u] = a0;"))
    out.append(("array-store-order", "array_state", adv, STORE, STORE.replace("(a0, a1, a2, a3)", "(a1, a0, a2, a3)")))
    out.append(("array-load-index", "array_state", adv, LOAD1, LOAD1.replace("[1u]", "[2u]")))

    g = "guarded_div_rem"
    out.append(("guard-value", "guarded_div", g, DIV, DIV.replace("1u", "2u")))
    out.append(("guard-value", "guarded_div", g, REM, REM.replace("1u", "2u")))
    out.append(("guard-swap", "guarded_div", g, DIV, "t / select(1u, d, d == 0u)"))
    out.append(("div-rem", "guarded_div", g, DIV, DIV.replace("t /", "t %")))
    out.append(("div-rem", "guarded_div", g, REM, REM.replace("t %", "t /")))
    out.append(("param-order", "guarded_div", g, SIG, SIG.replace("a2: u32, a3: u32", "a3: u32, a2: u32")))
    out.append(("param-order", "guarded_div", g, SIG, SIG.replace("a7: u32, d: u32", "d: u32, a7: u32")))
    out.append(("param-op", "guarded_div", g, MIX, MIX.replace("a2 - a3", "a2 + a3")))

    out.append(("equivalent", "guarded_div", g, DIV, "t / d"))
    out.append(("equivalent", "guarded_div", g, REM, "t % d"))
    out.append(("equivalent", "guarded_div", g, SIG, SIG.replace("a0: u32, a1: u32", "a1: u32, a0: u32")))
    out.append(("reject-syntax", "xorshift32", xs, XS[1], XS[1].rstrip(";")))
    out.append(("reject-type", "xorshift32", xs, XS[1], XS[1].replace("13u", "13i")))
    out.append(("reject-name", "xorshift32", xs, XS[1], XS[1].replace("= x ^", "= y ^")))
    for m in out:
        assert m[3] != m[4], m
    return out


def cargo_test(work, target_dir):
    env = dict(os.environ)
    env["RUSTFLAGS"] = "-Dwarnings"
    cmd = ["cargo", "test", "--locked", "--manifest-path", os.path.join(work, "Cargo.toml"),
           "--target-dir", target_dir, "--features", "gpu-test", "--no-fail-fast",
           "--", "--test-threads=1", "--show-output"]
    p = subprocess.run(cmd, env=env, capture_output=True, text=True)
    failed = re.findall(r"^test (\S+) \.\.\. FAILED$", p.stdout, re.M)
    passed = re.findall(r"^test (\S+) \.\.\. ok$", p.stdout, re.M)
    return p, failed, passed


def failure_text(stdout, test):
    """The captured output that cargo test prints for a failed test."""
    m = re.search(rf"^---- {re.escape(test)} stdout ----\n(.*?)(?=^---- |^failures:$)", stdout, re.M | re.S)
    return m.group(1) if m else ""


def outcome(module, function, p, failed, passed):
    """'detected', 'rejected-build', 'rejected-link', 'survived' or 'error: ...'."""
    out = p.stdout + p.stderr
    if "Compiling generation-reference" not in p.stderr:
        return "error: cargo did not recompile the mutated copy"
    mod = MODULES[module]
    gpu = mod["gpu"][function]
    mismatch = f"{function} on the GPU ("
    if "gpu-test: SKIPPED" in out:
        return "error: a GPU test skipped (no Vulkan adapter)"
    if p.returncode != 0 and not failed and not passed:
        if BUILD_REJECT in p.stderr:
            return "rejected-build"
        return f"error: cargo failed (exit {p.returncode}) without running tests or the build-script message"
    if p.returncode == 0:
        if len(MATCHED.findall(out)) != sum(len(d["gpu"]) for d in MODULES.values()):
            return "error: every test passed, but not every GPU test reported a match"
        return "survived"
    link_failure = failure_text(p.stdout, mod["link"])
    if (sorted(failed) == sorted([mod["link"]] + list(mod["gpu"].values()))
            and any(n in link_failure for n in NAGA)):
        if any(f"{f} on the GPU (" in out for f in mod["gpu"]):
            return "error: a link rejection that also reports a vector mismatch"
        return "rejected-link"
    if failed != [gpu]:
        return f"error: failed tests {failed}, expected only {gpu}"
    if mod["link"] not in passed:
        return f"error: {mod['link']} did not pass"
    if mismatch not in failure_text(p.stdout, gpu):
        return "error: the GPU test failed without the vector-mismatch assertion"
    return "detected"


def describe(old, new):
    return f"{old.strip()} -> {new.strip() if new else '(removed)'}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--crate", required=True)
    ap.add_argument("--work")
    ap.add_argument("--target-dir")
    ap.add_argument("--list", action="store_true")
    a = ap.parse_args()
    originals = {m: open(os.path.join(a.crate, d["path"])).read() for m, d in MODULES.items()}
    ms = mutants()
    for cls, module, function, old, new in ms:
        n = originals[module].count(old)
        if n != 1:
            sys.exit(f"{MODULES[module]['path']}: {old.strip()!r} occurs {n} times, not once; "
                     "the generated module is not the one this script mutates")
    counts = {c: sum(m[0] == c for m in ms) for c in EXPECTED}
    if counts != EXPECTED:
        sys.exit(f"mutant counts {counts} differ from EXPECTED {EXPECTED}")
    if a.list:
        for k, (cls, module, function, old, new) in enumerate(ms):
            print(f"mutant {k} {cls} ({function}): {describe(old, new)}")
        return 0
    if a.work is None or a.target_dir is None:
        ap.error("--work and --target-dir are required unless --list is given")

    shutil.rmtree(a.work, ignore_errors=True)
    shutil.copytree(a.crate, a.work, ignore=shutil.ignore_patterns("target"))
    # The copy keeps the modification times of the crate, older than artifacts that an earlier
    # run (of a mutant) may have left in the target directory, which cargo would take for up to
    # date.
    subprocess.run(["cargo", "clean", "--locked", "--manifest-path", os.path.join(a.work, "Cargo.toml"),
                    "--target-dir", a.target_dir, "-p", "generation-reference", "--quiet"], check=True)

    p, failed, passed = cargo_test(a.work, a.target_dir)
    if "Compiling generation-reference" not in p.stderr:
        sys.stdout.write(p.stderr)
        sys.exit("cargo did not compile the unmutated copy")
    out = p.stdout + p.stderr
    gpu_tests = [t for d in MODULES.values() for t in d["gpu"].values()]
    matched = MATCHED.findall(out)
    if (p.returncode != 0 or failed or "gpu-test: SKIPPED" in out
            or any(t not in passed for t in gpu_tests) or len(matched) != len(gpu_tests)):
        sys.stdout.write(out)
        sys.exit("the unmutated copy does not pass with every WESL function run on the GPU")
    print("unmutated copy passes, " + ", ".join(f"{f} matched {n} vectors" for f, n in matched)
          + f"; {len(ms)} mutants")

    detected = {c: 0 for c in EXPECTED}
    rejected = {c: 0 for c in EXPECTED}
    errors = []
    for k, (cls, module, function, old, new) in enumerate(ms):
        path = os.path.join(a.work, MODULES[module]["path"])
        with open(path, "w") as f:
            f.write(originals[module].replace(old, new, 1))
        p, failed, passed = cargo_test(a.work, a.target_dir)
        with open(path, "w") as f:
            f.write(originals[module])
        o = outcome(module, function, p, failed, passed)
        what = describe(old, new)
        print(f"mutant {k} {cls} ({function}): {o}: {what}")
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
