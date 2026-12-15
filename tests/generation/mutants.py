#!/usr/bin/env python3
"""Mutation testing of the tests of the reference crate (tests/generation/expected).

Each mutant is a copy of the crate with one operator or one integer constant of the generated
Rust kernel `xorshift32_step` (src/random/xorshift32.rs) replaced:

* `^` by `|` and by `&`; `^=` by `|=` and by `&=`; `<<` by `>>` and `>>` by `<<`;
* `wrapping_add` by `wrapping_sub` and by `wrapping_mul`, `wrapping_mul` by `wrapping_add`,
  `wrapping_sub` by `wrapping_add`, and `rotate_left` by `rotate_right`;
* `+` by `-` and by `*`, `*` (a product) by `+`, the bitwise `&` by `|`, `|` by `&`, `-` by
  `+`, `%` by `/`, `/` by `%`, the comparison `<` by `<=`, and `==` by `!=`;
* the two blocks of an `if c { a } else { b }` swapped;
* a shift amount n by n - 1 (if n > 0) and by n + 1 (if n < 31);
* any other integer constant n by n - 1 (if n > 0) and by n + 1 (if n + 1 is below 2^32).

The reference kernel uses only `^=`, `<<`, `>>` and shift amounts, so the others make no
mutant today; they are listed so that a change of the printed kernel is mutated too. For each distinct line of the body, every mutant of that line is made at one occurrence
of the line, the occurrence SHA-256(path, function, line) mod (number of occurrences); the
selection is deterministic.

Each mutant runs `cargo test --locked --features xorshift32 --no-fail-fast`
(RUSTFLAGS=-Dwarnings) on a copy of the crate. A mutant is detected when the crate compiles,
cargo test exits with code 101 and the test `rust_matches_lean_vectors` fails. A mutant that
fails to compile is an error of this script, not a detection. Every mutant must be detected;
otherwise the exit code is 1. There are no equivalent mutants of this kernel: each one changes
the value on some input. The output ends with the line `score: MUTANTS DETECTED`.

`--counts` prints, without running anything, the line `xorshift32_step MUTANTS`, which
generate.sh passes to `lake exe generate manifest`.

Usage: mutants.py --crate DIR --work DIR --target-dir DIR
       mutants.py --crate DIR --counts
"""
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys

RUST = "src/random/xorshift32.rs"
FUNCTIONS = ["xorshift32_step"]
VECTOR_TEST = "random_xorshift32_tests::rust_matches_lean_vectors"

OP = re.compile(r"\^=|<<|>>|\^|\+|\*|%|(?<= )<(?= )|==|(?<= )[&|/-](?= )"
                r"|\b(?:wrapping_add|wrapping_mul|wrapping_sub|rotate_left)\b"
                r"|(?<![A-Za-z0-9_])\d+(?:u32)?(?![A-Za-z0-9_])")

# Replacements of the operators other than the integer constants.
REPLACEMENTS = {
    "^": ("|", "&"), "^=": ("|=", "&="), "<<": (">>",), ">>": ("<<",),
    "+": ("-", "*"), "*": ("+",), "%": ("/",), "<": ("<=",), "==": ("!=",),
    "&": ("|",), "|": ("&",), "-": ("+",), "/": ("%",),
    "wrapping_add": ("wrapping_sub", "wrapping_mul"), "wrapping_mul": ("wrapping_add",),
    "wrapping_sub": ("wrapping_add",), "rotate_left": ("rotate_right",),
}

RUST_CHOICE = re.compile(r"\{ ([^{}]*) \} else \{ ([^{}]*) \}")


def line_mutants(line):
    """Yields (column, original token, replacement) for each mutant of one line."""
    for m in RUST_CHOICE.finditer(line):
        yield m.start(), m.group(0), f"{{ {m.group(2)} }} else {{ {m.group(1)} }}"
    for m in OP.finditer(line):
        tok = m.group(0)
        if tok == "*" and not re.search(r"[\w)\]]\s*$", line[:m.start()]):
            continue  # a dereference, not a product
        if tok in REPLACEMENTS:
            yield from ((m.start(), tok, r) for r in REPLACEMENTS[tok])
        else:
            before = line[:m.start()]
            suffix = "u32" if tok.endswith("u32") else ""
            n = int(tok[:len(tok) - len(suffix)])
            shift = re.search(r"(<<|>>)\s*$", before) is not None
            if n > 0:
                yield m.start(), tok, f"{n - 1}{suffix}"
            if (not shift or n < 31) and n + 1 < 2 ** 32:
                yield m.start(), tok, f"{n + 1}{suffix}"


def kernels(text):
    """Yields (function, [line indices of its body]) for the functions FUNCTIONS in `text`."""
    lines = text.split("\n")
    fn = re.compile(r"^pub fn (\w+)\(")
    i = 0
    while i < len(lines):
        m = fn.match(lines[i])
        if m and m.group(1) in FUNCTIONS:
            end = i + 1
            while lines[end] != "}":
                end += 1
            yield m.group(1), list(range(i + 1, end))
            i = end
        i += 1


def enumerate_mutants(crate):
    """The mutants, in a fixed order: dicts with function, line index, column, original token,
    replacement and mutated line."""
    text = open(os.path.join(crate, RUST)).read()
    lines = text.split("\n")
    out = []
    found = []
    for function, body in kernels(text):
        found.append(function)
        groups = {}
        for i in body:
            if any(True for _ in line_mutants(lines[i])):
                groups.setdefault(lines[i].strip(), []).append(i)
        for key, occ in groups.items():
            h = hashlib.sha256(f"{RUST}\n{function}\n{key}".encode()).hexdigest()
            i = occ[int(h, 16) % len(occ)]
            for col, tok, rep in line_mutants(lines[i]):
                mutated = lines[i][:col] + rep + lines[i][col + len(tok):]
                out.append(dict(function=function, line=i, column=col, token=tok,
                                replacement=rep, mutated=mutated.strip()))
    if found != FUNCTIONS:
        sys.exit(f"{RUST}: kernels {found}, expected {FUNCTIONS}")
    return out


def cargo_test(work, target_dir):
    env = dict(os.environ)
    env["RUSTFLAGS"] = "-Dwarnings"
    cmd = ["cargo", "test", "--locked", "--manifest-path", os.path.join(work, "Cargo.toml"),
           "--target-dir", target_dir, "--features", "xorshift32", "--no-fail-fast"]
    p = subprocess.run(cmd, env=env, capture_output=True, text=True)
    failed = re.findall(r"^test (\S+) \.\.\. FAILED$", p.stdout, re.M)
    return p, failed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--crate", required=True)
    ap.add_argument("--work")
    ap.add_argument("--target-dir")
    ap.add_argument("--counts", action="store_true")
    a = ap.parse_args()
    mutants = enumerate_mutants(a.crate)
    if a.counts:
        for f in FUNCTIONS:
            print(f"{f} {sum(m['function'] == f for m in mutants)}")
        return 0
    if a.work is None or a.target_dir is None:
        ap.error("--work and --target-dir are required unless --counts is given")

    shutil.rmtree(a.work, ignore_errors=True)
    shutil.copytree(a.crate, a.work, ignore=shutil.ignore_patterns("target"))
    # Another copy of the crate (same name and version) may have left artifacts of the same
    # names in the target directory, which cargo could take for up to date.
    subprocess.run(["cargo", "clean", "--locked", "--manifest-path", os.path.join(a.work, "Cargo.toml"),
                    "--target-dir", a.target_dir, "-p", "generation-reference", "--quiet"], check=True)

    p, failed = cargo_test(a.work, a.target_dir)
    if "Compiling generation-reference" not in p.stderr:
        sys.stdout.write(p.stderr)
        sys.exit("cargo did not compile the unmutated copy")
    if p.returncode != 0 or failed:
        sys.stdout.write(p.stdout + p.stderr)
        sys.exit("the unmutated copy of the crate does not pass its tests")
    print(f"unmutated copy passes; {len(mutants)} mutants")

    path = os.path.join(a.work, RUST)
    original = open(path).read()
    detected = 0
    undetected = []
    for k, m in enumerate(mutants):
        lines = original.split("\n")
        i, col = m["line"], m["column"]
        lines[i] = lines[i][:col] + m["replacement"] + lines[i][col + len(m["token"]):]
        with open(path, "w") as f:
            f.write("\n".join(lines))
        p, failed = cargo_test(a.work, a.target_dir)
        with open(path, "w") as f:
            f.write(original)
        if "Compiling generation-reference" not in p.stderr:
            sys.stdout.write(p.stderr)
            sys.exit(f"mutant {k}: cargo did not recompile the crate")
        if p.returncode not in (0, 101) or (p.returncode == 101 and not failed):
            sys.stdout.write(p.stdout + p.stderr)
            sys.exit(f"mutant {k} did not build or the tests did not run (exit code {p.returncode})")
        where = f"{RUST}:{i + 1}:{col + 1} {m['function']}: {m['token']} -> {m['replacement']}"
        if VECTOR_TEST in failed:
            detected += 1
            print(f"mutant {k} detected: {where}")
        else:
            undetected.append(f"mutant {k} ({where}) NOT detected: `{m['mutated']}`; failed: {failed}")
            print(f"mutant {k} NOT detected: {where}")
    print(f"score: {len(mutants)} {detected}")
    for u in undetected:
        print(u, file=sys.stderr)
    if not mutants:
        print("no mutants were generated", file=sys.stderr)
        return 1
    return 1 if undetected else 0


if __name__ == "__main__":
    sys.exit(main())
