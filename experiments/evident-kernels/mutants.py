#!/usr/bin/env python3
"""Mutation testing of the tests that crates/evident-kernels ships.

Each mutant is a copy of one generated kernel (a function of a Rust module, or of a WESL
module under src/shaders) with one operator or one integer constant replaced:

* `^` by `|` and by `&`; `^=` by `|=` and by `&=`; `<<` by `>>` and `>>` by `<<`;
* in WESL, `+` by `-` and by `*`, and `*` (a product, not the indirection `*state`) by `+`;
  in Rust, `wrapping_add` by `wrapping_sub`
  and by `wrapping_mul`, `wrapping_mul` by `wrapping_add`, and `rotate_left` by
  `rotate_right`;
* the bitwise `&` by `|`, and `|` by `&`; in WESL, `-` by `+`, and in Rust, `wrapping_sub` by
  `wrapping_add`;
* `%` by `/`, and `/` by `%`; the comparison `<` by `<=`, and `==` by `!=`; in WESL, the
  increment `++` of a loop counter by `--`;
* the two values of a choice swapped: the first two arguments of a WESL `select(f, t, c)`, and
  the two blocks of a Rust `if c { a } else { b }` whose blocks hold no braces;
* a shift amount n by n - 1 (if n > 0) and by n + 1 (if n < 31);
* an array index n (`state[n]` in Rust, `(*state)[nu]` in WESL) by n - 1 (if n > 0) and by
  n + 1 (if n + 1 is below the length N of the array in the function's signature,
  `[u32; N]` or `array<u32, N>`); an index outside the array does not compile;
* any other integer constant n by n - 1 (if n > 0) and by n + 1 (if n + 1 is below 2^32: a
  u32 literal of 2^32 does not compile), except the element count N of an array type
  (`array<u32, N>` in a WESL body), which is part of the type, not of the computation: a
  wrong one does not compile. The constants include the bounds of a loop: the start `0` and
  the count `Nu32` of a Rust `for i in 0..Nu32`, and the initializer `0u` and the count `Nu` of
  a WESL `for (var i = 0u; i < Nu; i++)`.

No other operator is mutated. `&`, `|`, `-` and `/` are binary operators between spaces, as
the printers write them (not `&mut`, `||`, `->` or a comment). A line of a loop body is one line
of the text, so its mutant changes every iteration.

The kernels are the functions of each WESL module and the Rust functions of the same names
(so not `xorshift32_next`, which calls `xorshift32_step`, nor the host helper). By default,
for each kernel and each distinct line of its body, every mutant of that line is made at one
occurrence of the line, the occurrence SHA-256(path, function, line) mod (number of
occurrences); `--all` makes every mutant of every occurrence. Both are deterministic.

Target `rust` runs `cargo test --features random,checksum,image` (RUSTFLAGS=-Dwarnings) on a copy
of the crate with the mutated Rust module; target `wesl` runs `cargo test --features gpu-test
-- --test-threads=1` on a copy with the mutated WESL module, which needs a Vulkan adapter
(lavapipe in experiments/gpu-conformance/run.sh). A mutant is detected when the crate
compiles, cargo test exits with code 101, the vector test of the mutated model
(`rust_matches_lean_vectors` or `wesl_on_gpu_matches_lean_vectors`) fails, and no test of
another model fails. A mutant that fails to compile is an error of this script, not a
detection. Every mutant must be detected or be covered by EQUIVALENT, every mutant covered by
EQUIVALENT must survive, and with --all every entry of EQUIVALENT must cover a mutant;
otherwise the exit code is 1. The output ends with the mutation score of each kernel.

`--counts` prints, without running anything, one line `<domain>/<model> function mutants
equivalent` per kernel of the selection: the number of its mutants and how many of them
EQUIVALENT covers. When a run of the same selection passes, every other mutant was detected,
so these are the counts of that run. experiments/evident-kernels/generate-crate.sh records
them for the default selection in the manifest of each model (the claims
rust_tests_detect_mutants and wesl_tests_detect_mutants).

Usage: mutants.py {rust,wesl} --crate DIR --work DIR --target-dir DIR [--all] [--list]
       mutants.py {rust,wesl} --crate DIR [--all] --counts
"""
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys

# The models: Rust module, WESL module and the prefixes of their tests in `cargo test`.
MODELS = [
    ("random/xorshift32", "src/random/xorshift32.rs", "src/shaders/random/xorshift32.wesl",
     ("random_xorshift32_tests::", "random::xorshift32::")),
    ("random/chip_word", "src/random/chip_word.rs", "src/shaders/random/chip_word.wesl",
     ("random_chip_word_tests::", "random::chip_word::")),
    ("random/xoshiro128_output", "src/random/xoshiro128_output.rs",
     "src/shaders/random/xoshiro128_output.wesl",
     ("random_xoshiro128_output_tests::", "random::xoshiro128_output::")),
    ("random/xoshiro128_state", "src/random/xoshiro128_state.rs",
     "src/shaders/random/xoshiro128_state.wesl",
     ("random_xoshiro128_state_tests::", "random::xoshiro128_state::")),
    ("random/bounded_u32", "src/random/bounded_u32.rs",
     "src/shaders/random/bounded_u32.wesl",
     ("random_bounded_u32_tests::", "random::bounded_u32::")),
    ("image/tile_pattern", "src/image/tile_pattern.rs", "src/shaders/image/tile_pattern.wesl",
     ("image_tile_pattern_tests::", "image::tile_pattern::")),
    ("checksum/crc16_ccitt_false", "src/checksum/crc16_ccitt_false.rs",
     "src/shaders/checksum/crc16_ccitt_false.wesl",
     ("checksum_crc16_ccitt_false_tests::", "checksum::crc16_ccitt_false::")),
]

# Mutants that no test can detect, because the mutated function returns the same value as
# the original on every input (argued below by hand, not proven). Each entry: function,
# original line and mutated line of the Rust module (stripped; the WESL lines are the same
# with the suffix `u` in place of `u32` on each integer literal and `var` for `let mut`), the
# occurrences of the line in the function that it covers (None: all, 0: the first, -1: the
# last), and the reason.
_BYTE_SHIFT = ("j runs from 0 to 3, so j << 3 is 0, 8, 16 or 24, whose bit 0 is 0; 25 differs from 24 "
               "only in bit 0, so (j << 3) & 25 = (j << 3) & 24")
_EQUIVALENT = [
    ("xorshift32_chip_word", "let mut w = 0u32;", "let mut w = 1u32;", None,
     "w is shifted left by 1 thirty-two times before it is returned, so its initial value is "
     "shifted out of the 32-bit word and never reaches the result"),
    ("xorshift32_chip_word", "w = (w << 1u32) ^ (x >> 31u32);", "w = (w << 1u32) | (x >> 31u32);", None,
     "bit 0 of w << 1 is 0 and x >> 31 is 0 or 1, so the operands have no set bit in common "
     "and a ^ b = a | b"),
] + [
    (f, line, line.replace("& 24u32", "& 25u32"), None, _BYTE_SHIFT)
    for f, line in [
        ("tile_pattern_word", "let v = (word >> ((j << 3u32) & 24u32)) & 255u32;"),
        ("tile_pattern_word", "acc = acc | (nb << ((j << 3u32) & 24u32));"),
        ("tile_pattern_masked_word", "let v = (word >> ((j << 3u32) & 24u32)) & 255u32;"),
        ("tile_pattern_masked_word", "acc = acc | (nv << ((j << 3u32) & 24u32));"),
        ("tile_pattern_masked_pixel", "let v = (pixel >> ((j << 3u32) & 24u32)) & 255u32;"),
        ("tile_pattern_masked_pixel", "acc = acc | (nv << ((j << 3u32) & 24u32));"),
    ]
]


# Equivalent mutants of WESL lines that have no Rust counterpart: the rotation, which the
# Rust module writes as rotate_left and the WESL module as (a << k) ^ (a >> (32 - k)).
# Entries as in _EQUIVALENT, with the original and mutated line of the WESL module.
_ROTATION_OR = ("the operands of ^ are the two halves of a rotation by 7, (a << 7u) and "
                "(a >> 25u); bits 0 to 6 of the first and bits 7 to 31 of the second are 0, so "
                "they have no set bit in common and a ^ b = a | b")
_ROTATION_OR_11 = ("the operands of ^ are the two halves of a rotation by 11, (a3 << 11u) and "
                   "(a3 >> 21u); bits 0 to 10 of the first and bits 11 to 31 of the second are 0, "
                   "so they have no set bit in common and a ^ b = a | b")
_GUARD_VALUE = ("the divisor is 0 only when bound is 0, where the original divides by 1; r % 1u is 0, and WGSL "
                "gives u32 % 0u at run time the value 0 (§ 8.8 Arithmetic Expressions), so both are 0. The "
                "IR rejects this program (the divisor is not Ir.Expr.nonZero), and in Rust it panics")
_GUARD_VALUE_EQ1 = ("bound == 1u instead of bound == 0u: for bound 1 the select gives 1u, which is bound; for bound "
                    "0 the divisor is 0, and r % 0u is 0 at run time in WGSL (§ 8.8), as r % 1u is")
_GUARD_THRESHOLD = ("the divisor is 0 only when bound is 0, where the dividend (bound ^ 4294967295u) + 1u is 0; "
                    "0u % 1u and 0u % 0u (at run time, § 8.8) are both 0")
_GUARD_THRESHOLD_2 = ("the divisor is 2 instead of 1 only when bound is 0, where the dividend "
                      "(bound ^ 4294967295u) + 1u is 0, and 0u % 2u = 0u % 1u = 0")
_GUARD_THRESHOLD_EQ1 = ("bound == 1u instead of bound == 0u: for bound 1 the select gives 1u, which is bound; for "
                        "bound 0 the dividend is 0, and 0u % 0u is 0 at run time in WGSL (§ 8.8), as 0u % 1u is")
# The tile pattern: a divisor guard select(d, 1u, d == 0u) with 1u made 0u, or with its test
# made d == 1u.
_GUARD_DIV = ("the divisor is 0 only when {d} is 0, where the original divides by 1; WGSL gives e / 0u "
              "at run time the value e (§ 8.8 Arithmetic Expressions), which is e / 1u; for {d} 1 the "
              "mutated test gives 1u, which is {d}. The IR rejects this program (the divisor is not "
              "Ir.Expr.nonZero), and in Rust it panics")
_GUARD_REM = ("the divisor is 0 only when {d} is 0, where the original divides by 1; WGSL gives e % 0u "
              "at run time the value 0 (§ 8.8 Arithmetic Expressions), which is e % 1u; for {d} 1 the "
              "mutated test gives 1u, which is {d}. The IR rejects this program (the divisor is not "
              "Ir.Expr.nonZero), and in Rust it panics")
_SATURATE = ("s < 255u instead of s < 256u: they differ only at s = 255, where both give 255u, the value "
             "of s")
_LOWER = ("v <= a instead of v < a: they differ only at v = a, where both give 0u, the value of v - a")


def _guards(f, line, d, why):
    """The two equivalent mutants of each guard select(d, 1u, d == 0u) in `line` (of WESL
    function f): 1u made 0u, and 0u made 1u in the test. Each guard is a distinct occurrence
    in the line, so each mutant changes one of them."""
    guard = f"select({d}, 1u, {d} == 0u)"
    out = []
    start = 0
    while (k := line.find(guard, start)) >= 0:
        for mutated in (f"select({d}, 0u, {d} == 0u)", f"select({d}, 1u, {d} == 1u)"):
            out.append((f, line, line[:k] + mutated + line[k + len(guard):], None, why.format(d=d)))
        start = k + len(guard)
    return out


_TILE_K = ("let k = ((x / select(scale, 1u, scale == 0u)) % 8u) + "
           "(((y / select(scale, 1u, scale == 0u)) % 8u) * 8u);")
_EQUIVALENT_TILE_WESL = [
    e
    for f in ("tile_pattern_word", "tile_pattern_masked_word")
    for e in (
        _guards(f, "let pixel = b / select(channels, 1u, channels == 0u);", "channels", _GUARD_DIV)
        + _guards(f, "let x = pixel % select(width, 1u, width == 0u);", "width", _GUARD_REM)
        + _guards(f, "let y = pixel / select(width, 1u, width == 0u);", "width", _GUARD_DIV)
    )
] + [
    e
    for f in ("tile_pattern_word", "tile_pattern_masked_word", "tile_pattern_masked_pixel")
    for e in (
        _guards(f, _TILE_K, "scale", _GUARD_DIV)
        + [(f, "let hi = select(255u, s, s < 256u);", "let hi = select(255u, s, s < 255u);", None, _SATURATE),
           (f, "let lo = select(v - a, 0u, v < a);", "let lo = select(v - a, 0u, v <= a);", None, _LOWER)]
    )
] + _guards("tile_pattern_masked_word", "let c = b % select(channels, 1u, channels == 0u);", "channels",
            _GUARD_REM)
_EQUIVALENT_WESL = _EQUIVALENT_TILE_WESL + [
    ("xoshiro128pp_output", "return (((s0 + s3) << 7u) ^ ((s0 + s3) >> 25u)) + s0;",
     "return (((s0 + s3) << 7u) | ((s0 + s3) >> 25u)) + s0;", None, _ROTATION_OR),
    ("xoshiro128ss_output", "return (((s1 * 5u) << 7u) ^ ((s1 * 5u) >> 25u)) * 9u;",
     "return (((s1 * 5u) << 7u) | ((s1 * 5u) >> 25u)) * 9u;", None, _ROTATION_OR),
    ("xoshiro128_next", "a3 = (a3 << 11u) ^ (a3 >> 21u);",
     "a3 = (a3 << 11u) | (a3 >> 21u);", None, _ROTATION_OR_11),
    ("xoshiro128_advance", "a3 = (a3 << 11u) ^ (a3 >> 21u);",
     "a3 = (a3 << 11u) | (a3 >> 21u);", None, _ROTATION_OR_11),
    ("bounded_u32_try", 'return array<u32, 2>(r % select(bound, 1u, bound == 0u), select(1u, 0u, r < (((bound ^ 4294967295u) + 1u) % select(bound, 1u, bound == 0u))));',
     'return array<u32, 2>(r % select(bound, 0u, bound == 0u), select(1u, 0u, r < (((bound ^ 4294967295u) + 1u) % select(bound, 1u, bound == 0u))));', None, _GUARD_VALUE),
    ("bounded_u32_try", 'return array<u32, 2>(r % select(bound, 1u, bound == 0u), select(1u, 0u, r < (((bound ^ 4294967295u) + 1u) % select(bound, 1u, bound == 0u))));',
     'return array<u32, 2>(r % select(bound, 1u, bound == 1u), select(1u, 0u, r < (((bound ^ 4294967295u) + 1u) % select(bound, 1u, bound == 0u))));', None, _GUARD_VALUE_EQ1),
    ("bounded_u32_try", 'return array<u32, 2>(r % select(bound, 1u, bound == 0u), select(1u, 0u, r < (((bound ^ 4294967295u) + 1u) % select(bound, 1u, bound == 0u))));',
     'return array<u32, 2>(r % select(bound, 1u, bound == 0u), select(1u, 0u, r < (((bound ^ 4294967295u) + 1u) % select(bound, 0u, bound == 0u))));', None, _GUARD_THRESHOLD),
    ("bounded_u32_try", 'return array<u32, 2>(r % select(bound, 1u, bound == 0u), select(1u, 0u, r < (((bound ^ 4294967295u) + 1u) % select(bound, 1u, bound == 0u))));',
     'return array<u32, 2>(r % select(bound, 1u, bound == 0u), select(1u, 0u, r < (((bound ^ 4294967295u) + 1u) % select(bound, 2u, bound == 0u))));', None, _GUARD_THRESHOLD_2),
    ("bounded_u32_try", 'return array<u32, 2>(r % select(bound, 1u, bound == 0u), select(1u, 0u, r < (((bound ^ 4294967295u) + 1u) % select(bound, 1u, bound == 0u))));',
     'return array<u32, 2>(r % select(bound, 1u, bound == 0u), select(1u, 0u, r < (((bound ^ 4294967295u) + 1u) % select(bound, 1u, bound == 1u))));', None, _GUARD_THRESHOLD_EQ1),
]

# Equivalent mutants of Rust lines whose WESL counterpart is written differently (an `if`
# expression in Rust, `select` in WESL). Entries as in _EQUIVALENT.
_EQUIVALENT_RUST = [
    (f, "let hi = if s < 256u32 { s } else { 255u32 };", "let hi = if s < 255u32 { s } else { 255u32 };", None,
     "s < 255 instead of s < 256: they differ only at s = 255, where both give 255, the value of s")
    for f in ("tile_pattern_word", "tile_pattern_masked_word", "tile_pattern_masked_pixel")
] + [
    (f, "let lo = if v < a { 0u32 } else { v.wrapping_sub(a) };",
     "let lo = if v <= a { 0u32 } else { v.wrapping_sub(a) };", None,
     "v <= a instead of v < a: they differ only at v = a, where both give 0, the value of v.wrapping_sub(a)")
    for f in ("tile_pattern_word", "tile_pattern_masked_word", "tile_pattern_masked_pixel")
] + [
    ("bounded_u32_try", '[r % (if bound == 0u32 { 1u32 } else { bound }), if r < ((bound ^ 4294967295u32).wrapping_add(1u32) % (if bound == 0u32 { 1u32 } else { bound })) { 0u32 } else { 1u32 }]',
     '[r % (if bound == 0u32 { 1u32 } else { bound }), if r < ((bound ^ 4294967295u32).wrapping_add(1u32) % (if bound == 0u32 { 2u32 } else { bound })) { 0u32 } else { 1u32 }]', None,
     "the divisor is 2 instead of 1 only when bound is 0, where the dividend "
     "(bound ^ 4294967295).wrapping_add(1) is 0, and 0 % 2 = 0 % 1 = 0"),
]


def _wesl(line):
    return re.sub(r"(?<![A-Za-z0-9_])(\d+)u32(?![A-Za-z0-9_])", r"\1u", line.replace("let mut ", "var "))


# Key: (target, function, original line, mutated line, occurrence).
EQUIVALENT = {}
for _f, _o, _m, _occ, _why in _EQUIVALENT:
    EQUIVALENT[("rust", _f, _o, _m, _occ)] = _why
    EQUIVALENT[("wesl", _f, _wesl(_o), _wesl(_m), _occ)] = _why
for _f, _o, _m, _occ, _why in _EQUIVALENT_WESL:
    EQUIVALENT[("wesl", _f, _o, _m, _occ)] = _why
for _f, _o, _m, _occ, _why in _EQUIVALENT_RUST:
    EQUIVALENT[("rust", _f, _o, _m, _occ)] = _why


def equivalent(target, m):
    """The key of EQUIVALENT that covers mutant m, or None."""
    for occ in (None, 0, -1):
        if occ is not None and m["occurrence"] != (occ if occ >= 0 else m["occurrences"] + occ):
            continue
        key = (target, m["function"], m["original"], m["mutated"], occ)
        if key in EQUIVALENT:
            return key
    return None


OP = re.compile(r"\^=|<<|>>|\^|\+\+|\+|\*|%|(?<= )<(?= )|==|(?<= )[&|/-](?= )"
                r"|\b(?:wrapping_add|wrapping_mul|wrapping_sub|rotate_left)\b"
                r"|(?<![A-Za-z0-9_])\d+(?:u32|u)?(?![A-Za-z0-9_])")

# Replacements of the operators other than the integer constants.
REPLACEMENTS = {
    "^": ("|", "&"), "^=": ("|=", "&="), "<<": (">>",), ">>": ("<<",),
    "+": ("-", "*"), "*": ("+",), "%": ("/",), "<": ("<=",), "==": ("!=",), "++": ("--",),
    "&": ("|",), "|": ("&",), "-": ("+",), "/": ("%",),
    "wrapping_add": ("wrapping_sub", "wrapping_mul"), "wrapping_mul": ("wrapping_add",),
    "wrapping_sub": ("wrapping_add",), "rotate_left": ("rotate_right",),
}


RUST_CHOICE = re.compile(r"\{ ([^{}]*) \} else \{ ([^{}]*) \}")


def choices(line):
    """Yields (column, original text, text with the two values swapped) for each choice of one
    line: each WESL call select(f, t, c), and each Rust `{ a } else { b }` of an if expression
    (an if whose condition holds an if is found through its blocks, which hold no braces)."""
    for m in RUST_CHOICE.finditer(line):
        yield m.start(), m.group(0), f"{{ {m.group(2)} }} else {{ {m.group(1)} }}"
    for m in re.finditer(r"\bselect\(", line):
        depth, args, start = 0, [], m.end()
        for k in range(m.end(), len(line)):
            c = line[k]
            if c == "(":
                depth += 1
            elif c == ")" and depth > 0:
                depth -= 1
            elif c in ",)" and depth == 0:
                args.append(line[start:k].strip())
                start = k + 1
                if c == ")":
                    break
        else:
            sys.exit(f"an unbalanced select: {line!r}")
        if len(args) != 3:
            sys.exit(f"a select without three arguments: {line!r}")
        tok = line[m.start():k + 1]
        yield m.start(), tok, f"select({args[1]}, {args[0]}, {args[2]})"


def line_mutants(line, length=None):
    """Yields (column, original token, replacement) for each mutant of one line. `length` is
    the length of the array in the function's signature, if any, which bounds the indices."""
    yield from choices(line)
    for m in OP.finditer(line):
        tok = m.group(0)
        if tok == "*" and not re.search(r"[\w)\]]\s*$", line[:m.start()]):
            continue  # the unary indirection `*state`, not a product
        if tok in REPLACEMENTS:
            yield from ((m.start(), tok, r) for r in REPLACEMENTS[tok])
        else:
            before = line[:m.start()]
            if re.search(r"(array<\w+,\s*|\[\w+;\s*)$", before):
                continue  # the element count of an array type
            suffix = re.search(r"u32$|u$", tok)
            suffix = suffix.group(0) if suffix else ""
            n = int(tok[:len(tok) - len(suffix)])
            shift = re.search(r"(<<|>>)\s*$", before) is not None
            index = re.search(r"\[\s*$", before) is not None and line[m.end():].lstrip().startswith("]")
            if index and length is None:
                sys.exit(f"an array index in a function without an array in its signature: {line!r}")
            if n > 0:
                yield m.start(), tok, f"{n - 1}{suffix}"
            if (not shift or n < 31) and (not index or n + 1 < length) and n + 1 < 2 ** 32:
                yield m.start(), tok, f"{n + 1}{suffix}"


ARRAY = re.compile(r"\[u32; (\d+)\]|array<u32, (\d+)>")


def kernels(path, text, names):
    """Yields (function, [line indices of its body], length of the array in its signature or
    None) for the functions `names` in `text`."""
    lines = text.split("\n")
    fn = re.compile(r"^(?:pub |public )?fn (\w+)\(")
    i = 0
    while i < len(lines):
        m = fn.match(lines[i])
        if m and (names is None or m.group(1) in names):
            start = i + 1
            end = start
            while lines[end] != "}":
                end += 1
            a = ARRAY.search(lines[i])
            yield m.group(1), list(range(start, end)), int(a.group(1) or a.group(2)) if a else None
            i = end
        i += 1


def enumerate_mutants(crate, target, select_all):
    """The mutants of `target`, in a fixed order: dicts with model, file, function, line
    index, column, original token, replacement, original and mutated line."""
    out = []
    for model, rs, wesl, prefixes in MODELS:
        wesl_text = open(os.path.join(crate, wesl)).read()
        names = [f for f, _, _ in kernels(wesl, wesl_text, None)]
        path = rs if target == "rust" else wesl
        text = open(os.path.join(crate, path)).read()
        lines = text.split("\n")
        found = []
        for function, body, length in kernels(path, text, names):
            found.append(function)
            groups = {}
            for i in body:
                if any(True for _ in line_mutants(lines[i], length)):
                    groups.setdefault(lines[i].strip(), []).append(i)
            for key, occ in groups.items():
                chosen = occ
                if not select_all:
                    h = hashlib.sha256(f"{path}\n{function}\n{key}".encode()).hexdigest()
                    chosen = [occ[int(h, 16) % len(occ)]]
                for i in chosen:
                    for col, tok, rep in line_mutants(lines[i], length):
                        mutated = lines[i][:col] + rep + lines[i][col + len(tok):]
                        out.append(dict(model=model, file=path, function=function, line=i,
                                        column=col, token=tok, replacement=rep,
                                        original=lines[i].strip(), mutated=mutated.strip(),
                                        occurrence=occ.index(i), occurrences=len(occ),
                                        prefixes=prefixes))
        if sorted(found) != sorted(names):
            sys.exit(f"{path}: kernels {found}, expected {names}")
    return out


def cargo_test(target, work, target_dir):
    manifest = os.path.join(work, "Cargo.toml")
    env = dict(os.environ)
    if target == "rust":
        env["RUSTFLAGS"] = "-Dwarnings"
        cmd = ["cargo", "test", "--locked", "--manifest-path", manifest, "--target-dir", target_dir,
               "--features", "random,checksum,image", "--no-fail-fast"]
    else:
        cmd = ["cargo", "test", "--locked", "--manifest-path", manifest, "--target-dir", target_dir,
               "--features", "gpu-test", "--no-fail-fast", "--", "--test-threads=1"]
    p = subprocess.run(cmd, env=env, capture_output=True, text=True)
    failed = re.findall(r"^test (\S+) \.\.\. FAILED$", p.stdout, re.M)
    return p, failed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("target", choices=["rust", "wesl"])
    ap.add_argument("--crate", required=True)
    ap.add_argument("--work")
    ap.add_argument("--target-dir")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--counts", action="store_true")
    a = ap.parse_args()
    target = a.target
    mutants = enumerate_mutants(a.crate, target, a.all)
    if a.counts:
        counts = {}
        for m in mutants:
            c = counts.setdefault((m["model"], m["function"]), [0, 0])
            c[0] += 1
            c[1] += equivalent(target, m) is not None
        for (model, function), (n, e) in counts.items():
            print(f"{model} {function} {n} {e}")
        return 0
    if a.list:
        for k, m in enumerate(mutants):
            print(f"{k}\t{m['file']}:{m['line'] + 1}:{m['column'] + 1}\t{m['function']}\t"
                  f"{m['token']} -> {m['replacement']}\t{m['mutated']}")
        return 0
    if a.work is None or a.target_dir is None:
        ap.error("--work and --target-dir are required unless --list or --counts is given")
    vector_test = "rust_matches_lean_vectors" if target == "rust" else "wesl_on_gpu_matches_lean_vectors"

    shutil.rmtree(a.work, ignore_errors=True)
    os.makedirs(a.work)
    for f in ("Cargo.toml", "Cargo.lock", "build.rs", "src", "manifests"):
        src = os.path.join(a.crate, f)
        (shutil.copytree if os.path.isdir(src) else shutil.copy)(src, os.path.join(a.work, f))

    p, failed = cargo_test(target, a.work, a.target_dir)
    if p.returncode != 0 or failed:
        sys.stdout.write(p.stdout + p.stderr)
        sys.exit("the unmutated copy of the crate does not pass its tests")
    if target == "wesl":
        matched = len(re.findall(r"^evident-kernels gpu-test: .* matched", p.stderr, re.M))
        if "gpu-test: SKIPPED" in p.stderr or matched != 12:
            sys.stdout.write(p.stderr)
            sys.exit("the GPU test did not run all 12 functions on the unmutated copy")
    print(f"unmutated copy passes; {len(mutants)} {target} mutants "
          f"({'every occurrence' if a.all else 'one occurrence per distinct line'})")

    originals = {}
    survived = []
    unexpected = []
    stats = {}
    for k, m in enumerate(mutants):
        path = os.path.join(a.work, m["file"])
        if path not in originals:
            originals[path] = open(path).read()
        lines = originals[path].split("\n")
        i, col = m["line"], m["column"]
        lines[i] = lines[i][:col] + m["replacement"] + lines[i][col + len(m["token"]):]
        with open(path, "w") as f:
            f.write("\n".join(lines))
        p, failed = cargo_test(target, a.work, a.target_dir)
        with open(path, "w") as f:
            f.write(originals[path])
        if "Compiling evident-kernels" not in p.stderr:
            sys.stdout.write(p.stderr)
            sys.exit(f"mutant {k}: cargo did not recompile the crate")
        if p.returncode not in (0, 101) or (p.returncode == 101 and not failed):
            sys.stdout.write(p.stdout + p.stderr)
            sys.exit(f"mutant {k} did not build or the tests did not run (exit code {p.returncode})")
        where = f"{m['file']}:{i + 1}:{col + 1} {m['function']}: {m['token']} -> {m['replacement']}"
        own = [t for t in failed if t.startswith(m["prefixes"])]
        other = [t for t in failed if t not in own]
        key = equivalent(target, m)
        s = stats.setdefault(m["function"], [0, 0, 0])
        s[0] += 1
        if other:
            unexpected.append(f"mutant {k} ({where}) failed tests of another model: {other}")
        if m["prefixes"][0] + vector_test in failed:
            s[1] += 1
            if key is not None:
                unexpected.append(f"mutant {k} ({where}) is listed as equivalent but was detected")
            print(f"mutant {k} detected: {where}")
        elif key is not None:
            s[2] += 1
            survived.append(key)
            print(f"mutant {k} survived, equivalent: {where}: {EQUIVALENT[key]}")
        else:
            unexpected.append(f"mutant {k} ({where}) NOT detected: `{m['mutated']}`; failed: {failed}")
            print(f"mutant {k} NOT detected: {where}")

    if a.all:
        for key in EQUIVALENT:
            if key[0] == target and key not in survived:
                unexpected.append(f"equivalent mutant {key} was not generated")
    print(f"mutation score ({target}): function, mutants, detected, equivalent")
    total = [0, 0, 0]
    for function, s in stats.items():
        print(f"  {function} {s[0]} {s[1]} {s[2]}")
        total = [x + y for x, y in zip(total, s)]
    print(f"  total {total[0]} {total[1]} {total[2]}")
    if total[0] == 0:
        unexpected.append("no mutants were generated")
    for u in unexpected:
        print(u, file=sys.stderr)
    return 1 if unexpected else 0


if __name__ == "__main__":
    sys.exit(main())
