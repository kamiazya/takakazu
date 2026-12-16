#!/usr/bin/env python3
"""Falsification controls for the safety claims of the generated code (no cargo or Lean build).

Each section has:
* an independent oracle, written from a published definition (Rust reference and std docs,
  the WGSL specification, OpenBSD arc4random_uniform, Marsaglia's xorshift, the xoshiro128
  state update), not from the Lean model or the generator;
* a transliteration of the emitted code (committed files of tests/generation/expected, or the
  emitted text quoted in an experiment README) into Python under the run-time semantics of
  a target: "rust-debug" (overflow checks on), "rust-release" (rustc -O: overflow checks off,
  a run-time shift amount masked to 5 bits), and "wgsl" (WGSL 8.8/8.9: u32 + - * wrap, a
  run-time `a / 0` is `a` and `a % 0` is 0, a run-time shift amount taken modulo 32, and an
  out-of-bounds access never traps; we model it by clamping the index, one allowed outcome);
* planted defects in scratch copies of that transliteration, each run against the oracle; the
  unmodified copy must pass and each defect is reported as detected or BLIND.

A defect is "detected" on an input set when, for some input, the transliteration panics (the
target traps) or returns a value other than the oracle's. Results go to stdout as JSON lines
and to out/results.json. Exit code 0 when every unmodified copy passed its oracle and every
control that is expected to be detected was; BLIND results that the README predicts are
expected outcomes, not failures (EXPECT below).

Usage: python3 -I research/safety-oracles/controls.py [--repo DIR] [--out DIR]
       (naga-cli on PATH for section N; that section is reported as unknown without it)
"""
import argparse
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

M = 0xFFFFFFFF
B = 1 << 32


class Panic(Exception):
    """The target traps (a Rust panic)."""


# ---------------------------------------------------------------------------------------
# Target run-time semantics of the u32 operations the emitted code uses.
# ---------------------------------------------------------------------------------------
class Sem:
    def __init__(self, mode):
        assert mode in ("rust-debug", "rust-release", "wgsl")
        self.mode = mode

    # Explicitly wrapping operations (Rust wrapping_*; WGSL + - * on u32): wrap in every mode.
    def wadd(self, a, b): return (a + b) & M
    def wsub(self, a, b): return (a - b) & M
    def wmul(self, a, b): return (a * b) & M

    # A plain Rust `+` on u32: panics on overflow with overflow checks on, wraps with them off.
    def plain_add(self, a, b):
        s = a + b
        if s > M and self.mode == "rust-debug":
            raise Panic("attempt to add with overflow")
        return s & M

    def div(self, a, b):
        if b == 0:
            if self.mode == "wgsl":
                return a  # WGSL 8.8: run-time e1 / 0 is e1
            raise Panic("attempt to divide by zero")  # in debug and in release
        return a // b

    def rem(self, a, b):
        if b == 0:
            if self.mode == "wgsl":
                return 0  # WGSL 8.8: run-time e1 % 0 is 0
            raise Panic("attempt to calculate the remainder with a divisor of zero")
        return a % b

    def shr(self, a, s):
        if s >= 32:
            if self.mode == "rust-debug":
                raise Panic("attempt to shift right with overflow")
            s &= 31  # rustc -O and WGSL: the amount modulo 32
        return a >> s

    def index(self, arr, i):
        if not 0 <= i < len(arr):
            if self.mode == "wgsl":
                return arr[min(i, len(arr) - 1)]  # one outcome WGSL allows; never a trap
            raise Panic("index out of bounds")  # Rust, in debug and in release
        return arr[i]


MODES = ("rust-debug", "rust-release", "wgsl")


def run(fn, sem, args):
    try:
        return fn(sem, *args)
    except Panic as e:
        return ("PANIC", str(e))


def detect(fn, oracle, sem, inputs):
    """(detected, first witness, number of inputs on which fn differs or panics)."""
    first, n = None, 0
    for args in inputs:
        got = run(fn, sem, args)
        if got != oracle(*args):
            n += 1
            if first is None:
                first = (list(args), got)
    return n > 0, first, n


RESULTS = []


def record(section, **kw):
    kw = {"section": section, **kw}
    RESULTS.append(kw)
    print(json.dumps(kw, default=str))


def control(section, name, fn, oracle, inputs_by_set, expect):
    """Run fn (a transliteration, possibly with a planted defect) in every mode on every input
    set. `expect[mode]` is the expected detection on the set "existing" (True/False) or None for
    the unmodified copy, which must pass everywhere."""
    for mode in MODES:
        sem = Sem(mode)
        for set_name, inputs in inputs_by_set.items():
            det, wit, n = detect(fn, oracle, sem, inputs)
            want = expect.get(mode) if set_name == "existing" else None
            record(section, control=name, mode=mode, input_set=set_name, inputs=len(inputs),
                   detected=det, failing_inputs=n, witness=wit,
                   expected=("pass" if name == "unmodified" else
                             None if want is None else ("detected" if want else "BLIND")))


# ---------------------------------------------------------------------------------------
# Section G: guarded_div_rem (tests/generation, committed code and vectors).
# ---------------------------------------------------------------------------------------
def read_vectors(path):
    header, rows = {}, []
    for line in open(path):
        if line.startswith("#"):
            p = line[1:].split()
            if len(p) == 2 and p[1].isdigit():
                header[p[0]] = int(p[1])
            continue
        if line.strip():
            rows.append([int(w, 16) for w in line.split()])
    return header, rows


def gd_oracle(a0, a1, a2, a3, a4, a5, a6, a7, d):
    """From the doc comment of guarded_div_rem and Rust's u32 semantics: t is the mix modulo
    2^32, g is d or 1 when d is 0, the result is [t / g, t % g] on natural numbers."""
    t = (((a0 + a1) % B) ^ ((a2 - a3) % B)) ^ (((a4 * a5) % B) ^ (a6 & a7))
    g = 1 if d == 0 else d
    return [t // g, t % g]


def gd_emitted(defect=None):
    """The body of src/fixture/guarded_div.rs (and, operator for operator, of the WESL):
    let t = (a0.wrapping_add(a1) ^ a2.wrapping_sub(a3)) ^ (a4.wrapping_mul(a5) ^ (a6 & a7));
    [t / (if d == 0u32 { 1u32 } else { d }), t % (if d == 0u32 { 1u32 } else { d })]"""
    def f(s, a0, a1, a2, a3, a4, a5, a6, a7, d):
        add = s.wadd
        if defect == "wrapping_add_as_plain_plus":
            add = s.plain_add
        if defect == "wrapping_add_as_saturating":
            add = lambda x, y: min(x + y, M)
        sub = (lambda x, y: max(x - y, 0)) if defect == "wrapping_sub_as_saturating" else s.wsub
        mul = (lambda x, y: min(x * y, M)) if defect == "wrapping_mul_as_saturating" else s.wmul
        t = (add(a0, a1) ^ sub(a2, a3)) ^ (mul(a4, a5) ^ (a6 & a7))
        if defect == "guard_dropped":
            g = d
        elif defect == "guard_value_0":
            g = 0 if d == 0 else d
        elif defect == "guard_value_2":
            g = 2 if d == 0 else d
        elif defect == "guard_condition_negated":
            g = 1 if d != 0 else d
        else:
            g = 1 if d == 0 else d
        return [s.div(t, g), s.rem(t, g)]
    return f


def section_guarded_div(repo):
    path = os.path.join(repo, "tests/generation/expected/src/fixture/guarded_div/vectors.txt")
    header, rows = read_vectors(path)
    nb = header["boundary"]
    assert len(rows) == nb + header["random"], "row count differs from the header"
    # 1. The committed (Lean model) vectors against the independent oracle.
    bad = [r for r in rows if gd_oracle(*r[:9]) != r[9:]]
    record("G", check="committed vectors vs independent Python oracle", rows=len(rows),
           mismatches=len(bad))
    # Negative control of that check: one expected word changed must be caught.
    planted = [list(r) for r in rows]
    planted[nb + 3][9] ^= 1
    record("G", check="negative control: one quotient bit flipped in a copy of the vectors",
           mismatches=sum(gd_oracle(*r[:9]) != r[9:] for r in planted))
    # 2. Boundary coverage, from the u32 type and the guard, not from the generator.
    def mix(r):
        return gd_oracle(*r[:8], 1)[0]
    bnd, rnd = rows[:nb], rows[nb:]
    wanted = {
        "d = 0": lambda r: r[8] == 0,
        "d = 1": lambda r: r[8] == 1,
        "d = 2^32-2": lambda r: r[8] == M - 1,
        "d = 2^32-1": lambda r: r[8] == M,
        "t = 0": lambda r: mix(r) == 0,
        "t = 1": lambda r: mix(r) == 1,
        "t = 2^32-1": lambda r: mix(r) == M,
        "t = 2^32-2": lambda r: mix(r) == M - 1,
        "t != 0 and d = 0 (guard value observable in Rust)": lambda r: r[8] == 0 and mix(r) != 0,
        "t = 2^32-1 and d = 0": lambda r: r[8] == 0 and mix(r) == M,
        "t = d > 0": lambda r: r[8] > 0 and mix(r) == r[8],
        "0 < t < d": lambda r: 0 < mix(r) < r[8],
        "a0 + a1 carries": lambda r: r[0] + r[1] > M,
        "a2 - a3 borrows": lambda r: r[2] < r[3],
        "a4 * a5 overflows": lambda r: r[4] * r[5] > M,
    }
    cov = {k: {"boundary_rows": sum(map(p, bnd)), "random_rows": sum(map(p, rnd))}
           for k, p in wanted.items()}
    record("G", check="boundary coverage of the committed vectors", coverage=cov)
    # 3. Planted defects, on the committed inputs ("existing"), their boundary and random parts.
    inputs = {"existing": [r[:9] for r in rows], "existing_boundary_only": [r[:9] for r in bnd],
              "existing_random_only": [r[:9] for r in rnd]}
    control("G", "unmodified", gd_emitted(), gd_oracle, inputs, {})
    # Expected detection on the existing vectors, per mode (README section 4 explains each).
    E = {
        "guard_dropped": {"rust-debug": True, "rust-release": True, "wgsl": False},
        "guard_value_0": {"rust-debug": True, "rust-release": True, "wgsl": False},
        "guard_value_2": {"rust-debug": True, "rust-release": True, "wgsl": True},
        "guard_condition_negated": {"rust-debug": True, "rust-release": True, "wgsl": True},
        "wrapping_add_as_plain_plus": {"rust-debug": True, "rust-release": False, "wgsl": False},
        "wrapping_add_as_saturating": {m: True for m in MODES},
        "wrapping_sub_as_saturating": {m: True for m in MODES},
        "wrapping_mul_as_saturating": {m: True for m in MODES},
    }
    for d, exp in E.items():
        control("G", d, gd_emitted(d), gd_oracle, inputs, exp)
    return E


# ---------------------------------------------------------------------------------------
# Section O: experiments/overflow-policy, its 13 functions as documented in its README.
# ---------------------------------------------------------------------------------------
def s32(w): return w - B if w >= 1 << 31 else w


def ov_oracle_table():
    """From Rust std: u32/i32 wrapping_add, saturating_add, checked_add (None as [0, 0]),
    the exact sum in u64/i64 as [lo, hi], i32::try_from / u32::try_from saturated or checked,
    and u8::saturating_add of the low bytes. Written from the std documentation, not from the
    Lean policies or from check_vectors.py."""
    def chk(v, lo, hi): return [v & M, 1] if lo <= v <= hi else [0, 0]
    def wide(v): v &= (1 << 64) - 1; return [v & M, v >> 32]
    I32MIN, I32MAX = -(1 << 31), (1 << 31) - 1
    return {
        "u32_wrapping_add": lambda a, b: [(a + b) & M],
        "u32_saturating_add": lambda a, b: [min(a + b, M)],
        "u32_checked_add": lambda a, b: chk(a + b, 0, M),
        "u32_widening_add": lambda a, b: wide(a + b),
        "i32_saturating_add": lambda a, b: [max(I32MIN, min(s32(a) + s32(b), I32MAX)) & M],
        "i32_checked_add": lambda a, b: chk(s32(a) + s32(b), I32MIN, I32MAX),
        "i32_widening_add": lambda a, b: wide(s32(a) + s32(b)),
        "u32_to_i32_saturating": lambda x: [min(x, I32MAX)],
        "i32_to_u32_saturating": lambda x: [max(s32(x), 0)],
        "sign_cast_checked": lambda x: chk(x, 0, I32MAX),
        "byte_checked_add": lambda a, b: [(a & 255) + (b & 255), 1],
        "byte_saturating_add": lambda a, b: [min((a & 255) + (b & 255), 255)],
        "byte_saturating_add_full": lambda a, b: [min((a & 255) + (b & 255), 255)],
    }


def ov_emitted(defect=None):
    """The 13 functions as the README of overflow-policy prints or describes their emitted
    expressions (select(c, t, f) here is `t if c else f`); every `+` is wrapping_add in Rust
    and `+` on u32 in WGSL, so `add` wraps unless a defect prints it as a plain Rust `+`."""
    def mk(s):
        add = s.plain_add if defect == "wrapping_add_as_plain_plus" else s.wadd
        def usat(a, b):
            t = add(a, b)
            if defect == "u32_saturating_check_dropped":
                return t
            return M if t < a else t
        def ichk_ovf(a, b):
            t = add(a, b)
            if defect == "i32_overflow_test_unsigned":
                return t < a
            return (((a ^ t) & (b ^ t)) >> 31) != 0
        def isat(a, b):
            t = add(a, b)
            if not ichk_ovf(a, b):
                return t
            lim = 0x7FFFFFFE if defect == "i32_saturation_bound_off_by_one" else 0x7FFFFFFF
            return add(a >> 31, lim)
        def byte_sum(a, b): return add(a & 255, b & 255)
        def clamp255(t):
            if defect == "byte_clamp_test_le":
                return t if t <= 256 else 255
            return t if t < 256 else 255
        return {
            "u32_wrapping_add": lambda a, b: [add(a, b)],
            "u32_saturating_add": lambda a, b: [usat(a, b)],
            "u32_checked_add": lambda a, b: (
                [add(a, b), 1] if defect == "u32_checked_flag_constant_1" else
                [0 if add(a, b) < a else add(a, b), 0 if add(a, b) < a else 1]),
            "u32_widening_add": lambda a, b: [add(a, b), 1 if add(a, b) < a else 0],
            "i32_saturating_add": lambda a, b: [isat(a, b)],
            "i32_checked_add": lambda a, b: [0 if ichk_ovf(a, b) else add(a, b),
                                             0 if ichk_ovf(a, b) else 1],
            "i32_widening_add": lambda a, b: [add(a, b), (
                s.wmul(a >> 31, M) + s.wmul(b >> 31, M) +
                (0 if defect == "i32_widening_carry_dropped" else (1 if add(a, b) < a else 0))) & M],
            "u32_to_i32_saturating": lambda x: [
                x if (x <= 0x80000000 if defect == "cast_compare_le" else x < 0x80000000)
                else 0x7FFFFFFF],
            "i32_to_u32_saturating": lambda x: [x if x < 0x80000000 else 0],
            "sign_cast_checked": lambda x: [x if x < 0x80000000 else 0,
                                            1 if x < 0x80000000 else 0],
            "byte_checked_add": lambda a, b: [byte_sum(a, b), 1],
            "byte_saturating_add": lambda a, b: [clamp255(byte_sum(a, b))],
            "byte_saturating_add_full": lambda a, b: [clamp255(usat(a & 255, b & 255))],
        }
    return mk


OV_EDGES = [0, 1, 2, 0x7F, 0x80, 0xFF, 0x100, 0x1FF, 0x7FFFFFFE, 0x7FFFFFFF, 0x80000000,
            0x80000001, 0xFFFFFFFE, 0xFFFFFFFF]  # experiments/overflow-policy/Main.lean `edges`
SPEC_EDGES = sorted(set(OV_EDGES) | {3, 0xFE, 0x55555555, 0xAAAAAAAA, 0x7FFFFFFD, 0x80000002,
                                      0xFFFFFFFD})


def splitmix_pairs(count=4096, seed=0x4F564552):
    """overflow-policy's generatedPairs (Main.lean), reproduced to build a vectors file."""
    out, s = [], seed
    for _ in range(count):
        s = (s + 0x9E3779B97F4A7C15) % 2 ** 64
        z = (s ^ (s >> 30)) * 0xBF58476D1CE4E5B9 % 2 ** 64
        z = (z ^ (z >> 27)) * 0x94D049BB133111EB % 2 ** 64
        r = z ^ (z >> 31)
        lo, hi = r % B, r // B
        if hi % 4 == 0:
            lo >>= hi // 4 % 32
        out.append((lo, hi))
    return out


def ov_inputs(names, edges, pairs=()):
    oracle = ov_oracle_table()
    res = []
    for n in names:
        if oracle[n].__code__.co_argcount == 2:
            res += [(n, a, b) for a in edges for b in edges] + [(n, a, b) for a, b in pairs]
        else:
            res += [(n, a) for a in edges] + [(n, a) for a, _ in pairs]
    return res


def section_overflow(repo, work):
    oracle = ov_oracle_table()
    names = list(oracle)
    def as_fn(mk):
        def f(s, name, *args):
            return mk(s)[name](*args)
        return f
    def orc(name, *args): return oracle[name](*args)
    pairs = splitmix_pairs()
    inputs = {"existing": ov_inputs(names, OV_EDGES, pairs),
              "existing_edges_only": ov_inputs(names, OV_EDGES),
              "spec_boundary_set": ov_inputs(names, SPEC_EDGES)}
    # Cross-check the oracle against the experiment's own Python (both independent of Lean).
    cv_path = os.path.join(repo, "experiments/overflow-policy/check_vectors.py")
    spec = importlib.util.spec_from_file_location("ov_check_vectors", cv_path)
    cv = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cv)
    disagree = [i for i in inputs["spec_boundary_set"] if cv.POLICIES[i[0]](*i[1:]) != orc(*i)]
    record("O", check="this oracle vs experiments/overflow-policy/check_vectors.py POLICIES",
           inputs=len(inputs["spec_boundary_set"]), disagreements=len(disagree))
    control("O", "unmodified", as_fn(ov_emitted()), orc, inputs, {})
    E = {
        "u32_saturating_check_dropped": {m: True for m in MODES},
        "u32_checked_flag_constant_1": {m: True for m in MODES},
        "i32_overflow_test_unsigned": {m: True for m in MODES},
        "i32_saturation_bound_off_by_one": {m: True for m in MODES},
        "i32_widening_carry_dropped": {m: True for m in MODES},
        "cast_compare_le": {m: True for m in MODES},
        "byte_clamp_test_le": {m: True for m in MODES},
        # wrapping_add printed as a plain `+`: debug panics on the existing inputs; with -O
        # (how vectors_cpu.rs is built) and in WGSL it computes the same words.
        "wrapping_add_as_plain_plus": {"rust-debug": True, "rust-release": False, "wgsl": False},
    }
    for d, exp in E.items():
        control("O", d, as_fn(ov_emitted(d)), orc, inputs, exp)
    # The experiment's own falsifier, run unmodified on vectors files written from each copy
    # (the same argument lists as `generate vectors`), in a scratch directory.
    for d in [None] + list(E):
        mk = ov_emitted(d)
        sem = Sem("rust-release")
        path = os.path.join(work, f"ov_vectors_{d or 'unmodified'}.txt")
        with open(path, "w") as fh:
            for n, *args in inputs["existing"]:
                got = run(lambda s, *a: mk(s)[n](*a), sem, args)
                if isinstance(got, tuple):
                    got = [0]  # a panic has no words; write something the checker can read
                fh.write(f"{n} {' '.join(map(str, args))} = {' '.join(map(str, got))}\n")
        p = subprocess.run([sys.executable, "-I", cv_path, path], capture_output=True, text=True)
        want = 0 if d in (None, "wrapping_add_as_plain_plus") else 1
        record("O", check="experiments/overflow-policy/check_vectors.py on a vectors file of "
               "this copy (rust-release words)", control=d or "unmodified",
               exit_code=p.returncode, expected_exit_code=want,
               last_line=(p.stdout.strip().splitlines() or [""])[-1][:160])
    return E


# ---------------------------------------------------------------------------------------
# Section S: shift by a run-time amount masked to 5 bits (scalar-params heat_advance).
# ---------------------------------------------------------------------------------------
def section_shift():
    xs = [0, 1, 0x80000000, 0xFFFFFFFF, 0x12345678, 0x9E3779B9]
    heat_s = [8, 8, 2, 40, 0, 13, 0xFFFFFFFF]  # u32Sets of experiments/scalar-params/Main.lean
    spec_s = [0, 1, 30, 31, 32, 33, 40, 63, 64, 0x80000000, 0xFFFFFFFE, 0xFFFFFFFF]
    # The oracle is the IR's shift contract (Evidentc/Ir.lean, shrBy: `a >>> b.toNat`, which is
    # 0 for b >= 32) applied to the amount the model states (scalar-params README:
    # `>> (s & 31)`). It is NOT independent of the program's own expression; the blindness
    # result below does not depend on it, because it is also checked oracle-free: the defect
    # copy against the unmodified copy, in each mode.
    def ir_shr(a, b): return 0 if b >= 32 else a >> b
    oracle = lambda x, s: ir_shr(x, s & 31)
    emitted = lambda sem, x, s: sem.shr(x, s & 31)
    dropped = lambda sem, x, s: sem.shr(x, s)
    inputs = {"existing": [(x, s) for x in xs for s in heat_s],
              "spec_boundary_set": [(x, s) for x in xs for s in spec_s]}
    control("S", "unmodified", emitted, oracle, inputs, {})
    E = {"mask_dropped": {"rust-debug": True, "rust-release": False, "wgsl": False}}
    control("S", "mask_dropped", dropped, oracle, inputs, E["mask_dropped"])
    for mode in MODES:
        sem = Sem(mode)
        allin = inputs["existing"] + inputs["spec_boundary_set"]
        diff = sum(run(dropped, sem, a) != run(emitted, sem, a) for a in allin)
        record("S", check="oracle-free: mask_dropped vs unmodified copy", mode=mode,
               inputs=len(allin), differing=diff,
               expected_differing=("> 0" if mode == "rust-debug" else "0"))
        if (diff > 0) != (mode == "rust-debug"):
            RESULTS.append({"section": "S", "disagreements": 1, "mode": mode})
    return E


# ---------------------------------------------------------------------------------------
# Section I: index bounds of the gather (scalar-params), as a trace of the indices read.
# ---------------------------------------------------------------------------------------
def section_index():
    LEN = 16
    src = list(range(100, 100 + LEN))  # distinct cells, so a different index is a different value

    def oracle(k):  # README: o = min(k, 7); dst[i] = f(src[o + i]) for i < 8
        o = min(k, 7)
        return [src[o + i] for i in range(8)]

    def emitted(defect=None):
        def f(sem, k):
            if defect == "clamp_dropped":
                o = k
            elif defect == "clamp_else_9":
                o = k if k < 8 else 9
            elif defect == "clamp_test_le":
                o = k if k <= 8 else 7
            elif defect == "clamp_limit_9_else_8":
                o = k if k < 9 else 8
            else:
                o = k if k < 8 else 7  # select(k < 8, k, 7)
            return [sem.index(src, (o + i) & M) for i in range(8)]
        return f
    k_existing = [0, 3, 7, 8, 1000, 16777217, 0xFFFFFFFF]  # gatherSets of Main.lean
    k_spec = [0, 1, 6, 7, 8, 9, 15, 16, 0x7FFFFFFF, 0xFFFFFFF8, 0xFFFFFFFE, 0xFFFFFFFF]
    inputs = {"existing": [(k,) for k in k_existing], "spec_boundary_set": [(k,) for k in k_spec]}
    control("I", "unmodified", emitted(), oracle, inputs, {})
    E = {
        "clamp_dropped": {m: True for m in MODES},
        "clamp_else_9": {m: True for m in MODES},
        "clamp_test_le": {m: True for m in MODES},
        "clamp_limit_9_else_8": {m: True for m in MODES},
    }
    for d, exp in E.items():
        control("I", d, emitted(d), oracle, inputs, exp)
    # Which of these reach an out-of-bounds index at all (the property, not the value)?
    for d in E:
        oob = [k for (k,) in inputs["spec_boundary_set"]
               if isinstance(run(emitted(d), Sem("rust-release"), (k,)), tuple)]
        record("I", control=d, check="spec boundary k values that index out of bounds in Rust",
               k=oob)
    return E


# ---------------------------------------------------------------------------------------
# Section X: xorshift32 and the unsafe NonZeroU32::new_unchecked of xorshift32_next.
# ---------------------------------------------------------------------------------------
def xorshift_step(x, ops=("^", "^", "^")):
    def ap(op, x, y):
        return {"^": x ^ y, "|": x | y, "&": x & y}[op]
    x = ap(ops[0], x, (x << 13) & M)
    x = ap(ops[1], x, x >> 17)
    x = ap(ops[2], x, (x << 5) & M)
    return x


def gf2_rank(cols):
    rows, rank = list(cols), 0
    for bit in range(32):
        piv = next((i for i in range(rank, len(rows)) if rows[i] >> bit & 1), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i] >> bit & 1:
                rows[i] ^= rows[rank]
        rank += 1
    return rank


def nonzero_falsifier(step):
    """Independent of Lean: for a step that is linear over GF(2) (xor of shifts), the step maps
    no nonzero word to 0 iff its matrix has rank 32. For a step that is not linear (| or &),
    search a witness: a nonzero x with step(x) = 0 among single bits, pairs of bits and runs."""
    cols = [step(1 << i) for i in range(32)]
    linear = all(step(a ^ b) == step(a) ^ step(b) for a in (1, 3, 0x80000001, 0xDEADBEEF)
                 for b in (2, 5, 0x40000000, 0x12345678))
    if linear:
        r = gf2_rank(cols)
        return {"linear": True, "rank": r, "nonzero_preserved_for_all_inputs": r == 32}
    cands = [1 << i for i in range(32)] + [(1 << i) | (1 << j) for i in range(32)
                                           for j in range(i)] + [(1 << n) - 1 for n in range(1, 33)]
    wit = next((x for x in cands if step(x) == 0), None)
    return {"linear": False, "witness_nonzero_input_mapped_to_0": wit}


def section_xorshift(repo):
    path = os.path.join(repo, "tests/generation/expected/src/random/xorshift32/vectors.txt")
    header, rows = read_vectors(path)
    bad = [r for r in rows if xorshift_step(r[0]) != r[1]]
    record("X", check="committed xorshift32 vectors vs Marsaglia xorshift32 (13, 17, 5)",
           rows=len(rows), mismatches=len(bad),
           input_0_present=any(r[0] == 0 for r in rows),
           input_0_output=[r[1] for r in rows if r[0] == 0])
    record("X", check="nonzero preservation, unmodified step", **nonzero_falsifier(xorshift_step))
    for ops in [("&", "^", "^"), ("^", "|", "^"), ("^", "^", "&")]:
        record("X", check="nonzero preservation, planted defect", ops="".join(ops),
               **nonzero_falsifier(lambda x, ops=ops: xorshift_step(x, ops)))
    # Same check on the array_state fixture (xoshiro128 state update), committed vectors.
    p2 = os.path.join(repo, "tests/generation/expected/src/fixture/array_state/vectors.txt")
    _, rows2 = read_vectors(p2)

    def xoshiro_next(s0, s1, s2, s3):  # the update of xoshiro128++/** (Blackman, Vigna)
        t = (s1 << 9) & M
        s2 ^= s0; s3 ^= s1; s1 ^= s2; s0 ^= s3; s2 ^= t
        s3 = ((s3 << 11) | (s3 >> 21)) & M
        return [s0, s1, s2, s3]
    bad2 = [r for r in rows2 if xoshiro_next(*r[:4]) != r[4:]]
    record("X", check="committed array_state vectors vs the xoshiro128 state update",
           rows=len(rows2), mismatches=len(bad2))


# ---------------------------------------------------------------------------------------
# Section B: bounded_u32_try (bounded-u32 README), guard and value range against OpenBSD C.
# ---------------------------------------------------------------------------------------
def section_bounded():
    def oracle(r, u):  # arc4random_uniform, one try: [value, accepted]
        if u < 2:
            return [0, 1]
        return [r % u, 1 if r >= ((-u) & M) % u else 0]

    def emitted(defect=None):  # the Rust and WGSL that the README prints
        def f(s, r, u):
            g = u if defect == "guard_dropped" else (1 if u == 0 else u)
            thr = s.rem(s.wadd(u ^ M, 1), g)
            return [s.rem(r, g), 0 if r < thr else 1]
        return f
    bounds = [0, 1, 2, 3, 5, 6, 7, 10, 1000, 0x10000, 0x7FFFFFFF, 0x80000000, 0x80000001,
              0xAAAAAAAB, 0xFFFFFFFE, 0xFFFFFFFF]  # bounded-u32 Main.lean vectorInputs
    ins = []
    for u in bounds:
        t = 0 if u < 2 else ((-u) & M) % u
        ins += [(r & M, u) for r in (0, 1, t - 1, t, t + 1, u, u - 1, 0x7FFFFFFF, M)]
    inputs = {"existing_edges": ins}
    control("B", "unmodified", emitted(), oracle, inputs, {})
    # value < bound for every accepted try with bound >= 2 (the range claim, P5)
    viol = [(r, u) for r, u in ins if u >= 2 and emitted()(Sem("rust-debug"), r, u)[0] >= u]
    record("B", check="value < bound on the edge inputs (bound >= 2)", violations=len(viol))
    E = {"guard_dropped": {"rust-debug": True, "rust-release": True, "wgsl": False}}
    inputs = {"existing": ins}
    control("B", "guard_dropped", emitted("guard_dropped"), oracle, inputs, E["guard_dropped"])
    return E


# ---------------------------------------------------------------------------------------
# Section N: naga on the committed WESL, unmodified and with planted defects.
# ---------------------------------------------------------------------------------------
NAGA_CASES = [
    # (file, description, old, new, expected: "accept" or "reject")
    ("fixture/array_state.wesl", "unmodified", None, None, "accept"),
    ("fixture/array_state.wesl", "constant index 3u made 4u (out of bounds)",
     "(*state)[3u]", "(*state)[4u]", "reject"),
    ("fixture/array_state.wesl", "constant index 3u made a run-time index s0 (unchecked)",
     "let s3 = (*state)[3u];", "let s3 = (*state)[(*state)[0u]];", "accept"),
    ("fixture/guarded_div.wesl", "unmodified", None, None, "accept"),
    ("fixture/guarded_div.wesl", "first guard made the constant 0u",
     "t / select(d, 1u, d == 0u)", "t / 0u", "reject"),
    ("fixture/guarded_div.wesl", "both guards dropped (run-time divisor d)",
     "array<u32, 2>(t / select(d, 1u, d == 0u), t % select(d, 1u, d == 0u))",
     "array<u32, 2>(t / d, t % d)", "accept"),
    ("random/xorshift32.wesl", "unmodified", None, None, "accept"),
    ("random/xorshift32.wesl", "first shift amount made 32u", "<< 13u", "<< 32u", "reject"),
]


def section_naga(repo, work):
    naga = shutil.which("naga")
    if not naga:
        record("N", status="unknown", reason="naga-cli not on PATH")
        return
    ver = subprocess.run([naga, "--version"], capture_output=True, text=True).stdout.strip()
    base = os.path.join(repo, "tests/generation/expected/src/shaders")
    ok = True
    for rel, desc, old, new, want in NAGA_CASES:
        text = open(os.path.join(base, rel)).read()
        text = "\n".join(l[len("public "):] if l.startswith("public fn") else l
                         for l in text.split("\n"))
        if old is not None:
            assert text.count(old) >= 1, (rel, old)
            text = text.replace(old, new, 1)
        p = os.path.join(work, rel.replace("/", "_") + "." + str(abs(hash(desc)) % 10 ** 8) + ".wgsl")
        open(p, "w").write(text)
        r = subprocess.run([naga, "--input-kind", "wgsl", p], capture_output=True, text=True,
                           env={**os.environ, "NO_COLOR": "1"})
        got = "accept" if r.returncode == 0 else "reject"
        ok &= got == want
        msg = [re.sub(r"\x1b\[[0-9;]*m", "", l).strip()
               for l in (r.stderr + r.stdout).splitlines()]
        msg = [l for l in msg if l.startswith("error:") or l.startswith("= ")]
        record("N", naga=ver, file=rel, case=desc, expected=want, observed=got,
               message=(" | ".join(msg)[:240] if got == "reject" else ""))
    return ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                   "..", ".."))
    ap.add_argument("--out", default=os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                  "out"))
    a = ap.parse_args()
    repo = os.path.abspath(a.repo)
    os.makedirs(a.out, exist_ok=True)
    work = tempfile.mkdtemp(prefix="safety-oracles-")
    try:
        section_guarded_div(repo)
        section_overflow(repo, work)
        section_shift()
        section_index()
        section_xorshift(repo)
        section_bounded()
        naga_ok = section_naga(repo, work)
    finally:
        shutil.rmtree(work, ignore_errors=True)
    # Verdicts: unmodified copies pass everywhere; expected detections match.
    failures = []
    for r in RESULTS:
        if r.get("control") == "unmodified" and r.get("detected"):
            failures.append(r)
        if r.get("expected") in ("detected", "BLIND") and \
                (r["expected"] == "detected") != r["detected"]:
            failures.append(r)
        if r.get("mismatches") and "negative control" not in r.get("check", ""):
            failures.append(r)
        if r.get("disagreements"):
            failures.append(r)
        if "expected_exit_code" in r and r["exit_code"] != r["expected_exit_code"]:
            failures.append(r)
        if "negative control" in r.get("check", "") and r.get("mismatches") != 1:
            failures.append(r)
    if naga_ok is False:
        failures.append({"section": "N", "naga": "an observed accept/reject differs"})
    json.dump(RESULTS, open(os.path.join(a.out, "results.json"), "w"), indent=1, default=str)
    print(f"results: {len(RESULTS)} records; unexpected: {len(failures)}")
    for f in failures:
        print("UNEXPECTED", json.dumps(f, default=str)[:300])
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
