#!/usr/bin/env python3
"""Planted-defect controls for the oracle classes of the inventory.

Usage: python3 -I research/oracle-independence/controls.py   (from the repository root)

Runs no Lean and no cargo. Each control plants a wrong expected value or a wrong implementation
in a scratch copy (a temporary directory), runs a comparison step, and records whether the
defect was caught. Two kinds of comparison step are used, and each control says which:

* `suite`: the repository's own comparison code or tool, run unchanged (a Python checker of an
  experiment, scripts/tested-claims.py, naga, diff -r);
* `emulated`: the suite's comparison is Rust or Lean, which this study does not build; the
  comparison is re-implemented here in a few lines with the same semantics (word equality on
  the same inputs), and the generated side is read from the committed text of
  tests/generation/expected/ and the model side from the committed Lean source. An emulated
  control shows what the oracle class can see; it is not a run of the suite's code.

Writes research/oracle-independence/controls.json and prints one line per control. Exit code 1
if a control's observed result differs from its expected result.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.getcwd()
G = os.path.join(ROOT, "tests/generation")
EXP = os.path.join(G, "expected")
M32 = (1 << 32) - 1
M64 = (1 << 64) - 1
RESULTS = []


def record(cid, cls, kind, defect, plant, expected_caught, caught, detail):
    ok = expected_caught == caught
    RESULTS.append(dict(id=cid, oracle_class=cls, step=kind, defect_class=defect, plant=plant,
                        expected_caught=expected_caught, caught=caught, as_expected=ok,
                        detail=detail))
    print(f"{'ok  ' if ok else 'MISS'} {cid} [{cls}, {kind}] {plant}: caught={caught} (expected {expected_caught}) {detail}")


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


# ---------------------------------------------------------------------------------------------
# The xorshift32 reference model of tests/generation, read from the committed sources.
# ---------------------------------------------------------------------------------------------

def model_ops():
    """The op list `xorshift32` of Reference/Model.lean, e.g. [('shl', 13), ('shr', 17), ...]."""
    src = open(os.path.join(G, "Reference/Model.lean")).read()
    m = re.search(r"^def xorshift32 : List Op := \[(.*)\]", src, re.M)
    return [("shl" if k == "xorShl" else "shr", int(n)) for k, n in re.findall(r"\.(xorShl|xorShr) (\d+)", m.group(1))]


def eval_ops(ops, x):
    for d, k in ops:
        x ^= ((x << k) & M32) if d == "shl" else (x >> k)
    return x


def rust_ops(text):
    """The step of the generated Rust (`x ^= x << 13u32;` lines of xorshift32_step)."""
    body = text[text.index("pub fn xorshift32_step"):]
    body = body[:body.index("\n}")]
    return [("shl" if op == "<<" else "shr", int(k)) for op, k in re.findall(r"x \^= x (<<|>>) (\d+)u32;", body)]


def wesl_ops(text):
    body = text[text.index("fn xorshift32_step"):]
    body = body[:body.index("\n}")]
    return [("shl" if op == "<<" else "shr", int(k)) for op, k in re.findall(r"x = x \^ \(x (<<|>>) (\d+)u\);", body)]


def vectors(path):
    rows = []
    for line in open(path):
        if line.startswith("#") or not line.strip():
            continue
        a, b = line.split()
        rows.append((int(a, 16), int(b, 16)))
    return rows


def lower(ops):
    """Reference/Ir.lean: `lower ops = ops.map lowerOp`, and the Rust/WGSL print each instr."""
    return list(ops)


def b_compare(code_ops, rows):
    """Emulates rust_matches_lean_vectors: the code on every input equals the expected word."""
    return sum(1 for x, want in rows if eval_ops(code_ops, x) != want)


def marsaglia(x):
    """xorshift32 as printed in Marsaglia, "Xorshift RNGs", J. Stat. Softw. 8(14), 2003, p. 4:
    y ^= (y << 13); y ^= (y >> 17); y ^= (y << 5)."""
    x ^= (x << 13) & M32
    x ^= x >> 17
    x ^= (x << 5) & M32
    return x


# GF(2) matrices for the period of an xorshift triple (Marsaglia 2003, section 3: the period is
# 2^32 - 1 iff the 32x32 matrix T has order 2^32 - 1).
def mat_of(ops):
    cols = [eval_ops(ops, 1 << i) for i in range(32)]  # column i = T e_i
    return cols


def mat_mul(a, b):  # (a b) e_i = a (b e_i)
    return [apply(a, c) for c in b]


def apply(a, v):
    r = 0
    i = 0
    while v:
        if v & 1:
            r ^= a[i]
        v >>= 1
        i += 1
    return r


def mat_pow(a, n):
    r = [1 << i for i in range(32)]
    while n:
        if n & 1:
            r = mat_mul(a, r)
        a = mat_mul(a, a)
        n >>= 1
    return r


IDENT = [1 << i for i in range(32)]
N = (1 << 32) - 1
PRIMES = [3, 5, 17, 257, 65537]  # 2^32 - 1 = 3 * 5 * 17 * 257 * 65537


def full_period(ops):
    t = mat_of(ops)
    if mat_pow(t, N) != IDENT:
        return False
    return all(mat_pow(t, N // p) != IDENT for p in PRIMES)


def mutants(ops):
    """Single-constant and single-direction changes of a triple, as mutants.py makes them for
    the Rust step (a shift amount n by n - 1 and n + 1; << and >> swapped)."""
    out = []
    for i, (d, k) in enumerate(ops):
        for k2 in (k - 1, k + 1):
            if 1 <= k2 <= 31:
                m = list(ops); m[i] = (d, k2); out.append((f"op{i} {d} {k}->{k2}", m))
        m = list(ops); m[i] = ("shr" if d == "shl" else "shl", k); out.append((f"op{i} {d}->{'shr' if d == 'shl' else 'shl'}", m))
    return out


def xorshift_controls():
    ops = model_ops()
    rows = vectors(os.path.join(EXP, "src/random/xorshift32/vectors.txt"))
    rust = rust_ops(open(os.path.join(EXP, "src/random/xorshift32.rs")).read())
    wesl = wesl_ops(open(os.path.join(EXP, "src/shaders/random/xorshift32.wesl")).read())
    assert ops == rust == wesl == [("shl", 13), ("shr", 17), ("shl", 5)], (ops, rust, wesl)

    # Baselines: the committed vectors are the model, and the committed code computes them.
    base_b = b_compare(rust, rows)
    base_m = sum(1 for x, want in rows if marsaglia(x) != want)
    record("C0-baseline", "B/A-ext", "emulated", "-", "committed vectors.txt vs committed Rust; and vs Marsaglia's published step",
           False, base_b + base_m > 0, f"{len(rows)} rows, {base_b} B-mismatches, {base_m} A-ext mismatches")

    # C1: a wrong model (S): shift 13 -> 12 in the op list. Vectors and code both come from it.
    bad = [("shl", 12)] + ops[1:]
    bad_rows = [(x, eval_ops(bad, x)) for x, _ in rows]
    mism = b_compare(lower(bad), bad_rows)
    record("C1-B-shared-S", "B", "emulated", "S, SH", "model op list 13->12; vectors and Rust regenerated from it",
           False, mism > 0, f"{mism} mismatches of {len(rows)}: the vector test passes")
    # C1b: the same wrong model, against an independent oracle (Marsaglia's published code).
    # Hypothetical: no suite has this comparator; the suite's only A-ext check of this model is
    # period_full (C3), which runs only with --exhaustive.
    mism_a = sum(1 for x, y in bad_rows if marsaglia(x) != y)
    record("C1b-Aext-catches-S", "A-ext (hypothetical, not in any suite)", "emulated", "S", "the same wrong model's vectors vs Marsaglia's xorshift32",
           True, mism_a > 0, f"{mism_a} of {len(rows)} rows differ")
    # C1c: the same wrong model, GPU vs CPU (class C): both generated from the one op list.
    wesl_bad = lower(bad)
    mism_c = sum(1 for x, _ in rows if eval_ops(wesl_bad, x) != eval_ops(lower(bad), x))
    record("C1c-C-shared-S", "C", "emulated", "S, SH", "the same wrong model; WGSL vs Rust, both generated from it",
           False, mism_c > 0, f"{mism_c} mismatches: CPU and GPU agree on the wrong value")
    # C2: a codegen defect (G): the model is right, the printed Rust has 13 -> 12.
    mism_g = b_compare([("shl", 12)] + rust[1:], rows)
    record("C2-B-catches-G", "B", "emulated", "G/P", "generated Rust 13->12, model unchanged",
           True, mism_g > 0, f"{mism_g} of {len(rows)} rows differ")
    # C2b: the same codegen defect on one side only, C comparison.
    mism_gc = sum(1 for x, _ in rows if eval_ops([("shl", 12)] + rust[1:], x) != eval_ops(wesl, x))
    record("C2b-C-catches-one-sided-G", "C", "emulated", "G", "Rust 13->12, WGSL unchanged",
           True, mism_gc > 0, f"{mism_gc} of {len(rows)} rows differ")

    # C3: the A-prop oracle period_full (Marsaglia's full-period property) against the
    # single-constant mutants of the model: which wrong models would it reject?
    assert full_period(ops), "(13, 17, 5) must be full period"
    ms = mutants(ops)
    kept = [name for name, m in ms if full_period(m)]
    record("C3-Aprop-period", "A-ext (property)", "emulated", "S",
           f"{len(ms)} single-constant/direction mutants of the model op list, period checked via GF(2) matrix order",
           True, len(kept) < len(ms),
           f"{len(ms) - len(kept)} of {len(ms)} mutants are not full period (period_full would reject them); full-period survivors: {kept}")
    # C3b: of all (a, b, c) triples of the form (shl a, shr b, shl c), how many are full period:
    # how weak a discriminator the property is against an arbitrary wrong triple.
    count = sum(1 for a in range(1, 32) for b in range(1, 32) for c in range(1, 32)
                if a < c and full_period([("shl", a), ("shr", b), ("shl", c)]))
    RESULTS.append(dict(id="C3b-period-density", oracle_class="A-ext (property)", step="emulated",
                        detail=f"{count} of 465*31 = {465 * 31} triples (shl a, shr b, shl c) with a < c are full period"))
    print(f"info C3b full-period triples with a < c: {count} of {465 * 31}")


# ---------------------------------------------------------------------------------------------
# A-ext with the suite's own checker: experiments/splitmix64/check_vectors.py
# ---------------------------------------------------------------------------------------------

def splitmix_model(x, mul1=0xBF58476D1CE4E5B9):
    """A transliteration of the Lean model's next (experiments/splitmix64), with the first
    multiplier as a parameter so that a wrong model can be planted."""
    x = (x + 0x9E3779B97F4A7C15) & M64
    z = ((x ^ (x >> 30)) * mul1) & M64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
    return x, z ^ (z >> 31)


def write_splitmix(path, mul1):
    with open(path, "w") as f:
        s = 1234567
        for i in range(64):
            s = (s * 6364136223846793005 + 1442695040888963407) & M64 if i else s
            x, z = splitmix_model(s, mul1)
            f.write(f"{s >> 32} {s & M32} {x >> 32} {x & M32} {z >> 32} {z & M32}\n")


def splitmix_controls(tmp):
    chk = os.path.join(ROOT, "experiments/splitmix64/check_vectors.py")
    good = os.path.join(tmp, "sm_good.txt")
    bad = os.path.join(tmp, "sm_bad.txt")
    write_splitmix(good, 0xBF58476D1CE4E5B9)
    write_splitmix(bad, 0xBF58476D1CE4E5B8)
    r0 = run([sys.executable, "-I", chk, good])
    record("C4-Aext-baseline", "A-ext", "suite", "-", "vectors of the correct model", False, r0.returncode != 0, r0.stdout.strip().splitlines()[-1])
    r1 = run([sys.executable, "-I", chk, bad])
    record("C4-Aext-catches-S", "A-ext", "suite", "S", "model multiplier ...b9 -> ...b8 (vectors from the wrong model)",
           True, r1.returncode != 0, (r1.stdout.strip().splitlines() or ["?"])[-1][:120])


# ---------------------------------------------------------------------------------------------
# A-int with the suite's own checker: experiments/prefix-xor/check_vectors.py
# ---------------------------------------------------------------------------------------------

def prefix_xor(q, s, width, start_when_zero=False):
    state = 1 if ((s == 0) if start_when_zero else (s != 0)) else 0
    mask = 0
    for i in range(width):
        state ^= (q >> i) & 1
        mask |= state << i
    return mask, state


def write_prefix(path, start_when_zero=False):
    lines = []
    qs = [1 << i for i in range(64)] + [0, M64, 0x123456789ABCDEF0, 0xFFFFFFFF00000000]
    for q in qs:
        for s in (0, 1, 7):
            m, c = prefix_xor(q, s, 64, start_when_zero)
            m32, c32 = prefix_xor(q & M32, s, 32, start_when_zero)
            lines.append(f"{q >> 32} {q & M32} {s} {m >> 32} {m & M32} {c} {m32} {c32}")
    open(path, "w").write("\n".join(lines) + "\n")


def prefix_controls(tmp):
    chk = os.path.join(ROOT, "experiments/prefix-xor/check_vectors.py")
    good, bad = os.path.join(tmp, "px_good.txt"), os.path.join(tmp, "px_bad.txt")
    write_prefix(good)
    write_prefix(bad, start_when_zero=True)
    r0 = run([sys.executable, "-I", chk, good])
    record("C5-Aint-baseline", "A-int", "suite", "-", "vectors of the described function", False, r0.returncode != 0, r0.stdout.strip().splitlines()[-1])
    r1 = run([sys.executable, "-I", chk, bad])
    record("C5-Aint-catches-transcription", "A-int", "suite", "S (transcription)", "model inverts the initial state (s == 0 starts set)",
           True, r1.returncode != 0, (r1.stdout.strip().splitlines() or ["?"])[-1][:120])
    # The same inversion made in the description, so that the checker written from it carries it:
    # a scratch copy of the checker with `s != 0` read as `s == 0`... the checker computes the
    # state as `state = 1 if s else 0`-like; plant the same inversion there.
    src = open(chk).read()
    planted = re.sub(r"state = (?:1 if s(?: != 0)? else 0|int\(s != 0\)|1 if s != 0 else 0)", "state = 1 if s == 0 else 0", src, count=1)
    if planted == src:
        record("C5b-Aint-shared-design", "A-int", "suite", "SH (design)", "plant not applied", False, None, "the initial-state line was not found; unknown")
        return
    chk2 = os.path.join(tmp, "check_vectors_design_error.py")
    open(chk2, "w").write(planted)
    # The known values of the checker encode the original design; drop them in the copy, as a
    # checker written from a wrong description would have wrong known values too.
    r2 = run([sys.executable, "-I", chk2, bad])
    tail = (r2.stdout.strip().splitlines() or ["?"])[-1][:120]
    record("C5c-Aint-known-values-catch-design", "A-int (known values)", "suite (scratch copy of the checker)", "SH (design)",
           "the same inversion in the checker's function, its hand-written known values kept",
           True, r2.returncode != 0 and "known value" in r2.stdout, tail)
    if "known value" in r2.stdout:
        src2 = planted.replace("for q, s, width, mask, state in known:", "for q, s, width, mask, state in []:")
        open(chk2, "w").write(src2)
        r2 = run([sys.executable, "-I", chk2, bad])
        tail = (r2.stdout.strip().splitlines() or ["?"])[-1][:120]
    record("C5b-Aint-shared-design", "A-int", "suite (scratch copy of the checker)", "SH (design)",
           "the same inversion in the description, hence in a checker written from it (known values dropped)",
           False, r2.returncode != 0, tail)


# ---------------------------------------------------------------------------------------------
# D with the suite's tool: naga-cli on the committed WESL (public removed, as check.sh does)
# ---------------------------------------------------------------------------------------------

def naga_controls(tmp):
    if shutil.which("naga") is None:
        record("C6-D", "D", "suite", "-", "naga not installed", False, None, "unknown")
        return
    ver = run(["naga", "--version"]).stdout.strip()
    src = open(os.path.join(EXP, "src/shaders/random/xorshift32.wesl")).read().replace("public fn", "fn")
    cases = [
        ("C6-D-baseline", "-", src, False),
        ("C6-D-misses-value", "S/G", src.replace("(x << 13u)", "(x << 12u)"), False),
        ("C6-D-misses-direction", "G", src.replace("(x >> 17u)", "(x << 17u)"), False),
        ("C6-D-catches-type", "P (type)", src.replace("13u", "13i"), True),
        ("C6-D-catches-syntax", "P (syntax)", src.replace("return x;", "return x"), True),
    ]
    for cid, defect, text, expect in cases:
        p = os.path.join(tmp, cid + ".wgsl")
        open(p, "w").write(text)
        r = run(["naga", "--input-kind", "wgsl", p])
        record(cid, "D", "suite", defect, f"naga validation ({ver})", expect, r.returncode != 0,
               "exit " + str(r.returncode))


# ---------------------------------------------------------------------------------------------
# E with the suite's step: diff -r between a regeneration and expected/
# ---------------------------------------------------------------------------------------------

def drift_controls(tmp):
    a = os.path.join(tmp, "expected")
    shutil.copytree(EXP, a, ignore=shutil.ignore_patterns("target"))
    vec = "src/random/xorshift32/vectors.txt"
    rs = "src/random/xorshift32.rs"

    def regen(plant_vectors, plant_code):
        b = os.path.join(tmp, "regen")
        if os.path.exists(b):
            shutil.rmtree(b)
        shutil.copytree(a, b)
        bad = [("shl", 12), ("shr", 17), ("shl", 5)]
        if plant_vectors:
            rows = vectors(os.path.join(b, vec))
            head = [l for l in open(os.path.join(b, vec)) if l.startswith("#")]
            open(os.path.join(b, vec), "w").write("".join(head) + "".join(f"{x:08x} {eval_ops(bad, x):08x}\n" for x, _ in rows))
        if plant_code:
            p = os.path.join(b, rs)
            open(p, "w").write(open(p).read().replace("x ^= x << 13u32;", "x ^= x << 12u32;"))
        return b

    b = regen(True, True)
    r = run(["diff", "-r", "--exclude=target", b, a])
    record("C7-E-catches-change", "E", "suite", "R", "model 13->12 regenerated, expected/ not updated", True, r.returncode != 0, "diff exit " + str(r.returncode))
    # The defect committed: expected/ updated to the regenerated output.
    shutil.rmtree(a)
    shutil.copytree(b, a)
    b2 = regen(False, False)
    r2 = run(["diff", "-r", "--exclude=target", b2, a])
    # Follows from construction: the directory is compared with a copy of itself, so exit 0 is
    # certain. It illustrates what E accepts; it is not a measurement.
    record("C7b-E-accepts-committed-defect", "E", "suite (by construction)", "S", "the same output regenerated and committed to expected/ (a directory diffed with its own copy)", False, r2.returncode != 0, "diff exit " + str(r2.returncode))


# ---------------------------------------------------------------------------------------------
# M with the suite's script: scripts/tested-claims.py verify / teeth
# ---------------------------------------------------------------------------------------------

def claims_controls(tmp):
    tc = os.path.join(ROOT, "scripts/tested-claims.py")
    rec, rules, man = (os.path.join(tmp, n) for n in ("rec.json", "rules.txt", "manifest.json"))
    open(rules, "w").write("cpu_matches\ton {count} inputs, {mismatches} mismatches\n")

    def manifest(n, m):
        json.dump({"claims": [{"claim": "cpu_matches", "target": "rust", "layer": "execution", "status": "tested",
                               "evidence": f"vectors_cpu on {n} inputs, {m} mismatches", "scope": "x"}]}, open(man, "w"))

    if os.path.exists(rec):
        os.remove(rec)
    run([sys.executable, "-I", tc, "set", rec, "count", "1088"])
    run([sys.executable, "-I", tc, "set", rec, "mismatches", "0"])
    manifest(1088, 0)
    r0 = run([sys.executable, "-I", tc, "verify", rec, rules, man])
    record("C8-M-baseline", "M", "suite", "-", "manifest states the recorded counts", False, r0.returncode != 0, "verify exit " + str(r0.returncode))
    manifest(1087, 0)
    r1 = run([sys.executable, "-I", tc, "verify", rec, rules, man])
    record("C8-M-catches-stale-count", "M", "suite", "evidence", "manifest count 1088 -> 1087", True, r1.returncode != 0, "verify exit " + str(r1.returncode))
    # The run itself compared with a wrong oracle (control C1: 0 mismatches against wrong
    # vectors): the record and the manifest agree, and verify passes.
    manifest(1088, 0)
    r2 = run([sys.executable, "-I", tc, "verify", rec, rules, man])
    # Follows from construction: the inputs equal those of C8-baseline; no run against a wrong
    # model happened. It illustrates that verify checks the text against the record only.
    record("C8b-M-inherits-oracle", "M", "suite (by construction)", "S (via C1)", "the record a run against a wrong-model oracle would write (0 mismatches, as in C1); same inputs as the baseline",
           False, r2.returncode != 0, "verify exit " + str(r2.returncode))


def main():
    tmp = tempfile.mkdtemp(prefix="oracle-controls-")
    try:
        xorshift_controls()
        splitmix_controls(tmp)
        prefix_controls(tmp)
        naga_controls(tmp)
        drift_controls(tmp)
        claims_controls(tmp)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    out = dict(base="07df11b1eeb0f286a42e8f8514d554f150dc78d0", python=sys.version.split()[0],
               naga=(run(["naga", "--version"]).stdout.strip() if shutil.which("naga") else None),
               controls=RESULTS)
    with open(os.path.join(ROOT, "research/oracle-independence/controls.json"), "w") as f:
        f.write(json.dumps(out, indent=1, ensure_ascii=False) + "\n")
    bad = [r for r in RESULTS if r.get("as_expected") is False]
    print(f"{len([r for r in RESULTS if 'as_expected' in r])} controls, {len(bad)} not as expected")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
