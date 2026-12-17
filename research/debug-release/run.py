"""Debug/release reproduction for emitted Rust: wrapping and shift-mask defects on rustc.

Usage (from the repository root or anywhere):
    python3 -I research/debug-release/run.py predict      # model predictions only, no rustc
    python3 -I research/debug-release/run.py observe      # build and run on rustc, compare
    python3 -I research/debug-release/run.py negctl-model # the comparison with a wrong model

`predict` evaluates a Python model of the target semantics (the same rules as the
safety-oracles record: a plain Rust `+` panics on overflow with overflow checks on and wraps
with them off; `x >> s` panics for s >= 32 with overflow checks on and takes s modulo 32 with
them off) and prints the counts it predicts. `observe` copies each kernel into a scratch
directory, plants each defect by exact text replacement (the number of replaced occurrences is
asserted), compiles it in five modes with rustc (three single-file modes and two
split builds, library plus harness), runs it on the inputs, and compares every
output with the model, with an oracle, and with the unmodified copy in the same mode. It writes
research/debug-release/results/results.json and exits 1 on any outcome the README did not
pre-register.
"""
import importlib.util
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", ".."))
M = (1 << 32) - 1

MODES = {
    "release": ["-O"],
    "debug": ["-C", "opt-level=0", "-C", "debug-assertions=on", "-C", "overflow-checks=on"],
    "plain": [],  # rustc with no flags: opt-level 0, debug assertions and overflow checks on
}
# Split builds: the kernel as its own library crate, the harness built with -O against it, as
# the experiments' check.sh do (scripts/check-generated.sh `rust_build`: the library without -O;
# the harness `rustc -O ... --extern`). "split_lib_O" builds the library with -O as well.
SPLIT = {
    "split": ["--crate-type", "lib", "-Dwarnings"],
    "split_lib_O": ["--crate-type", "lib", "-Dwarnings", "-O"],
}
CHECKED = {"release": False, "debug": True, "plain": True, "split": True, "split_lib_O": False}
ALL_MODES = list(MODES) + list(SPLIT)


class Panic(Exception):
    pass


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(REPO, path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ----------------------------------------------------------------------------------------
# Inputs. Each input is (function name, [u32 args]).
# ----------------------------------------------------------------------------------------
GD_VECTORS = "tests/generation/expected/src/fixture/guarded_div/vectors.txt"


def gd_inputs():
    """The committed vectors of tests/generation (70 boundary + 256 random rows)."""
    rows = []
    for line in open(os.path.join(REPO, GD_VECTORS)):
        if line.startswith("#") or not line.strip():
            continue
        rows.append([int(w, 16) for w in line.split()])
    return [("guarded_div_rem", r[:9]) for r in rows], [r[9:] for r in rows]


OV_EDGES = [0, 1, 2, 0x7F, 0x80, 0xFF, 0x100, 0x1FF, 0x7FFFFFFE, 0x7FFFFFFF, 0x80000000,
            0x80000001, 0xFFFFFFFE, 0xFFFFFFFF]  # experiments/overflow-policy/Main.lean `edges`


def ov_pairs(count=4096, seed=0x4F564552):
    """experiments/overflow-policy/Main.lean `generatedPairs`, reproduced."""
    out, s = [], seed
    for _ in range(count):
        s = (s + 0x9E3779B97F4A7C15) % 2 ** 64
        z = (s ^ (s >> 30)) * 0xBF58476D1CE4E5B9 % 2 ** 64
        z = (z ^ (z >> 27)) * 0x94D049BB133111EB % 2 ** 64
        r = z ^ (z >> 31)
        lo, hi = r % 2 ** 32, r // 2 ** 32
        if hi % 4 == 0:
            lo >>= hi // 4 % 32
        out.append((lo, hi))
    return out


def ov_inputs():
    """overflow-policy `argLists 2`: every pair of edges, then the 4096 generated pairs."""
    args = [[a, b] for a in OV_EDGES for b in OV_EDGES] + [list(p) for p in ov_pairs()]
    return [(n, a) for n in ("u32_checked_add", "i32_saturating_add") for a in args]


HEAT_SETS = [("default", 64, 128, 8), ("r_eighth", 32, 192, 8), ("small", 1, 2, 2),
             ("shift_40", 64, 128, 40), ("shift_0", 3, 10, 0),
             ("wrapping", 0x9E3779B9, 0x7F4A7C15, 13), ("shift_max", 5, 0xFFFFFFF0, 0xFFFFFFFF)]


def xorshift(s):
    s ^= (s << 13) & M
    s ^= s >> 17
    s ^= (s << 5) & M
    return s


def heat_states(seed, n=16, random=30):
    """experiments/scalar-params/Main.lean `u32States`, reproduced."""
    states = [[0] * n, [M] * n, [1000 * k for k in range(n)]]
    st = seed
    for k in range(random - 1, -1, -1):
        w = []
        for _ in range(n):
            st = xorshift(st)
            w.append(st)
        states.append(w if k % 2 == 0 else [x >> 12 for x in w])
    return states


def heat_inputs():
    """experiments/scalar-params/Main.lean `u32Vectors`, reproduced: 7 sets x 33 states."""
    out = []
    for i, (_, p, q, s) in enumerate(HEAT_SETS):
        for u in heat_states(0x27D4EB2F + i):
            out.append(("heat_advance", [p, q, s] + u))
    return out


SHIFT_XS = [0, 1, 0x80000000, 0xFFFFFFFF, 0x12345678, 0x9E3779B9]  # safety-oracles section S
SHIFT_S = [8, 8, 2, 40, 0, 13, 0xFFFFFFFF]  # the s values of HEAT_SETS, in order


def shift_inputs():
    return [("shr_masked", [x, s]) for x in SHIFT_XS for s in SHIFT_S]


# ----------------------------------------------------------------------------------------
# Python model of the target semantics, per kernel and variant.
# ----------------------------------------------------------------------------------------
def plain_add(checked, a, b):
    if a + b > M and checked:
        raise Panic("add")
    return (a + b) & M


def shr(checked, a, s):
    if s >= 32:
        if checked:
            raise Panic("shr")
        s &= 31
    return a >> s


def wadd(a, b): return (a + b) & M
def wsub(a, b): return (a - b) & M
def wmul(a, b): return (a * b) & M


def model_gd(variant, checked, a):
    a0, a1, a2, a3, a4, a5, a6, a7, d = a
    if variant == "plus_for_wrapping_add":
        s = plain_add(checked, a0, a1)
    elif variant == "control_wrapping_sub":
        s = wsub(a0, a1)
    else:
        s = wadd(a0, a1)
    t = (s ^ wsub(a2, a3)) ^ (wmul(a4, a5) ^ (a6 & a7))
    g = 1 if d == 0 else d
    return [t // g, t % g]


def model_ov(variant, checked, name, a):
    x, y = a
    def add(u, v):
        if variant == "plus_for_wrapping_add":
            return plain_add(checked, u, v)
        if variant == "control_wrapping_sub":
            return wsub(u, v)
        return wadd(u, v)
    if name == "u32_checked_add":
        return [0 if add(x, y) < x else add(x, y), 0 if add(x, y) < x else 1]
    if (((x ^ add(x, y)) & (y ^ add(x, y))) >> 31) == 0:
        return [add(x, y)]
    return [wadd(x >> 31, 2147483647)]


def model_heat(variant, checked, a):
    p, q, s = a[:3]
    u = list(a[3:])
    prev = u[0]
    for i in range(14):
        c, r = u[i + 1], u[i + 2]
        left = wadd(wmul(prev, p), wmul(c, q))
        tot = plain_add(checked, left, wmul(r, p)) if variant == "plus_for_wrapping_add" \
            else wadd(left, wmul(r, p))
        if variant == "mask_dropped":
            u[i + 1] = shr(checked, tot, s)
        elif variant == "control_mask_30":
            u[i + 1] = tot >> (s & 30)
        else:
            u[i + 1] = tot >> (s & 31)
        prev = c
    return u


def model_shift(variant, checked, a):
    x, s = a
    if variant == "mask_dropped":
        return [shr(checked, x, s)]
    if variant == "control_mask_30":
        return [x >> (s & 30)]
    return [x >> (s & 31)]


def model(kernel, variant, mode, name, args):
    checked = CHECKED[mode]
    try:
        if kernel == "guarded_div":
            return model_gd(variant, checked, args)
        if kernel == "overflow_policy":
            return model_ov(variant, checked, name, args)
        if kernel == "heat_advance":
            return model_heat(variant, checked, args)
        return model_shift(variant, checked, args)
    except Panic as e:
        return "PANIC " + str(e)


# ----------------------------------------------------------------------------------------
# Kernels, defects (exact text replacements and their asserted counts), oracles.
# ----------------------------------------------------------------------------------------
KERNELS = {
    "guarded_div": {
        "variants": {
            "unmodified": None,
            "plus_for_wrapping_add": ("a0.wrapping_add(a1)", "(a0 + a1)", 1),
            "control_wrapping_sub": ("a0.wrapping_add(a1)", "a0.wrapping_sub(a1)", 1),
        },
    },
    "overflow_policy": {
        "variants": {
            "unmodified": None,
            "plus_for_wrapping_add": ("a.wrapping_add(b)", "a + b", 6),
            "control_wrapping_sub": ("a.wrapping_add(b)", "a.wrapping_sub(b)", 6),
        },
    },
    "heat_advance": {
        "variants": {
            "unmodified": None,
            "plus_for_wrapping_add": (
                "prev.wrapping_mul(p).wrapping_add(c.wrapping_mul(q)).wrapping_add(r.wrapping_mul(p)) >>",
                "(prev.wrapping_mul(p).wrapping_add(c.wrapping_mul(q)) + r.wrapping_mul(p)) >>", 1),
            "mask_dropped": (">> (s & 31u32)", ">> s", 1),
            "control_mask_30": ("(s & 31u32)", "(s & 30u32)", 1),
        },
    },
    "shift_scalar": {
        "variants": {
            "unmodified": None,
            "mask_dropped": ("x >> (s & 31u32)", "x >> s", 1),
            "control_mask_30": ("(s & 31u32)", "(s & 30u32)", 1),
        },
    },
}


def inputs_and_oracle(kernel):
    if kernel == "guarded_div":
        inputs, expected = gd_inputs()
        return inputs, expected, "committed vectors.txt (Lean model, compiled)"
    if kernel == "overflow_policy":
        cv = load("experiments/overflow-policy/check_vectors.py", "ov_check_vectors")
        inputs = ov_inputs()
        return inputs, [cv.POLICIES[n](*a) for n, a in inputs], \
            "experiments/overflow-policy/check_vectors.py POLICIES (Python, from Rust std docs)"
    if kernel == "heat_advance":
        ch = load("experiments/scalar-params/check_u32_heat.py", "ch_u32_heat")
        inputs = heat_inputs()
        return inputs, [ch.step(a[0], a[1], a[2], a[3:]) for _, a in inputs], \
            "experiments/scalar-params/check_u32_heat.py step (Python, from the formula)"
    inputs = shift_inputs()
    # NOT independent: the IR shift contract applied to the program's own amount `s & 31`.
    return inputs, [[x >> (s & 31)] for _, (x, s) in inputs], \
        "IR shift contract on s & 31 (not independent of the program)"


def summarize_model(kernel, variant, mode, inputs, base):
    outs = [model(kernel, variant, mode, n, a) for n, a in inputs]
    panics = sum(isinstance(o, str) for o in outs)
    differs = sum(o != b for o, b in zip(outs, base))
    return outs, panics, differs


def predict():
    table = []
    for kernel, spec in KERNELS.items():
        inputs, _, _ = inputs_and_oracle(kernel)
        for variant in spec["variants"]:
            for mode in ALL_MODES:
                base = [model(kernel, "unmodified", mode, n, a) for n, a in inputs]
                _, panics, differs = summarize_model(kernel, variant, mode, inputs, base)
                table.append({"kernel": kernel, "variant": variant, "mode": mode,
                              "inputs": len(inputs), "panics": panics,
                              "differs_from_unmodified": differs})
    return table


# ----------------------------------------------------------------------------------------
# Observation on rustc.
# ----------------------------------------------------------------------------------------
def kernel_source(kernel, variant):
    text = open(os.path.join(HERE, "kernels", kernel + ".rs")).read()
    rep = KERNELS[kernel]["variants"][variant]
    if rep is not None:
        old, new, count = rep
        found = text.count(old)
        if found != count:
            raise SystemExit(f"defect {kernel}/{variant}: {found} matches of {old!r}, "
                             f"expected {count}")
        text = text.replace(old, new)
    return text


def harness_source(kernel):
    harness = open(os.path.join(HERE, "harness", kernel + ".rs")).read()
    common = open(os.path.join(HERE, "harness", "common.rs")).read()
    return harness + "\n" + common


def compile_mode(work, kernel, variant, mode):
    """Build one executable; returns its path. Single file for MODES, two crates for SPLIT."""
    stem = os.path.join(work, f"{kernel}_{variant}_{mode}")
    if mode in MODES:
        src = stem + ".rs"
        open(src, "w").write(kernel_source(kernel, variant) + "\n" + harness_source(kernel))
        subprocess.run(["rustc", "--edition=2021", *MODES[mode], src, "-o", stem],
                       check=True, capture_output=True, text=True)
        return stem
    os.makedirs(stem + "_d", exist_ok=True)
    lib_src, lib = os.path.join(stem + "_d", "kernel.rs"), os.path.join(stem + "_d", "libkernel.rlib")
    open(lib_src, "w").write(kernel_source(kernel, variant))
    subprocess.run(["rustc", "--edition=2021", *SPLIT[mode], "--crate-name", "kernel", lib_src,
                    "-o", lib], check=True, capture_output=True, text=True)
    main_src = os.path.join(stem + "_d", "main.rs")
    open(main_src, "w").write("use kernel::*;\n" + harness_source(kernel))
    subprocess.run(["rustc", "--edition=2021", "-O", main_src, "--extern", f"kernel={lib}",
                    "-o", stem], check=True, capture_output=True, text=True)
    return stem


# Section 9 probe: the library built as rust_build builds it (no -O), the harness with and
# without -O. Expected outcome per harness mode, as measured by an independent review.
PROBE_EXPECTED = {
    "-O": {"add_plain": "PANIC", "shr_plain": "PANIC", "add_inline": "0", "shr_inline": "1",
           "add_generic": "0", "shr_generic": "1"},
    "none": {k: "PANIC" for k in ("add_plain", "shr_plain", "add_inline", "shr_inline",
                                  "add_generic", "shr_generic")},
}


def probe(work):
    d = os.path.join(HERE, "probe")
    lib = os.path.join(work, "libprobe.rlib")
    subprocess.run(["rustc", "--edition=2021", "--crate-type", "lib", "-Dwarnings",
                    "--crate-name", "probe", os.path.join(d, "lib.rs"), "-o", lib],
                   check=True, capture_output=True, text=True)
    observed = {}
    for mode, flags in (("-O", ["-O"]), ("none", [])):
        exe = os.path.join(work, "probe_main_" + ("O" if flags else "none"))
        subprocess.run(["rustc", "--edition=2021", "-Dwarnings", *flags,
                        os.path.join(d, "main.rs"), "--extern", f"probe={lib}", "-o", exe],
                       check=True, capture_output=True, text=True)
        out = subprocess.run([exe], check=True, capture_output=True, text=True).stdout
        observed[mode] = dict(line.split() for line in out.splitlines())
    return {"check": "probe: library without -O (rust_build flags), harness -O and without; "
            "plain, #[inline] and generic fns", "expected": PROBE_EXPECTED, "observed": observed}


def observe(out_name="results.json"):
    work = tempfile.mkdtemp(prefix="debug-release-")
    results, unexpected = [], []
    t_all = time.time()
    try:
        for kernel, spec in KERNELS.items():
            inputs, oracle, oracle_name = inputs_and_oracle(kernel)
            stdin = "".join(f"{n} {' '.join(map(str, a))}\n" for n, a in inputs)
            observed = {}
            for variant in spec["variants"]:
                for mode in ALL_MODES:
                    flags = MODES[mode] if mode in MODES else \
                        ["lib:"] + SPLIT[mode] + ["main:", "-O"]
                    t0 = time.time()
                    exe = compile_mode(work, kernel, variant, mode)
                    t1 = time.time()
                    p = subprocess.run([exe], input=stdin, capture_output=True, text=True)
                    t2 = time.time()
                    if p.returncode != 0:
                        raise SystemExit(f"{kernel}/{variant}/{mode}: exit {p.returncode}: "
                                         f"{p.stderr[-300:]}")
                    outs = []
                    for line in p.stdout.splitlines():
                        outs.append(line if line.startswith("PANIC")
                                    else [int(w) for w in line.split()])
                    assert len(outs) == len(inputs), "one output line per input"
                    observed[(variant, mode)] = outs
                    msgs = {}
                    for o in outs:
                        if isinstance(o, str):
                            msgs[o[6:]] = msgs.get(o[6:], 0) + 1
                    pred = [model(kernel, variant, mode, n, a) for n, a in inputs]
                    def same(o, m):
                        if isinstance(o, str) or isinstance(m, str):
                            kinds = {"add": "attempt to add with overflow",
                                     "shr": "attempt to shift right with overflow"}
                            return isinstance(o, str) and isinstance(m, str) and \
                                o[6:] == kinds[m[6:]]
                        return o == m
                    disagree = [i for i, (o, m) in enumerate(zip(outs, pred)) if not same(o, m)]
                    results.append({
                        "kernel": kernel, "variant": variant, "mode": mode,
                        "rustc_flags": " ".join(flags) or "(none)", "inputs": len(inputs),
                        "panics": sum(isinstance(o, str) for o in outs),
                        "panic_messages": msgs,
                        "differs_from_oracle": sum(o != w for o, w in zip(outs, oracle)),
                        "model_disagreements": len(disagree),
                        "first_model_disagreement": (None if not disagree else
                                                     [inputs[disagree[0]], outs[disagree[0]],
                                                      pred[disagree[0]]]),
                        "compile_seconds": round(t1 - t0, 3),
                        "run_seconds": round(t2 - t1, 3),
                        "oracle": oracle_name,
                    })
            for r in results:
                if r["kernel"] != kernel:
                    continue
                base = observed[("unmodified", r["mode"])]
                cur = observed[(r["variant"], r["mode"])]
                r["differs_from_unmodified_same_mode"] = sum(a != b for a, b in zip(cur, base))
            # Unmodified copy: identical outputs in all modes.
            u = [observed[("unmodified", m)] for m in ALL_MODES]
            same_all = all(x == u[0] for x in u)
            results.append({"kernel": kernel, "check": "unmodified outputs identical across "
                            "all modes", "modes": ALL_MODES, "identical": same_all})
            if not same_all:
                unexpected.append(results[-1])
            # Negative control of the oracle comparison: one expected word changed.
            planted = [list(w) for w in oracle]
            planted[len(planted) // 2][0] ^= 1
            n = sum(o != w for o, w in zip(observed[("unmodified", "release")], planted))
            results.append({"kernel": kernel, "check": "negative control: one oracle word "
                            "flipped, compared with the unmodified release outputs",
                            "mismatches": n})
            if n != 1:
                unexpected.append(results[-1])
        results.append(probe(work))
        if results[-1]["observed"] != results[-1]["expected"]:
            unexpected.append(results[-1])
    finally:
        shutil.rmtree(work, ignore_errors=True)
    # Verdicts against the pre-registration (README section 2).
    for r in results:
        if "variant" not in r:
            continue
        v, mode = r["variant"], r["mode"]
        bad = r["model_disagreements"] != 0
        if v == "unmodified":
            bad |= r["panics"] != 0 or r["differs_from_oracle"] != 0
        elif v.startswith("control_"):
            bad |= r["differs_from_unmodified_same_mode"] == 0
        else:  # a planted safety defect
            if not CHECKED[mode]:
                bad |= r["panics"] != 0 or r["differs_from_unmodified_same_mode"] != 0
            else:
                bad |= r["panics"] == 0
        if bad:
            unexpected.append(r)
    env = {
        "rustc": subprocess.run(["rustc", "-vV"], capture_output=True, text=True).stdout,
        "python": sys.version.split()[0], "host": f"{platform.machine()} {platform.system()}",
        "total_seconds": round(time.time() - t_all, 2),
    }
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    with open(os.path.join(HERE, "results", out_name), "w") as fh:
        json.dump({"environment": env, "results": results,
                   "unexpected": len(unexpected)}, fh, indent=1)
        fh.write("\n")
    for r in results:
        if "variant" in r:
            print(f"{r['kernel']:16} {r['variant']:22} {r['mode']:8} inputs={r['inputs']:5} "
                  f"panics={r['panics']:5} diff_unmod={r['differs_from_unmodified_same_mode']:5}"
                  f" diff_oracle={r['differs_from_oracle']:5} model_disagree="
                  f"{r['model_disagreements']} msgs={r['panic_messages']}")
        else:
            print(json.dumps(r))
    print(f"rustc: {env['rustc'].splitlines()[0]}; total {env['total_seconds']} s; "
          f"unexpected: {len(unexpected)}")
    return unexpected


def main():
    if sys.argv[1:] == ["predict"]:
        for r in predict():
            print(json.dumps(r))
        return 0
    if sys.argv[1:] == ["observe"]:
        return 1 if observe() else 0
    if sys.argv[1:] == ["negctl-model"]:
        # Negative control of the per-input model comparison: a WRONG model that gives release
        # overflow checks too. It must flag exactly the release rows of the five planted safety
        # defects, and nothing else.
        CHECKED["release"] = True
        bad = observe("negctl-model.json")
        rows = sorted((r["kernel"], r["variant"], r["mode"]) for r in bad if "variant" in r)
        want = sorted([("guarded_div", "plus_for_wrapping_add", "release"),
                       ("overflow_policy", "plus_for_wrapping_add", "release"),
                       ("heat_advance", "plus_for_wrapping_add", "release"),
                       ("heat_advance", "mask_dropped", "release"),
                       ("shift_scalar", "mask_dropped", "release")])
        ok = rows == want and len(bad) == len(want)
        print("negative control of the model comparison:", "as expected" if ok else "NOT as expected")
        return 0 if ok else 1
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
