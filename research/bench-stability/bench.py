#!/usr/bin/env python3
"""Builds the bench programs from the kernel copies and measures Ir (cachegrind) and wall time.

Usage: python3 -I bench.py [--rounds P] [--out FILE]
Writes build/ (ignored) and results/*.json. See README.md for the protocol.
"""
import hashlib
import json
import os
import re
import statistics
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
BUILD = os.path.join(HERE, "build")
RESULTS = os.path.join(HERE, "results")

N_CHAIN = 1 << 24
N_BUFFER = 1 << 21
B = 128
FRACTIONS = {"plant1": 0.01, "plant5": 0.05, "plant20": 0.20}
RUSTC = ["rustc", "-O", "-C", "codegen-units=1", "-C", "panic=abort", "--edition", "2021",
         "--crate-name", "bench"]
CPU = "3"

# (copy, source file, first line, last line); last None = whole file
SOURCES = {
    "xorshift32": ("kernels/xorshift32.rs", "tests/generation/expected/src/random/xorshift32.rs", None, None),
    "splitmix64": ("kernels/splitmix64.rs", "experiments/splitmix64/README.md", 41, 62),
    "prefix_xor": ("kernels/prefix_xor.rs", "experiments/prefix-xor/README.md", 24, 32),
}

KERNELS = {
    "xorshift32": dict(
        elem="u32",
        gen_chain="""
    let mut x = NonZeroU32::new((seed as u32) | 1).unwrap();
    for _ in 0..n / B {
        for _ in 0..B { x = k::xorshift32_next(x); }
        let mut v = x.get();
        PLANT
        x = unsafe { NonZeroU32::new_unchecked(v) };
    }
    x.get() as u64""",
        base_chain="""
    let mut x = (seed as u32) | 1;
    for _ in 0..n / B {
        for _ in 0..B { x ^= x << 13; x ^= x >> 17; x ^= x << 5; }
    }
    x as u64""",
        gen_buffer="""
    for (o, i) in out.iter_mut().zip(inp) { *o = k::xorshift32_step(*i); }
    0""",
        base_buffer="""
    for (o, i) in out.iter_mut().zip(inp) { let mut x = *i; x ^= x << 13; x ^= x >> 17; x ^= x << 5; *o = x; }
    0""",
    ),
    "splitmix64": dict(
        elem="u64",
        gen_chain="""
    let mut hi = (seed >> 32) as u32;
    let mut v = seed as u32;
    for _ in 0..n / B {
        for _ in 0..B { let w = k::splitmix64_next(hi, v); hi = w[2]; v = w[3]; }
        PLANT
    }
    ((hi as u64) << 32) | v as u64""",
        base_chain="""
    let mut s = seed;
    for _ in 0..n / B {
        for _ in 0..B { s = native_splitmix(s); }
    }
    s""",
        gen_buffer="""
    for (o, i) in out.iter_mut().zip(inp) {
        let w = k::splitmix64_next((*i >> 32) as u32, *i as u32);
        *o = ((w[2] as u64) << 32) | w[3] as u64;
    }
    0""",
        base_buffer="""
    for (o, i) in out.iter_mut().zip(inp) { *o = native_splitmix(*i); }
    0""",
    ),
    "prefix_xor": dict(
        elem="u64",
        gen_chain="""
    let mut q = seed;
    let mut v = 0u32;
    for _ in 0..n / B {
        for _ in 0..B {
            let [ml, c] = k::prefix_xor(q as u32, v);
            let [mh, c2] = k::prefix_xor((q >> 32) as u32, c);
            v = c2;
            q = (((mh as u64) << 32) | ml as u64).wrapping_add(G);
        }
        PLANT
    }
    q ^ v as u64""",
        base_chain="""
    let mut q = seed;
    let mut s = 0u64;
    for _ in 0..n / B {
        for _ in 0..B { let (m, c) = native_prefix(q, s); s = c; q = m.wrapping_add(G); }
    }
    q ^ s""",
        gen_buffer="""
    let mut s = 0u32;
    for (o, i) in out.iter_mut().zip(inp) {
        let [ml, c] = k::prefix_xor(*i as u32, s);
        let [mh, c2] = k::prefix_xor((*i >> 32) as u32, c);
        s = c2;
        *o = ((mh as u64) << 32) | ml as u64;
    }
    s as u64""",
        base_buffer="""
    let mut s = 0u64;
    for (o, i) in out.iter_mut().zip(inp) { let (m, c) = native_prefix(*i, s); s = c; *o = m; }
    s""",
    ),
}

TEMPLATE = r"""#![allow(unused_mut, unused_unsafe, dead_code, unused_imports)]
use core::num::NonZeroU32;
use std::hint::black_box;
use std::time::Instant;

mod k {
KERNEL_SOURCE
}

const B: usize = 128;
const N_CHAIN: usize = NCHAIN;
const N_BUFFER: usize = NBUFFER;
const G: u64 = 0x9e37_79b9_7f4a_7c15;
type T = ELEM;

/// Hand-written baseline: next() of https://prng.di.unimi.it/splitmix.c, output only.
#[inline(always)]
fn native_splitmix(s: u64) -> u64 {
    let x = s.wrapping_add(G);
    let mut z = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Hand-written baseline: prefix XOR of a u64 mask with an incoming state.
#[inline(always)]
fn native_prefix(q: u64, s: u64) -> (u64, u64) {
    let mut x = q;
    x ^= x << 1; x ^= x << 2; x ^= x << 4; x ^= x << 8; x ^= x << 16; x ^= x << 32;
    let m = if s == 0 { x } else { !x };
    (m, m >> 63)
}

#[inline(never)]
fn kernel_chain(seed: u64, n: usize) -> u64 {
CHAIN_BODY
}

#[inline(never)]
fn kernel_buffer(inp: &[T], out: &mut [T]) -> u64 {
BUFFER_BODY
}

fn fill() -> Vec<T> {
    let mut x: u32 = 2463534242;
    (0..N_BUFFER).map(|_| {
        x ^= x << 13; x ^= x >> 17; x ^= x << 5;
        let a = x as u64;
        x ^= x << 13; x ^= x >> 17; x ^= x << 5;
        ((a << 32) | x as u64) as T
    }).collect()
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (mode, shape) = (a[1].as_str(), a[2].as_str());
    let reps = if mode == "time" { 5 } else { 0 };
    let seed = 0x0123_4567_89ab_cdefu64;
    let (inp, mut out) = if shape == "buffer" { (fill(), vec![0 as T; N_BUFFER]) } else { (vec![], vec![]) };
    let mut call = |out: &mut Vec<T>| -> u64 {
        if shape == "chain" { kernel_chain(black_box(seed), black_box(N_CHAIN)) }
        else { kernel_buffer(black_box(&inp), black_box(out)) }
    };
    let mut r = call(&mut out);
    let mut ns = Vec::new();
    for _ in 0..reps {
        let t = Instant::now();
        r = black_box(call(&mut out));
        ns.push(t.elapsed().as_nanos());
    }
    let mut h = r;
    for &o in &out { h = (h.rotate_left(5) ^ (o as u64)).wrapping_mul(0x100_0000_01b3); }
    println!("checksum {h:016x}");
    for t in ns { println!("ns {t}"); }
}
"""


def sh(cmd, **kw):
    return subprocess.run(cmd, check=True, capture_output=True, text=True, **kw)


def read_copy(name):
    with open(os.path.join(HERE, SOURCES[name][0])) as f:
        return f.read()


def check_copies(mutate=False):
    """NC2: each copy equals its source range. With mutate, a one-character change must fail."""
    ok = {}
    for name, (copy, src, first, last) in SOURCES.items():
        with open(os.path.join(REPO, src)) as f:
            lines = f.read().splitlines(keepends=True)
        want = "".join(lines if first is None else lines[first - 1:last])
        got = read_copy(name)
        if mutate:
            got = got.replace("13u32", "12u32", 1) if "13u32" in got else got.replace("16u32", "15u32", 1)
        ok[name] = got == want
    return ok


def kernel_source(name, variant):
    src = read_copy(name)
    ls = src.splitlines()
    if "pub mod host;" in ls:  # drop the unused host module and its doc comment
        i = ls.index("pub mod host;")
        j = i
        while j > 0 and ls[j - 1].startswith("///"):
            j -= 1
        del ls[j:i + 1]
    src = "\n".join(ls)
    if variant == "ctrl_reorder":
        ls = src.splitlines()
        i2 = next(i for i, l in enumerate(ls) if "let cse_2 " in l)
        i7 = next(i for i, l in enumerate(ls) if "let cse_7 " in l)
        line7 = ls.pop(i7)
        ls.insert(i2, line7)
        src = "\n".join(ls)
    if variant == "mutant":
        assert "x << 13u32" in src
        src = src.replace("x << 13u32", "x << 12u32", 1)
    return src


def plant_code(variant, ks):
    if variant in FRACTIONS:
        k = ks[variant]
        body = "\\n".join(["add {0:e}, 0"] * k)
        return f'unsafe {{ core::arch::asm!("{body}", inout(reg) v, options(nomem, nostack)); }}'
    if variant == "ctrl_empty":
        return 'unsafe { core::arch::asm!("/* {0:e} */", inout(reg) v, options(nomem, nostack)); }'
    return ""


def build(name, variant, ks):
    kd = KERNELS[name]
    impl = "base" if variant == "base" else "gen"
    chain = kd[f"{impl}_chain"]
    chain = chain.replace("PLANT", plant_code(variant, ks)) if impl == "gen" else chain
    text = (TEMPLATE.replace("KERNEL_SOURCE", kernel_source(name, variant))
            .replace("CHAIN_BODY", chain).replace("BUFFER_BODY", kd[f"{impl}_buffer"])
            .replace("ELEM", kd["elem"]).replace("NCHAIN", str(N_CHAIN))
            .replace("NBUFFER", str(N_BUFFER)))
    os.makedirs(os.path.join(BUILD, "src"), exist_ok=True)
    src = os.path.join(BUILD, "src", f"{name}_{variant}.rs")
    with open(src, "w") as f:
        f.write(text)
    exe = os.path.join(BUILD, f"{name}_{variant}")
    sh(RUSTC + [src, "-o", exe])
    return exe


def sha(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def kernel_disasm(exe, fn):
    """Machine code of one function, addresses and symbol hashes removed."""
    out = sh(["objdump", "-d", "--no-show-raw-insn", "-C", exe]).stdout
    m = re.search(r"<bench::" + fn + r"[^>]*>:\n(.*?)\n\n", out, re.S)
    if not m:
        return None
    return "\n".join(re.sub(r"[0-9a-f]+ <", "<", l.split("\t", 1)[-1]).strip()
                     for l in m.group(1).splitlines())


def kernel_ir(cgfile):
    """Ir of the functions bench::kernel_* in a cachegrind output file, the other bench::
    functions seen, and the file's total (which must equal the sum over all functions)."""
    fn, per = None, {}
    total = None
    for line in open(cgfile):
        if line.startswith("fn="):
            fn = line[3:].strip()
        elif line.startswith("summary:"):
            total = int(line.split()[1])
        elif line[:1].isdigit():
            parts = line.split()
            per[fn] = per.get(fn, 0) + int(parts[1])
    assert total == sum(per.values()), (total, sum(per.values()))
    k = sum(v for f, v in per.items() if f.startswith("bench::kernel_"))
    others = sorted(f for f in per if f.startswith("bench::") and not f.startswith("bench::kernel_"))
    return k, total, others


def run_ir(exe, shape, env=None, prefix=()):
    """(kernel Ir, whole-process Ir, checksum) of one run under cachegrind."""
    out = os.path.join(BUILD, "cg.out")
    cmd = list(prefix) + ["valgrind", "--tool=cachegrind", "--cache-sim=no",
                          f"--cachegrind-out-file={out}", exe, "once", shape]
    p = subprocess.run(cmd, capture_output=True, text=True, env=env, check=True)
    cs = re.search(r"checksum (\w+)", p.stdout).group(1)
    k, total, others = kernel_ir(out)
    assert all(o.startswith(("bench::main", "bench::fill")) for o in others), others  # kernels inlined
    os.remove(out)
    return k, total, cs


def run_wall(exe, shape):
    p = sh(["taskset", "-c", CPU, exe, "time", shape])
    ns = [int(l.split()[1]) for l in p.stdout.splitlines() if l.startswith("ns ")]
    return statistics.median(ns), re.search(r"checksum (\w+)", p.stdout).group(1)


def main():
    rounds = 15
    if "--rounds" in sys.argv:
        rounds = int(sys.argv[sys.argv.index("--rounds") + 1])
    out_name = sys.argv[sys.argv.index("--out") + 1] if "--out" in sys.argv else "raw.json"
    os.makedirs(RESULTS, exist_ok=True)
    meta = {
        "rustc": sh(["rustc", "--version"]).stdout.strip(),
        "valgrind": sh(["valgrind", "--version"]).stdout.strip(),
        "cpu": next(l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")),
        "nproc": os.cpu_count(),
        "kernel": os.uname().release,
        "aslr": open("/proc/sys/kernel/randomize_va_space").read().strip(),
        "repo_head": sh(["git", "-C", REPO, "rev-parse", "HEAD"]).stdout.strip(),
        "N_chain": N_CHAIN, "N_buffer": N_BUFFER, "B": B, "rounds": rounds,
    }

    checks = {"copies": check_copies(), "copies_mutated": check_copies(mutate=True)}
    assert all(checks["copies"].values()), checks
    assert not any(checks["copies_mutated"].values()), checks
    print("NC2 copies ok; mutated copies rejected", flush=True)

    # Stage 1: gen, gencopy, base, ctrl variants; Ir of gen chain fixes K_f.
    exes = {}
    for name in KERNELS:
        for v in ["gen", "gencopy", "base", "ctrl_empty"] + (["ctrl_reorder"] if name == "splitmix64" else []) \
                + (["mutant"] if name == "xorshift32" else []):
            exes[(name, v)] = build(name, v, {})
    ks = {}
    for name in KERNELS:
        ir = run_ir(exes[(name, "gen")], "chain")[0]
        i_block = ir / (N_CHAIN // B)
        ks[name] = {"I_block": i_block, **{v: round(f * i_block) for v, f in FRACTIONS.items()}}
        for v in FRACTIONS:
            exes[(name, v)] = build(name, v, ks[name])
    print("K:", ks, flush=True)

    shas = {f"{n}/{v}": sha(e) for (n, v), e in exes.items()}
    disasm = {}
    for (n, v), e in exes.items():
        disasm[(n, v)] = {fn: kernel_disasm(e, fn) for fn in ("kernel_chain", "kernel_buffer")}

    # Ir: 3 repetitions per binary and shape.
    ir = {}
    for (n, v), e in exes.items():
        shapes = ["chain"] + (["buffer"] if v in ("gen", "gencopy", "base", "mutant") else [])
        for s in shapes:
            ir[f"{n}/{v}/{s}"] = [run_ir(e, s) for _ in range(3)]
        print("ir", n, v, flush=True)

    # Environment (H1c).
    # 1 MiB in 16 variables: Linux limits one string of the environment to 128 KiB.
    big = dict(os.environ, **{f"PAD{i}": "x" * (1 << 16) for i in range(16)})
    envr = {}
    for n in KERNELS:
        e = exes[(n, "gen")]
        for label, env, prefix in [("default", None, ()), ("env_i", None, ()), ("env_1MiB", big, ()),
                                   ("aslr_off", None, ("setarch", "-R"))]:
            if label == "env_i":
                prefix = ("env", "-i")
            k, total, _ = run_ir(e, "chain", env=env, prefix=prefix)
            envr[f"{n}/{label}"] = {"kernel_ir": k, "process_ir": total}
    print("env done", flush=True)

    # Wall: interleaved rounds per (kernel, shape) group.
    wall = {}
    for n in KERNELS:
        for s in ("chain", "buffer"):
            vs = ["gen", "gencopy", "base"]
            if s == "chain":
                vs += list(FRACTIONS) + ["ctrl_empty"] + (["ctrl_reorder"] if n == "splitmix64" else [])
            for r in range(rounds):
                order = vs[r % len(vs):] + vs[:r % len(vs)]
                for v in order:
                    wall.setdefault(f"{n}/{v}/{s}", []).append(run_wall(exes[(n, v)], s))
            print("wall", n, s, flush=True)

    raw = {"meta": meta, "checks": checks, "K": ks, "sha256": shas,
           "disasm_equal_to_gen": {f"{n}/{v}": {fn: disasm[(n, v)][fn] == disasm[(n, "gen")][fn]
                                                for fn in ("kernel_chain", "kernel_buffer")}
                                   for (n, v) in exes},
           "ir": ir, "env": envr, "wall": wall}
    with open(os.path.join(RESULTS, out_name), "w") as f:
        json.dump(raw, f, indent=1, sort_keys=True)
    print("wrote results/" + out_name)


if __name__ == "__main__":
    main()
