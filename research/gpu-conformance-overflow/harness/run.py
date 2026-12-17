#!/usr/bin/env python3
"""Release (R) versus release with overflow checks (R+OC) on a subset of gpu-conformance.

Usage:
  run.py setup   SCRATCH            mirror tree + emitted files (from SCRATCH/emitted/)
  run.py build   SCRATCH CONF NAME  build every program of variant NAME in configuration CONF
  run.py observe SCRATCH OUT.json   build and run every variant in R and R+OC (sections 4.1, 4.2)
  run.py cost    SCRATCH OUT.json   cold builds, interleaved rebuilds and runs (section 4.3)

SCRATCH is outside the repository. Nothing under tests/ or experiments/ is written.
"""
import json
import os
import shutil
import statistics
import subprocess
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
ICD = "/usr/share/vulkan/icd.d/lvp_icd.json"
ALL_CONFS = {
    "R": {},
    "R+OC": {"CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS": "true"},
    "D": {},  # the dev profile: no --release (optional configuration)
}
# The configurations that observe and cost run: R and R+OC unless CONFS (e.g. "D") is set.
CONFS = {c: ALL_CONFS[c] for c in os.environ.get("CONFS", "R,R+OC").split(",")}
# program -> (feature, bin, emitted file relative to the mirror root, args relative to SCRATCH)
PROGRAMS = {
    "overflow_policy": ("overflow-policy", "overflow_policy",
                        "experiments/overflow-policy/out/overflow_policy.rs",
                        ["emitted/overflow_policy.wesl", "emitted/overflow_policy_vectors.txt"]),
    "scalar_params_u32": ("scalar-params-u32", "scalar_params_u32",
                          "experiments/scalar-params/out/u32/scalar_params_u32.rs",
                          ["emitted/scalar_params_u32.wesl", "emitted/scalar_params_u32_vectors.txt"]),
    "gpu-conformance": (None, "gpu-conformance", None, []),
}
# variant -> {program: (old, new)}; exactly one occurrence of old is replaced.
# The sites are filled in from the emitted text (see README section 5).
VARIANTS = {
    "unmodified": {},
    "plus": {
        "overflow_policy": ("a.wrapping_add(b)", "(a + b)", "u32_wrapping_add"),
        "scalar_params_u32": None,  # set by SITE_U32 below
    },
    "mask": {"scalar_params_u32": ("(s & 31u32)", "s", None)},
    "control": {
        "overflow_policy": ("a.wrapping_add(b)", "a.wrapping_sub(b)", "u32_wrapping_add"),
        "scalar_params_u32": None,
    },
}
SITE_U32 = json.loads(os.environ.get("SITE_U32", "null"))  # [old, new_plus, new_control]
if SITE_U32:
    VARIANTS["plus"]["scalar_params_u32"] = (SITE_U32[0], SITE_U32[1], None)
    VARIANTS["control"]["scalar_params_u32"] = (SITE_U32[0], SITE_U32[2], None)


def env(conf, scratch):
    e = dict(os.environ)
    e.update(ALL_CONFS[conf])
    e["CARGO_TARGET_DIR"] = str(scratch / ("target-" + conf.replace("+", "")))
    e["CARGO_BUILD_JOBS"] = "3"
    e["VK_DRIVER_FILES"] = ICD
    e["VK_ICD_FILENAMES"] = ICD
    return e


def setup(scratch):
    m = scratch / "mirror"
    if m.exists():
        shutil.rmtree(m)
    gc = m / "tests/gpu-conformance"
    gc.mkdir(parents=True)
    src = REPO / "tests/gpu-conformance"
    for name in ["Cargo.toml", "Cargo.lock", "src", "shaders"]:
        s = src / name
        (shutil.copytree if s.is_dir() else shutil.copy2)(s, gc / name)
    (m / "tests/generation").symlink_to(REPO / "tests/generation")
    (m / "scripts").symlink_to(REPO / "scripts")


def body_of(text, fn):
    """The span of the function fn (from `fn NAME(` to the next `\\n}`)."""
    i = text.index(f"fn {fn}(")
    return i, text.index("\n}", i)


def plant(program, variant, scratch):
    """Writes the emitted file of program for variant into the mirror; returns the change."""
    feature, binname, rel, _ = PROGRAMS[program]
    if rel is None:
        return None
    text = (scratch / "emitted" / Path(rel).name).read_text()
    change = VARIANTS[variant].get(program)
    if change:
        old, new, fn = change
        lo, hi = body_of(text, fn) if fn else (0, len(text))
        part = text[lo:hi]
        if part.count(old) != 1:
            raise SystemExit(f"{program}/{variant}: {part.count(old)} matches of {old!r}, expected 1")
        text = text[:lo] + part.replace(old, new) + text[hi:]
    dst = scratch / "mirror" / rel
    dst.parent.mkdir(parents=True, exist_ok=True)
    if not dst.exists() or dst.read_text() != text:
        dst.write_text(text)
    return change


def build(program, conf, scratch):
    feature, binname, _, _ = PROGRAMS[program]
    cmd = ["cargo", "+1.97.1", "build", "--locked", "--bin", binname]
    if conf != "D":
        cmd.insert(3, "--release")
    if feature:
        cmd += ["--features", feature]
    t = time.monotonic()
    p = subprocess.run(cmd, cwd=scratch / "mirror/tests/gpu-conformance", env=env(conf, scratch),
                       capture_output=True, text=True)
    dt = time.monotonic() - t
    if p.returncode != 0:
        raise SystemExit(f"build failed {program} {conf}:\n{p.stderr[-3000:]}")
    return dt, outdir(conf, scratch) / binname


def outdir(conf, scratch):
    return Path(env(conf, scratch)["CARGO_TARGET_DIR"]) / ("debug" if conf == "D" else "release")


def run(program, binpath, scratch, conf):
    args = [str(scratch / a) for a in PROGRAMS[program][3]]
    t = time.monotonic()
    p = subprocess.run([str(binpath)] + args, env=env(conf, scratch), capture_output=True, text=True)
    dt = time.monotonic() - t
    return p.returncode, p.stdout, p.stderr, dt


def summary_lines(stdout):
    keep = []
    for line in stdout.splitlines():
        if line.startswith(("adapter", "wgpu", "ICD")):
            continue
        keep.append(line)
    return keep


def observe(scratch, out):
    res = []
    for variant in VARIANTS:
        for program in PROGRAMS:
            if variant != "unmodified" and not VARIANTS[variant].get(program):
                continue
            for conf in CONFS:
                change = plant(program, variant, scratch)
                _, b = build(program, conf, scratch)
                code, so, se, dt = run(program, b, scratch, conf)
                panic = [l for l in se.splitlines() if "panicked" in l or l.startswith("attempt")]
                res.append({"program": program, "variant": variant, "conf": conf,
                            "change": change, "exit": code, "stdout": summary_lines(so),
                            "panic": panic, "stderr_tail": se.splitlines()[-6:],
                            "seconds": round(dt, 2)})
                print(program, variant, conf, "exit", code, panic[:2], flush=True)
            plant(program, "unmodified", scratch)
    Path(out).write_text(json.dumps(res, indent=1) + "\n")


def stats(xs):
    return {"n": len(xs), "min": round(min(xs), 2), "median": round(statistics.median(xs), 2),
            "max": round(max(xs), 2), "all": [round(x, 2) for x in xs]}


def cost(scratch, out, reps=5):
    res = {"cold_build": {}, "rebuild": {}, "run": {}, "size": {}}
    for program in PROGRAMS:
        plant(program, "unmodified", scratch)
    # Cold builds: every program of one configuration into an empty target dir, R first.
    for conf in CONFS:
        td = Path(env(conf, scratch)["CARGO_TARGET_DIR"])
        if td.exists():
            shutil.rmtree(td)
        for program in PROGRAMS:
            dt, b = build(program, conf, scratch)
            res["cold_build"][f"{program} {conf}"] = round(dt, 1)
            print("cold", program, conf, round(dt, 1), flush=True)
    for program in PROGRAMS:
        srcfile = scratch / "mirror/tests/gpu-conformance" / (
            "src/main.rs" if program == "gpu-conformance" else f"src/bin/{PROGRAMS[program][1]}.rs")
        rb = {c: [] for c in CONFS}
        rn = {c: [] for c in CONFS}
        for _ in range(reps):
            for conf in CONFS:
                os.utime(srcfile)
                dt, b = build(program, conf, scratch)
                rb[conf].append(dt)
                code, so, se, rt = run(program, b, scratch, conf)
                if code != 0:
                    raise SystemExit(f"{program} {conf} exit {code}")
                rn[conf].append(rt)
        for conf in CONFS:
            res["rebuild"][f"{program} {conf}"] = stats(rb[conf])
            res["run"][f"{program} {conf}"] = stats(rn[conf])
            b = outdir(conf, scratch) / PROGRAMS[program][1]
            stripped = scratch / "stripped"
            subprocess.run(["strip", "-o", str(stripped), str(b)], check=True)
            res["size"][f"{program} {conf}"] = {"bytes": b.stat().st_size,
                                                "stripped": stripped.stat().st_size}
        print(program, json.dumps({k: v for k, v in res.items() if k != "cold_build"}), flush=True)
    Path(out).write_text(json.dumps(res, indent=1) + "\n")


if __name__ == "__main__":
    cmd, scratch = sys.argv[1], Path(sys.argv[2]).resolve()
    if cmd == "setup":
        setup(scratch)
    elif cmd == "observe":
        observe(scratch, sys.argv[3])
    elif cmd == "cost":
        cost(scratch, sys.argv[3])
    else:
        raise SystemExit(__doc__)
