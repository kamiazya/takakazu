#!/usr/bin/env python3
"""Round two (README section 10): the main run and the negative controls of 11 programs, R and R+OC.

Usage:
  round2.py observe MIRROR BINS MUTANTS OUT.json
  round2.py time    MIRROR BINS OUT.json [PROGRAM...]

MIRROR is the mirror tree (README section 10.2); the programs run with the working directory
MIRROR/tests/gpu-conformance, as the run scripts run them, and with the arguments the scripts
pass. BINS/R/<bin> and BINS/R+OC/<bin> are the binaries the two configurations built (copied out
of the mirror's target/release after each configuration's script run). MUTANTS is a copy of the
out/ directory that the R script runs left in the mirror: the changed WGSL/WESL files of the
controls, made by the scripts' own sed and python commands. A control's verdict is the script's
condition, restated here per script (VERDICT).

observe: per configuration, one main run per program and one run per control: exit status,
stdout lines, panic lines of stderr, and the script's verdict.
time: wall time of the main run, interleaved R, R+OC; 5 repetitions, or 3 when the first R run
takes longer than 60 s; every repetition's lines must equal the first's.
"""
import json
import re
import statistics
import subprocess
import sys
import time
from pathlib import Path

CONFS = ["R", "R+OC"]
ICD = "/usr/share/vulkan/icd.d/lvp_icd.json"
E = "../../experiments"
SU = f"{E}/storage-lowering/out/uniform"

# program -> (binary, main args, [(control, args)]); "M/" is the MUTANTS directory.
PROGRAMS = {
    "conversions": ("conversions",
                    [f"{E}/conversions/prototype/conversions.wgsl", f"{E}/conversions/out/vectors.txt"],
                    [(n, [f"M/{n}.wgsl", f"{E}/conversions/out/vectors.txt", "4096"])
                     for n in ["conversions_zero_extend", "conversions_or1"]]),
    "exp": ("exp", [f"{E}/exp-f32/out/exp_f32.wesl", f"{E}/exp-f32/out/vectors.txt"],
            [("exp_mutant", ["M/exp_mutant.wesl", f"{E}/exp-f32/out/vectors.txt", "1048576"])]),
    "fixed_point": ("fixed_point",
                    [f"{E}/fixed-point/out/fixed_point.wesl", f"{E}/fixed-point/out/vectors.txt"],
                    [(n, [f"M/{n}.wesl", f"{E}/fixed-point/out/vectors.txt", "65536"])
                     for n in ["fixed_point_shift12", "fixed_point_noparity"]]),
    "posterize": ("posterize",
                  [f"{E}/posterize-f32/out/posterize_f32.wesl", f"{E}/posterize-f32/out/vectors.txt"],
                  [("posterize_mutant", ["M/posterize_mutant.wesl", f"{E}/posterize-f32/out/vectors.txt"])]),
    "prefix_xor": ("prefix_xor",
                   [f"{E}/prefix-xor/out/prefix_xor.wesl", f"{E}/prefix-xor/out/vectors.txt"],
                   [(n, [f"M/{n}.wesl", f"{E}/prefix-xor/out/vectors.txt", "4096"])
                    for n in ["prefix_xor_shift", "prefix_xor_carry"]]),
    "scalar_params": ("scalar_params",
                      [f"{E}/scalar-params/out/scalar_params.wesl", f"{E}/scalar-params/out/vectors.txt"],
                      [(f"scalar-params-{n}", [f"{E}/scalar-params/out/mutants/{n}/scalar_params.wesl",
                                               f"{E}/scalar-params/out/vectors.txt"])
                       for n in ["swap", "as_element"]]),
    "splitmix64": ("splitmix64",
                   [f"{E}/splitmix64/out/splitmix64.wesl", f"{E}/splitmix64/out/vectors.txt"],
                   [(n, [f"M/{n}.wesl", f"{E}/splitmix64/out/vectors.txt", "4096"])
                    for n in ["splitmix64_carry", "splitmix64_const"]]),
    "storage": ("storage", [f"{E}/storage-lowering/out/default", f"{E}/storage-lowering/out/n64"],
                [("storage-mutant", ["M/storage-mutant/default", f"{E}/storage-lowering/out/n64", "64", "1"])]),
    "storage_uniform": ("storage_uniform",
                        [f"{SU}/wave_kernel.wgsl", f"{SU}/gather_kernel.wgsl", f"{SU}/wave_vectors.txt",
                         f"{SU}/gather_vectors.txt"],
                        [(m, [f"{SU}/mutant_{m}.wgsl", f"{SU}/gather_kernel.wgsl", f"{SU}/wave_vectors.txt",
                              f"{SU}/gather_vectors.txt"]) for m in ["swap-fields", "same-field", "as-element"]]
                        + [("gather-swap-fields", [f"{SU}/wave_kernel.wgsl", "M/gather-swap-fields.wgsl",
                                                   f"{SU}/wave_vectors.txt", f"{SU}/gather_vectors.txt"])]),
    "two_sum": ("two_sum", [f"{E}/two-sum/out/two_sum.wesl", f"{E}/two-sum/out/vectors.txt"],
                [("two_sum_dekker_mutant", ["M/two_sum_dekker_mutant.wesl", f"{E}/two-sum/out/vectors.txt", "65536"])]),
    "wave": ("wave", [f"{E}/wave-grid/out/default/wave_grid.wesl", f"{E}/wave-grid/out/default/vectors.txt"],
             [(n, [f"M/{n}.wesl", f"{E}/wave-grid/out/default/vectors.txt", "4096"])
              for n in ["wave_coef_mutant", "wave_index_mutant"]]),
}


def has(pattern, lines):
    return any(re.search(pattern, l) for l in lines)


def uniform_ok(what, lines):
    rows = [m for m in (re.match(r"^uniform (wave [a-z_]+|gather): [0-9]+ vectors, ([0-9]+) compared, [0-9]+ "
                                 r"mismatched, ([0-9]+) compared differ", l) for l in lines)
            if m and m.group(1).startswith(what)]
    compared = [m for m in rows if int(m.group(2)) > 0]
    need = 3 if what == "wave" else 1
    return len(compared) == need and all(int(m.group(3)) > 0 for m in compared)


def scalar_params_ok(lines):
    rows = [l for l in lines if l.startswith("wave_step ") and " 0 compared," not in l]
    return not any(" 0 mismatched values" in l for l in rows)


# The script's condition for a control (code: exit status, lines: stdout lines).
VERDICT = {
    "conversions": lambda c, l: c == 1
    and has(r"^conversions vectors\.[a-z0-9_]+: [0-9]+ inputs, [1-9][0-9]* mismatched", l)
    and has(r"^conversions random\.[a-z0-9_]+: [0-9]+ inputs, [1-9][0-9]* mismatched", l),
    "exp": lambda c, l: c == 1,
    "fixed_point": lambda c, l: c == 1 and not has(r"^fixed_point [a-z]+: [0-9]+ inputs, 0 mismatched words", l),
    "posterize": lambda c, l: c == 1,
    "prefix_xor": lambda c, l: c == 1 and not has(r"^prefix_xor [a-z]+: [0-9]+ inputs, 0 mismatched words", l)
    and not has(r" [1-9][0-9]* native mismatched words", l),
    "scalar_params": lambda c, l: c == 1 and scalar_params_ok(l),
    "splitmix64": lambda c, l: c == 1 and not has(r"^splitmix64 [a-z]+: [0-9]+ states, 0 mismatched words", l)
    and not has(r" [1-9][0-9]* native mismatched words", l),
    "storage": lambda c, l: c == 1 and not has(r"^storage n8 (vectors|unit): .* 0 kernel mismatched", l),
    "two_sum": lambda c, l: c == 1 and not has(r"dekker_two_prod_err 0 of", l),
    "wave": lambda c, l: c == 1 and not has(r"^wave_step .* 0 mismatched values", l),
}
UNIFORM_WHAT = {"swap-fields": "wave", "same-field": "wave", "as-element": "wave", "gather-swap-fields": "gather"}


def verdict(program, control, code, lines):
    if program == "storage_uniform":
        return code == 1 and uniform_ok(UNIFORM_WHAT[control], lines)
    return VERDICT[program](code, lines)


def main_ok(program, code):
    return code in (0, 1) if program == "two_sum" else code == 0


def compared(lines):
    """Lines compared between configurations: no adapter/driver lines, no measured times."""
    out = []
    for l in lines:
        if l.startswith(("adapter", "wgpu", "ICD")):
            continue
        out.append(re.sub(r"per-cell [0-9.]+ ms per step, loop [0-9.]+ ms per step",
                          "per-cell T ms per step, loop T ms per step", l))
    return out


def run(mirror, bins, mutants, conf, binname, args):
    cwd = mirror / "tests/gpu-conformance"
    args = [str(mutants / a[2:]) if a.startswith("M/") else a for a in args]
    env = {"PATH": "/usr/bin:/bin", "HOME": "/root", "VK_DRIVER_FILES": ICD, "VK_ICD_FILENAMES": ICD}
    t = time.monotonic()
    p = subprocess.run([str(bins / conf / binname)] + args, cwd=cwd, env=env, capture_output=True, text=True)
    dt = time.monotonic() - t
    err = p.stderr.splitlines()
    panic = [l for l in err if "panicked" in l or l.startswith("attempt to")]
    return {"exit": p.returncode, "stdout": compared(p.stdout.splitlines()), "panic": panic,
            "stderr_tail": err[-6:], "seconds": round(dt, 2)}


def observe(mirror, bins, mutants, out):
    res = []
    for program, (binname, margs, controls) in PROGRAMS.items():
        for conf in CONFS:
            r = run(mirror, bins, mutants, conf, binname, margs)
            r.update(program=program, run="main", conf=conf, ok=main_ok(program, r["exit"]))
            res.append(r)
            print(program, "main", conf, r["exit"], r["panic"][:1], r["seconds"], flush=True)
            for name, cargs in controls:
                r = run(mirror, bins, mutants, conf, binname, cargs)
                r.update(program=program, run=name, conf=conf, ok=verdict(program, name, r["exit"], r["stdout"]))
                res.append(r)
                print(program, name, conf, r["exit"], r["ok"], r["panic"][:1], flush=True)
    Path(out).write_text(json.dumps(res, indent=1) + "\n")


def stats(xs):
    return {"n": len(xs), "min": round(min(xs), 2), "median": round(statistics.median(xs), 2),
            "max": round(max(xs), 2), "all": [round(x, 2) for x in xs]}


def timing(mirror, bins, out, programs):
    path = Path(out)
    res = json.loads(path.read_text()) if path.exists() else {}
    for program in programs:
        binname, margs, _ = PROGRAMS[program]
        times = {c: [] for c in CONFS}
        first = {}
        reps, i = 5, 0
        same = True
        while i < reps:
            for conf in CONFS:
                r = run(mirror, bins, Path("/nonexistent"), conf, binname, margs)
                times[conf].append(r["seconds"])
                first.setdefault(conf, r["stdout"])
                same = same and r["stdout"] == first[conf] and main_ok(program, r["exit"])
            if i == 0 and times["R"][0] > 60:
                reps = 3
            i += 1
            print(program, i, {c: times[c][-1] for c in CONFS}, flush=True)
        res[program] = {c: stats(times[c]) for c in CONFS}
        res[program]["repetitions_identical"] = same
        res[program]["R_equals_ROC"] = first["R"] == first["R+OC"]
        path.write_text(json.dumps(res, indent=1) + "\n")


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "observe":
        observe(Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4]), sys.argv[5])
    elif cmd == "time":
        timing(Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[4], sys.argv[5:] or list(PROGRAMS))
    else:
        raise SystemExit(__doc__)
