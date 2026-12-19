#!/usr/bin/env python3
"""Evaluates results/raw.json against the pre-registered hypotheses (README.md).
Usage: analyze.py [raw.json | raw_rep.json]; writes results/summary<suffix>.json and tables<suffix>.md."""
import json
import os
import statistics as st

HERE = os.path.dirname(os.path.abspath(__file__))
import sys
NAME = sys.argv[1] if len(sys.argv) > 1 else "raw.json"
SUFFIX = NAME[len("raw"):-len(".json")]
R = json.load(open(os.path.join(HERE, "results", NAME)))
KERNELS = ["xorshift32", "splitmix64", "prefix_xor"]
PLANTS = {"plant1": 0.01, "plant5": 0.05, "plant20": 0.20}
nblocks = R["meta"]["N_chain"] // R["meta"]["B"]
out, md = {}, []


def ir(key):
    return [x[0] for x in R["ir"][key]]


def wall(key):
    return [x[0] for x in R["wall"][key]]


def med(xs):
    return st.median(xs)


# H1a: Ir A/A.
band, h1a = {}, True
rows = []
for key, reps in R["ir"].items():
    ks = [x[0] for x in reps]
    if max(ks) != min(ks):
        h1a = False
    rows.append((key, max(ks) - min(ks)))
for k in KERNELS:
    diffs = [d for key, d in rows if key.startswith(k + "/")]
    gg = [abs(ir(f"{k}/gen/{s}")[0] - ir(f"{k}/gencopy/{s}")[0]) for s in ("chain", "buffer")]
    if any(gg):
        h1a = False
    band[k] = max(diffs + gg)
out["H1a"] = {"holds": h1a, "ir_band": band,
              "max_rep_spread": max(d for _, d in rows), "n_binaries_x_shapes": len(rows)}

# H1b: wall spread per binary.
spreads = {key: (max(v) - min(v)) / med(v) for key, v in ((k, wall(k)) for k in R["wall"])}
n_over = sum(1 for s in spreads.values() if s > 0.01)
out["H1b"] = {"holds": n_over >= len(spreads) / 2, "over_1pct": n_over, "of": len(spreads),
              "spread_min": min(spreads.values()), "spread_median": med(list(spreads.values())),
              "spread_max": max(spreads.values())}

# H1c: environment.
h1c = {}
for k in KERNELS:
    ki = {lab: R["env"][f"{k}/{lab}"]["kernel_ir"] for lab in ("default", "env_i", "env_1MiB", "aslr_off")}
    pi = {lab: R["env"][f"{k}/{lab}"]["process_ir"] for lab in ki}
    h1c[k] = {"kernel_ir_equal": len(set(ki.values())) == 1, "kernel_ir": ki, "process_ir": pi}
out["H1c"] = {"holds": all(v["kernel_ir_equal"] for v in h1c.values()), "per_kernel": h1c}


# Wall noise band T per (kernel, shape).
def ratio(a, b):
    return med(a) / med(b)


T = {}
for k in KERNELS:
    for s in ("chain", "buffer"):
        g, c = wall(f"{k}/gen/{s}"), wall(f"{k}/gencopy/{s}")
        T[f"{k}/{s}"] = max(abs(ratio(g, c) - 1), abs(ratio(g[0::2], g[1::2]) - 1),
                            abs(ratio(c[0::2], c[1::2]) - 1))
out["T_wall"] = T

# H2: plants.
h2 = {}
for k in KERNELS:
    g_ir = ir(f"{k}/gen/chain")[0]
    g_w = wall(f"{k}/gen/chain")
    for v, f in PLANTS.items():
        d = ir(f"{k}/{v}/chain")[0] - g_ir
        expect = R["K"][k][v] * nblocks
        wr = ratio(wall(f"{k}/{v}/chain"), g_w) - 1
        h2[f"{k}/{v}"] = {"K": R["K"][k][v], "dIr": d, "expected_dIr": expect,
                          "dIr_rel": d / g_ir, "ir_detected": d > band[k],
                          "ir_size_ok": abs(d - expect) <= 0.1 * expect,
                          "wall_rel": wr, "T": T[f"{k}/chain"], "wall_detected": wr > T[f"{k}/chain"]}
out["H2"] = h2
out["H2a_holds"] = all(x["ir_detected"] and x["ir_size_ok"] for x in h2.values())
out["H2b_holds"] = (all(h2[f"{k}/plant20"]["wall_detected"] for k in KERNELS)
                    and not all(h2[f"{k}/plant1"]["wall_detected"] for k in KERNELS))

# NC1: controls.
nc1 = {}
for k in KERNELS:
    for v in ("ctrl_empty", "ctrl_reorder"):
        key = f"{k}/{v}/chain"
        if key not in R["ir"]:
            continue
        d = ir(key)[0] - ir(f"{k}/gen/chain")[0]
        wr = ratio(wall(key), wall(f"{k}/gen/chain")) - 1
        nc1[f"{k}/{v}"] = {"code_equal_to_gen": R["disasm_equal_to_gen"][f"{k}/{v}"]["kernel_chain"],
                           "binary_equal_to_gen": R["sha256"][f"{k}/{v}"] == R["sha256"][f"{k}/gen"],
                           "dIr": d, "ir_detected": abs(d) > band[k],
                           "wall_rel": wr, "wall_detected": wr > T[f"{k}/chain"]}
out["NC1"] = nc1

# NC3: checksums.
nc3 = {}
for k in KERNELS:
    for s in ("chain", "buffer"):
        cs = {}
        for src in ("ir", "wall"):
            for key, reps in R[src].items():
                kk, v, ss = key.split("/")
                if kk == k and ss == s and v != "mutant":
                    cs.setdefault(reps[0][-1], set()).add(v)
                    for x in reps:
                        cs.setdefault(x[-1], set()).add(v)
        nc3[f"{k}/{s}"] = {"distinct_checksums": len(cs)}
mut = {s: R["ir"][f"xorshift32/mutant/{s}"][0][-1] != R["ir"][f"xorshift32/gen/{s}"][0][-1]
       for s in ("chain", "buffer")}
out["NC3"] = {"per_group": nc3, "mutant_differs": mut,
              "holds": all(v["distinct_checksums"] == 1 for v in nc3.values()) and all(mut.values())}
out["NC2"] = R["checks"]

# gen / base ratios.
gb = {}
for k in KERNELS:
    for s in ("chain", "buffer"):
        gb[f"{k}/{s}"] = {"ir_gen": ir(f"{k}/gen/{s}")[0], "ir_base": ir(f"{k}/base/{s}")[0],
                          "ir_ratio": ir(f"{k}/gen/{s}")[0] / ir(f"{k}/base/{s}")[0],
                          "wall_gen_ms": med(wall(f"{k}/gen/{s}")) / 1e6,
                          "wall_base_ms": med(wall(f"{k}/base/{s}")) / 1e6,
                          "wall_ratio": ratio(wall(f"{k}/gen/{s}"), wall(f"{k}/base/{s}")),
                          "wall_ratio_range": [min(wall(f"{k}/gen/{s}")) / max(wall(f"{k}/base/{s}")),
                                               max(wall(f"{k}/gen/{s}")) / min(wall(f"{k}/base/{s}"))],
                          "code_gen_equals_base": R["disasm_equal_to_gen"][f"{k}/base"][f"kernel_{s}"],
                          "spread_gen": spreads[f"{k}/gen/{s}"], "spread_base": spreads[f"{k}/base/{s}"]}
out["gen_vs_base"] = gb
out["gencopy_binary_identical"] = {k: R["sha256"][f"{k}/gen"] == R["sha256"][f"{k}/gencopy"] for k in KERNELS}
out["wall_spreads"] = spreads

json.dump(out, open(os.path.join(HERE, "results", f"summary{SUFFIX}.json"), "w"), indent=1, sort_keys=True)

# Tables.
p = lambda x: f"{100 * x:+.2f}%"
md.append("| kernel / shape | Ir gen | Ir base | Ir gen/base | wall gen (ms) | wall base (ms) | wall gen/base | wall ratio range | T (wall A/A band) |")
md.append("|---|---|---|---|---|---|---|---|---|")
for key, v in gb.items():
    md.append(f"| {key} | {v['ir_gen']:,} | {v['ir_base']:,} | {v['ir_ratio']:.3f} | {v['wall_gen_ms']:.2f} | "
              f"{v['wall_base_ms']:.2f} | {v['wall_ratio']:.3f} | {v['wall_ratio_range'][0]:.2f}-{v['wall_ratio_range'][1]:.2f} | {100 * T[key]:.2f}% |")
md.append("")
md.append("| kernel / plant | K per block | ΔIr observed | ΔIr expected | ΔIr / Ir(gen) | Ir detects | wall Δ | wall band T | wall detects |")
md.append("|---|---|---|---|---|---|---|---|---|")
for key, v in h2.items():
    md.append(f"| {key} | {v['K']} | {v['dIr']:,} | {v['expected_dIr']:,} | {p(v['dIr_rel'])} | {v['ir_detected']} | "
              f"{p(v['wall_rel'])} | {100 * v['T']:.2f}% | {v['wall_detected']} |")
md.append("")
md.append("| control | machine code = gen | ΔIr | Ir detects | wall Δ | wall detects |")
md.append("|---|---|---|---|---|---|")
for key, v in nc1.items():
    md.append(f"| {key} | {v['code_equal_to_gen']} | {v['dIr']:,} | {v['ir_detected']} | {p(v['wall_rel'])} | {v['wall_detected']} |")
md.append("")
md.append("| kernel | kernel Ir: default / env -i / 1 MiB env / ASLR off | process Ir: default / env -i / 1 MiB env / ASLR off |")
md.append("|---|---|---|")
for k, v in h1c.items():
    md.append(f"| {k} | {' / '.join(f'{x:,}' for x in v['kernel_ir'].values())} | "
              f"{' / '.join(f'{x:,}' for x in v['process_ir'].values())} |")
md.append("")
md.append("| binary / shape | wall spread (max-min)/median over 15 processes |")
md.append("|---|---|")
for key, s in sorted(spreads.items()):
    md.append(f"| {key} | {100 * s:.2f}% |")
open(os.path.join(HERE, "results", f"tables{SUFFIX}.md"), "w").write("\n".join(md) + "\n")
for h in ("H1a", "H1b", "H1c"):
    print(h, out[h]["holds"])
print("H2a", out["H2a_holds"], "H2b", out["H2b_holds"], "NC3", out["NC3"]["holds"])
