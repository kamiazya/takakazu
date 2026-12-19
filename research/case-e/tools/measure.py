# tool: e1 — measurements over the generated runs (export identity, reuse, type identity, input hashes, closures)
"""usage: python3 tools/measure.py   (reads gen/*/e1-report.json and the Lean files; writes out/measure.json)"""
import glob, hashlib, json, os, re

E = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MAIN = ["M-kernel", "M-prekernel", "L-kernel", "L-prekernel"]


def h(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True).encode()).hexdigest()[:16]


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()[:16]


runs = {}
for d in sorted(glob.glob(os.path.join(E, "gen", "*"))):
    name = os.path.basename(d)
    f = os.path.join(d, "e1-report.json")
    runs[name] = json.load(open(f)) if os.path.exists(f) else json.load(open(os.path.join(d, "reject.json")))

out = {}
# 1. logical export record and physical API, per run
out["logical_export"] = {n: h(r["logical_export"]) for n, r in runs.items() if "logical_export" in r}
out["physical_api"] = {n: h(r["physical_api"]) for n, r in runs.items() if "physical_api" in r}
out["physical_api_by_crate"] = {n: {c: h(v) for c, v in r["physical_api"].items()} for n, r in runs.items()
                                if "physical_api" in r}
# 2. reuse: Lean files, declarations, per-site copies; one dump
lean = sorted(glob.glob(os.path.join(E, "lean", "Fixtures", "*.lean")))
decls = []
for f in lean:
    decls += re.findall(r"^(?:def|theorem|structure)\s+(\S+)", open(f).read(), re.M)
out["lean_model_files"] = [os.path.relpath(f, E) for f in lean]
out["lean_decls"] = sorted(decls)
out["lean_decls_per_site"] = sorted(d for d in decls if re.search(r"(?i)gpu|cpu|wgsl|device", d))
out["dump_sha256"] = sorted({r["inputs_sha256"]["dump"][:16] for r in runs.values()})
out["duplicated_rust_realisations"] = {n: r.get("duplicated_rust_realisations") for n, r in runs.items()}
# 3. type identity: where `Rejected` is defined and how the site crates name it
ti = {}
for n in runs:
    defs, uses = {}, {}
    for lib in glob.glob(os.path.join(E, "gen", n, "*", "lib.rs")):
        c = os.path.basename(os.path.dirname(lib))
        t = open(lib).read()
        defs[c] = len(re.findall(r"pub struct Rejected\b", t))
        uses[c] = len(re.findall(r"::pipe::Rejected\b", t))
    ti[n] = {"definitions": {c: v for c, v in sorted(defs.items()) if v}, "uses_of_::pipe::Rejected": dict(sorted(uses.items()))}
out["type_identity"] = ti
# 5. inputs per run
out["inputs_sha256"] = {n: {k: v[:16] for k, v in r["inputs_sha256"].items()} for n, r in runs.items()}
out["lean_file_sha256"] = {os.path.relpath(f, E): sha(f) for f in lean}
# 6. closures per crate and declarations needed by both sites
cl = {}
for n, r in runs.items():
    if "rust_decls_by_crate" not in r:
        cl[n] = {"reject": r.get("reject"), "details": r.get("details")}
        continue
    per = {c: [d.replace("Pipe.", "") for d in v] for c, v in r["rust_decls_by_crate"].items()}
    for c, v in r["wgsl_decls_by_crate"].items():
        per[c + " (WGSL)"] = [d.replace("Pipe.", "") for d in v]
    by_product = {}
    for a in r["assignment"]:
        by_product.setdefault(a["decl"], {}).setdefault(a["product"], set()).add(f'{a["crate"]}:{a["form"]}')
    both = {d.replace("Pipe.", ""): {p: sorted(v) for p, v in ps.items()} for d, ps in sorted(by_product.items())
            if len(ps) > 1}
    emitted = {d for v in per.values() for d in v}
    cl[n] = {"crates": per, "needed_by_both_products": both,
             "not_emitted": sorted(d.replace("Pipe.", "") for d in out["lean_decls"] if d not in emitted
                                   and "Pipe." + d not in r["logical_export"]["closure"]) +
             [d for d in ["legacy", "pre_zero"] if d in emitted]}
out["closures"] = cl
open(os.path.join(E, "out", "measure.json"), "w").write(json.dumps(out, indent=1, sort_keys=True) + "\n")
print(json.dumps({k: out[k] for k in ["logical_export", "physical_api", "dump_sha256", "lean_decls_per_site",
                                     "duplicated_rust_realisations", "type_identity"]}, indent=1))
for n in MAIN + ["L-min", "T-neg"]:
    print(n, json.dumps(cl[n]["crates"]), "| both:", json.dumps(cl[n]["needed_by_both_products"]))
for n in ["L-dup", "M-bad-validate", "L-bad-validate"]:
    print(n, json.dumps(cl[n]))
print(json.dumps(out["inputs_sha256"], indent=0))
