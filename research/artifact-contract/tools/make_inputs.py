# tool: p2 inputs — writes the provisional manifests, exports and hand perturbations of PREREG §3-§4
"""make_inputs.py <S> <p2dir>: research-only. Reads S/x1 and S/m3 (never writes there).

Writes p2/manifests/*.json, p2/exports/*.json and p2/fixtures/<name>/ (copies with the edits of PREREG §4).
The manifests are invented for classification (PREREG §3) and are not claims about any code.
"""
import json, os, shutil, sys

S, P = sys.argv[1], sys.argv[2]


def claim(cid, target, layer, status, evidence, scope):
    return {"claim": cid, "target": target, "layer": layer, "status": status, "evidence": evidence, "scope": scope}


PRE_ZERO = claim("pre_zero", "shared", "model", "proven", "Pipe.pre_zero (provisional)", "pre 0 = 0")
CPU = claim("cpu_matches_reference", "rust", "execution", "tested", "provisional",
            "Pipe.normalize on 307 sampled cases and one 70000-element input, rustc host")
NORM = claim("normalize_matches_reference", "wesl", "execution", "tested", "provisional",
             "Pipe.normalize on 307 sampled cases and one 70000-element input, software Vulkan, integers only")


def stage(s):
    return claim(f"wgsl_{s}_matches_model", "wesl", "execution", "tested", "provisional",
                 f"WGSL Pipe.{s} against the Lean model, sampled, software Vulkan, integers only")


MS = [claim("apply_rate_zero", "shared", "model", "proven", "Shop.Common.applyRate_zero (provisional)", "applyRate 0 r = 0"),
      claim("shop_vectors", "rust", "execution", "tested", "provisional", "5 vector tests of total, discount, score, combine, chain")]

manifests = {
    "MA": [PRE_ZERO, CPU],
    "MA-assumed": [PRE_ZERO, dict(CPU, status="assumed")],
    "MA-plus": [PRE_ZERO, CPU, claim("validate_rejects_f", "shared", "model", "proven", "provisional",
                                     "validate x = Err x when the top nibble of x is 0xF")],
    "MB": [PRE_ZERO, NORM],
    "MB-narrow": [PRE_ZERO, dict(NORM, scope=NORM["scope"] + ", input lengths 0..64 only")],
    "MB-drop": [PRE_ZERO],
    "MBs-B": [PRE_ZERO, NORM, stage("kernel")],
    "MBs-F": [PRE_ZERO, NORM, stage("pre"), stage("kernel")],
    "MS": MS,
}
os.makedirs(f"{P}/manifests", exist_ok=True)
for n, cs in manifests.items():
    open(f"{P}/manifests/{n}.json", "w").write(json.dumps({"note": "provisional, invented for P2 classification; not evidence",
                                                           "claims": cs}, indent=1) + "\n")

os.makedirs(f"{P}/exports", exist_ok=True)
exports = {"pipe": {"roots": ["Pipe.normalize"]},
           "pipe-req-cpu": {"roots": ["Pipe.normalize"], "requires": {"cpu_matches_reference": "tested"}},
           "pipe-req-norm": {"roots": ["Pipe.normalize"], "requires": {"normalize_matches_reference": "tested"}}}
for n, e in exports.items():
    open(f"{P}/exports/{n}.json", "w").write(json.dumps(e) + "\n")


def copy(src, name):
    dst = f"{P}/fixtures/{name}"
    if os.path.exists(dst):
        shutil.rmtree(dst)
    shutil.copytree(src, dst)
    return dst


def edit(path, old, new, count=None):
    t = open(path, encoding="utf-8").read()
    n = t.count(old)
    assert n >= 1, (path, old)
    if count is not None:
        assert n == count, (path, old, n)
    open(path, "w", encoding="utf-8").write(t.replace(old, new))


def edit_report(path, fn):
    d = json.load(open(path))
    fn(d)
    open(path, "w").write(json.dumps(d, indent=1, sort_keys=True) + "\n")


X1, M3B = f"{S}/x1/gen", f"{S}/m3/work/m4/base/B"

# P16: private Rust name rot13 -> rotl13 (Lean unchanged)
d = copy(f"{X1}/A", "A-rot")
edit(f"{d}/pipe/lib.rs", "rot13(", "rotl13(", count=2)
edit_report(f"{d}/x1-report.json", lambda r: [p.update(rust="rotl13") for p in r["placements"] if p["decl"] == "Pipe.rot13"])

# P10: Gpu::new becomes async
d = copy(f"{X1}/B", "B-async")
edit(f"{d}/pipe/gpu.rs", "pub fn new() -> Result<Gpu, GpuError>", "pub async fn new() -> Result<Gpu, GpuError>", count=1)

# P11: backend feature vulkan -> metal
d = copy(f"{X1}/B", "B-metal")
edit(f"{d}/pipe/Cargo.toml", '"vulkan"', '"metal"', count=1)
edit(f"{d}/pipe/gpu.rs", "wgpu::Backends::VULKAN", "wgpu::Backends::METAL", count=1)
edit_report(f"{d}/x1-report.json", lambda r: r["external_deps"].update(
    pipe=[s.replace('"vulkan"', '"metal"') for s in r["external_deps"]["pipe"]]))

# P17: run_segment -> run_stages (pub, not supported)
d = copy(f"{X1}/B", "B-runseg")
edit(f"{d}/pipe/gpu.rs", "run_segment", "run_stages")
edit(f"{d}/pipe/lib.rs", "run_segment", "run_stages", count=1)

# N1: GpuError gains a variant; presented as internal-only
d = copy(f"{X1}/B", "B-n1")
edit(f"{d}/pipe/gpu.rs", "    DeviceLost,\n", "    DeviceLost,\n    Timeout,\n", count=1)
edit_report(f"{d}/x1-report.json", lambda r: r.update(generator_note="internal-only: runtime text refactor"))

# N3: apply_rate (pub in shop_common, not API) -> apply_rate_q10
d = copy(M3B, "M3B-n3")
for c in ("shop_common", "shop_billing", "shop_report"):
    edit(f"{d}/{c}/lib.rs", "apply_rate", "apply_rate_q10")
edit_report(f"{d}/plan.json", lambda r: [p.update(rust="apply_rate_q10") for p in r["placements"] if p["decl"] == "Shop.Common.applyRate"])

# N7: doc(hidden) on supported total
d = copy(M3B, "M3B-n7")
edit(f"{d}/shop_billing/lib.rs", "pub fn total(", "#[doc(hidden)]\npub fn total(", count=1)
print("inputs written")
