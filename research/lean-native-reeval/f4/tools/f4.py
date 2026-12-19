#!/usr/bin/env python3
"""F4: dependency classes before and after selection, artefacts per Export, and the checks T1-T5.

usage: f4.py <f4-dir>   (after tools/run.sh has written out/selection.jsonl, out/kernel/F4.jsonl,
                          out/ir.jsonl.gz, out/icl/; see tools/run.sh)

Reused unchanged (vendor/m9, byte-identical to takakazu #761 research/tree-shaking-ir/tools):
load_kernel_lines, kedges, bfs, load_ir, ir_succ, map_ir (compare.py). New here: the stage
classification, the artefact assembly from the target table, the layout, T1-T5 and their controls.

Every check is meta code over sets. A check "fails" when it finds a violation; a negative control
is "caught" when its check fails. Exit status 0 only if every real check passes and every control
is caught; the summary lines say which.
"""
import json
import os
import subprocess
import sys
from collections import Counter

F = os.path.abspath(sys.argv[1])
sys.path.insert(0, os.path.join(F, "vendor", "m9"))
from compare import load_kernel_lines, kedges, bfs, load_ir, ir_succ, map_ir  # noqa: E402

OUT = os.path.join(F, "out")
sel = [json.loads(x) for x in open(os.path.join(OUT, "selection.jsonl"))]
raw = {}
for line in open(os.path.join(OUT, "kernel", "F4.jsonl")):
    d = json.loads(line)
    raw[d["node"]] = d
with open(os.path.join(OUT, "kernel", "F4.jsonl")) as f:
    nodes = load_kernel_lines(f)
ir = load_ir(os.path.join(OUT, "ir.jsonl.gz"))
targets = json.load(open(os.path.join(F, "tools", "targets.json")))
targets.pop("_comment", None)
report = {"exports": {}, "checks": [], "compile": []}
results = []  # (name, kind 'check'|'control', ok)


# REVIEW REVISION: every record carries a group and a basis.
# group: "H4.2-prereg" (the pre-registered T1-T5 and controls), "H4.1", "posthoc" (ctl-proof-leak-ir),
# "review" (added after the independent review). basis: "by construction" when the check cannot fail
# on any input this pipeline produces (the reviewer's M2), else "can fail".
BY_CONSTRUCTION = ("T5-control drop-",)  # the manifest part; set per record below for the rest


def group_of(name):
    # post hoc first (re-review): every record about ctl-proof-leak-ir, including its H4.1 and
    # root-B records, is post hoc; "H4.1" then holds only pre-registered items.
    if "ctl-proof-leak-ir" in name:
        return "posthoc"
    if name.startswith("review:"):
        return "review"
    if name.startswith("H4.1"):
        return "H4.1"
    return "H4.2-prereg"


def record(name, kind, ok, detail, basis="can fail"):
    """kind 'check': ok means no violation. kind 'control': ok means the violation was caught."""
    if name.startswith(BY_CONSTRUCTION) and name.endswith(": manifest"):
        basis = "by construction (the table is compared with itself)"
    g = group_of(name)
    results.append((name, kind, ok, g, basis))
    report["checks"].append({"name": name, "kind": kind, "ok": ok, "detail": detail, "group": g, "basis": basis})
    print(f"{'PASS' if ok else 'FAIL'} [{kind}|{g}|{basis}] {name}: {detail}")


# ---------- kernel views ----------
def local(n):
    return n in nodes


def kclosure(roots, view="rtty", ur=True, cs=False):
    """M9 G_ur (or G_cs) closure, fixture-local; the view a non-Lean target generator follows."""
    return bfs(roots, lambda n: kedges(nodes, n, view, ur, cs), local)


def all_edges(n, classes=("runtime", "type", "proof")):
    return [e["dst"] for e in raw[n]["kernel"] if set(e["classes"]) & set(classes)]


def closure_all(roots):
    """Every kernel edge (runtime, type and proof positions), fixture-local."""
    return bfs(roots, all_edges, local)


def closure_math(roots):
    """Runtime and type edges only, never entering a theorem (the model's own definitions)."""
    return bfs(roots, lambda n: [] if raw[n]["kind"] == "theorem" else all_edges(n, ("runtime", "type")),
               lambda n: local(n) and raw[n]["kind"] != "theorem")


def stage_of(n):
    d = raw[n]
    if d["kind"] == "theorem":
        return "proof"
    if d["kind"] in ("inductive", "ctor", "recursor", "quot") or set(d["tags"]) & {"structure", "instance", "class"} \
            or d["role"].startswith("aux:"):
        return "type/instance"
    return "math"


# ---------- Lean runtime (compiler IR, M9) ----------
def ir_closure(roots):
    return bfs(roots, lambda n: ir_succ(ir, n), lambda n: n in ir)


def ir_fixture(cir):
    return {m for m in (map_ir(n, lambda p: p in nodes) for n in cir) if m}


# ---------- selection ----------
by_name = {e["export"]: e for e in sel}
real_roots = {}
for e in sel:
    if e.get("realization"):
        real_roots[e["realization"]] = e["runtime_roots"]
candidates = sorted(real_roots)
main_exports = [e for e in sel if not e["control"]]
main_reals = sorted({e["realization"] for e in main_exports})


# ---------- targets ----------
def tkey(t, n):
    """Longest prefix of a Lean name with an entry in target t (constructors, projections -> type)."""
    if n in targets[t]:
        return n
    return map_ir(n, lambda p: p in targets[t])


def assemble(roots, device, extras):
    """Artefact per target: Lean closure (G_ur, rtty) -> target keys (+ target-only extras) -> requires*.
    Returns ({target: set(keys)}, refusals, lean_set)."""
    lean = kclosure(roots) if roots else set()
    arts, refusals = {}, []
    want = {}
    for n in sorted(lean):
        if stage_of(n) == "proof":
            continue
        k = tkey(device, n)
        if k is None:
            if raw[n]["kind"] in ("recursor",):
                continue
            refusals.append(f"{n}: no {device} entry")
            continue
        want.setdefault(device, set()).add(k)
    for x in extras:
        t = x.split(":", 1)[0]
        want.setdefault(t, set()).add(x)
    for t, ks in want.items():
        seen, stack = set(), sorted(ks)
        while stack:
            k = stack.pop()
            if k in seen:
                continue
            if k not in targets[t]:
                refusals.append(f"{k}: no {t} entry")
                continue
            seen.add(k)
            stack.extend(targets[t][k]["requires"])
        arts[t] = seen
    return arts, refusals, lean


# ---------- per Export: before and after selection ----------
info = {}
for e in sel:
    name = e["export"]
    # Root choice A (used by every pre-registered record): model + claims; the Export's need is left
    # out. Proof-only rule: not in the runtime/type closure of the non-theorem roots, i.e. reachable
    # only through theorems (with A the only non-theorem root is the model).
    pre_roots = [e["model"]] + e["claims"]
    c_all = closure_all(pre_roots)
    c_math = closure_math([e["model"]])
    proof_only = {n for n in c_all if raw[n]["kind"] != "theorem" and n not in c_math}
    # REVIEW (M1). Root choice B: model + need + claims. Classes: model math, need-derived
    # (runtime/type closure of the need minus the model's), proof-only by the same rule over all
    # non-theorem roots (B, rule as stated), and, for disclosure, the first implementation's rule
    # ("not in the model's math closure") applied to B (B, old rule; the reviewer's t3need.py).
    rootsB = [e["model"], e["need"]] + e["claims"]
    c_allB = closure_all(rootsB)
    need_math = closure_math([e["need"]]) - c_math if e["need"] in nodes else set()
    proof_onlyB = {n for n in c_allB if raw[n]["kind"] != "theorem" and n not in c_math and n not in need_math}
    proof_onlyB_old = {n for n in c_allB if raw[n]["kind"] != "theorem" and n not in c_math}
    pre_cls = Counter(stage_of(n) for n in c_all)
    r = e.get("realization")
    roots = e.get("runtime_roots", [])
    arts, refusals, lean = assemble(roots, e.get("device", "rust"), e.get("extras", []))
    cir = ir_closure(roots)
    irfix = ir_fixture(cir)
    externs = sorted(n for n in cir if ir[n]["k"] == "extern")
    info[name] = dict(pre_all=c_all, pre_math=c_math, proof_only=proof_only, lean=lean, arts=arts,
                      pre_allB=c_allB, need_math=need_math, proof_onlyB=proof_onlyB, proof_onlyB_old=proof_onlyB_old,
                      refusals=refusals, cir=cir, irfix=irfix, externs=externs, real=r)
    report["exports"][name] = {
        "control": e["control"], "selected": r, "plan": e.get("plan"),
        "before_selection": {
            "roots": pre_roots, "closure": sorted(c_all), "classes": dict(pre_cls),
            "math": sorted(n for n in c_all if stage_of(n) == "math" and n not in proof_only),
            "proofs": sorted(n for n in c_all if stage_of(n) == "proof"),
            "types_instances": sorted(n for n in c_all if stage_of(n) == "type/instance"),
            "proof_only_defs": sorted(proof_only)},
        "before_selection_with_need": {
            "roots": rootsB, "closure": sorted(c_allB),
            "need_derived_defs": sorted(need_math),
            "proof_only_defs": sorted(proof_onlyB),
            "proof_only_defs_old_rule": sorted(proof_onlyB_old)},
        "after_selection": {
            "realization_runtime_roots": roots,
            "realization_lean_closure_G_ur_rtty": sorted(lean),
            "lean_runtime_ir_closure": sorted(cir), "lean_runtime_fixture": sorted(irfix),
            "lean_runtime_externs": externs,
            "lean_runtime_not_in_kernel_closure": sorted(irfix - lean),
            "kernel_closure_not_in_lean_runtime": sorted(lean - irfix),
            "target": {t: sorted(ks) for t, ks in arts.items()},
            "target_only_items": sorted(k for ks in arts.values() for k in ks if ":" in k),
            "generator_refusals": refusals}}

print("== stages")
for name, x in info.items():
    print(f"{name}: selected={x['real']} pre={len(x['pre_all'])} proof_only={sorted(x['proof_only'])} "
          f"lean={len(x['lean'])} ir_fixture={sorted(x['irfix'])} externs={x['externs']} "
          f"targets={ {t: sorted(k) for t, k in x['arts'].items()} } refusals={x['refusals']}")

# ---------- H4.1 ----------
print("== H4.1")
rd_core = set(candidates) | {n for rs in real_roots.values() for n in rs}
for name, x in info.items():
    e = by_name[name]
    seen_core = sorted(x["pre_all"] & rd_core)
    d_r = x["lean"]
    ok = not seen_core
    detail = (f"pre-selection closure ∩ registered realizations and their runtime roots = {seen_core}; "
              f"selected realization's Lean closure visible before selection: {sorted(d_r & x['pre_all'])} "
              f"of {len(d_r)}")
    record(f"H4.1 {name}", "control" if e["control"] and name == "ctl-export-leak" else "check",
           (not ok) if name == "ctl-export-leak" else ok, detail)
    # REVIEW (M1): the same with the need among the roots (root choice B)
    seenB = sorted(x["pre_allB"] & rd_core)
    record(f"review: H4.1 roots+need {name}", "control" if name == "ctl-export-leak" else "check",
           bool(seenB) if name == "ctl-export-leak" else not seenB,
           f"∩ realizations and runtime roots = {seenB}; selected closure visible before selection: "
           f"{sorted(d_r & x['pre_allB'])} of {len(d_r)}")
union_all = set().union(*(kclosure(rs) for rs in real_roots.values()))
report["h41_candidate_union"] = sorted(union_all)
print(f"   (inference aid) union of every registered candidate's Lean closure, computable before selection: "
      f"{len(union_all)} nodes")

# ---------- T1 ----------
print("== T1 unselected realizations removed")


def t1_violations(name, arts_lean, arts_t, ir_set):
    r = info[name]["real"]
    others = [r2 for r2 in main_reals if r2 != r]
    excl = set().union(*(kclosure(real_roots[r2]) for r2 in others)) - kclosure(real_roots[r]) if others else set()
    excl_t = set()
    for r2 in others:
        e2 = next(e for e in main_exports if e["realization"] == r2)
        for t, ks in info[e2["export"]]["arts"].items():
            excl_t |= {(t, k) for k in ks} - {(t, k) for k in arts_t.get(t, set())} - \
                {(t, k) for k in info[name]["arts"].get(t, set())}
    v = sorted(arts_lean & excl) + sorted(ir_set & excl) + \
        sorted(f"{t}:{k}" for t, ks in arts_t.items() for k in ks if (t, k) in excl_t)
    parts = {"kernel (by construction)": sorted(arts_lean & excl), "IR (can fail)": sorted(ir_set & excl),
             "target (by construction)": sorted(f"{t}:{k}" for t, ks in arts_t.items() for k in ks if (t, k) in excl_t)}
    return v, excl, parts


for e in main_exports:
    n = e["export"]
    v, excl, parts = t1_violations(n, info[n]["lean"], info[n]["arts"], info[n]["irfix"])
    record(f"T1 {n}", "check", not v, f"exclusive deps of unselected {sorted(excl)}; violations by part {parts}",
           basis="partly by construction: kernel and target parts; only the IR part can fail")
# control: no selection, the artefact of every registered main candidate
for e in main_exports:
    n = e["export"]
    roots = sorted({x for r in main_reals for x in real_roots[r]})
    arts_u, _, lean_u = assemble(roots, e["device"], e["extras"])
    v, _, parts = t1_violations(n, lean_u, arts_u, ir_fixture(ir_closure(roots)))
    record(f"T1-control union-of-candidates for {n}", "control", bool(v), f"violations by part {parts}")

# ---------- T2 ----------
print("== T2 no GPU dependency in a CPU-only artefact")
gpu_only = {k for k in targets["wgsl"] if k not in targets["rust"]}


def is_gpu(n):
    return n in gpu_only or (tkey("wgsl", n) in gpu_only and tkey("rust", n) is None)


for e in sel:
    n = e["export"]
    x = info[n]
    cpu_only = e["device"] == "rust" and not any(k.startswith("wgsl:") for k in e["extras"])
    if not cpu_only or n.startswith("ctl-proof-leak") or n == "ctl-export-leak":
        continue
    v = sorted(m for m in x["lean"] | x["irfix"] if is_gpu(m)) + sorted("wgsl:" + k for k in x["arts"].get("wgsl", []))
    if n == "ctl-gpu-leak":
        record(f"T2-control {n}", "control", bool(v), f"GPU deps {v}; generator refusals {x['refusals']}")
    else:
        record(f"T2 {n}", "check", not v, f"GPU-only keys {sorted(gpu_only)}; violations {v}")

# ---------- T3 ----------
print("== T3 proof-only dependencies are not runtime dependencies")
theorems_in_runtime = {n: sorted(m for m in info[n]["lean"] | info[n]["irfix"] if raw.get(m, {}).get("kind") == "theorem")
                       for n in info}
for e in sel:
    n = e["export"]
    if n in ("ctl-gpu-leak", "ctl-export-leak"):
        continue
    x = info[n]
    v_t = sorted(x["proof_only"] & x["lean"])
    v_ir = sorted(x["proof_only"] & x["irfix"])
    detail = (f"proof-only before selection {sorted(x['proof_only'])}; in target-view runtime set {v_t}; "
              f"in Lean IR runtime set {v_ir}; theorems in runtime sets {theorems_in_runtime[n]}")
    if n.startswith("ctl-proof-leak"):
        record(f"T3-control {n} (target view)", "control", bool(v_t), detail)
        record(f"T3-control {n} (Lean IR view)", "control", bool(v_ir), detail)
    else:
        record(f"T3 {n}", "check", not (v_t or v_ir or theorems_in_runtime[n]), detail,
               basis="partly by construction: 'no theorem in a runtime set'; the proof-only part can fail "
                     "(kclosure drops erased nodes; theorems have no IR decl)")
    # REVIEW (M1): T3 with the need among the pre-selection roots (root choice B), both rules.
    for rule, po in (("rule as stated", x["proof_onlyB"]), ("first implementation's rule", x["proof_onlyB_old"])):
        vt, vi = sorted(po & x["lean"]), sorted(po & x["irfix"])
        d = f"proof-only {sorted(po)}; need-derived {sorted(x['need_math'])}; in target view {vt}; in IR view {vi}"
        if n.startswith("ctl-proof-leak"):
            record(f"review: T3-control roots+need, {rule}, {n} (target view)", "control", bool(vt), d)
            record(f"review: T3-control roots+need, {rule}, {n} (Lean IR view)", "control", bool(vi), d)
        else:
            record(f"review: T3 roots+need, {rule}, {n}", "check", not (vt or vi), d)

# ---------- T4 + layout ----------
print("== T4 shared definitions emitted once (layout)")


def layout(shared):
    """Rust units for the main Exports: with `shared`, keys needed by >= 2 Exports go to f4_shared."""
    need = Counter()
    for e in main_exports:
        for k in info[e["export"]]["arts"].get("rust", set()):
            need[k] += 1
    units = {"f4_shared": set()} if shared else {}
    for e in main_exports:
        u = "f4_" + e["export"].replace("-", "_")
        units[u] = set()
        for k in info[e["export"]]["arts"].get("rust", set()):
            if shared and need[k] >= 2:
                units["f4_shared"].add(k)
            else:
                units[u].add(k)
    return units


def t4_violations(units):
    c = Counter(k for ks in units.values() for k in ks)
    return sorted(k for k, v in c.items() if v > 1)


lay = layout(True)
lay_copy = layout(False)
# REVIEW (M2): the layout rule itself is what T4 tests; `Px` is shared only because the hand-written
# target-only item rust:host_pack requires it (M3).
# re-review: layout(True) puts every key needed by >= 2 Exports only into f4_shared (a set), so
# the real case cannot fail; only the control (a different layout) exercises the counter.
record("T4 shared layout", "check", not t4_violations(lay), basis="by construction (layout rule)", detail=
       f"units {{ {', '.join(f'{u}: {sorted(ks)}' for u, ks in lay.items())} }}; emitted more than once {t4_violations(lay)}")
record("T4-control per-Export copies", "control", bool(t4_violations(lay_copy)),
       f"emitted more than once {t4_violations(lay_copy)}")
lean_copies = Counter(n for e in main_exports for n in info[e["export"]]["lean"])
report["t4_lean_shared"] = sorted(n for n, c in lean_copies.items() if c > 1)
print(f"   Lean constants used by both Exports (one declaration each): {report['t4_lean_shared']}")


# ---------- emission and T5 ----------
def manifest_violations(units, wgsl_items, drop_lean_check=None):
    """(a) every emitted snippet's requires resolve in its unit or f4_shared (rust) / the module (wgsl);
    (b) recomputed need: each main Export's target keys are all emitted in a unit it can see."""
    v = []
    for u, ks in units.items():
        vis = ks | units.get("f4_shared", set())
        for k in ks:
            for r in targets["rust"][k]["requires"]:
                if r not in vis:
                    v.append(f"rust {u}: {k} requires {r}")
    for k in wgsl_items:
        for r in targets["wgsl"][k]["requires"]:
            if r not in wgsl_items:
                v.append(f"wgsl: {k} requires {r}")
    for e in main_exports:
        n = e["export"]
        u = "f4_" + n.replace("-", "_")
        vis = units.get(u, set()) | units.get("f4_shared", set())
        for k in info[n]["arts"].get("rust", set()):
            if k not in vis:
                v.append(f"export {n}: rust key {k} not emitted")
        for k in info[n]["arts"].get("wgsl", set()):
            if k not in wgsl_items:
                v.append(f"export {n}: wgsl key {k} not emitted")
    return v


def emit(dirn, units, wgsl_items):
    os.makedirs(dirn, exist_ok=True)
    members = sorted(units)
    with open(os.path.join(dirn, "Cargo.toml"), "w") as f:
        f.write("# generated by tools/f4.py (research)\n[workspace]\nresolver = \"2\"\nmembers = [" +
                ", ".join(f'"{m}"' for m in members) + "]\n")
    for u in members:
        os.makedirs(os.path.join(dirn, u, "src"), exist_ok=True)
        dep = "" if u == "f4_shared" or "f4_shared" not in units else '[dependencies]\nf4_shared = { path = "../f4_shared" }\n'
        with open(os.path.join(dirn, u, "Cargo.toml"), "w") as f:
            f.write(f'[package]\nname = "{u}"\nversion = "0.0.0"\nedition = "2021"\npublish = false\n\n{dep}')
        body = [f"// generated by tools/f4.py from the F4 target table; keys: {sorted(units[u])}"]
        if dep:
            body.append("#[allow(unused_imports)]\nuse f4_shared::*;")
        body += [targets["rust"][k]["emit"] for k in sorted(units[u]) if targets["rust"][k]["emit"]]
        with open(os.path.join(dirn, u, "src", "lib.rs"), "w") as f:
            f.write("\n\n".join(body) + "\n")
    order = sorted(wgsl_items, key=lambda k: (k.startswith("wgsl:"), k))
    with open(os.path.join(dirn, "gpu.wgsl"), "w") as f:
        f.write("// generated by tools/f4.py from the F4 target table; keys: " + str(order) + "\n\n" +
                "\n\n".join(targets["wgsl"][k]["emit"] for k in order if targets["wgsl"][k]["emit"]) + "\n")


def compile_(dirn, label):
    env = dict(os.environ, CARGO_TARGET_DIR=os.environ["CARGO_TARGET_DIR"], CARGO_INCREMENTAL="0")
    rc = subprocess.run(["cargo", "+1.97.1", "check", "--offline", "-q", "--manifest-path",
                         os.path.join(dirn, "Cargo.toml")], env=env, capture_output=True, text=True)
    nv = subprocess.run(["naga", os.path.join(dirn, "gpu.wgsl")], capture_output=True, text=True)
    first = lambda s: next((ln.strip() for ln in s.splitlines() if "error" in ln.lower()), s.strip()[:160])  # noqa
    r = {"variant": label, "cargo_rc": rc.returncode, "cargo_first_error": first(rc.stderr) if rc.returncode else "",
         "cargo_warnings": rc.stderr.count("warning:"), "naga_rc": nv.returncode,
         "naga_first_error": first(nv.stderr + nv.stdout) if nv.returncode else ""}
    report["compile"].append(r)
    print(f"   compile {label}: cargo rc={r['cargo_rc']} {r['cargo_first_error']} | naga rc={r['naga_rc']} "
          f"{r['naga_first_error']}")
    return r


ART = os.path.join(OUT, "art")
gpu_e = next(e for e in main_exports if e["device"] == "wgsl")
wgsl_items = set(info[gpu_e["export"]]["arts"]["wgsl"])
emit(os.path.join(ART, "shared-layout"), lay, wgsl_items)
base = compile_(os.path.join(ART, "shared-layout"), "shared-layout")
record("T5 baseline: manifest complete", "check", not manifest_violations(lay, wgsl_items),
       str(manifest_violations(lay, wgsl_items)))
record("T5 baseline: target compilers accept", "check", base["cargo_rc"] == 0 and base["naga_rc"] == 0,
       f"cargo rc {base['cargo_rc']}, naga rc {base['naga_rc']}")
emit(os.path.join(ART, "copy-layout"), lay_copy, wgsl_items)
cp = compile_(os.path.join(ART, "copy-layout"), "copy-layout (T4 control)")
report["t4_control_compiles"] = cp["cargo_rc"] == 0

print("== T5 removing a needed dependency is detected")
drops = [("rust", "F4.Shared.Px", "shared type"), ("rust", "F4.Shared.word", "shared math def"),
         ("rust", "F4.Shared.mulDiv", "shared helper (csimp source)"),
         ("wgsl", "F4.Gpu.mulHi", "WGSL-only helper"), ("wgsl", "wgsl:entry", "target-only item")]
for t, k, what in drops:
    u2 = {u: set(ks) - ({k} if t == "rust" else set()) for u, ks in lay.items()}
    w2 = wgsl_items - ({k} if t == "wgsl" else set())
    mv = manifest_violations(u2, w2)
    lab = f"drop-{t}-{k.replace(':', '_')}"
    emit(os.path.join(ART, "variants", lab), u2, w2)
    c = compile_(os.path.join(ART, "variants", lab), lab)
    comp = (c["cargo_rc"] != 0) if t == "rust" else (c["naga_rc"] != 0)
    record(f"T5-control {lab} ({what}): manifest", "control", bool(mv), f"{mv[:3]}")
    if k != "wgsl:entry":
        record(f"T5-control {lab} ({what}): target compiler", "control", comp,
               f"cargo rc {c['cargo_rc']} naga rc {c['naga_rc']}")
    else:
        report.setdefault("t5_unchecked_by_compiler", []).append(lab)
        print(f"   note: {lab}: target compiler rejects = {comp} (an unused entry point is not an error)")

# Lean runtime view: the runtime set must be closed under IR edges (M9 G_ir), so dropping the csimp
# target is detected; under the kernel graph G_ur (no csimp edge) the same drop is not.
cpu_e = next(e for e in main_exports if e["device"] == "rust")
cir = info[cpu_e["export"]]["cir"]


def ir_closed(s):
    return sorted((n, m) for n in s for m in ir_succ(ir, n) if m not in s)


def kernel_closed(s):
    s_f = {n for n in s if n in nodes}
    return sorted((n, m) for n in s_f for m in kedges(nodes, n, "rt", True, False) if m in nodes and m not in s_f)


record("T5 baseline Lean runtime set closed (IR)", "check", not ir_closed(cir), str(ir_closed(cir)))
d1 = cir - {"F4.Shared.mulDivImpl"}
record("T5-control drop csimp target F4.Shared.mulDivImpl: IR check", "control", bool(ir_closed(d1)), str(ir_closed(d1)))
kc = kernel_closed(d1 | (kclosure(cpu_e["runtime_roots"], "rt") - {"F4.Shared.mulDivImpl"}))
report["t5_kernel_graph_misses_csimp_drop"] = not kc
print(f"   reproduction of M9 (control, not a T5 check): the kernel graph G_ur sees the dropped csimp target: {bool(kc)}")
d2 = cir - {m for m in cir if m.startswith("Nat.mod")}
record("T5-control drop extern Nat.mod (Lean primitive): IR check", "control", bool(ir_closed(d2)), str(ir_closed(d2))[:200])
# false-alarm control: removing what is not needed at Lean runtime (inlined `word`) raises nothing in IR
record("T5 no false alarm: Lean runtime set without F4.Shared.word (inlined)", "check",
       not ir_closed(cir - {"F4.Shared.word"}) and "F4.Shared.word" not in cir, "word not an IR dependency")

# ---------- REVIEW (M3): the table's `requires` against the kernel graph ----------
print("== review: requires vs kernel successors")
for t in ("rust", "wgsl"):
    for k, ent in sorted(targets[t].items()):
        if ":" in k or k not in nodes:
            continue
        # re-review: direct kernel successors (G_ur, rtty), as `requires` lists direct uses
        succ = {m for m in kedges(nodes, k, "rtty", True, False) if m in nodes} - {k}
        exp = set()
        for m in succ:
            tk = tkey(t, m)
            if tk is None or tk == k or stage_of(m) == "proof":
                continue
            if targets[t][tk]["emit"] is not None:
                exp.add(tk)
        got_lean = {r for r in ent["requires"] if ":" not in r}
        got_only = sorted(r for r in ent["requires"] if ":" in r)
        unmapped = sorted(m for m in succ if tkey(t, m) is None and stage_of(m) != "proof")
        ok = exp == got_lean and not unmapped
        record(f"review: requires {t} {k}", "check", ok,
               f"kernel-derived {sorted(exp)}; table {sorted(got_lean)}; target-only in table {got_only}; "
               f"kernel successors without a {t} entry {unmapped}")
        if t == "rust" and k == "F4.Cpu.cpuScaleFn":
            # control: the same comparison with `F4.Shared.Px` removed from the table's requires
            bad_req = got_lean - {"F4.Shared.Px"}
            record("review: requires-control rust F4.Cpu.cpuScaleFn without Px", "control", exp != bad_req,
                   f"kernel-derived {sorted(exp)}; perturbed table {sorted(bad_req)}")

# ---------- summary ----------
bad = [r for r in results if not r[2]]
report["summary"] = {}
for g in ("H4.2-prereg", "H4.1", "posthoc", "review"):
    rs = [r for r in results if r[3] == g]
    report["summary"][g] = {
        "checks": sum(1 for r in rs if r[1] == "check"), "checks_passed": sum(1 for r in rs if r[1] == "check" and r[2]),
        "checks_by_construction": sum(1 for r in rs if r[1] == "check" and r[4].startswith("by construction")),
        "checks_partly_by_construction": sum(1 for r in rs if r[1] == "check" and r[4].startswith("partly by construction")),
        "controls": sum(1 for r in rs if r[1] == "control"),
        "controls_caught": sum(1 for r in rs if r[1] == "control" and r[2]),
        "controls_by_construction": sum(1 for r in rs if r[1] == "control" and r[4].startswith("by construction"))}
report["summary"]["not_ok"] = [r[0] for r in bad]
with open(os.path.join(OUT, "f4-report.json"), "w") as f:
    json.dump(report, f, indent=1, sort_keys=True, default=sorted)
print("== summary", json.dumps(report["summary"]))
sys.exit(0 if not bad else 4)
