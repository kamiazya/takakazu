# tool: p2 record generator — extracts a p2-artefact-record/0 from X1/M3 generator outputs (research only)
"""record.py: research-only (P2). Not Evidentc; no guarantee is claimed.

usage: record.py --tree DIR --report FILE --dump FILE --manifest FILE [--export FILE] [--stages-dump FILE] OUT.json

--tree      generated tree (one directory per crate; X1 or M3 layout)
--report    generator report: x1-report.json (X1) or plan.json (M3)
--dump      Lean dump (JSONL, M3/X1 format): fp_type, fp_value, edges, pipeline
--manifest  scoped assurance manifest (claim format of tests/generation/expected/manifest.json)
--export    Export file ({"roots": [...], optional "requires": {claim: level}})

The Rust reader is a line/brace scanner fitted to these fixtures, not a Rust parser.
"""
import argparse, hashlib, json, os, re

RUNTIME_SUPPORTED = {"Gpu": "struct", "Gpu::new": "fn", "GpuError": "enum"}  # declared by the runtime text owner
RUNTIME_SUPPORTED_FALLBACK = {"Ran": "enum"}
PRIM = {"u8": (1, 1), "u16": (2, 2), "u32": (4, 4), "i32": (4, 4), "u64": (8, 8), "f32": (4, 4)}
WGSL_T = {"u32": (4, 4), "i32": (4, 4), "f32": (4, 4), "vec2<u32>": (8, 8), "vec4<u32>": (16, 16)}
BACKENDS = {"vulkan", "metal", "dx12", "gles", "webgpu"}


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha_text(t):
    return sha_bytes(t.encode("utf-8"))


def load_dump(path):
    nodes = {}
    for line in open(path, encoding="utf-8"):
        d = json.loads(line)
        nodes[d["name"]] = d
    return nodes


def closure(nodes, root):
    seen, stack = set(), [root]
    while stack:
        n = stack.pop()
        if n in seen or n not in nodes:
            continue
        seen.add(n)
        stack += [e[0] for e in nodes[n]["edges"] if e[2]]
    return sorted(seen)


def logical(nodes, report, export):
    roots = sorted(report["roots"])
    api = sorted(report["api"])
    per_root = {}
    for r in roots:
        cl = closure(nodes, r)
        text = "\n".join(f"{n}\0{nodes[n]['fp_type']}\0{nodes[n]['fp_value']}" for n in cl)
        per_root[r] = {"type_fp": sha_text(nodes[r]["fp_type"]), "closure_value_fp": sha_text(text),
                       "model_error_layers": nodes[r]["fp_type"].count("Except")}
    types = {}
    for a in api:
        n = nodes.get(a)
        if n and n.get("struct") and n.get("ctor"):
            types[a] = {"ctor_type_fp": sha_text(nodes[n["ctor"]]["fp_type"])}
    return {"roots": roots, "requires": dict(sorted((export or {}).get("requires", {}).items())),
            "per_root": per_root, "api_types": types}


# ---------- Rust reading (fixture-specific) ----------

def split_top(s, sep=","):
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "<([{":
            depth += 1
        elif ch in ">)]}":
            depth -= 1
        if ch == sep and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur)
    return [x.strip() for x in out]


def norm_type(t, crate, modpath, local_types):
    t = re.sub(r"\s+", " ", t.strip())
    t = re.sub(r"(?<![\w:])::(\w)", r"\1", t)          # ::shop_common::Price -> shop_common::Price
    t = re.sub(r"\bcrate::", crate + "::", t)

    def q(m):
        w = m.group(0)
        return local_types[w] if w in local_types else w
    return re.sub(r"(?<![\w:])[A-Z]\w*", q, t)


def fn_sig(header, crate, modpath, local_types):
    """header: text from 'fn' to '{'. Returns (normalized signature, params, ret)."""
    # post-hoc fix 3 (run 3): balanced parentheses (a tuple return type broke the greedy match on Bfb)
    m = re.match(r"fn\s+(\w+)\s*\(", header)
    name, k, depth = m.group(1), m.end(), 1
    while depth:
        depth += {"(": 1, ")": -1}.get(header[k], 0)
        k += 1
    params, rest = header[m.end():k - 1], header[k:].strip()
    ret = rest[2:].strip() if rest.startswith("->") else "()"
    ptypes = []
    for p in split_top(params):
        if p in ("&self", "self", "&mut self"):
            ptypes.append(p)
        else:
            ptypes.append(norm_type(p.split(":", 1)[1], crate, modpath, local_types))
    r = norm_type(ret, crate, modpath, local_types)
    return f"fn {name}({', '.join(ptypes)}) -> {r}", ptypes, r


def result_depth(r):
    if r.startswith("("):  # tuple carrier (Bfb): count the first element
        r = split_top(r[1:-1])[0]
    d = 0
    while r.startswith("Result<"):
        d += 1
        r = split_top(r[len("Result<"):-1])[0]
    return d


def scan_rust(text, crate, modpath):
    """Yield pub items: dicts with kind, name, owner (impl type or None), header/body text, doc_hidden."""
    lines = text.split("\n")
    items, depth, impl_stack, i, pending_attrs = [], 0, [], 0, []
    # post-hoc fix 1 (run 2): inline `pub mod x {` blocks (M3 single-crate layouts) open a module scope
    mod_stack, base_mod = [], list(modpath)
    local_types = {}
    d0, ms = 0, []
    for ln in lines:
        mm = re.match(r"(?:pub )?mod (\w+)\s*\{", ln.strip())
        if mm and d0 == (ms[-1][1] + 1 if ms else 0):
            ms.append((mm.group(1), d0))
        m = re.match(r"\s*pub (?:struct|enum) (\w+)", ln)
        if m:
            local_types.setdefault(tuple(x for x, _ in ms), {})[m.group(1)] = "::".join(
                [crate] + base_mod + [x for x, _ in ms] + [m.group(1)])
        d0 += ln.count("{") - ln.count("}")
        while ms and d0 <= ms[-1][1]:
            ms.pop()
    while i < len(lines):
        ln = lines[i]
        s = ln.strip()
        if s.startswith("#["):
            pending_attrs.append(s)
            i += 1
            continue
        hidden = any("doc(hidden)" in a for a in pending_attrs)
        mbase = mod_stack[-1][1] + 1 if mod_stack else 0
        top = depth == mbase
        modpath = base_mod + [x for x, _ in mod_stack]
        lt = local_types.get(tuple(x for x, _ in mod_stack), {})
        mm = re.match(r"(?:pub )?mod (\w+)\s*\{", s) if top else None
        if mm:
            if s.startswith("pub "):
                items.append({"kind": "mod", "name": f"pub mod {mm.group(1)}", "owner": None, "doc_hidden": hidden,
                              "modpath": list(modpath)})
            mod_stack.append((mm.group(1), depth))
            pending_attrs = []
            depth += ln.count("{") - ln.count("}")
            i += 1
            continue
        in_impl = impl_stack and depth == impl_stack[-1][1] + 1
        m_impl = re.match(r"impl\s+(\w+)\s*\{", s) if top else None
        if m_impl:
            impl_stack.append((m_impl.group(1), depth))
        elif top or in_impl:
            owner = impl_stack[-1][0] if in_impl else None
            m = re.match(r"pub (async )?fn ", s)
            if m:
                hdr = s
                j = i
                while "{" not in hdr:
                    j += 1
                    hdr += " " + lines[j].strip()
                hdr = hdr[: hdr.index("{")]
                is_async = bool(m.group(1))
                hdr2 = re.sub(r"^pub (async )?", "", hdr).strip()
                sig, ptypes, ret = fn_sig(hdr2, crate, modpath, lt)
                items.append({"kind": "fn", "name": re.match(r"fn (\w+)", hdr2).group(1), "owner": owner,
                              "sig": sig, "params": ptypes, "ret": ret, "async": is_async, "doc_hidden": hidden,
                              "modpath": list(modpath)})
            elif top and re.match(r"pub (struct|enum) ", s):
                kind, name = re.match(r"pub (struct|enum) (\w+)", s).groups()
                body, j = [], i + 1
                while lines[j].strip() != "}":
                    body.append(lines[j].strip())
                    j += 1
                members = [b.rstrip(",") for b in body if b and not b.startswith("//") and not b.startswith("///")]
                items.append({"kind": kind, "name": name, "owner": None, "members": members, "doc_hidden": hidden,
                              "modpath": list(modpath)})
            elif top and re.match(r"pub (mod|use) ", s):
                items.append({"kind": s.split()[1], "name": s, "owner": None, "doc_hidden": hidden, "modpath": list(modpath)})
        pending_attrs = []
        depth += ln.count("{") - ln.count("}")
        while impl_stack and depth <= impl_stack[-1][1]:
            impl_stack.pop()
        while mod_stack and depth <= mod_stack[-1][1]:
            mod_stack.pop()
        i += 1
    return items, local_types


def crate_modules(tree):
    """[(crate, modpath, file)] for every .rs file; lib.rs is the crate root, x.rs is module x."""
    out = []
    for crate in sorted(os.listdir(tree)):
        d = os.path.join(tree, crate)
        if not os.path.isdir(d):
            continue
        for f in sorted(os.listdir(d)):
            if f.endswith(".rs"):
                out.append((crate, [] if f == "lib.rs" else [f[:-3]], os.path.join(d, f)))
    return out


def physical(tree, report, nodes, lg, fallback):
    supported_rust = {}
    for p in report["placements"]:
        if p["decl"] in report["api"]:
            mod = [] if p["module"] == "-" else p["module"].split("::")
            supported_rust["::".join([p["crate"]] + mod + [p["rust"]])] = p["decl"]
    api, accessible = {}, {}
    gpu_handle = None
    for crate, modpath, path in crate_modules(tree):
        items, _lt = scan_rust(open(path, encoding="utf-8").read(), crate, modpath)
        is_runtime = modpath == ["gpu"]
        for it in items:
            local = (it["owner"] + "::" if it["owner"] else "") + it["name"]
            mp = it.get("modpath", modpath)
            full = "::".join([crate] + mp + [local]) if it["kind"] not in ("mod", "use") else "::".join([crate] + mp) + f"::<{it['name']}>"
            runtime_sup = dict(RUNTIME_SUPPORTED, **(RUNTIME_SUPPORTED_FALLBACK if fallback != "none" else {}))
            sup = (full in supported_rust) or (is_runtime and local in runtime_sup)
            if sup:
                e = {"path": full, "kind": it["kind"]}
                if it["kind"] == "fn":
                    dev = [t for t in it["params"] if re.search(r"\bgpu::Gpu\b", t)]
                    depth = result_depth(it["ret"])
                    model = lg["per_root"].get(supported_rust.get(full, ""), {}).get("model_error_layers", 0)
                    e.update({"sig": it["sig"], "async": it["async"], "device_param": dev,
                              "error_layers": {"total": depth, "model": min(model, depth),
                                               "realization": max(depth - model, 0)},
                              "lean": supported_rust.get(full)})
                elif it["kind"] == "enum":
                    e["variants"] = it["members"]
                elif it["kind"] == "struct":
                    if is_runtime:
                        e["opaque"] = True
                        for f in it["members"]:
                            if f.startswith("pub "):
                                accessible[full + "." + f[4:].split(":")[0]] = {"kind": "field", "sig": f, "doc_hidden": False}
                        gpu_handle = full
                    else:
                        e["fields"] = it["members"]
                        e["lean"] = supported_rust.get(full)
                e["doc_hidden"] = it["doc_hidden"]
                api[full] = e
            else:
                accessible[full] = {"kind": it["kind"], "sig": it.get("sig") or " ".join(it.get("members", [])) or it["name"],
                                    "doc_hidden": it["doc_hidden"]}
                if it["kind"] == "struct":
                    for f in it["members"]:
                        if f.startswith("pub "):
                            accessible[full + "." + f[4:].split(":")[0]] = {"kind": "field", "sig": f, "doc_hidden": False}
    return api, accessible, gpu_handle


def cargo_deps(tree):
    deps, graph = {}, {}
    for crate in sorted(os.listdir(tree)):
        f = os.path.join(tree, crate, "Cargo.toml")
        if not os.path.isfile(f):
            continue
        sec = None
        for ln in open(f, encoding="utf-8"):
            ln = ln.strip()
            if ln.startswith("["):
                sec = ln
                continue
            if sec != "[dependencies]" or not ln or ln.startswith("#"):
                continue
            name, spec = [x.strip() for x in ln.split("=", 1)]
            if spec.startswith("{"):
                if "path" in spec:
                    graph.setdefault(crate, []).append(name)
                    continue
                ver = re.search(r'version\s*=\s*"([^"]*)"', spec)
                feats = re.search(r"features\s*=\s*\[([^\]]*)\]", spec)
                e = {"name": name, "req": ver.group(1) if ver else None,
                     "features": sorted(x.strip().strip('"') for x in feats.group(1).split(",") if x.strip()) if feats else [],
                     "default_features": "default-features = false" not in spec, "optional": "optional = true" in spec}
            else:
                e = {"name": name, "req": spec.strip('"'), "features": [], "default_features": True, "optional": False}
            deps.setdefault(crate, []).append(e)
    return deps, graph


def files_of(tree):
    out = []
    for root, _d, fs in os.walk(tree):
        for f in fs:
            p = os.path.join(root, f)
            rel = os.path.relpath(p, tree)
            if f in ("x1-report.json", "plan.json"):
                continue
            b = open(p, "rb").read()
            head = b[:80].decode("utf-8", "replace")
            if f == "gpu.rs":
                owner, role = "gen:runtime-text", "module"
            elif f == "Cargo.toml" and head.startswith("# @generated"):
                owner, role = "gen:build", "build"
            elif "@generated" in head:
                owner, role = "gen:model", ("shader" if f.endswith(".wgsl") else ("crate-root" if f == "lib.rs" else "module"))
            else:
                owner, role = "hand", "other"
            out.append({"path": rel, "sha256": sha_bytes(b), "owner": owner, "role": role})
    return sorted(out, key=lambda x: x["path"])


def struct_layout(fields):
    off, align, offs = 0, 1, []
    for f in fields:
        t = f.split(":", 1)[1].strip()
        size, al = PRIM[t]
        off = (off + al - 1) // al * al
        offs.append([f.split(":")[0].replace("pub ", "").strip(), t, off])
        off += size
        align = max(align, al)
    # review fix: these are repr(C)-order predictions; for repr(Rust) the language fixes neither order nor padding
    return {"predicted_size_repr_c": (off + align - 1) // align * align, "predicted_align": align,
            "predicted_fields_repr_c": offs}


def layouts(tree, api):
    out = []
    for path, e in sorted(api.items()):
        if e["kind"] == "struct" and "fields" in e:
            lay = struct_layout(e["fields"])
            out.append({"name": path, "boundary": "api", "host": dict(lay, type=path, repr="Rust", offsets="predicted in repr(C) order; not guaranteed for repr(Rust)",
                                                                       endianness="target"), "device": None})
    for crate in sorted(os.listdir(tree)):
        w = os.path.join(tree, crate, "kernel.wgsl")
        if not os.path.isfile(w):
            continue
        g = os.path.join(tree, crate, "gpu.rs")
        gtext = open(g, encoding="utf-8").read() if os.path.isfile(g) else ""
        for m in re.finditer(r"@binding\((\d+)\) var<(\w+)(?:, ?(\w+))?> (\w+): ([^;]+);", open(w, encoding="utf-8").read()):
            b, space, access, name, wt = m.groups()
            if wt.startswith("array<"):
                el = wt[6:-1]
                dev = {"type": wt, "address_space": space, "stride": WGSL_T[el][0], "align": WGSL_T[el][1], "size": "runtime"}
                host = {"type": "&[u32] / Vec<u32> (bytes via to_le_bytes)", "stride": 4, "align": 4, "size": "runtime"}
            else:
                hs = re.search(r"\[u32; (\d+)\]", gtext)
                n = int(hs.group(1)) if hs else None
                dev = {"type": wt, "address_space": space, "size": WGSL_T[wt][0], "align": WGSL_T[wt][1]}
                host = {"type": f"[u32; {n}]", "size": 4 * n if n else None, "align": 4}
            out.append({"name": f"{crate}/kernel.wgsl@binding({b}) {name}", "boundary": "internal",
                        "host": dict(host, endianness="target"), "device": dict(dev, endianness="little (WGSL)"),
                        "size_match": host.get("size") == dev.get("size") or host.get("stride") == dev.get("stride")})
    return out


def realizations(report, nodes):
    rz = {}
    if "rust_decls" in report:  # X1
        for d in report["rust_decls"]:
            rz.setdefault(d, set()).add("cpu")
        for d in report["wgsl_decls"]:
            rz.setdefault(d, set()).add("gpu")
    else:  # M3: every placed declaration is Rust on the CPU
        for p in report["placements"]:
            rz.setdefault(p["decl"], set()).add("cpu")
    gpu = set(report.get("gpu_stages", []))
    segs = []
    for r in report["roots"]:
        pipe = nodes.get(r, {}).get("pipeline")
        if not pipe:
            continue
        cur = []
        for _op, fn, _x in pipe["stages"]:
            if fn in gpu:
                cur.append(fn)
            elif cur:
                segs.append([r, cur])
                cur = []
        if cur:
            segs.append([r, cur])
    return {"sites": {k: sorted(v) for k, v in sorted(rz.items())}, "segments": segs,
            "fallback": report.get("fallback", "none")}


def main():
    ap = argparse.ArgumentParser()
    for a in ("tree", "report", "dump", "manifest"):
        ap.add_argument("--" + a, required=True)
    ap.add_argument("--export")
    ap.add_argument("out")
    a = ap.parse_args()
    report = json.load(open(a.report, encoding="utf-8"))
    nodes = load_dump(a.dump)
    export = json.load(open(a.export, encoding="utf-8")) if a.export else None
    lg = logical(nodes, report, export)
    rz = realizations(report, nodes)
    api, accessible, gpu_handle = physical(a.tree, report, nodes, lg, rz["fallback"])
    deps, graph = cargo_deps(a.tree)
    if not graph and "build" in report:
        graph = {c: v["deps"] for c, v in report["build"]["crates"].items() if v["deps"]}
    feats = sorted({f for ds in deps.values() for d in ds if d["name"] == "wgpu" for f in d["features"]} & BACKENDS)
    inst = set()
    for crate, modpath, path in crate_modules(a.tree):
        if modpath == ["gpu"]:
            inst |= set(re.findall(r"wgpu::Backends::(\w+)", open(path, encoding="utf-8").read()))
    resources = []
    if gpu_handle:
        resources.append({"kind": "gpu-device", "handle": gpu_handle, "backend_features": feats,
                          "instance_backends": sorted(inst)})
    rec = {
        "schema": "p2-artefact-record/0",
        "generator_note": report.get("generator_note"),
        "inputs": {"export_sha256": sha_bytes(open(a.export, "rb").read()) if a.export else None,
                   "generator_inputs_sha256": report.get("inputs_sha256")},
        "logical": lg,
        "guarantee": {"manifest": os.path.relpath(a.manifest, os.path.dirname(os.path.abspath(a.out))),
                      "sha256": sha_bytes(open(a.manifest, "rb").read())},
        "realizations": rz,
        "physical": {"api": [api[k] for k in sorted(api)], "required_resources": resources,
                     "accessible_not_supported": [dict(v, path=k) for k, v in sorted(accessible.items())]},
        "assignment": sorted(({"decl": p["decl"], "crate": p["crate"], "module": p["module"], "rust": p["rust"],
                               "vis": p["vis"]} for p in report["placements"]), key=lambda x: x["decl"]),
        "crate_graph": {k: sorted(v) for k, v in sorted(graph.items())},
        "files": files_of(a.tree),
        "layouts": layouts(a.tree, api),
        "dependencies": {k: sorted(v, key=lambda d: d["name"]) for k, v in sorted(deps.items())},
    }
    with open(a.out, "w", encoding="utf-8") as f:
        f.write(json.dumps(rec, indent=1, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
