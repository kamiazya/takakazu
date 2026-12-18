# tool: p2 classifier — classifies a regeneration from two p2-artefact-record/0 files (research only)
"""classify.py OLD.json NEW.json: prints {"classes": [...], "reasons": {...}, "diagnostics": [...]}.

Rules are those of PREREG §2. `generator_note` is never read. Lists are compared as sets keyed by their
identity (path, name, decl), so their order does not matter; segments keep their stage order.
"""
import hashlib, json, os, sys

LEVEL = {"proven": 3, "tested": 2, "assumed": 1, "unknown": 0, "refuted": -1}
REQ = {"proven": 3, "tested": 2}


def canon(x):
    return json.dumps(x, sort_keys=True)


def keyed(lst, key, drop=()):
    return {e[key]: canon({k: v for k, v in e.items() if k not in drop}) for e in lst}


def load_claims(rec_path, rec):
    p = os.path.join(os.path.dirname(os.path.abspath(rec_path)), rec["guarantee"]["manifest"])
    b = open(p, "rb").read()
    # review fix: the referenced manifest must be the one the record names (no silent substitution)
    if hashlib.sha256(b).hexdigest() != rec["guarantee"]["sha256"]:
        raise SystemExit(f"manifest hash mismatch: {p}")
    # limit: `further` supports of upstream ManifestClaim are not read (the manifests here have none)
    return {c["claim"]: c for c in json.loads(b)["claims"]}


def diff_keys(a, b):
    return sorted(k for k in set(a) | set(b) if a.get(k) != b.get(k))


def classify(old_path, new_path):
    o, n = (json.load(open(p, encoding="utf-8")) for p in (old_path, new_path))
    reasons, diags = {}, []

    def add(c, r):
        reasons.setdefault(c, []).append(r)

    # L
    lo, ln = o["logical"], n["logical"]
    if set(lo["roots"]) != set(ln["roots"]):
        add("L", f"roots: -{sorted(set(lo['roots']) - set(ln['roots']))} +{sorted(set(ln['roots']) - set(lo['roots']))}")
    if lo["requires"] != ln["requires"]:
        add("L", f"required claims: {lo['requires']} -> {ln['requires']}")
    for r in sorted(set(lo["roots"]) & set(ln["roots"])):
        a, b = lo["per_root"][r], ln["per_root"][r]
        if a["type_fp"] != b["type_fp"]:
            add("L", f"{r}: Lean type")
        elif a["closure_value_fp"] != b["closure_value_fp"]:
            add("L", f"{r}: value (closure fingerprint)")
    for t in diff_keys({k: canon(v) for k, v in lo["api_types"].items()}, {k: canon(v) for k, v in ln["api_types"].items()}):
        add("L", f"{t}: API type")

    # P
    po, pn = o["physical"], n["physical"]
    # doc(hidden) is an aid, not part of the supported API (decision 12): it is not compared here
    for p in diff_keys(keyed(po["api"], "path", ("doc_hidden",)), keyed(pn["api"], "path", ("doc_hidden",))):
        add("P", f"supported item {p}")
    if canon(po["required_resources"]) != canon(pn["required_resources"]):
        add("P", "required resources")
    sup_crates = {e["path"].split("::")[0] for e in po["api"] + pn["api"]}
    for c in sorted(sup_crates):
        a = keyed(o["dependencies"].get(c, []), "name")
        b = keyed(n["dependencies"].get(c, []), "name")
        for d in diff_keys(a, b):
            add("P", f"dependency {c}: {d}")
    la = {x["name"]: canon(x) for x in o["layouts"] if x["boundary"] == "api"}
    lb = {x["name"]: canon(x) for x in n["layouts"] if x["boundary"] == "api"}
    for x in diff_keys(la, lb):
        add("P", f"api layout {x}")

    # S
    ro, rn = o["realizations"], n["realizations"]
    # post-hoc fix 2 (run 2): only declarations emitted on both sides; added or removed declarations are
    # covered by roots (L) and the layout assignment (I), not by the compute site
    both = set(ro["sites"]) & set(rn["sites"])
    for d in diff_keys({k: v for k, v in ro["sites"].items() if k in both}, {k: v for k, v in rn["sites"].items() if k in both}):
        add("S", f"{d}: {ro['sites'].get(d)} -> {rn['sites'].get(d)}")
    if canon(ro["segments"]) != canon(rn["segments"]):
        add("S", f"segments {ro['segments']} -> {rn['segments']}")
    if ro["fallback"] != rn["fallback"]:
        add("S", f"fallback {ro['fallback']} -> {rn['fallback']}")

    # G
    co, cn = load_claims(old_path, o), load_claims(new_path, n)
    for cid in sorted(set(co) | set(cn)):
        if cid not in co:
            add("G", f"claim added {cid}")
        elif cid not in cn:
            add("G", f"claim dropped {cid}")
        else:
            for f in ("status", "scope", "target", "layer", "build_profile"):
                if co[cid].get(f) != cn[cid].get(f):
                    add("G", f"{cid}.{f}: {co[cid].get(f)!r} -> {cn[cid].get(f)!r}")
            if co[cid].get("evidence") != cn[cid].get("evidence"):
                diags.append(f"note: evidence text of {cid} changed (not a guarantee change by itself)")
    for cid, lvl in sorted(ln["requires"].items()):
        have = cn.get(cid)
        if have is None or LEVEL[have["status"]] < REQ[lvl]:
            diags.append(f"unmet requirement {cid}={lvl} (have {have['status'] if have else 'none'})")

    # I (only when nothing above)
    internal = []
    if diff_keys(keyed(o["files"], "path"), keyed(n["files"], "path")):
        internal.append("files: " + ", ".join(diff_keys(keyed(o["files"], "path"), keyed(n["files"], "path"))))
    if diff_keys(keyed(po["accessible_not_supported"], "path"), keyed(pn["accessible_not_supported"], "path")):
        internal.append("accessible-not-supported: " + ", ".join(
            diff_keys(keyed(po["accessible_not_supported"], "path"), keyed(pn["accessible_not_supported"], "path"))))
    if diff_keys(keyed(po["api"], "path"), keyed(pn["api"], "path")) and not diff_keys(
            keyed(po["api"], "path", ("doc_hidden",)), keyed(pn["api"], "path", ("doc_hidden",))):
        internal.append("doc(hidden) marks of supported items")
    ia = {x["name"]: canon(x) for x in o["layouts"] if x["boundary"] != "api"}
    ib = {x["name"]: canon(x) for x in n["layouts"] if x["boundary"] != "api"}
    if diff_keys(ia, ib):
        internal.append("internal layouts")
    if canon(o["crate_graph"]) != canon(n["crate_graph"]):
        internal.append("crate graph")
    if diff_keys(keyed(o["assignment"], "decl"), keyed(n["assignment"], "decl")):
        internal.append("layout assignment: " + ", ".join(diff_keys(keyed(o["assignment"], "decl"), keyed(n["assignment"], "decl"))))
    if internal and not reasons:
        reasons["I"] = internal
    elif internal:
        diags.append("also internal: " + "; ".join(internal))

    # aid lint (decision 12): doc(hidden) on supported items
    for e in pn["api"]:
        if e.get("doc_hidden"):
            diags.append(f"aid lint: supported item hidden by doc(hidden): {e['path']}")
    return {"classes": sorted(reasons), "reasons": reasons, "diagnostics": diags}


if __name__ == "__main__":
    print(json.dumps(classify(sys.argv[1], sys.argv[2]), indent=1))
