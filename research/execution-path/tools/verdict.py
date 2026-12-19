# tool: p3 — compare the checker's results with the pre-registered expectations (tools/expect.json)
"""usage: verdict.py <check.json> <expect.json>. For a control, the stated rule must have the stated count (a [lo, hi]
range for N2b); other rules may fire too and are listed. For a main run, violations must be empty and classes equal.
exit 0 if every expectation holds."""
import json, os, sys

res = {os.path.basename(r["file"])[:-6]: r for r in json.load(open(sys.argv[1]))}
exp = json.load(open(sys.argv[2]))
ok_all = True
for name, e in exp.items():
    if name.startswith("_"):
        continue
    r = res.get(name)
    if r is None:
        print(f"{name}: NOT RUN"); ok_all = False; continue
    why = []
    v = r["violations"]
    if not e["violations"]:
        if v: why.append(f"violations {v}")
    for rule, want in e["violations"].items():
        got = v.get(rule, 0)
        if isinstance(want, list):
            if not (want[0] <= got <= want[1]): why.append(f"{rule} {got} not in {want}")
        elif got != want:
            why.append(f"{rule} {got} != {want}")
    if "classes" in e and r["classes"] != e["classes"]:
        why.append(f"classes {r['classes']} != {e['classes']}")
    if "unsupported" in e and sum(r["claims_unsupported"].values()) != e["unsupported"]:
        why.append(f"unsupported {sum(r['claims_unsupported'].values())} != {e['unsupported']}")
    if "stages" in e and r.get("header", {}).get("stages") != e["stages"]:  # post-review addition
        why.append(f"stages {r.get('header', {}).get('stages')} != {e['stages']}")
    if r["gpu_evidence"] != e["gpu_evidence"]:
        why.append(f"gpu_evidence {r['gpu_evidence']}")
    if r["rust_class_disagree"]:
        why.append(f"rust class disagrees {r['rust_class_disagree']}")
    extra = {k: n for k, n in v.items() if k not in e["violations"]}
    print(f"{name}: {'HOLDS' if not why else 'FAILS: ' + '; '.join(why)}" + (f" (also fired: {extra})" if extra and e['violations'] else ""))
    ok_all &= not why
print("ALL HOLD" if ok_all else "SOME FAIL")
sys.exit(0 if ok_all else 1)
