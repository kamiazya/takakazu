# tool: p3 — post-review addition: test of the checker's evidence rule on forged headers (writes out/cpu/scope-test.txt)
"""Takes the E-kernel `gpu` records (test double data), replaces the header's runtime/adapter/p3_double, and runs the
checker on each variant. It shows that the build mark is a guard against mistakes, not against a dishonest harness:
a header forged to `p3_double: false, runtime: device` is counted as evidence.
usage: python3 tools/scope-test.py   (from this directory; needs out/cpu/E-kernel-gpu.jsonl)"""
import json, os, subprocess, sys, tempfile

lines = open("out/cpu/E-kernel-gpu.jsonl", encoding="utf-8").read().splitlines()
out = []
for name, patch in [("device, p3_double false", {"runtime": "device", "adapter": "forged", "p3_double": False}),
                    ("device, p3_double true", {"runtime": "device", "adapter": "forged", "p3_double": True}),
                    ("device, p3_double missing", {"runtime": "device", "adapter": "forged", "p3_double": None})]:
    h = json.loads(lines[0])
    h.update(patch)
    if patch["p3_double"] is None:
        del h["p3_double"]
    with tempfile.NamedTemporaryFile("w", suffix=".jsonl", delete=False, encoding="utf-8") as f:
        f.write("\n".join([json.dumps(h)] + lines[1:]) + "\n")
    res = subprocess.run([sys.executable, "tools/check_paths.py", f.name], capture_output=True, text=True).stdout
    os.remove(f.name)
    out.append(name + " -> " + [l.strip() for l in res.splitlines() if "GPU evidence" in l][0])
open("out/cpu/scope-test.txt", "w", encoding="utf-8").write("\n".join(out) + "\n")
print("\n".join(out))
