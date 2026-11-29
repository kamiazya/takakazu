"""Checks a GPU result file (from run_gpu.mjs) against out/ref_<seed>.txt from Lean.

Usage: python3 compare_gpu.py out/gpu_raw.txt
Exit code 0 when every seed matches exactly.
"""
import sys

lines = open(sys.argv[1]).read().split("\n")
print(lines[0])
i, ok = 1, True
while i < len(lines) and lines[i].startswith("SEED"):
    seed = lines[i].split()[1]
    count = 1024
    values = lines[i + 1:i + 1 + count]
    reference = open(f"out/ref_{seed}.txt").read().split()
    same = values == reference
    ok &= same
    print(f"seed {seed}: {'identical' if same else 'DIFFERENT'} ({len(values)} values)")
    i += 1 + count
ok &= i < len(lines) and lines[i] == "DONE"
sys.exit(0 if ok else 1)
