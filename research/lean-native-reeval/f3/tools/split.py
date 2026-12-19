#!/usr/bin/env python3
"""Research tool: splits the output of tools/lean/EmitAll.lean (lines `=== <path>`) into files under DIR."""
import sys, pathlib
out = pathlib.Path(sys.argv[1]); cur = None; buf = {}
for line in sys.stdin.read().splitlines():
    if line.startswith("=== "):
        cur = line[4:]; buf[cur] = []
    elif cur is not None:
        buf[cur].append(line)
for p, ls in buf.items():
    f = out / p; f.parent.mkdir(parents=True, exist_ok=True); f.write_text("\n".join(ls) + "\n")
print(f"{len(buf)} files")
