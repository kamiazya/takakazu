#!/usr/bin/env python3
# Research tool (copied from F2): pin the messages of bare `#guard_msgs in` lines of one Lean file.
# Reads the output of `lake env lean FILE` on stdin; for each "Docstring on `#guard_msgs` does
# not match" report at line L whose expected text is empty, writes the generated messages as the
# docstring above line L. Only empty docstrings are filled; a mismatch with a written docstring
# is left for a human. Usage: lean-output | tools/pin.py FILE. Accepts both `lake env lean` output
# and `lake build` output (where the report is prefixed by "error: <path>"); reports for other
# files are ignored. Every pinned message is the observed output: it is read before it is kept.
import re, sys
path = sys.argv[1]
out = sys.stdin.read().split('\n')
fills = {}
i = 0
while i < len(out):
    m = re.match(r'^(?:error: )?(\S+?):(\d+):\d+: (?:error: )?.*Docstring on `#guard_msgs` does not match', out[i])
    if m and path.endswith(m.group(1).split('/', 1)[-1]) and (m.group(1) in path or path.endswith(m.group(1))):
        line = int(m.group(2)); i += 1
        # skip blank line and the '-' (empty expected) line
        while i < len(out) and out[i] == '': i += 1
        if i < len(out) and out[i] == '-':
            i += 1; plus = []
            while i < len(out) and (out[i].startswith('+') or out[i].startswith(' ')):
                plus.append(out[i][2:] if len(out[i]) > 1 else ''); i += 1
            fills[line] = plus
        continue
    i += 1
src = open(path).read().split('\n')
for line in sorted(fills, reverse=True):
    assert src[line - 1].startswith('#guard_msgs'), (line, src[line - 1])
    src[line - 1:line - 1] = ['/--'] + fills[line] + ['-/']
open(path, 'w').write('\n'.join(src))
print(f"pinned {len(fills)} guards in {path}")
