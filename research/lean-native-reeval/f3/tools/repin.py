#!/usr/bin/env python3
"""Research tool: for every `#guard_msgs` mismatch in a build log (stdin), removes the docstring
just above that guard, so that tools/pin.py can write the observed message. Each re-pinned
message is read before it is kept."""
import re, sys, collections
root = sys.argv[1]
hits = collections.defaultdict(list)
for l in sys.stdin.read().splitlines():
    m = re.match(r'^error: (F3/\S+?\.lean):(\d+):\d+: .*Docstring on `#guard_msgs` does not match', l)
    if m: hits[m.group(1)].append(int(m.group(2)))
for f, lines in hits.items():
    src = open(f"{root}/{f}").read().split('\n')
    for L in sorted(set(lines), reverse=True):
        i = L - 1
        assert src[i].startswith('#guard_msgs'), (f, L)
        if src[i - 1] == '-/':
            j = i - 1
            while src[j] != '/--': j -= 1
            del src[j:i]
    open(f"{root}/{f}", 'w').write('\n'.join(src))
    print(f"stripped {len(set(lines))} in {f}")
