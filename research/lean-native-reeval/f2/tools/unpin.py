#!/usr/bin/env python3
# Research tool: remove the docstring above each `#guard_msgs` that a build log reports as not
# matching, in one file, so that tools/pin.py can pin the new observed output. Used after a
# deliberate change (the re-review fix); the old and new messages are compared in the report.
# Usage: build-log | tools/unpin.py FILE
import re, sys
path = sys.argv[1]
lines = set()
for l in sys.stdin:
    m = re.match(r'^(?:error: )?(\S+?):(\d+):\d+: (?:error: )?.*Docstring on `#guard_msgs` does not match', l)
    if m and path.endswith(m.group(1)):
        lines.add(int(m.group(2)))
src = open(path).read().split('\n')
for L in sorted(lines, reverse=True):
    assert src[L - 1].startswith('#guard_msgs'), (L, src[L - 1])
    j = L - 2
    if src[j] != '-/':
        continue  # an empty expectation: tools/pin.py fills it directly
    while not src[j].startswith('/--'): j -= 1
    del src[j:L - 1]
open(path, 'w').write('\n'.join(src))
print(f"unpinned {len(lines)} guards in {path}")
