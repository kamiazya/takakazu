"""bytecheck.py PREREG SELECT: check the (i) block (docstrings and statements) and the (ii)
bullet of the preregistration against E′'s Select.lean, byte for byte.
(i): each theorem's docstring and statement lines must appear consecutively in SELECT, every
line byte-equal, except that the last statement line is followed by exactly " := by".
(ii): the bullet must appear verbatim, as whole lines."""
import sys
pre = open(sys.argv[1], encoding='utf-8').read()
sel = open(sys.argv[2], encoding='utf-8').read()
i = pre.index("**(i) The five theorems.**"); a = pre.index("```lean\n", i) + 8; b = pre.index("```", a)
block = pre[a:b].rstrip("\n").split("\n\n")
ok = True
lines = sel.split("\n")
for k, thm in enumerate(block):
    tl = thm.split("\n")
    want = tl[:-1] + [tl[-1] + " := by"]
    hits = [j for j in range(len(lines)) if lines[j:j + len(want)] == want]
    print(f"(i) theorem {k + 1}: {len(tl)} lines, found at line(s) {[h + 1 for h in hits]}")
    ok &= len(hits) == 1
i = pre.index("**(ii) The module docstring.**"); a = pre.index("```\n", i) + 4; b = pre.index("```", a)
bullet = pre[a:b]
n = sel.count("\n" + bullet)
print(f"(ii) bullet ({len(bullet.encode())} bytes): occurs {n} time(s)")
ok &= n == 1
old = "* new: `Candidate.profile_of_own_nil`, `Candidate.facts_of_own_nil` and\n  `Candidate.excluded_of_no_own_claim_about`.\n"
print("(ii) old bullet absent:", old not in sel); ok &= old not in sel
print("BYTE CHECK", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
