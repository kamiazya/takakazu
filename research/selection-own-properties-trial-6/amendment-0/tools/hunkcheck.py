"""hunkcheck.py PREREG DIFF: hunk 1 adds exactly the (ii) bullet and removes the old one; hunk 2
only adds lines, among them the (i) docstrings and statements consecutively (last statement
line + " := by"); hunk 3 only adds five lines to the axiom shard."""
import sys, re
pre = open(sys.argv[1], encoding='utf-8').read(); d = open(sys.argv[2], encoding='utf-8').read()
hunks = re.split(r"(?m)^@@ .*\n", d)[1:]
def plus(h): return [l[1:] for l in h.split("\n") if l.startswith("+")]
def minus(h): return [l[1:] for l in h.split("\n") if l.startswith("-") and not l.startswith("---")]
# hunk 3 text includes the next file header; cut it
hunks = [h.split("\ndiff --git")[0] for h in hunks]
i = pre.index("**(ii) The module docstring.**"); a = pre.index("```\n", i) + 4; b = pre.index("```", a)
bullet = pre[a:b].rstrip("\n").split("\n")
ok = plus(hunks[0]) == bullet and len(minus(hunks[0])) == 2
print("hunk 1 (ii):", ok)
i = pre.index("**(i) The five theorems.**"); a = pre.index("```lean\n", i) + 8; b = pre.index("```", a)
added = plus(hunks[1]); ok2 = not minus(hunks[1])
for thm in pre[a:b].rstrip("\n").split("\n\n"):
    tl = thm.split("\n"); want = tl[:-1] + [tl[-1] + " := by"]
    ok2 &= any(added[j:j + len(want)] == want for j in range(len(added)))
print("hunk 2 (i):", ok2, f"({len(added)} added lines, 0 removed)")
p3 = plus(hunks[2]); ok3 = len(p3) == 5 and not minus(hunks[2]) and all(" depends on axioms: [propext, Classical.choice, Quot.sound]" in l for l in p3)
print("hunk 3 (iii):", ok3, f"({len(p3)} added lines)")
print("HUNK CHECK", "PASS" if ok and ok2 and ok3 and len(hunks) == 3 else "FAIL")
