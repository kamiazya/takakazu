# tool: p2 naive baseline — classifies a regeneration from the generated trees alone, without the record
"""baseline.py OLDTREE NEWTREE: P if any `pub` line of any .rs file or any [dependencies] line differs,
else I if any file differs, else {}. It never reports L, S or G (PREREG §5, H-base)."""
import hashlib, os, re, sys
from collections import Counter

SKIP = {"x1-report.json", "plan.json"}


def walk(tree):
    out = {}
    for root, _d, fs in os.walk(tree):
        for f in fs:
            if f not in SKIP:
                p = os.path.join(root, f)
                out[os.path.relpath(p, tree)] = open(p, "rb").read()
    return out


def pub_surface(files):
    c = Counter()
    for rel, b in files.items():
        if rel.endswith(".rs"):
            for ln in b.decode().split("\n"):
                if re.match(r"\s*pub\b", ln):
                    c[re.sub(r"\s+", " ", ln.strip())] += 1
    return c


def deps(files):
    c = Counter()
    for rel, b in files.items():
        if rel.endswith("Cargo.toml"):
            sec = None
            for ln in b.decode().split("\n"):
                if ln.startswith("["):
                    sec = ln.strip()
                elif sec == "[dependencies]" and ln.strip():
                    c[(rel.split("/")[0], ln.strip())] += 1
    return c


def baseline(a, b):
    fa, fb = walk(a), walk(b)
    if pub_surface(fa) != pub_surface(fb) or deps(fa) != deps(fb):
        return ["P"]
    if {k: hashlib.sha256(v).hexdigest() for k, v in fa.items()} != {k: hashlib.sha256(v).hexdigest() for k, v in fb.items()}:
        return ["I"]
    return []


if __name__ == "__main__":
    print(baseline(sys.argv[1], sys.argv[2]))
