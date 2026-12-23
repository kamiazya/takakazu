#!/usr/bin/env python3
"""Manifest, verification and log checks of the pinned-cache kit. Run with `python3 -I`.

Usage:
  cachekit.py manifest CACHE CHECKOUT
      Print the manifest of CACHE (a directory holding `.lake` and optionally `std/.lake`) as
      pinned for CHECKOUT. Lines, in this order:
        format cache-kit-manifest 1
        commit <40-hex HEAD of CHECKOUT>
        checkout-root <absolute real path of CHECKOUT>
                                     the cache is bound to this root (README.md, "Paths")
        lean-toolchain <the line of CHECKOUT/lean-toolchain>
        meta <sha256>  <path>        lean-toolchain, lake-manifest.json, and the same files
                                     under std/ when present
        toolchain <sha256>  <path>   the toolchain's binaries (TOOLCHAIN_FILES), relative to the
                                     toolchain directory that elan uses for that line
        file <sha256>  <path>        every regular file under CACHE/.lake and CACHE/std/.lake,
                                     sorted by the bytes of the path
      Exits 1 (printing nothing on stdout) when CACHE holds a symbolic link, a special file, an
      empty directory, a path with white space, a trial path (TRIAL_PATH), or anything at its
      top level or in std/ other than the cache directories and the kit's own records
      (KIT_FILES).
  cachekit.py verify CACHE CHECKOUT
      Compute the manifest as above and compare it with CACHE/manifest.txt. Every line that
      differs, is missing or is extra is printed as `BAD <reason>`. Also refuses when CHECKOUT
      has a change to a tracked file. Exits 0 only when there is no difference at all.
  cachekit.py logcheck CACHE LOG
      The post-run log check. LOG is the log of a `lake build` in a checkout into which CACHE
      was copied. The pinned modules are those with a `.trace` under build/lib/lean in CACHE.
      A `Built` or `Building` line for a pinned module is BAD (it was compiled again). A
      `Replayed` line is allowed: Lake replays the stored messages of an up-to-date module. The
      last line must report a successful build.
  cachekit.py runcheck CACHE CHECKOUT LOG
      The post-run check for a run that changed sources (prototype 2 check 4; it also decides
      the probe, check 2). The changed modules are the pinned modules whose source in CHECKOUT
      differs from the pinned commit; their importers are read from the `import` lines in
      CHECKOUT. BAD when: a changed module has no `Built`/`Building` line or has a `Replayed`
      line (a stale cache was used); an importer was `Replayed`, or was not compiled although
      the build completed; any other pinned module was compiled; a tracked file other than a
      pinned module's source differs; or a new `.lean` file exists outside a trial path.
"""
import hashlib
import os
import re
import stat
import subprocess
import sys
from pathlib import Path

FORMAT = "format cache-kit-manifest 2"
CACHE_DIRS = (".lake", "std/.lake")
KIT_FILES = {"manifest.txt", "build.log", "pin.log"}
META_FILES = ("lean-toolchain", "lake-manifest.json", "std/lean-toolchain", "std/lake-manifest.json")
# A path of a trial package (trial 7's OfferTrial, anything under research/) never belongs in a
# pinned library cache (ANALYSIS.md 4.4: "They must hold no trial-package path").
TRIAL_PATH = re.compile(r"OfferTrial|(^|/)research(/|$)")
TOOLCHAIN_FILES = ("bin/lean", "bin/lake", "lib/lean/libleanshared.so", "lib/lean/libLake_shared.so")


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def toolchain_dir(line):
    """elan's directory for a toolchain line such as `leanprover/lean4:v4.36.0`."""
    home = Path(os.environ.get("HOME", "/nonexistent")) / ".elan"
    return home / "toolchains" / line.replace(":", "---").replace("/", "--")


def git(checkout, *args):
    r = subprocess.run(["git", "-C", str(checkout), *args], capture_output=True, text=True)
    return r.returncode, r.stdout.strip()


def cache_files(cache):
    """Sorted (path, sha256) of the cache's files, or (None, problems)."""
    problems, rows = [], []
    cache = Path(cache)
    for top in os.listdir(cache):
        if top not in KIT_FILES and top not in (".lake", "std"):
            problems.append(f"unexpected entry at the cache's top level: {top}")
    if (cache / "std").exists():
        extra = [n for n in os.listdir(cache / "std") if n != ".lake"]
        problems += [f"unexpected entry in std/: {n}" for n in extra]
    if not (cache / ".lake").is_dir():
        problems.append("the cache has no .lake directory")
    for d in CACHE_DIRS:
        base = cache / d
        if not base.exists():
            continue
        for root, dirs, files in os.walk(base):
            if not dirs and not files:
                problems.append(f"empty directory: {os.path.relpath(root, cache)}")
            for n in dirs + files:
                p = os.path.join(root, n)
                rel = os.path.relpath(p, cache)
                st = os.lstat(p)
                if re.search(r"\s", rel):
                    problems.append(f"path with white space: {rel!r}")
                elif TRIAL_PATH.search(rel):
                    problems.append(f"trial path in the cache: {rel}")
                elif stat.S_ISLNK(st.st_mode):
                    problems.append(f"symbolic link: {rel}")
                elif n in files and not stat.S_ISREG(st.st_mode):
                    problems.append(f"special file: {rel}")
                elif n in files:
                    rows.append((rel, sha256(p)))
    rows.sort(key=lambda r: r[0].encode("utf-8"))
    return (None, problems) if problems else (rows, [])


def compute(cache, checkout):
    """(manifest lines, problems)."""
    checkout = Path(checkout)
    problems = []
    rc, head = git(checkout, "rev-parse", "HEAD")
    if rc != 0 or not re.fullmatch(r"[0-9a-f]{40}", head):
        problems.append(f"cannot read the commit of {checkout}")
        head = "unknown"
    tc_file = checkout / "lean-toolchain"
    tc = tc_file.read_text(encoding="utf-8").strip() if tc_file.is_file() else "missing"
    lines = [FORMAT, f"commit {head}", f"checkout-root {os.path.realpath(checkout)}", f"lean-toolchain {tc}"]
    for m in META_FILES:
        p = checkout / m
        if p.is_file():
            lines.append(f"meta {sha256(p)}  {m}")
        elif not m.startswith("std/"):
            lines.append(f"meta missing  {m}")
    tdir = toolchain_dir(tc)
    for t in TOOLCHAIN_FILES:
        p = tdir / t
        lines.append(f"toolchain {sha256(p) if p.is_file() else 'missing'}  {t}")
    rows, cp = cache_files(cache)
    problems += cp
    for rel, h in rows or []:
        lines.append(f"file {h}  {rel}")
    if rows is not None and not rows:
        problems.append("the cache holds no file")
    return lines, problems


def key(line):
    """The identity of a line: its kind, and its path for meta, toolchain and file lines."""
    kind = line.split(" ", 1)[0]
    if kind in ("meta", "toolchain", "file"):
        return (kind, line.split("  ", 1)[1] if "  " in line else line)
    return (kind,)


def cmd_manifest(cache, checkout):
    lines, problems = compute(cache, checkout)
    if problems:
        for p in problems:
            print(f"BAD {p}", file=sys.stderr)
        return 1
    missing = [l for l in lines if l.split(" ")[1:2] == ["missing"]]
    if missing:
        print("BAD a pinned input is missing: " + "; ".join(missing), file=sys.stderr)
        return 1
    sys.stdout.write("\n".join(lines) + "\n")
    return 0


def cmd_verify(cache, checkout):
    bad = []
    mpath = Path(cache) / "manifest.txt"
    if not mpath.is_file():
        print(f"BAD no manifest at {mpath}")
        return 1
    want = mpath.read_text(encoding="utf-8").splitlines()
    got, problems = compute(cache, checkout)
    bad += problems
    if not want or want[0] != FORMAT:
        bad.append("the manifest's first line is not the kit's format line")
    wk, gk = {}, {}
    for name, lines, d in (("manifest", want, wk), ("computed", got, gk)):
        for l in lines:
            if key(l) in d:
                bad.append(f"the {name} lists {key(l)} twice")
            d[key(l)] = l
    for k in list(wk) + [k for k in gk if k not in wk]:
        w, g = wk.get(k), gk.get(k)
        if w == g:
            continue
        what = {"commit": "commit", "checkout-root": "checkout root", "lean-toolchain": "toolchain line",
                "meta": "pinned input file", "toolchain": "toolchain binary", "file": "cache file",
                "format": "format"}.get(k[0], k[0])
        if g is None:
            bad.append(f"{what} in the manifest but not found now: {w}")
        elif w is None:
            bad.append(f"{what} found now but not in the manifest: {g}")
        else:
            bad.append(f"{what} differs: manifest `{w}`, now `{g}`")
    rc, out = git(checkout, "status", "--porcelain", "--untracked-files=no")
    if rc != 0 or out:
        bad.append(f"the checkout has changes to tracked files: {out.splitlines()[:5]}")
    for b in bad:
        print(f"BAD {b}")
    if bad:
        print(f"REFUSED: {len(bad)} difference(s) from the manifest")
        return 1
    print(f"OK the cache and the checkout equal the manifest ({len(want)} lines, "
          f"sha256 {sha256(mpath)})")
    return 0


def pinned_modules(cache):
    mods = set()
    for d in CACHE_DIRS:
        base = Path(cache) / d / "build/lib/lean"
        for t in base.rglob("*.trace"):
            mods.add(".".join(t.relative_to(base).with_suffix("").parts))
    return mods


def cmd_logcheck(cache, log):
    mods = pinned_modules(cache)
    text = Path(log).read_text(encoding="utf-8", errors="replace").splitlines()
    rebuilt = sorted({m for l in text for m in re.findall(r"\] (?:Built|Building) ([\w.]+)", l) if m in mods})
    ok_end = bool(text) and re.search(r"Build completed successfully", text[-1]) is not None
    if not mods:
        print("BAD the cache pins no module")
    for m in rebuilt:
        print(f"BAD pinned module was rebuilt: {m}")
    if not ok_end:
        print("BAD the log does not end with a successful build")
    if mods and not rebuilt and ok_end:
        print(f"OK no rebuilt job for any of the {len(mods)} pinned modules; build completed")
        return 0
    return 1


IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z_][\w.]*)", re.M)


def module_source(checkout, mod):
    """The source of a pinned module in CHECKOUT: the root package's, else std's."""
    rel = "/".join(mod.split(".")) + ".lean"
    return rel if (Path(checkout) / rel).is_file() else "std/" + rel


def importers_of(checkout, mods, changed):
    """The pinned modules that import a module of CHANGED, directly or not, without CHANGED."""
    graph = {}
    for m in mods:
        f = Path(checkout) / module_source(checkout, m)
        graph[m] = set(IMPORT.findall(f.read_text(encoding="utf-8"))) if f.is_file() else set()
    want, grown = set(changed), True
    while grown:
        grown = False
        for m, imps in graph.items():
            if m not in want and imps & want:
                want.add(m)
                grown = True
    return want - set(changed)


def changed_modules(cache, checkout):
    """(pinned modules whose source in CHECKOUT differs from the pinned commit, problems)."""
    head = next((l.split(" ", 1)[1] for l in (Path(cache) / "manifest.txt").read_text().splitlines()
                 if l.startswith("commit ")), None)
    rc, diff = git(checkout, "diff", "--name-only", head)
    rc2, new = git(checkout, "ls-files", "--others", "--exclude-standard")
    if head is None or rc or rc2:
        return set(), [f"cannot compare {checkout} with the pinned commit {head}"]
    mods = pinned_modules(cache)
    paths = {module_source(checkout, m): m for m in mods}
    changed, problems = set(), []
    for f in diff.splitlines():
        if f in paths:
            changed.add(paths[f])
        else:
            problems.append(f"a tracked file other than a pinned module's source differs: {f}")
    for f in new.splitlines():
        if f.endswith(".lean") and not TRIAL_PATH.search(f):
            problems.append(f"a new module source outside a trial path: {f}")
    return changed, problems


def lines_for(text, kinds):
    return {m for m in re.findall(rf"\] (?:{kinds}) ([\w.]+)", text)}


def cmd_runcheck(cache, checkout, log):
    """The post-run check of a build in CHECKOUT after the cache was copied in (README.md)."""
    mods = pinned_modules(cache)
    changed, problems = changed_modules(cache, checkout)
    imp = importers_of(checkout, mods, changed)
    text = Path(log).read_text(encoding="utf-8", errors="replace")
    compiled = lines_for(text, "Built|Building") & mods
    replayed = lines_for(text, "Replayed") & mods
    lines = text.splitlines()
    done = bool(lines) and "Build completed successfully" in lines[-1]
    bad = list(problems)
    for m in sorted(changed):
        if m not in compiled or m in replayed:
            bad.append(f"changed module not rebuilt (stale cache used): {m}"
                       + (" (Replayed)" if m in replayed else " (no Built line)"))
    for m in sorted(imp):
        if m in replayed:
            bad.append(f"importer of a changed module was Replayed: {m}")
        elif done and m not in compiled:
            bad.append(f"importer of a changed module not rebuilt in a successful build: {m}")
    for m in sorted(compiled - changed - imp):
        bad.append(f"pinned module was rebuilt although neither it nor an import changed: {m}")
    print(f"runcheck: {len(changed)} changed module(s) {sorted(changed)}, {len(imp)} importer(s), "
          f"{len(compiled)} pinned module(s) compiled, build {'completed' if done else 'did not complete'}")
    for b in bad:
        print(f"BAD {b}")
    if not bad:
        print("OK every changed module and importer was compiled, and no other pinned module")
    return 1 if bad else 0


def main(argv):
    if len(argv) == 4 and argv[1] == "manifest":
        return cmd_manifest(argv[2], argv[3])
    if len(argv) == 4 and argv[1] == "verify":
        return cmd_verify(argv[2], argv[3])
    if len(argv) == 5 and argv[1] == "runcheck":
        return cmd_runcheck(argv[2], argv[3], argv[4])
    if len(argv) == 4 and argv[1] == "logcheck":
        return cmd_logcheck(argv[2], argv[3])
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
