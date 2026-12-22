#!/usr/bin/env python3
"""The cache checks of the third registration (CONFIRMATION-3.md, PR4 and R-cache).

Usage:
  cachecheck.py manifest CACHE
      Print the content manifest of CACHE: one line `<sha256>  <path>` per regular file, the path
      relative to CACHE, sorted by bytes. Exits 1 when CACHE holds a symbolic link, a special
      file or an empty directory (the manifest would not describe it).
  cachecheck.py hashargs CACHE SRC
      Print the arguments for confirmation-3/LakeHash.lean, one per line: `text:<source>` for
      the source at SRC of every module trace in CACHE, `text:<file>` for every file named by
      `--text FILE...` after SRC, and `bin:<artifact>` for every artifact with a `.hash` file.
  cachecheck.py traces CACHE SRC HASHES MUTANTS...
      HASHES is LakeHash.lean's output for the arguments of `hashargs` (and for MUTANTS, the
      mutated and probe texts of Select.lean). Checks (b):
        - every module trace in CACHE names a module whose source exists at SRC (the E′ tree),
          and records, as the hash of its source text, Lake's hash of that file at SRC;
        - no module trace records the source hash of any file in MUTANTS;
        - every `.hash` file holds Lake's hash of its artifact, and every output a module trace
          names (`<hash>.olean`, `.ilean`, `.c`) is the hash of the artifact next to it;
        - no path of CACHE belongs to a trial package (OfferTrial, research/), and every module
          trace is of a module of the packages `evidentc` or `evident`.
  cachecheck.py probe LOG SRC
      Checks (a): the modules LOG shows as compiled (`] Built <module>`) are exactly
      Evidentc.Realization.Select and the modules of SRC that import it, directly or not.
  cachecheck.py runlogs OUT
      The post-run check R-cache: in every mutation's build log OUT/<k>/build.log, in tool E's
      self-test build of its scratch change, and in the builds of comb Ep (OUT/Ep/build.log) and
      P1b′ (OUT/E/build.log), Lake compiled Evidentc.Realization.Select (a `Built` or `Building`
      line, no `Replayed` line); a trial package build log exists for comb main,
      comb Ep and every mutation with which the library built; in each, the trial modules
      OfferTrial.T5Cands and (except at main) OfferTrial.T6 and OfferTrial.T6Scratch were
      compiled, and no OfferTrial module was replayed.

Prints `OK <what>` or `BAD <what>` per check and exits 0 only when every check is OK.
"""
import hashlib
import json
import os
import re
import stat
import sys
from pathlib import Path

LIB = {".lake/build/lib/lean": "", "std/.lake/build/lib/lean": "std/"}


def manifest(cache):
    bad, rows = 0, []
    for root, dirs, files in os.walk(cache):
        rel_root = os.path.relpath(root, cache)
        if not dirs and not files and rel_root != ".":
            print(f"empty directory: {rel_root}", file=sys.stderr); bad += 1
        for n in dirs + files:
            p = os.path.join(root, n)
            st = os.lstat(p)
            rel = os.path.relpath(p, cache)
            if stat.S_ISLNK(st.st_mode):
                print(f"symbolic link: {rel}", file=sys.stderr); bad += 1
            elif n in files and not stat.S_ISREG(st.st_mode):
                print(f"special file: {rel}", file=sys.stderr); bad += 1
            elif n in files:
                h = hashlib.sha256(Path(p).read_bytes()).hexdigest()
                rows.append((rel.encode("utf-8"), f"{h}  {rel}"))
    for _, line in sorted(rows):
        print(line)
    return 1 if bad or not rows else 0


def module_traces(cache):
    """(trace path, module name, source path relative to the repository) for each module trace."""
    out = []
    for lib, pkg in LIB.items():
        base = Path(cache) / lib
        for t in sorted(base.rglob("*.trace")):
            rel = t.relative_to(base).with_suffix("")
            out.append((t, ".".join(rel.parts), pkg + str(rel) + ".lean"))
    return out


def hashed_artifacts(cache):
    return sorted(p for p in Path(cache).rglob("*.hash"))


def hashargs(cache, src, extra):
    for _, _, s in module_traces(cache):
        print(f"text:{Path(src) / s}")
    for f in extra:
        print(f"text:{f}")
    for h in hashed_artifacts(cache):
        print(f"bin:{str(h)[:-len('.hash')]}")
    return 0


def leaves(x):
    """The [caption, hash] pairs of a trace's inputs, at any depth."""
    if isinstance(x, list) and len(x) == 2 and isinstance(x[0], str) and isinstance(x[1], str):
        yield x[0], x[1]
    elif isinstance(x, list) and len(x) == 2 and isinstance(x[0], str) and isinstance(x[1], list):
        for y in x[1]:
            yield from leaves(y)
    elif isinstance(x, list):
        for y in x:
            yield from leaves(y)


def traces(cache, src, hashes_file, mutants):
    lake = {}
    for line in open(hashes_file, encoding="utf-8").read().splitlines():
        h, mode, f = line.split("  ", 2)
        lake[(mode, f)] = h
    bad = 0

    def report(ok, what):
        nonlocal bad
        print(("OK " if ok else "BAD ") + what)
        bad += not ok

    mods = module_traces(cache)
    mutant_hashes = {lake.get(("text", m)) for m in mutants}
    report(None not in mutant_hashes and len(mutant_hashes) == len(mutants),
           f"the {len(mutants)} mutated and probe texts of Select.lean have distinct Lake hashes")
    n_src = n_mut = n_out = 0
    for t, mod, s in mods:
        data = json.load(open(t, encoding="utf-8"))
        srcfile = Path(src) / s
        want = lake.get(("text", str(srcfile)))
        pkg_rel = s[len("std/"):] if s.startswith("std/") else s
        recs = [h for cap, h in leaves(data.get("inputs", [])) if cap.endswith("/" + pkg_rel)]
        if not srcfile.is_file() or want is None:
            print(f"{mod}: no source {s} at E′"); n_src += 1; continue
        if recs != [want]:
            print(f"{mod}: recorded source hash {recs}, Lake's hash of E′'s {s} is {want}"); n_src += 1
        if mod == "Evidentc.Realization.Select" or set(recs) & mutant_hashes:
            if set(recs) & mutant_hashes:
                print(f"{mod}: records the hash of a mutated or probe text"); n_mut += 1
        names = [cap for cap, _ in leaves(data.get("inputs", [])) if cap.startswith("Module.name: ")]
        if names != [f"Module.name: {mod}"]:
            print(f"{mod}: the trace names {names}"); n_src += 1
        outs = data.get("outputs", {})
        lib_dir = t.parent
        stem = t.name[: -len(".trace")]
        ir_dir = Path(str(t.parent).replace("/build/lib/lean", "/build/ir"))
        for key, path in (("o", lib_dir / f"{stem}.olean"), ("i", lib_dir / f"{stem}.ilean"),
                          ("c", ir_dir / f"{stem}.c")):
            v = outs.get(key)
            v = v[0] if isinstance(v, list) and v else v
            if not isinstance(v, str):
                print(f"{mod}: the trace names no output '{key}'"); n_out += 1; continue
            got = lake.get(("bin", str(path)))
            if v.split(".")[0] != got:
                print(f"{mod}: output '{key}' is {v}, Lake's hash of {path.name} is {got}"); n_out += 1
    report(mods and n_src == 0,
           f"each of the {len(mods)} module traces records, as its source, Lake's hash of the file at E′")
    report(n_mut == 0, "no module trace records the hash of a mutated or probe text of Select.lean")
    report(n_out == 0, "every output a module trace names is the hash of the artifact on disk")
    n_hash = 0
    arts = hashed_artifacts(cache)
    for h in arts:
        a = str(h)[: -len(".hash")]
        if open(h, encoding="utf-8").read().strip() != lake.get(("bin", a)):
            print(f"{a}: its .hash file differs from Lake's hash of its bytes"); n_hash += 1
    report(arts and n_hash == 0, f"each of the {len(arts)} .hash files holds Lake's hash of its artifact")
    trial = [str(p.relative_to(cache)) for p in Path(cache).rglob("*") if re.search(r"OfferTrial|research", str(p.relative_to(cache)))]
    report(not trial, "no path of the cache belongs to a trial package (OfferTrial, research/)")
    foreign = [m for _, m, _ in mods if not (m == "Evidentc" or m.startswith("Evidentc.") or m == "Evident"
                                             or m.startswith(("Evident.", "EvidentStd")))]
    report(not foreign, "every module trace is of a module of evidentc or evident")
    return 1 if bad else 0


IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z_][\w.]*)", re.M)


def importers(src):
    """module -> set of modules it imports, for the .lean files of the root package and std."""
    graph = {}
    for base, prefix in ((Path(src), "Evidentc"), (Path(src) / "std", "Evident")):
        files = [base / f"{prefix}.lean"] + sorted((base / prefix).rglob("*.lean"))
        if prefix == "Evident":
            files += [base / "EvidentStd.lean"] + sorted((base / "EvidentStd").rglob("*.lean"))
        for f in files:
            if not f.is_file():
                continue
            mod = ".".join(f.relative_to(base).with_suffix("").parts)
            graph[mod] = set(IMPORT.findall(f.read_text(encoding="utf-8")))
    return graph


def probe(log, src):
    graph = importers(src)
    target = "Evidentc.Realization.Select"
    want = {target}
    changed = True
    while changed:
        changed = False
        for m, imps in graph.items():
            if m not in want and imps & want:
                want.add(m); changed = True
    text = open(log, encoding="utf-8").read()
    built = set(re.findall(r"\] Built ([\w.]+)", text))
    print(f"compiled by the probe build: {len(built)} modules; Select and its importers at E′: {len(want)}")
    for m in sorted(built ^ want):
        print(f"  {'compiled, not an importer of Select' if m in built else 'an importer of Select, not compiled'}: {m}")
    ok = built == want and target in built
    print(("OK " if ok else "BAD ") + "the probe build compiled exactly Select and every module that imports it")
    return 0 if ok else 1


def runlogs(out):
    bad = 0

    def report(ok, what):
        nonlocal bad
        print(("OK " if ok else "BAD ") + what)
        bad += not ok

    sel = "Evidentc.Realization.Select"
    for k in ["L6", "L7", "L8", "K1", "K2", "K3"]:
        f = Path(out) / k / "build.log"
        if not f.is_file():
            report(False, f"{k}: no build log"); continue
        t = f.read_text(encoding="utf-8", errors="replace")
        compiled = re.search(rf"\] (Built|Building) {re.escape(sel)}\b", t) is not None
        replayed = re.search(rf"\] Replayed {re.escape(sel)}\b", t) is not None
        report(compiled and not replayed, f"{k}: Lake compiled the mutated {sel} (not replayed)")
    for label, name in (("tool E self-test (its scratch change)", "selftest-scratch-build.log"),
                        ("comb Ep", "Ep/build.log"), ("P1b′ (E)", "E/build.log")):
        f = Path(out) / name
        t = f.read_text(encoding="utf-8", errors="replace") if f.is_file() else ""
        compiled = re.search(rf"\] (Built|Building) {re.escape(sel)}\b", t) is not None
        replayed = re.search(rf"\] Replayed {re.escape(sel)}\b", t) is not None
        report(compiled and not replayed, f"{label}: Lake compiled {sel} (not replayed)")
    for d in ["main", "Ep", "L6", "L7", "L8", "K1", "K2", "K3"]:
        f = Path(out) / d / "trial-build.log"
        built = Path(out) / d / "built"
        must = d in ("main", "Ep") or (built.is_file() and built.read_text().strip() == "yes")
        if not f.is_file():
            report(not must, f"{d}: no trial package build log"
                   + (" although the step builds one" if must else " (the library did not build with the mutation)"))
            continue
        t = f.read_text(encoding="utf-8", errors="replace")
        need = ["OfferTrial.T5Cands"] + ([] if d == "main" else ["OfferTrial.T6", "OfferTrial.T6Scratch"])
        missing = [m for m in need if not re.search(rf"\] (Built|Building) {re.escape(m)}\b", t)]
        replayed = re.findall(r"\] Replayed (OfferTrial\.[\w.]+)", t)
        report(not missing and not replayed,
               f"{d}: the trial package was compiled ({', '.join(need)}), no trial module replayed"
               + (f"; missing {missing}" if missing else "") + (f"; replayed {replayed}" if replayed else ""))
    return 1 if bad else 0


def main(argv):
    if len(argv) == 3 and argv[1] == "manifest":
        return manifest(argv[2])
    if len(argv) >= 4 and argv[1] == "hashargs":
        extra = argv[5:] if len(argv) > 4 and argv[4] == "--text" else []
        return hashargs(argv[2], argv[3], extra)
    if len(argv) >= 6 and argv[1] == "traces":
        return traces(argv[2], argv[3], argv[4], argv[5:])
    if len(argv) == 4 and argv[1] == "probe":
        return probe(argv[2], argv[3])
    if len(argv) == 3 and argv[1] == "runlogs":
        return runlogs(argv[2])
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
