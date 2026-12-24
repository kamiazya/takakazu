#!/usr/bin/env python3
"""Manifest, verification and log checks of the pinned-cache kit. Run with `python3 -I`.

SHA256 below is always the registered SHA-256 of CACHE/manifest.txt. Every command that reads
the manifest reads its bytes once, refuses unless their SHA-256 equals SHA256, and parses
exactly those bytes. The manifest must be a regular file, not a symbolic link.

Usage:
  cachekit.py manifest CACHE CHECKOUT
      Print the manifest of CACHE (a directory holding `.lake` and optionally `std/.lake`) as
      pinned for CHECKOUT. Lines, in this order:
        format cache-kit-manifest 3
        commit <40-hex HEAD of CHECKOUT>
        checkout-root <absolute real path of CHECKOUT>
                                     the cache is bound to this root (README.md, "Paths")
        lean-toolchain <the line of CHECKOUT/lean-toolchain>
        meta <sha256>  <path>        lean-toolchain, lake-manifest.json, and the same files
                                     under std/ when present
        toolchain <sha256>  <path>   the toolchain's binaries (TOOLCHAIN_FILES), relative to the
                                     toolchain directory that elan uses for that line
        module <Name>                every module that the pin must hold (EXPECTED_LIBRARIES),
                                     from the library files of CHECKOUT (`tests/library/
                                     boundary.py modules`, run on CHECKOUT), sorted
        file <sha256>  <path>        every regular file under CACHE/.lake and CACHE/std/.lake,
                                     sorted by the bytes of the path
      Exits 1 (printing nothing on stdout) on any problem of `layout` below, and unless the
      modules with a `.trace` under build/lib/lean in the cache are exactly the `module` lines,
      each with a `.olean` there.
  cachekit.py verify CACHE CHECKOUT SHA256 [PKG_DIR]
      Compute the manifest as above and compare it with the registered manifest. Every line
      that differs, is missing or is extra is printed as `BAD <reason>`. Also refused: a change
      to a tracked file of CHECKOUT; an untracked or ignored file outside .lake and std/.lake
      that can change what Lake builds (BUILD_INPUT: a `.lean`, `.olean` or `.ilean` file, a
      lakefile, a lake-manifest.json or a lean-toolchain), and every untracked or ignored
      symbolic link and nested git work tree (an entry that git lists ending in `/`); and an elan that resolves `lake` in
      CHECKOUT to another toolchain directory than the manifest's line names. Exits 0 only when
      nothing differs. With PKG_DIR (the post-run stamp check), untracked files under PKG_DIR/
      (the trial package that the run created) are not counted as build inputs.
  cachekit.py verify-copy CACHE CHECKOUT SHA256
      After the cache was copied into CHECKOUT: the files of CHECKOUT/.lake and
      CHECKOUT/std/.lake must equal the manifest's `file` lines exactly (same paths, same
      SHA-256, no file missing, no extra file, no symbolic link, no special file).
  cachekit.py verify-after CACHE CHECKOUT SHA256 [PKG_DIR]
      After a command ran in CHECKOUT (prerun.sh's post-run check): every `file` line of the
      manifest must still hold in CHECKOUT (same path, same SHA-256: no pinned file removed,
      replaced or altered). Files that the manifest does not list may have been created (for
      example check.sh's `lake build` in std/ writes EvidentStd), and each is printed as
      `new file: <path>`. Every other `.lake` directory under CHECKOUT (for example
      PKG_DIR/.lake; `.lake/packages/*/.lake` is inside `.lake`) is walked too, and each of
      its files and links is printed as `new file` or `new link`. A new file or link anywhere
      in these trees is refused when it shadows a pinned module: it lies under a
      `.lake/build/lib/lean/` and its module name (the path after that, without a module
      artifact suffix of Lake v4.36.0, MODULE_SUFFIX, dots for slashes) is a `module` line of
      the manifest. A package that the run builds reads its imports through the
      `build/lib/lean` directories of the packages it depends on, so a file under a
      `build/lib/lean` with a pinned module's name could be read instead of the pinned one.
      Refused as well: a symbolic link anywhere in `.lake` and `std/.lake`, any `.lake` of
      CHECKOUT that is a link, any link inside another `.lake`, `std` as a link, and PKG_DIR or
      a directory above it as a link (os.walk does not follow links, so what is behind one
      would not be seen). Special files in `.lake` and `std/.lake` are refused; an empty
      directory there is printed as a note.
  cachekit.py logcheck CACHE SHA256 LOG
      The post-run log check of an unchanged checkout: there is at least one Lake build section
      (LOG_FORMAT), every section ended with a success line, no job line is outside a section,
      and no pinned module (a `.trace` under build/lib/lean in the manifest) has a `Built` or
      `Building` job line. `Replayed` lines are allowed. In the runs recorded here, Lake printed
      `Replayed` for up-to-date modules that had stored messages.
  cachekit.py runcheck CACHE SHA256 CHECKOUT LOG
      The post-run check for a run that may have changed sources (prototype 2 check 4; it also
      decides the probe, check 2). The changed modules are the pinned modules whose source in
      CHECKOUT differs from the pinned commit. Their importers are read from the `import` lines
      in CHECKOUT. BAD when any of these holds:
        - LOG has no Lake build section, or has job lines outside a section;
        - nothing changed and a section did not end with a success line;
        - a changed module has no `Built`/`Building` line, or has a `Replayed` line (a stale
          cache was used);
        - an importer was `Replayed`, or was not compiled although every section succeeded;
        - any other pinned module was compiled;
        - a tracked build configuration or artifact file differs (a lakefile, lake-manifest.json,
          lean-toolchain, an `.olean` or `.ilean`), or a tracked `.lean` of a library (a
          `[[lean_lib]]` of a lakefile) that the cache does not pin;
        - a file that tests/library/check.sh runs or reads (CHECK_INPUT: anything under
          tests/library/, scripts/check-axioms.py, scripts/lean-mem.py) differs from the pinned
          commit or is new and not ignored. This is refused, not passed with a note: a run with
          a changed check is not the check that the comparison was made for, and runcheck cannot
          run the full check itself. Run the full check without the cache instead;
        - a new `.lean` file exists outside a trial path.
      A tracked change outside every library and outside CHECK_INPUT (for example under docs/)
      is printed as a note: no Lake target of the lakefiles reads it, so no module may be
      rebuilt for it.
  cachekit.py replay CACHE SHA256 CHECKOUT OUTDIR [MODULE...]
      Kernel replay of the restored build: `lake env leanchecker --fresh <Module>` in CHECKOUT,
      once per pinned module of the registered manifest (or per MODULE given), sequentially. Each
      run's output goes to OUTDIR/<Module>.log, and OUTDIR/replay.tsv records the exit code, wall
      time and peak RSS. Any nonzero exit fails, and a death by a signal is reported as a crash.
      Neither is ever a pass.

LOG_FORMAT, read from the source of the Lake that toolchain v4.36.0 ships
(Lake/Build/Run.lean, `reportJob` and `reportResult`; Lake/CLI/Main.lean), and observed in the
recorded logs:
  - job line:   `<icon> [<n>/<m>]( (Optional))? <verb> <caption>`, for example
                `✔ [12/249] Built Evidentc.Fingerprint (1.2s)`;
  - end lines:  `Build completed successfully (<n> job[s]).`, `All targets up-to-date (<n>
                job[s]).` and `Nothing to build.` (success); `Some required targets logged
                failures:` (failure), and `error: build failed` (failure, unless it directly
                follows a failure end line with no job line between, as the CLI prints it);
  - a section is the text between the previous end line (or the start of LOG) and an end line.
    Only the job lines of sections are read. A job line after the last end line means an
    unterminated build. Text outside job lines, such as messages and other programs' output,
    is ignored.
"""
import hashlib
import os
import re
import stat
import subprocess
import sys
import time
from pathlib import Path

FORMAT = "format cache-kit-manifest 3"
CACHE_DIRS = (".lake", "std/.lake")
KIT_FILES = {"manifest.txt", "build.log", "pin.log"}
META_FILES = ("lean-toolchain", "lake-manifest.json", "std/lean-toolchain", "std/lake-manifest.json")
# A path of a trial package (trial 7's OfferTrial, anything under research/) never belongs in a
# pinned library cache (ANALYSIS.md 4.4: "They must hold no trial-package path").
TRIAL_PATH = re.compile(r"OfferTrial|(^|/)research(/|$)")
TOOLCHAIN_FILES = ("bin/lean", "bin/lake", "lib/lean/libleanshared.so", "lib/lean/libLake_shared.so")
# Files that tests/library/check.sh runs or reads besides the library sources and lakefiles.
CHECK_INPUT = re.compile(r"^(tests/library/|scripts/(check-axioms|lean-mem)\.py$)")
# The libraries that pin.sh's `lake build` at the root builds: its default target Evidentc
# (by its globs) and the Evident modules it imports. EvidentStd, a default target of std/ only,
# is not built (records/COMPARISON.md, "Finding"). The `module` lines are the modules of these
# libraries that boundary.py finds from their files; any other set in the cache is refused.
EXPECTED_LIBRARIES = ("Evident", "Evidentc")
BUILD_INPUT = re.compile(r"(\.(lean|olean|ilean)|(^|/)(lakefile\.(lean|toml)|lake-manifest\.json|lean-toolchain))$")
JOB = re.compile(r"^\S+ \[\d+/\d+\](?: \(Optional\))? (\w+) (\S+)")
END_OK = re.compile(r"^(Build completed successfully \(\d+ jobs?\)\.|All targets up-to-date \(\d+ jobs?\)\.|"
                    r"Nothing to build\.)$")
END_FAIL = re.compile(r"^Some required targets logged failures:$")
CLI_FAIL = re.compile(r"^error: build failed$")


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


def git_paths(checkout, *args):
    """(exit code, paths) of a git command run with -z: NUL-separated, never quoted."""
    r = subprocess.run(["git", "-C", str(checkout), *args, "-z"], capture_output=True)
    return r.returncode, [f for f in r.stdout.decode("utf-8", "surrogateescape").split("\0") if f]


def kind(path):
    """'link', 'dir', 'file', 'other' or 'missing', without following a symbolic link."""
    try:
        m = os.lstat(path).st_mode
    except FileNotFoundError:
        return "missing"
    return "link" if stat.S_ISLNK(m) else "dir" if stat.S_ISDIR(m) else "file" if stat.S_ISREG(m) else "other"


def read_manifest(cache, registered):
    """(lines, problems): the registered manifest's bytes, read once, hashed, then parsed."""
    p = Path(cache) / "manifest.txt"
    if not re.fullmatch(r"[0-9a-f]{64}", registered or ""):
        return [], ["the registered manifest SHA-256 is not 64 lower-case hex digits"]
    if kind(cache) != "dir":
        return [], [f"the cache {cache} is a {kind(cache)}, not a directory"]
    if kind(p) != "file":
        return [], [f"manifest.txt is a {kind(p)}, not a regular file"]
    data = p.read_bytes()
    got = hashlib.sha256(data).hexdigest()
    if got != registered:
        return [], [f"manifest.txt has SHA-256 {got}, not the registered {registered}"]
    return data.decode("utf-8").splitlines(), []


def tree_files(root, dirs):
    """Sorted (path, sha256) of the regular files under ROOT/<d> for d in DIRS, and problems."""
    problems, rows = [], []
    root = Path(root)
    for d in dirs:
        base = root / d
        k = kind(base)
        if k == "missing":
            continue
        if k != "dir":
            problems.append(f"{d} is a {k}, not a directory")
            continue
        for top, subdirs, files in os.walk(base):
            if not subdirs and not files:
                problems.append(f"empty directory: {os.path.relpath(top, root)}")
            for n in subdirs + files:
                p = os.path.join(top, n)
                rel = os.path.relpath(p, root)
                k = kind(p)
                if re.search(r"\s", rel):
                    problems.append(f"path with white space: {rel!r}")
                elif TRIAL_PATH.search(rel):
                    problems.append(f"trial path in the cache: {rel}")
                elif k == "link":
                    problems.append(f"symbolic link: {rel}")
                elif n in files and k != "file":
                    problems.append(f"special file: {rel}")
                elif n in files:
                    rows.append((rel, sha256(p)))
    rows.sort(key=lambda r: r[0].encode("utf-8"))
    return rows, problems


def layout(cache):
    """Problems of the cache's own layout: no link anywhere, nothing unexpected."""
    cache = Path(cache)
    k = kind(cache)
    if k != "dir":
        return [f"the cache {cache} is a {k}, not a directory"]
    problems = []
    for top in sorted(os.listdir(cache)):
        t = kind(cache / top)
        if top in (".lake", "std"):
            if t != "dir":
                problems.append(f"{top} is a {t}, not a directory")
        elif top in KIT_FILES:
            if t != "file":
                problems.append(f"{top} is a {t}, not a regular file")
        else:
            problems.append(f"unexpected entry at the cache's top level: {top}")
    if kind(cache / ".lake") != "dir":
        problems.append("the cache has no .lake directory")
    if kind(cache / "std") == "dir":
        for n in sorted(os.listdir(cache / "std")):
            if n != ".lake":
                problems.append(f"unexpected entry in std/: {n}")
    return problems


def cache_files(cache):
    """Sorted (path, sha256) of the cache's files, or (None, problems)."""
    problems = layout(cache)
    if problems:
        return None, problems
    rows, problems = tree_files(cache, CACHE_DIRS)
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
    expected, ep = expected_modules(checkout)
    problems += ep
    lines += [f"module {m}" for m in expected]
    rows, cp = cache_files(cache)
    problems += cp
    for rel, h in rows or []:
        lines.append(f"file {h}  {rel}")
    if rows is not None and not rows:
        problems.append("the cache holds no file")
    if rows is not None and not ep:
        problems += module_problems(expected, [f"file {h}  {rel}" for rel, h in rows])
    return lines, problems


def expected_modules(checkout):
    """(sorted modules of EXPECTED_LIBRARIES found from CHECKOUT's files, problems)."""
    script = Path(checkout) / "tests/library/boundary.py"
    if kind(script) != "file":
        return [], [f"no regular file {script}: the expected modules cannot be listed"]
    r = subprocess.run([sys.executable, "-I", str(script), "modules", str(checkout)], capture_output=True, text=True)
    mods = sorted(m for m in r.stdout.split() if m.split(".")[0] in EXPECTED_LIBRARIES)
    if r.returncode != 0 or not mods:
        return [], [f"boundary.py modules failed or listed no expected module (exit {r.returncode})"]
    return mods, []


def module_problems(expected, file_lines):
    """The cache must hold exactly the expected modules: a `.trace` and a `.olean` for each."""
    pinned = pinned_modules(file_lines)
    oleans = {re.sub(r"^file [0-9a-f]{64}  (?:std/)?\.lake/build/lib/lean/", "", l) for l in file_lines}
    bad = [f"expected module not in the cache: {m}" for m in sorted(set(expected) - pinned)]
    bad += [f"module in the cache but not expected: {m}" for m in sorted(pinned - set(expected))]
    bad += [f"expected module without a .olean: {m}" for m in sorted(set(expected) & pinned)
            if m.replace(".", "/") + ".olean" not in oleans]
    return bad


def key(line):
    """The identity of a line: its kind, and its path for meta, toolchain and file lines."""
    k = line.split(" ", 1)[0]
    if k in ("meta", "toolchain", "file"):
        return (k, line.split("  ", 1)[1] if "  " in line else line)
    if k == "module":
        return (k, line)
    return (k,)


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


def untracked_inputs(checkout, allowed=None):
    """Untracked or ignored files outside .lake and std/.lake (and ALLOWED/, the trial package
    after the run) that can change what is built."""
    r = subprocess.run(["git", "-C", str(checkout), "ls-files", "--others", "-z"], capture_output=True)
    if r.returncode != 0:
        return [f"cannot list the untracked files of {checkout}"]
    out = []
    for f in r.stdout.decode("utf-8", "replace").split("\0"):
        if not f or f.startswith((".lake/", "std/.lake/")) or (allowed and f.startswith(allowed + "/")):
            continue
        if f.endswith("/"):
            # git lists a nested work tree (a directory with its own .git) as one entry ending
            # in `/`, without its files; what it holds is not seen, so it is refused.
            out.append(f"an untracked nested git work tree in the checkout: {f}")
        elif kind(Path(checkout) / f) == "link":
            # A link is listed as one entry; a link to a directory hides the files behind it
            # (Lake builds them by a library's globs), so every untracked link is refused.
            out.append(f"an untracked or ignored symbolic link in the checkout: {f}")
        elif BUILD_INPUT.search(f):
            out.append(f"an untracked or ignored build input in the checkout: {f}")
    return out


def compare(want, got):
    bad, wk, gk = [], {}, {}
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
                "format": "format", "module": "expected module"}.get(k[0], k[0])
        if g is None:
            bad.append(f"{what} in the manifest but not found now: {w}")
        elif w is None:
            bad.append(f"{what} found now but not in the manifest: {g}")
        else:
            bad.append(f"{what} differs: manifest `{w}`, now `{g}`")
    return bad


def report(bad, ok):
    for b in bad:
        print(f"BAD {b}")
    if bad:
        print(f"REFUSED: {len(bad)} problem(s)")
        return 1
    print(f"OK {ok}")
    return 0


def cmd_verify(cache, checkout, registered, allowed=None):
    want, bad = read_manifest(cache, registered)
    if bad:
        return report(bad, "")
    got, problems = compute(cache, checkout)
    bad += problems
    if not want or want[0] != FORMAT:
        bad.append("the manifest's first line is not the kit's format line")
    bad += compare(want, got)
    rc, out = git(checkout, "status", "--porcelain", "--untracked-files=no")
    if rc != 0 or out:
        bad.append(f"the checkout has changes to tracked files: {out.splitlines()[:5]}")
    bad += untracked_inputs(checkout, allowed)
    if not bad:
        # Only reached when the checkout's toolchain line equals the manifest's: elan downloads nothing.
        tc = next(l.split(" ", 1)[1] for l in want if l.startswith("lean-toolchain "))
        r = subprocess.run(["elan", "which", "lake"], cwd=checkout, capture_output=True, text=True)
        if r.returncode != 0 or r.stdout.strip() != str(toolchain_dir(tc) / "bin/lake"):
            bad.append(f"elan resolves lake to {r.stdout.strip()!r}, not {toolchain_dir(tc) / 'bin/lake'}")
    return report(bad, f"the cache and the checkout equal the manifest ({len(want)} lines, sha256 {registered})")


def cmd_verify_copy(cache, checkout, registered):
    want, bad = read_manifest(cache, registered)
    if bad:
        return report(bad, "")
    files = [l for l in want if l.startswith("file ")]
    rows, problems = tree_files(checkout, CACHE_DIRS)
    bad = problems + compare(files, [f"file {h}  {rel}" for rel, h in rows])
    if not files:
        bad.append("the manifest lists no file")
    return report(bad, f"the copy in the checkout equals the manifest's {len(files)} files")


# The artifacts that Lake v4.36.0 writes per module under build/lib/lean (Lake/Config/Module.lean,
# `leanLibPath`: olean, olean.server, olean.private, ilean, ir.sig, ir, trace, ir.trace), each
# with or without a further `.hash`.
MODULE_SUFFIX = r"\.(?:olean(?:\.server|\.private)?|ilean|ir(?:\.sig|\.trace)?|trace)(?:\.hash)?"
MODULE_FILE = re.compile(r"(?:^|/)\.lake/build/lib/lean/(.+?)" + MODULE_SUFFIX + "$")


def other_lake_entries(checkout):
    """(files under every `.lake` directory of CHECKOUT other than CACHE_DIRS (and .git), links).
    The links are every `.lake` that is a link and every link inside a `.lake`: os.walk does not
    follow them, so what they point to would not be seen."""
    out, links = [], []
    for top, dirs, files in os.walk(checkout):
        rel_top = os.path.relpath(top, checkout)
        if rel_top == ".":
            dirs[:] = [d for d in dirs if d not in (".git", ".lake")]
        elif rel_top == "std":
            dirs[:] = [d for d in dirs if d != ".lake"]
        inside = rel_top.split(os.sep).count(".lake") > 0
        for n in dirs + files:
            p = os.path.join(top, n)
            rel = os.path.relpath(p, checkout)
            if kind(p) == "link" and (inside or n == ".lake"):
                links.append(rel)
            elif inside and n in files:
                out.append(rel)
    return sorted(out), sorted(links)


def cmd_verify_after(cache, checkout, registered, pkg_dir=None):
    want, bad = read_manifest(cache, registered)
    if bad:
        return report(bad, "")
    files = {key(l)[1]: l for l in want if l.startswith("file ")}
    expected = {l.split(" ", 1)[1] for l in want if l.startswith("module ")}
    rows, problems = tree_files(checkout, CACHE_DIRS)
    notes = [f"note: {p}" for p in problems if p.startswith("empty directory: ")]
    bad = [p for p in problems if not p.startswith("empty directory: ")]
    got = {rel: f"file {h}  {rel}" for rel, h in rows}
    for rel, line in files.items():
        if rel not in got:
            bad.append(f"pinned file missing after the command: {line}")
        elif got[rel] != line:
            bad.append(f"pinned file changed after the command: manifest `{line}`, now `{got[rel]}`")
    new = sorted(rel for rel in got if rel not in files)
    for rel in new:
        m = MODULE_FILE.search(rel)
        if m and m.group(1).replace("/", ".") in expected:
            bad.append(f"new file shadows the pinned module {m.group(1).replace('/', '.')}: {rel}")
        else:
            notes.append(f"new file: {rel}")
    others, links = other_lake_entries(checkout)
    bad += [f"symbolic link at or under a .lake: {rel}" for rel in links]
    for rel in others:
        new.append(rel)
        m = MODULE_FILE.search(rel)
        if m and m.group(1).replace("/", ".") in expected:
            bad.append(f"new file shadows the pinned module {m.group(1).replace('/', '.')}: {rel}")
        else:
            notes.append(f"new file: {rel}")
    # The trial package and the directories above it, and std/, must not be links: os.walk does
    # not follow a link, so a package behind one would not be read at all.
    parts = pkg_dir.split("/") if pkg_dir else []
    for i in range(len(parts)):
        rel = "/".join(parts[:i + 1])
        if kind(Path(checkout) / rel) == "link":
            bad.append(f"symbolic link at PKG_DIR or above it: {rel}")
    if kind(Path(checkout) / "std") == "link":
        bad.append("symbolic link: std")
    if not files or not expected:
        bad.append("the manifest lists no file or no module")
    for n in notes:
        print(n)
    return report(bad, f"every one of the manifest's {len(files)} files is unchanged; {len(new)} new file(s)")


def pinned_modules(lines):
    """Modules with a `.trace` under build/lib/lean in the manifest's file lines."""
    mods = set()
    for l in lines:
        m = re.fullmatch(r"file [0-9a-f]{64}  (?:std/)?\.lake/build/lib/lean/(.+)\.trace", l)
        if m:
            mods.add(m.group(1).replace("/", "."))
    return mods


def sections(text):
    """([(succeeded, [(verb, caption)])], job lines after the last end line) per LOG_FORMAT."""
    out, jobs = [], []
    for line in text.splitlines():
        m = JOB.match(line)
        if m:
            jobs.append((m.group(1), m.group(2)))
        elif END_OK.match(line) or END_FAIL.match(line):
            out.append((END_OK.match(line) is not None, jobs))
            jobs = []
        elif CLI_FAIL.match(line) and not (out and not out[-1][0] and not jobs):
            # The CLI's line after a failure report belongs to that section; alone, it ends one.
            out.append((False, jobs))
            jobs = []
    return out, jobs


def job_sets(secs, mods):
    jobs = [j for _, js in secs for j in js]
    compiled = {c for v, c in jobs if v in ("Built", "Building")} & mods
    replayed = {c for v, c in jobs if v == "Replayed"} & mods
    return compiled, replayed


def log_problems(secs, tail):
    bad = []
    if not secs:
        bad.append("the log has no Lake build section (no end line of LOG_FORMAT)")
    if tail:
        bad.append(f"{len(tail)} job line(s) after the last end line (an unterminated build)")
    return bad


def cmd_logcheck(cache, registered, log):
    lines, bad = read_manifest(cache, registered)
    if bad:
        return report(bad, "")
    mods = pinned_modules(lines)
    secs, tail = sections(Path(log).read_text(encoding="utf-8", errors="replace"))
    bad = log_problems(secs, tail)
    if not mods:
        bad.append("the manifest pins no module")
    bad += [f"a Lake build section did not succeed (section {i + 1})" for i, (ok, _) in enumerate(secs) if not ok]
    compiled, _ = job_sets(secs, mods)
    bad += [f"pinned module was rebuilt: {m}" for m in sorted(compiled)]
    return report(bad, f"no rebuilt job for any of the {len(mods)} pinned modules; "
                       f"{len(secs)} Lake build section(s), all succeeded")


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


def changed_modules(lines, checkout):
    """(pinned modules whose source in CHECKOUT differs from the pinned commit, problems)."""
    head = next((l.split(" ", 1)[1] for l in lines if l.startswith("commit ")), None)
    if head is None:
        return set(), ["the manifest names no commit"], []
    # -z: a non-ASCII path is printed as it is, not quoted; --no-renames: a rename is listed as
    # the old path (deleted) and the new one, not as the new one alone.
    rc, diff = git_paths(checkout, "diff", "--name-only", "--no-renames", head)
    rc2, new = git_paths(checkout, "ls-files", "--others", "--exclude-standard")
    if rc or rc2:
        return set(), [f"cannot compare {checkout} with the pinned commit {head}"], []
    mods = pinned_modules(lines)
    # Both candidate paths of each module, so a deleted or renamed pinned source still names it.
    paths = {p: m for m in mods for p in ("/".join(m.split(".")) + ".lean", "std/" + "/".join(m.split(".")) + ".lean")}
    libs = library_roots(checkout)
    changed, problems, notes = set(), [], []
    for f in diff:
        if CHECK_INPUT.search(f):
            problems.append(f"a file that tests/library/check.sh runs or reads differs: {f} "
                            "(refused: run the full check without the cache)")
        elif f in paths:
            changed.add(paths[f])
        elif BUILD_INPUT.search(f) and not f.endswith(".lean"):
            problems.append(f"a build configuration or artifact file differs: {f}")
        elif f.endswith(".lean") and is_library_source(f, libs):
            problems.append(f"a library source that the cache does not pin differs: {f}")
        else:
            notes.append(f"note: a tracked file outside every library differs (no Lake target reads it): {f}")
    for f in new:
        if CHECK_INPUT.search(f):
            problems.append(f"a new file where tests/library/check.sh reads: {f} "
                            "(refused: run the full check without the cache)")
        elif f.endswith(".lean") and not TRIAL_PATH.search(f):
            problems.append(f"a new module source outside a trial path: {f}")
    return changed, problems, notes


def library_roots(checkout):
    """{package directory prefix: library names}, from the `[[lean_lib]]` names of the lakefiles."""
    out = {}
    for prefix in ("", "std/"):
        f = Path(checkout) / prefix / "lakefile.toml"
        if f.is_file():
            out[prefix] = set(re.findall(r'\[\[lean_lib\]\]\s*\nname\s*=\s*"([^"]+)"', f.read_text(encoding="utf-8")))
    return out


def is_library_source(path, libs):
    """Whether PATH (relative to the checkout) is `<Lib>.lean` or under `<Lib>/` of a package."""
    for prefix, names in libs.items():
        if prefix and not path.startswith(prefix):
            continue
        rest = path[len(prefix):]
        if prefix == "" and any(rest.startswith(p) for p in libs if p):
            continue
        first = rest.split("/", 1)[0]
        if first.removesuffix(".lean") in names:
            return True
    return False


def crash_text(rc):
    """A nonzero exit of `lake env leanchecker`. When the child dies by signal N, lake may relay it
    as exit 128+N; no such exit occurs in this kit's committed records."""
    if rc < 0:
        return f"killed by signal {-rc} (a crash)"
    return f"exit {rc}" + (f" (the child probably died by signal {rc - 128}: a crash)" if rc > 128 else "")


def cmd_replay(cache, registered, checkout, outdir, *only):
    """Kernel replay: `lake env leanchecker --fresh <Module>` in CHECKOUT, once per pinned module."""
    lines, bad = read_manifest(cache, registered)
    if bad:
        return report(bad, "")
    pinned = sorted(pinned_modules(lines))
    targets = list(only) or pinned
    bad = [f"not a pinned module: {m}" for m in targets if m not in pinned]
    if not targets:
        bad.append("no module to replay")
    if os.path.lexists(outdir):
        bad.append(f"{outdir} exists")
    if bad:
        return report(bad, "")
    os.makedirs(outdir)
    rows, t0, peak = [], time.monotonic(), 0
    for m in targets:
        t = time.monotonic()
        with open(os.path.join(outdir, m + ".log"), "wb") as f:
            p = subprocess.Popen(["lake", "env", "leanchecker", "--fresh", m], cwd=checkout,
                                 stdout=f, stderr=subprocess.STDOUT)
            _, status, ru = os.wait4(p.pid, 0)
            p.returncode = os.waitstatus_to_exitcode(status)
        rc, rss = p.returncode, ru.ru_maxrss // 1024
        peak = max(peak, rss)
        rows.append((m, rc, time.monotonic() - t, rss))
        if rc != 0:
            bad.append(f"leanchecker --fresh {m}: " + crash_text(rc))
    with open(os.path.join(outdir, "replay.tsv"), "w", encoding="utf-8") as f:
        f.write("module\texit\twall_s\tpeak_rss_mib\n")
        for m, rc, w, rss in rows:
            f.write(f"{m}\t{rc}\t{w:.2f}\t{rss}\n")
    total = time.monotonic() - t0
    print(f"replay: {len(rows)} module(s), {len(rows) - len(bad)} exit 0, total {total:.1f} s, "
          f"peak RSS of one process {peak} MiB (details {outdir}/replay.tsv)")
    return report(bad, f"the kernel replayed every one of the {len(rows)} module(s) with exit 0")


def cmd_runcheck(cache, registered, checkout, log):
    """The post-run check of a build in CHECKOUT after the cache was copied in (README.md)."""
    lines, bad = read_manifest(cache, registered)
    if bad:
        return report(bad, "")
    mods = pinned_modules(lines)
    changed, problems, notes = changed_modules(lines, checkout)
    imp = importers_of(checkout, mods, changed)
    secs, tail = sections(Path(log).read_text(encoding="utf-8", errors="replace"))
    compiled, replayed = job_sets(secs, mods)
    done = bool(secs) and all(ok for ok, _ in secs)
    bad = problems + log_problems(secs, tail)
    if not changed and not done:
        bad.append("nothing changed, and the log shows no completed build (every section must end "
                   "with a success line)")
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
          f"{len(compiled)} pinned module(s) compiled, {len(secs)} Lake build section(s), "
          f"{'all succeeded' if done else 'not all succeeded'}")
    for n in notes:
        print(n)
    return report(bad, "every changed module and importer was compiled, and no other pinned module")


def main(argv):
    cmds = {("manifest", 4): cmd_manifest, ("verify", 5): cmd_verify, ("verify-copy", 5): cmd_verify_copy,
            ("verify-after", 5): cmd_verify_after, ("verify-after", 6): cmd_verify_after,
            ("verify", 6): cmd_verify,
            ("logcheck", 5): cmd_logcheck, ("runcheck", 6): cmd_runcheck}
    f = cmds.get((argv[1] if len(argv) > 1 else "", len(argv)))
    if len(argv) >= 6 and argv[1] == "replay":
        f = cmd_replay
    if f is None:
        print(__doc__, file=sys.stderr)
        return 2
    return f(*argv[2:])


if __name__ == "__main__":
    sys.exit(main(sys.argv))
