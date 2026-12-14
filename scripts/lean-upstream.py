#!/usr/bin/env python3
"""Compare the Lean toolchain and the Mathlib revision of this repository with the latest
upstream releases, and keep one issue open while the repository is behind.

Usage:
  lean-upstream.py report [REPO_ROOT]
  lean-upstream.py notify --repo OWNER/NAME [REPO_ROOT]
  lean-upstream.py self-test

`report` prints the comparison as Markdown and exits 0, behind or not (exit 2 when upstream
cannot be read). `notify` does the same and then, through `gh api` (GH_TOKEN from the
environment), opens an issue when the repository is behind, updates it when upstream moves
(with a comment, so that watchers are notified), and closes it when the repository has caught
up. It finds its issue by the marker MARKER in the body of an open issue, so it never touches
another issue.

What "behind" means. The repository moves its Lean toolchain and its Mathlib pins together, to
a Lean release for which Mathlib has published a tag of the same name (Mathlib tags `vX.Y.Z`
once it builds on Lean `vX.Y.Z`). The target is therefore the newest stable Lean tag (no
`-rc`) that leanprover-community/mathlib4 also has. The repository is behind when any tracked
`lean-toolchain` names an older Lean release, or any tracked `lake-manifest.json` pins
`mathlib` to an older tag. A Lean release that Mathlib has not tagged yet, and a release
candidate newer than the latest release, are reported for information only: neither can be
adopted together with Mathlib yet, so neither opens the issue.

Upstream is read with `git ls-remote --tags`, which needs no token and no API quota. The files
are the ones that `git ls-files` lists, so build directories and `.lake/packages` are not read.
"""

import json
import os
import re
import subprocess
import sys

LEAN_REMOTE = "https://github.com/leanprover/lean4.git"
MATHLIB_REMOTE = "https://github.com/leanprover-community/mathlib4.git"
MARKER = "<!-- lean-upstream -->"
TARGET_MARKER = re.compile(r"<!-- lean-upstream-target: (v[0-9][^ ]*) -->")
VERSION = re.compile(r"^v(\d+)\.(\d+)\.(\d+)(?:-rc(\d+))?$")
TOOLCHAIN = re.compile(r"^leanprover/lean4:(\S+)$")


def parse_version(tag):
    """(major, minor, patch, rc) with rc = None for a release, or None for any other name."""
    m = VERSION.match(tag)
    if not m:
        return None
    major, minor, patch, rc = m.groups()
    return (int(major), int(minor), int(patch), None if rc is None else int(rc))


def version_key(version):
    """Order versions so that every release candidate comes before its release."""
    major, minor, patch, rc = version
    return (major, minor, patch, 0 if rc is not None else 1, rc or 0)


def tag_name(version):
    major, minor, patch, rc = version
    return f"v{major}.{minor}.{patch}" + ("" if rc is None else f"-rc{rc}")


def tags_from_ls_remote(text):
    """The tag names of `git ls-remote --tags --refs` output."""
    tags = []
    for line in text.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[1].startswith("refs/tags/"):
            tags.append(parts[1][len("refs/tags/"):])
    return tags


def upstream_state(lean_tags, mathlib_tags):
    """The newest Lean release, the newest one that Mathlib has tagged (the target), and the
    newest release candidate when it is newer than every release."""
    lean = [v for v in map(parse_version, lean_tags) if v is not None]
    mathlib = {v for v in map(parse_version, mathlib_tags) if v is not None}
    releases = sorted((v for v in lean if v[3] is None), key=version_key)
    candidates = sorted((v for v in lean if v[3] is not None), key=version_key)
    if not releases:
        raise ValueError("no Lean release tag found upstream")
    with_mathlib = [v for v in releases if v in mathlib]
    if not with_mathlib:
        raise ValueError("no Lean release has a Mathlib tag of the same name")
    latest = releases[-1]
    target = with_mathlib[-1]
    rc = None
    if candidates and version_key(candidates[-1]) > version_key(latest):
        rc = candidates[-1]
    return {
        "latest": latest,
        "target": target,
        "rc": rc,
        "rc_in_mathlib": rc is not None and rc in mathlib,
    }


def read_pins(files):
    """files: (path, text) of tracked lean-toolchain and lake-manifest.json files. Returns the
    pins as (path, kind, value, version or None)."""
    pins = []
    for path, text in files:
        name = path.rsplit("/", 1)[-1]
        if name == "lean-toolchain":
            value = text.strip()
            m = TOOLCHAIN.match(value)
            version = parse_version(m.group(1)) if m else None
            pins.append((path, "lean", value, version))
        elif name == "lake-manifest.json":
            try:
                manifest = json.loads(text)
            except ValueError:
                pins.append((path, "mathlib", "(unreadable manifest)", None))
                continue
            for package in manifest.get("packages", []):
                if package.get("name") == "mathlib":
                    rev = package.get("inputRev") or package.get("rev") or ""
                    pins.append((path, "mathlib", rev, parse_version(rev)))
    return pins


def assess(pins, state):
    """Which pins are behind the target, which are not release versions, and whether the
    repository is behind."""
    target = version_key(state["target"])
    behind = [p for p in pins if p[3] is not None and version_key(p[3]) < target]
    other = [p for p in pins if p[3] is None]
    return {"behind": behind, "other": other, "is_behind": bool(behind)}


def summarize(pins):
    """Distinct values per kind, with the number of files that hold each."""
    counts = {}
    for _, kind, value, _ in pins:
        counts.setdefault(kind, {}).setdefault(value, 0)
        counts[kind][value] += 1
    return counts


def render(pins, state, result):
    target = tag_name(state["target"])
    lines = [MARKER, f"<!-- lean-upstream-target: {target} -->", ""]
    if result["is_behind"]:
        lines.append(
            f"Lean `{target}` has been released and Mathlib has a `{target}` tag, but this "
            "repository is still on an older version."
        )
    else:
        lines.append(f"This repository is on Lean `{target}`, the newest release that Mathlib has tagged.")
    lines += ["", "| | Version |", "|---|---|"]
    lines.append(f"| Newest Lean release | `{tag_name(state['latest'])}` |")
    lines.append(f"| Newest release with a Mathlib tag (target) | `{target}` |")
    if state["rc"] is not None:
        mathlib_rc = "yes" if state["rc_in_mathlib"] else "not yet"
        lines.append(f"| Newer release candidate (Mathlib tag: {mathlib_rc}) | `{tag_name(state['rc'])}` |")
    if version_key(state["latest"]) > version_key(state["target"]):
        lines += ["", f"Lean `{tag_name(state['latest'])}` is out, but Mathlib has not tagged it yet."]
    counts = summarize(pins)
    lines += ["", "In this repository:", ""]
    for kind, label in (("lean", "`lean-toolchain`"), ("mathlib", "`mathlib` in `lake-manifest.json`")):
        for value, n in sorted(counts.get(kind, {}).items()):
            lines.append(f"- {label}: `{value}` in {n} file{'s' if n != 1 else ''}")
    if result["behind"]:
        lines += ["", "Behind the target:", ""]
        for path, kind, value, _ in result["behind"]:
            lines.append(f"- `{path}` ({kind}): `{value}`")
    if result["other"]:
        lines += ["", "Not a release version (not compared):", ""]
        for path, kind, value, _ in result["other"]:
            lines.append(f"- `{path}` ({kind}): `{value}`")
    lines += [
        "",
        "Written by `scripts/lean-upstream.py` (workflow `lean-upstream`). It updates this issue "
        "when upstream moves and closes it once every pin is at the target.",
    ]
    return "\n".join(lines) + "\n"


def title(state):
    target = tag_name(state["target"])
    return f"Lean and Mathlib {target} are available"


def plan(issue, state, result, body):
    """What to do with the issue. issue is None or a dict with number, title, body. Returns a
    list of (action, payload): create, edit, comment, close."""
    target = tag_name(state["target"])
    if issue is None:
        return [("create", {"title": title(state), "body": body})] if result["is_behind"] else []
    if not result["is_behind"]:
        return [
            ("edit", {"body": body}),
            ("comment", f"Every pin is now at `{target}`. Closing."),
            ("close", None),
        ]
    m = TARGET_MARKER.search(issue.get("body") or "")
    actions = []
    if issue.get("body") != body or issue.get("title") != title(state):
        actions.append(("edit", {"title": title(state), "body": body}))
    if m is None or m.group(1) != target:
        actions.append(("comment", f"Upstream moved: the target is now `{target}`."))
    return actions


def git(root, *args):
    return subprocess.run(["git", "-C", root, *args], check=True, capture_output=True, text=True).stdout


def tracked_files(root):
    files = []
    for path in git(root, "ls-files", "-z").split("\0"):
        if path.rsplit("/", 1)[-1] in ("lean-toolchain", "lake-manifest.json"):
            with open(os.path.join(root, path), encoding="utf-8") as f:
                files.append((path, f.read()))
    return files


def remote_tags(url):
    out = subprocess.run(
        ["git", "ls-remote", "--tags", "--refs", url], check=True, capture_output=True, text=True, timeout=120
    ).stdout
    return tags_from_ls_remote(out)


def gh(*args, data=None):
    cmd = ["gh", "api", *args]
    if data is not None:
        cmd += ["--input", "-"]
    out = subprocess.run(
        cmd, check=True, capture_output=True, text=True, input=None if data is None else json.dumps(data)
    ).stdout
    return json.loads(out) if out.strip() else None


def find_issue(repo):
    for page in range(1, 11):
        issues = gh(f"repos/{repo}/issues?state=open&per_page=100&page={page}")
        for issue in issues:
            if "pull_request" not in issue and MARKER in (issue.get("body") or ""):
                return issue
        if len(issues) < 100:
            return None
    return None


def apply(repo, issue, actions):
    number = issue["number"] if issue else None
    for action, payload in actions:
        if action == "create":
            number = gh(f"repos/{repo}/issues", "-X", "POST", data=payload)["number"]
            print(f"opened issue #{number}")
        elif action == "edit":
            gh(f"repos/{repo}/issues/{number}", "-X", "PATCH", data=payload)
            print(f"updated issue #{number}")
        elif action == "comment":
            gh(f"repos/{repo}/issues/{number}/comments", "-X", "POST", data={"body": payload})
            print(f"commented on issue #{number}")
        elif action == "close":
            gh(f"repos/{repo}/issues/{number}", "-X", "PATCH", data={"state": "closed", "state_reason": "completed"})
            print(f"closed issue #{number}")


def compute(root):
    try:
        state = upstream_state(remote_tags(LEAN_REMOTE), remote_tags(MATHLIB_REMOTE))
    except (subprocess.SubprocessError, ValueError) as e:
        print(f"lean-upstream: cannot read upstream tags: {e}", file=sys.stderr)
        sys.exit(2)
    pins = read_pins(tracked_files(root))
    result = assess(pins, state)
    return state, result, render(pins, state, result)


def self_test():
    failures = []

    def check(name, got, want):
        if got != want:
            failures.append(f"{name}: got {got!r}, want {want!r}")

    check("parse release", parse_version("v4.36.0"), (4, 36, 0, None))
    check("parse rc", parse_version("v4.37.0-rc2"), (4, 37, 0, 2))
    for bad in ("4.36.0", "v4.36", "nightly-2026-01-01", "v4.36.0-nightly", "v4.36.0x"):
        check(f"parse {bad}", parse_version(bad), None)
    ordered = ["v4.9.0", "v4.10.0-rc1", "v4.10.0-rc2", "v4.10.0", "v4.10.1", "v5.0.0-rc1"]
    check(
        "order (numeric, rc before release)",
        sorted(reversed(ordered), key=lambda t: version_key(parse_version(t))),
        ordered,
    )
    check(
        "ls-remote",
        tags_from_ls_remote("abc\trefs/tags/v4.36.0\ndef\trefs/tags/nightly\n\nbad line here\n"),
        ["v4.36.0", "nightly"],
    )

    lean = ["v4.35.0", "v4.36.0", "v4.37.0-rc1", "v4.37.0-rc2", "nightly-2026-12-01"]
    s = upstream_state(lean, ["v4.35.0", "v4.36.0", "v4.37.0-rc1"])
    check("target", tag_name(s["target"]), "v4.36.0")
    check("latest", tag_name(s["latest"]), "v4.36.0")
    check("rc", tag_name(s["rc"]), "v4.37.0-rc2")
    check("rc not in mathlib", s["rc_in_mathlib"], False)
    lagging = upstream_state(lean + ["v4.37.0"], ["v4.36.0"])
    check("target waits for mathlib", tag_name(lagging["target"]), "v4.36.0")
    check("latest without mathlib", tag_name(lagging["latest"]), "v4.37.0")
    check("no rc older than the release", lagging["rc"], None)
    try:
        upstream_state(["v4.36.0"], ["v4.35.0"])
        failures.append("no common release: no error")
    except ValueError:
        pass

    manifest = json.dumps(
        {"packages": [{"name": "batteries", "inputRev": "v4.30.0"}, {"name": "mathlib", "inputRev": "v4.35.0"}]}
    )
    files = [
        ("lean-toolchain", "leanprover/lean4:v4.36.0\n"),
        ("a/lean-toolchain", "leanprover/lean4:v4.35.0\n"),
        ("b/lean-toolchain", "leanprover/lean4:nightly-2026-01-01\n"),
        ("a/lake-manifest.json", manifest),
        ("c/lake-manifest.json", json.dumps({"packages": [{"name": "mathlib", "inputRev": "master"}]})),
        ("d/lake-manifest.json", json.dumps({"packages": []})),
        ("e/lake-manifest.json", "{not json"),
    ]
    pins = read_pins(files)
    check("pins", [(p[0], p[1], p[2]) for p in pins], [
        ("lean-toolchain", "lean", "leanprover/lean4:v4.36.0"),
        ("a/lean-toolchain", "lean", "leanprover/lean4:v4.35.0"),
        ("b/lean-toolchain", "lean", "leanprover/lean4:nightly-2026-01-01"),
        ("a/lake-manifest.json", "mathlib", "v4.35.0"),
        ("c/lake-manifest.json", "mathlib", "master"),
        ("e/lake-manifest.json", "mathlib", "(unreadable manifest)"),
    ])
    r = assess(pins, s)
    check("behind", [p[0] for p in r["behind"]], ["a/lean-toolchain", "a/lake-manifest.json"])
    check("other", [p[0] for p in r["other"]], ["b/lean-toolchain", "c/lake-manifest.json", "e/lake-manifest.json"])
    check("is behind", r["is_behind"], True)
    current = read_pins([("lean-toolchain", "leanprover/lean4:v4.36.0"), ("x/lake-manifest.json", manifest.replace("v4.35.0", "v4.36.0"))])
    check("up to date", assess(current, s)["is_behind"], False)
    newer = read_pins([("lean-toolchain", "leanprover/lean4:v4.37.0-rc1")])
    check("ahead on an rc is not behind", assess(newer, s)["is_behind"], False)

    body = render(pins, s, r)
    check("marker in body", MARKER in body, True)
    check("target marker", TARGET_MARKER.search(body).group(1), "v4.36.0")
    check("rc row", "`v4.37.0-rc2`" in body, True)
    check("counts", "`leanprover/lean4:v4.36.0` in 1 file\n" in body, True)
    lag_body = render(pins, lagging, assess(pins, lagging))
    check("unreleased in mathlib noted", "has not tagged it yet" in lag_body, True)

    behind = {"is_behind": True}
    caught_up = {"is_behind": False}
    check("create when behind", [a for a, _ in plan(None, s, behind, body)], ["create"])
    check("nothing when up to date and no issue", plan(None, s, caught_up, body), [])
    same = {"number": 1, "title": title(s), "body": body}
    check("nothing when unchanged", plan(same, s, behind, body), [])
    check("edit when the body changed", [a for a, _ in plan(dict(same, body=body + "x"), s, behind, body)], ["edit"])
    moved = render(pins, s, r)
    old = {"number": 1, "title": "Lean and Mathlib v4.35.0 are available", "body": body.replace("v4.36.0 -->", "v4.35.0 -->")}
    check("edit and comment when the target moved", [a for a, _ in plan(old, s, behind, moved)], ["edit", "comment"])
    check("close when caught up", [a for a, _ in plan(same, s, caught_up, body)], ["edit", "comment", "close"])

    if failures:
        print("\n".join(failures))
        print(f"lean-upstream.py self-test: {len(failures)} failure(s)")
        return 1
    print("lean-upstream.py self-test passed")
    return 0


def main(argv):
    args = argv[1:]
    if args == ["self-test"]:
        return self_test()
    if args and args[0] == "report" and len(args) <= 2:
        root = args[1] if len(args) == 2 else "."
        print(compute(root)[2], end="")
        return 0
    if len(args) in (3, 4) and args[0] == "notify" and args[1] == "--repo":
        repo = args[2]
        root = args[3] if len(args) == 4 else "."
        state, result, body = compute(root)
        print(body, end="")
        issue = find_issue(repo)
        apply(repo, issue, plan(issue, state, result, body))
        return 0
    print(__doc__.split("\n\n")[1], file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
