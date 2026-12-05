"""Check that the code blocks of README.md marked as generated output are that output.

A marked block is a fenced code block whose opening fence is on the line right after a line
"<!-- generated: NAME -->". For each argument NAME=FILE, the README must have exactly one
block marked NAME, and its text (the lines between the fences, each with its newline) must
equal, byte for byte, the text of FILE without its leading comments: the lines before the
first line that neither starts with "//" nor is empty. Every marked block must be named by an
argument.

Usage: python3 -I check_readme.py README NAME=FILE... Exit code 0 if every block is equal,
1 otherwise.
"""
import difflib
import re
import sys

MARK = re.compile(r"<!-- generated: ([a-z0-9_-]+) -->")


def marked_blocks(lines):
    """The marked blocks of the README lines, as a dict from name to a list of block texts."""
    blocks = {}
    for i, line in enumerate(lines):
        m = MARK.fullmatch(line.rstrip("\n"))
        if not m:
            continue
        if i + 1 >= len(lines) or not lines[i + 1].startswith("```"):
            sys.exit(f"line {i + 1}: the marker {m.group(1)} is not followed by a fence")
        end = i + 2
        while end < len(lines) and lines[end].rstrip("\n") != "```":
            end += 1
        if end == len(lines):
            sys.exit(f"line {i + 1}: the block {m.group(1)} has no closing fence")
        blocks.setdefault(m.group(1), []).append("".join(lines[i + 2:end]))
    return blocks


def without_leading_comments(text):
    lines = text.splitlines(keepends=True)
    k = 0
    while k < len(lines) and (lines[k].startswith("//") or lines[k] == "\n"):
        k += 1
    return "".join(lines[k:])


def main(argv):
    if len(argv) < 3 or any("=" not in a for a in argv[2:]):
        sys.exit("usage: check_readme.py README NAME=FILE...")
    with open(argv[1], encoding="utf-8") as f:
        blocks = marked_blocks(f.readlines())
    files = dict(a.split("=", 1) for a in argv[2:])
    failed = False
    for name in sorted(set(blocks) - set(files)):
        print(f"{argv[1]}: the block {name} is marked but not checked", file=sys.stderr)
        failed = True
    for name, path in files.items():
        found = blocks.get(name, [])
        if len(found) != 1:
            print(f"{argv[1]}: {len(found)} blocks marked {name}, expected 1", file=sys.stderr)
            failed = True
            continue
        with open(path, encoding="utf-8") as f:
            generated = without_leading_comments(f.read())
        if found[0] != generated:
            print(f"{argv[1]}: the block {name} differs from {path} (without its leading comments):",
                  file=sys.stderr)
            sys.stderr.writelines(difflib.unified_diff(
                found[0].splitlines(keepends=True), generated.splitlines(keepends=True),
                f"{argv[1]} ({name})", path))
            failed = True
        else:
            print(f"{argv[1]}: the block {name} equals {path} without its leading comments, "
                  f"{len(generated.encode('utf-8'))} bytes")
    if failed:
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv)
