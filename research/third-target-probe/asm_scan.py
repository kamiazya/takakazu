#!/usr/bin/env python3
"""Count fused multiply-add instructions per function in `go build -gcflags=-S` output.

Usage: asm_scan.py ASM_FILE PKG FUNC...

A function's block starts at the line `PKG.FUNC STEXT ...` and ends at the next line that does
not start with a tab. The mnemonic is the second tab-separated field after the position
`(file:line)`. File names and symbol names are never matched, only mnemonics.
"""
import re
import sys

FUSED = re.compile(r"^V?FN?M(ADD|SUB)\w*$")


def blocks(lines, pkg, func):
    head = f"{pkg}.{func} STEXT"
    out, inside = [], False
    for line in lines:
        if line.startswith(head):
            inside = True
            continue
        if inside:
            if not line.startswith("\t"):
                break
            out.append(line)
    return out


def mnemonics(block):
    ms = []
    for line in block:
        fields = line.split("\t")
        # ['', '0x0000 00000 (file:line)', 'MNEMONIC', 'operands...']
        if len(fields) >= 3 and fields[1].startswith("0x") and "(" in fields[1]:
            ms.append(fields[2].strip())
    return ms


def main():
    path, pkg, funcs = sys.argv[1], sys.argv[2], sys.argv[3:]
    with open(path, encoding="utf-8", errors="replace") as f:
        lines = f.read().splitlines()
    for func in funcs:
        ms = mnemonics(blocks(lines, pkg, func))
        if not ms:
            print(f"{func}: NOT FOUND")
            continue
        fused = [m for m in ms if FUSED.match(m)]
        code = [m for m in ms if m not in ("FUNCDATA", "PCDATA")]
        print(f"{func}: fused={len(fused)} {sorted(set(fused))} instructions={code}")


if __name__ == "__main__":
    main()
