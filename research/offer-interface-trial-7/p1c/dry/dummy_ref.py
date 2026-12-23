#!/usr/bin/env python3
"""The dummy reference of the P1c dry run (PROBLEMS.md 5.2): the same N lines as Dummy.lean.
Usage: python3 -I dummy_ref.py N"""
import sys

n = int(sys.argv[1])
w = sys.stdout.write
for i in range(n):
    w('{"claims":[],"list":[%d],"mode":"dummy","out":%d,"quality":"q","request":"r","sites":[]}\n'
      % (i, (i * 7919) % 1000003))
