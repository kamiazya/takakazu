#!/usr/bin/env bash
# tool: p2 — negative control: a record whose guarantee.sha256 does not match its manifest must be refused
# usage: tools/hashcheck.sh   (run from p2/; writes out/hashcheck.txt)
set -u
cd "$(dirname "$0")/.."
T=$(mktemp -d -t p2hash.XXXXXX)
mkdir -p "$T/records" "$T/manifests"
cp manifests/MA.json "$T/manifests/"
python3 -I - records/A.MA.json "$T/records/A.MA.json" <<'PY'
import json, sys
r = json.load(open(sys.argv[1]))
r["guarantee"]["sha256"] = "0" * 64
json.dump(r, open(sys.argv[2], "w"), indent=1)
PY
cp records/A.MA.json "$T/records/old.json"
python3 -I tools/classify.py "$T/records/old.json" "$T/records/A.MA.json" 2>&1 | sed "s|$T/|records/../|; s|records/../records/|records/|" > out/hashcheck.txt
echo "exit=${PIPESTATUS[0]}" >> out/hashcheck.txt
rm -rf "$T"
cat out/hashcheck.txt
