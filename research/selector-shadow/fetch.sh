#!/usr/bin/env bash
# Fetches the CI records the replay reads (GitHub REST, read-only), into data/raw/.
#   runs.tsv            every run of the experiments workflow created since SINCE
#   jobs/<run>.json     the jobs of each run (latest attempt), one JSON object per line
#   discover/<run>.log  the log of the discover job of each pull-request run (BASE, HEAD, selection)
#   failed/<job>.log    the last 80 lines of each failed generation job
# and fetches the head commits of those runs into the object store (no ref is written).
# Usage: bash research/selector-shadow/fetch.sh [SINCE]   (default 2026-12-12)
set -euo pipefail
since="${1:-2026-12-12}"
here="$(cd "$(dirname "$0")" && pwd)"
raw="$here/data/raw"
repo=kamiazya/takakazu
mkdir -p "$raw/jobs" "$raw/discover"
gh api --paginate "repos/$repo/actions/workflows/experiments.yml/runs?created=>=$since&per_page=100" \
  --jq '.workflow_runs[]|[.id,.event,.head_sha,.head_branch,.status,.conclusion,.run_attempt,.created_at,.updated_at,.run_started_at]|@tsv' \
  > "$raw/runs.tsv"
for id in $(cut -f1 "$raw/runs.tsv"); do
  f="$raw/jobs/$id.json"
  grep -q '"run_id"' "$f" 2>/dev/null && continue
  # Large pages of runs with ~100 jobs answer 502 now and then; smaller pages succeed.
  for pp in 100 30 10; do
    gh api --paginate "repos/$repo/actions/runs/$id/jobs?filter=latest&per_page=$pp" --jq '.jobs[]' > "$f" 2>/dev/null && break
  done
done
python3 -I - "$raw" <<'PY' > "$raw/discover_jobs.tsv"
import json, os, sys, glob
raw = sys.argv[1]
runs = {l.split("\t")[0]: l.split("\t") for l in open(os.path.join(raw, "runs.tsv"))}
for f in glob.glob(os.path.join(raw, "jobs", "*.json")):
    rid = os.path.basename(f)[:-5]
    if runs[rid][1] != "pull_request":
        continue
    for line in open(f):
        try:
            o = json.loads(line)
        except ValueError:
            continue
        if o.get("name") == "discover experiments" and o.get("conclusion") == "success":
            print(rid, o["id"], sep="\t")
PY
while read -r rid jid; do
  [ -s "$raw/discover/$rid.log" ] || gh api "repos/$repo/actions/jobs/$jid/logs" > "$raw/discover/$rid.log"
done < "$raw/discover_jobs.tsv"
# The last 80 lines of the log of each failed `generation` job (the replay's false-negative
# candidates were all of this job; README §3.1).
mkdir -p "$raw/failed"
python3 -I - "$raw" <<'PY' > "$raw/failed/ids.txt"
import json, os, sys, glob
for f in glob.glob(os.path.join(sys.argv[1], "jobs", "*.json")):
    for line in open(f):
        try:
            o = json.loads(line)
        except ValueError:
            continue
        if o.get("name") == "generation" and o.get("conclusion") == "failure":
            print(o["id"])
PY
while read -r jid; do
  [ -s "$raw/failed/$jid.log" ] || gh api "repos/$repo/actions/jobs/$jid/logs" | tail -n 80 > "$raw/failed/$jid.log"
done < "$raw/failed/ids.txt"
missing=$(awk -F'\t' '$2=="pull_request"{print $3}' "$raw/runs.tsv" | sort -u | while read -r s; do
  git -C "$here" cat-file -e "$s^{commit}" 2>/dev/null || echo "$s"; done)
# shellcheck disable=SC2086
[ -z "$missing" ] || git -C "$here" fetch --no-write-fetch-head --no-tags origin $missing
