#!/usr/bin/env bash
# tool: e1 — assemble one generated run and the hand-written consumers into a Cargo workspace under build/
# usage: tools/assemble.sh <run> [<gen-dir>]   (into build/ws; sources only; the target dir is outside, see tools/env.sh)
set -eu
cd "$(dirname "$0")/.."
RUN=$1; GEN=${2:-gen}
B=build/ws  # one fixed path for every run: the cached dependency metadata is reused
rm -rf "$B"; mkdir -p "$B"
for c in "$GEN/$RUN"/*/; do cp -r "$c" "$B/"; done
cp -r hand/app hand/cpu_only "$B/"
mkdir -p "$B/cpu_only/tests/data"; cp out/vectors.rs "$B/cpu_only/tests/data/vectors.rs"
members=$(cd "$B" && ls -d */ | sed 's#/##' | sed 's/.*/"&"/' | paste -sd, -)
printf '[workspace]\nresolver = "2"\nmembers = [%s]\n' "$members" > "$B/Cargo.toml"
cp lock/Cargo.lock "$B/Cargo.lock"
echo "$B"
