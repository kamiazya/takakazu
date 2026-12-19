#!/usr/bin/env bash
# tool: e1 — report GPU packages in a `cargo tree -e normal` listing read from stdin; exit 1 if any is present
# usage: cargo tree -e normal -p <pkg> | tools/gpu-deps.sh
found=$(sed -E 's/^[^a-zA-Z0-9]*//' | awk '{print $1}' | grep -E '^(wgpu|wgpu-core|wgpu-hal|wgpu-types|naga|naga-types|pollster)$' | sort -u)
if [ -n "$found" ]; then echo "GPU deps: $(echo $found)"; exit 1; fi
echo "GPU deps: none"
