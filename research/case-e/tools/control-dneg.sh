#!/usr/bin/env bash
# tool: e1 — negative control D-neg: a non-optional wgpu dependency appended to the shared crate must be
# reported by tools/gpu-deps.sh for the CPU-only consumer (cargo tree only; nothing is built)
set -u
E="$(cd "$(dirname "$0")/.." && pwd)"
source "$E/tools/env.sh"
B="$E/$("$E/tools/assemble.sh" "${1:-M-kernel}")"
cd "$B"
echo 'wgpu = { version = "=30.0.2", default-features = false, features = ["std", "parking_lot", "vulkan", "wgsl"] }' >> pipe/Cargo.toml
c tree -e normal -p cpu_only 2>&1 | "$E/tools/gpu-deps.sh"; rc=$?
echo "D-neg on ${1:-M-kernel}: gpu-deps.sh exit $rc (1 = leak reported)"
"$E/tools/assemble.sh" "${1:-M-kernel}" >/dev/null   # restore the clean tree
