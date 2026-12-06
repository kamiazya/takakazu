#!/usr/bin/env bash
# H6 and control 2 of PREREGISTRATION.md: WGSL's exp on Mesa lavapipe (the llvmpipe Vulkan
# driver, which runs on the CPU), through wgpu, against WGSL's stated bound 3 + 2|x| ULP on the
# domain |x| <= 87. Run by hand, not in CI (it needs a Vulkan driver); check.sh verifies the
# claims against the committed record records/gpu-exp.json.
#
# Usage: bash run-gpu.sh
#
# Requires out/assumed_ops.wesl (run check.sh first), cargo and rustc, and the lavapipe ICD.
# Steps:
# 1. build the host gpu/ (cargo --offline --locked; its Cargo.lock is that of
#    experiments/gpu-conformance, pruned to the crates this host uses);
# 2. run it on exp_native of the emitted WGSL: every magnitude of the domain whose low 5 bits are
#    zero, with both signs, and 2^24 pseudo-random inputs (seed 0). Its exit code (0: no input
#    outside the bound, 1: some) is recorded, not required: H6 is the observation;
# 3. confirm each input it found outside the bound with the decimal reference
#    (check_reference.py outside-wgsl), so that a reported violation is not an artifact of the
#    f64 reference;
# 4. control 2: a copy whose exp_native returns exp(x) * 1.00000095 must exit with 1;
# 5. the record of the run, out/gpu-exp-record.json, must equal records/gpu-exp.json, the date
#    apart. When a driver, a tool or a count changes, the claims are stale: if the new run is the
#    one to claim, copy the fresh record over the committed one and update the claims.
set -euo pipefail
cd "$(dirname "$0")"
tc=../../scripts/tested-claims.py
rec=out/gpu-exp-record.json

[ -s out/assumed_ops.wesl ] || { echo "missing out/assumed_ops.wesl: run check.sh first" >&2; exit 2; }
icd="${LVP_ICD:-/usr/share/vulkan/icd.d/lvp_icd.json}"
[ -f "$icd" ] || { echo "lavapipe ICD not found: $icd (install mesa-vulkan-drivers, or set LVP_ICD)" >&2; exit 2; }
export VK_DRIVER_FILES="$icd" VK_ICD_FILENAMES="$icd"
rustc --version

echo "== build"
(cd gpu && cargo build --release --offline --locked)
bin=gpu/target/release/assumed-ops-gpu

echo "== exp_native on lavapipe against 3 + 2|x| ULP"
set +e
"$bin" out/assumed_ops.wesl out/gpu-outside.txt | tee out/gpu-exp.txt
code=${PIPESTATUS[0]}
set -e
[ "$code" = 0 ] || [ "$code" = 1 ] || { echo "the host failed: exit code $code" >&2; exit 1; }

echo "== the inputs outside the bound, with the decimal reference"
if [ -s out/gpu-outside.txt ]; then
  python3 check_reference.py outside-wgsl out/gpu-outside.txt | tail -n 1 | tee out/gpu-outside.log
fi

echo "== control 2: exp(x) * 1.00000095"
sed 's/let ex: f32 = exp(x);/let ex: f32 = exp(x) * 1.00000095;/' out/assumed_ops.wesl > out/assumed_ops_m.wesl
grep -qF 'exp(x) * 1.00000095;' out/assumed_ops_m.wesl || { echo "the mutant was not made" >&2; exit 1; }
set +e
"$bin" out/assumed_ops_m.wesl out/gpu-outside-m.txt > out/gpu-exp-m.txt
mcode=$?
set -e
grep -E '^(strided|random):' out/gpu-exp-m.txt
[ "$mcode" = 1 ] || { echo "control 2: exit code $mcode, expected 1" >&2; exit 1; }
echo "control 2 detected"

echo "== record"
rm -f "$rec"
python3 "$tc" set "$rec" date "$(date -u +%F)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
for p in mesa-vulkan-drivers libvulkan1; do
  python3 "$tc" set "$rec" "package.$p" "$(dpkg-query -W -f='${Version}' "$p" 2> /dev/null || echo unknown)"
done
python3 "$tc" grab "$rec" adapter out/gpu-exp.txt '^adapter: name "([^"]*)"'
python3 "$tc" grab "$rec" driver-info out/gpu-exp.txt ', driver info "([^"]*)"'
python3 "$tc" lock "$rec" crate. gpu/Cargo.lock wgpu
python3 "$tc" set "$rec" exit "$code"
line='^(?P<key>strided|random): (?P<items>[0-9]+) inputs, (?P<outside>[0-9]+) outside the bound, (?P<undecided>[0-9]+) undecided, (?P<relative_outside>[0-9]+) outside the relative form, (?P<not_nearest>[0-9]+) not the nearest f32, largest error (?P<max_ulp>[0-9.]+) ULP at x (?P<max_ulp_x>[0-9a-f]+), largest error/bound (?P<max_ratio>[0-9.]+) at x (?P<max_ratio_x>[0-9a-f]+)$'
python3 "$tc" grab-all "$rec" "" out/gpu-exp.txt "$line"
python3 "$tc" grab-all "$rec" "m." out/gpu-exp-m.txt "$line"
if [ -s out/gpu-outside.txt ]; then
  python3 "$tc" grab "$rec" outside.confirmed out/gpu-outside.log '^outside-wgsl: [0-9]+ inputs, ([0-9]+) confirmed'
  python3 "$tc" set "$rec" outside.x_range "$(python3 -I -c '
import struct, sys
xs = [struct.unpack("<f", struct.pack("<I", int(l.split()[0])))[0] for l in open(sys.argv[1])]
print(f"{min(xs):.6g} to {max(xs):.6g}")' out/gpu-outside.txt)"
fi
if [ -f records/gpu-exp.json ]; then
  python3 "$tc" same records/gpu-exp.json "$rec"
  echo "the record equals records/gpu-exp.json"
else
  echo "no committed record: copy $rec to records/gpu-exp.json after review" >&2
  exit 1
fi
