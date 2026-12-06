# Sourced by the run scripts of this directory: the record of what a run observed
# (scripts/tested-claims.py), and its comparison with the committed record in records/.
#
# The runs need a Vulkan driver, so CI cannot repeat all of them (run.sh runs in the
# gpu-conformance workflow, and with it run-storage.sh, and so does run-posterize.sh;
# run-heat.sh, run-wave.sh, run-rayleigh.sh and run-lifecycle.sh are run by hand).
# The claims that a manifest makes about a run name its committed record and the date of the
# run, and the check of that experiment verifies the claims against the committed record.
# Each run writes a fresh record to out/ and fails unless it equals the committed one (the
# date apart; run-storage.sh and run-lifecycle.sh also leave out their keys measured.): when a driver, a tool or a count changes, the claims are stale. If the new run
# is the one to claim, copy the fresh record over the committed one, update the claims that
# name it, and regenerate.
tc=../../scripts/tested-claims.py

# The counts that a line of Agreement::line (scripts/f32_results.rs) prints after "LABEL: ", as
# named groups for grab-all: the results compared under bit equality up to NaN, the pairs of NaNs,
# those of them with different bits, and the mismatched pairs.
agree_re='(?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'

# record_platform RECORD LOG...: start RECORD with the date (UTC), the host, rustc, the
# versions of the driver and loader packages, the wgpu adapter and driver that the program
# printed in each LOG, and the wgpu and wesl crates that cargo built (--locked).
record_platform() {
  local rec="$1" log p v
  shift
  rm -f "$rec"
  python3 "$tc" set "$rec" date "$(date -u +%F)"
  python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"
  python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
  for p in mesa-vulkan-drivers libvulkan1; do
    v=$(dpkg-query -W -f='${Version}' "$p" 2> /dev/null || echo "unknown (no dpkg-query)")
    python3 "$tc" set "$rec" "package.$p" "$v"
  done
  for log in "$@"; do
    python3 "$tc" grab "$rec" adapter "$log" '^adapter: name "([^"]*)"'
    python3 "$tc" grab "$rec" driver-info "$log" ', driver info "([^"]*)"'
  done
  python3 "$tc" lock "$rec" crate. Cargo.lock wgpu wesl
}

# check_record NAME RECORD: RECORD must equal records/NAME.json, the date apart.
check_record() {
  python3 "$tc" same "records/$1.json" "$2"
}
