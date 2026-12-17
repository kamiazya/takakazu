# Sourced by the run scripts of this directory: the build of the programs and the class of a
# program's exit code (below), the record of what a run observed (scripts/tested-claims.py), and
# its comparison with the committed record in records/.
#
# The runs need a Vulkan driver, so CI cannot repeat all of them (run.sh runs in the
# gpu-conformance workflow, and with it run-storage.sh, and so does run-posterize.sh;
# run-wave.sh and the other run-*.sh scripts are run by hand).
# The claims that a manifest makes about a run name its committed record and the date of the
# run, and the check of that experiment verifies the claims against the committed record.
# Each run writes a fresh record to out/ and fails unless it equals the committed one (the
# date apart; run-storage.sh also leaves out its keys measured.): when a driver, a tool or a count changes, the claims are stale. If the new run
# is the one to claim, copy the fresh record over the committed one, update the claims that
# name it, and regenerate.
tc=../../scripts/tested-claims.py

# The counts that a line of Agreement::line (scripts/f32_results.rs) prints after "LABEL: ", as
# named groups for grab-all: the results compared under bit equality up to NaN, the pairs of NaNs,
# those of them with different bits, and the mismatched pairs.
agree_re='(?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'

# The cargo profile of the programs that the run scripts build (Cargo.toml): verify, the release
# profile with overflow checks, unless GPU_CONFORMANCE_PROFILE=release asks for the release profile
# of the product build, to compare with. Neither is part of the record: a record holds what the
# programs printed, which the profile is meant not to change.
profile="${GPU_CONFORMANCE_PROFILE:-verify}"
case "$profile" in
  verify | release) ;;
  *)
    echo "GPU_CONFORMANCE_PROFILE must be verify or release, not $profile" >&2
    exit 2
    ;;
esac
bindir="target/$profile"

# build ARG...: cargo build --locked of this crate with ARG in that profile; the programs are in
# $bindir.
build() {
  echo "cargo profile: $profile; $(rustc --version)"
  cargo build --locked --profile "$profile" "$@"
}

# exit_class CODE: the exit code of a program run and its class. The programs exit with 0 when
# every compared value matched (passed), 1 when one did not (mismatch) and 2 on a usage or setup
# error; Rust exits with 101 on a panic, which an overflow check of the verify profile raises; a
# code above 128 is 128 plus a signal that ended the program. All but 0 and 1 are execution
# failures.
exit_class() {
  case "$1" in
    0) echo "exit code 0 (passed)" ;;
    1) echo "exit code 1 (mismatch)" ;;
    2) echo "exit code 2 (execution failure: usage or setup error)" ;;
    101) echo "exit code 101 (execution failure: panic)" ;;
    *)
      if [ "$1" -gt 128 ]; then
        echo "exit code $1 (execution failure: signal $(($1 - 128)))"
      else
        echo "exit code $1 (execution failure)"
      fi
      ;;
  esac
}

# control_exit LABEL CODE: a negative control must end in a mismatch (exit code 1). Any other
# class stops the script with the class named, before the control's conditions on the printed
# lines (a panic prints none of them).
control_exit() {
  if [ "$2" != 1 ]; then
    echo "negative control${1:+ $1}: $(exit_class "$2"), expected 1 (mismatch)" >&2
    exit 1
  fi
}

# run_main LOG PROGRAM ARG...: the main run of PROGRAM, its output printed and written to LOG; it
# must pass (exit code 0), else the script stops with the class of the exit code.
run_main() {
  local log="$1" code tee_code
  shift
  set +e
  "$@" | tee "$log"
  code=${PIPESTATUS[0]} tee_code=${PIPESTATUS[1]}
  set -e
  if [ "$tee_code" != 0 ]; then
    echo "could not write $log (tee: exit code $tee_code)" >&2
    exit 2
  fi
  if [ "$code" != 0 ]; then
    echo "$(basename "$1"): $(exit_class "$code"), expected 0 (passed)" >&2
    exit 1
  fi
}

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
