# tool: p3 — cargo environment (copied from E1) (source this file). The target dir must be outside this directory; reuse one that
# already holds the dependency metadata, so that `cargo check` of wgpu is not redone.
: "${CARGO_TARGET_DIR:?set CARGO_TARGET_DIR to a target dir outside this directory}"
export CARGO_TARGET_DIR CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0
c() { cargo +1.97.1 "$1" --offline "${@:2}"; }
