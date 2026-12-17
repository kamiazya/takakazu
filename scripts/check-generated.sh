#!/usr/bin/env bash
# Shared checker for the target code that the experiments emit. Every experiment's check.sh
# calls this script instead of running rustc and naga with its own flags, so the flags and
# the negative tests live in one place.
#
# Usage:
#   check-generated.sh rust OUT_DIR FILE.rs...
#       Build each file as a Rust library (full build, -Dwarnings, unoptimised, overflow
#       checks on) into OUT_DIR/lib<stem>.rlib, where <stem> is the file name without .rs; it
#       is also the crate name.
#   check-generated.sh harness HARNESS.rs -o OUT [--extern NAME=PATH]... [--opt release|none|3]
#                      [--overflow-checks on|off]
#       Build HARNESS.rs as a binary OUT linked to the libraries the rust mode built, with the
#       rust mode's -Dwarnings and edition. Optimisation and overflow checking are independent
#       and always passed explicitly: --opt release is -O, --opt none is -C opt-level=0,
#       --opt 3 is -C opt-level=3 (on rustc 1.97, -O means the same level; --opt 3 names it
#       explicitly); --overflow-checks gives -C overflow-checks. The default, --opt release with
#       --overflow-checks on, is the verification harness: the emitted functions are checked
#       for overflow wherever they are code-generated, also if #[inline] or generic (checked
#       on rustc 1.97.0 by the self-test). A
#       benchmark measures the normal release build, --overflow-checks off, since the checks
#       change its timing. Prints the optimisation and overflow-check flags it used. Each
#       option is given once and takes a value that does not start with --.
#   check-generated.sh wgsl FILE...
#       Parse and validate each file as WGSL with naga, whatever its extension (.wesl too).
#   check-generated.sh rust-shift32 OUT_DIR FILE.rs...
#       Copy each file to OUT_DIR/<stem>_shift32.rs with its first `<< N` replaced by `<< 32`,
#       and require that the rust mode rejects the copy through rustc's arithmetic_overflow lint.
#   check-generated.sh wgsl-shift32 OUT_DIR FILE...
#       Copy each file to OUT_DIR/<stem>_shift32.wgsl with its first `<< Nu` replaced by
#       `<< 32u`, and require that naga rejects the copy (Shift amount exceeds the bit width).
#   check-generated.sh rust-rem0 OUT_DIR FILE.rs...
#       Copy each file to OUT_DIR/<stem>_rem0.rs with its first ` % ` outside a comment line
#       replaced by ` % 0 * `, which makes the divisor of that remainder the constant 0, and
#       require that the rust mode rejects the copy through rustc's unconditional_panic lint.
#   check-generated.sh wgsl-rem0 OUT_DIR FILE...
#       Copy each file to OUT_DIR/<stem>_rem0.wgsl with its first ` % ` outside a comment
#       line replaced by ` % 0u * `, and require that naga rejects the copy (Division by zero).
#   check-generated.sh self-test OUT_DIR
#       Check this script on fixtures written to OUT_DIR: a u32 shift by 31 passes and a
#       u32 shift by 32 is rejected, and a u32 remainder by a non-zero divisor passes and one
#       by the constant 0 is rejected, in Rust and in WGSL; a function with named temporaries
#       bound with `let` passes, and the rust mode rejects it with a temporary bound with
#       `let mut` (unused_mut), with an assignment that nothing reads (unused_assignments) and
#       with a temporary that nothing reads (unused_variables); a function whose integer
#       literals have the suffix u32 passes, and the rust mode rejects it without the suffixes
#       (an out-of-range literal inferred as i32, a method call on a binding of unknown integer
#       type: E0689) and with a comparison `t < 0u32` (unused_comparisons); naga rejects a
#       second declaration of a name in one scope; a library built as the rust mode builds
#       it, linked to a harness built with -O, panics on a u32 `+` that overflows and on a
#       u32 shift by 32, and does not with `wrapping_add` and a shift amount masked with
#       `& 31u32`; the same library, with these functions also as #[inline] and as generic
#       functions, linked to a harness built by the harness mode with its defaults and with
#       --opt 3, panics on each of the six planted defects and returns the expected value from
#       each of the six correct functions, and returns the same values from the correct
#       functions with --overflow-checks off (what the planted ones do there is printed, not
#       required); the harness mode rejects --opt 2 with exit code 2; and
#       each mode fails with exit code 127 when rustc or naga is not on PATH.
#
# Exit code 0 means every file passed. A missing tool is an error (exit code 127), never a
# skipped check. Requires rustc (rust modes) and naga-cli (wgsl modes); GNU sed for the
# shift32 and rem0 modes.
set -euo pipefail

usage() {
  sed -n '/^# Usage:/,/^#$/p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//' >&2
  exit 2
}

# Uses only shell builtins, so it also works when PATH holds nothing (see self-test).
require() {
  local tool
  for tool in "$@"; do
    command -v "$tool" >/dev/null 2>&1 || {
      echo "check-generated.sh: required tool not found: $tool" >&2
      exit 127
    }
  done
}

stem_of() {
  local name="${1##*/}"
  echo "${name%.*}"
}

# Flags shared by every rustc build of this script: the emitted library and the harnesses.
rust_flags=(--edition=2021 -Dwarnings)

# A full library build, not --emit=metadata: rustc's deny-by-default arithmetic_overflow
# lint, which rejects a constant shift of 32 or more on u32 (an assumption of the Rust AST
# semantics in Evidentc/Target/Rust.lean), runs only when MIR is built. No -O: a harness
# built with -O and without -C overflow-checks=on gets the library's overflow checks only
# while the library is unoptimised (self-test). -C overflow-checks=on is explicit, apart from
# the optimisation: the checks are compiled into the library's MIR only when it is on, and a
# harness cannot add them back to an #[inline] or generic function, or to a function an
# optimised library lets the harness code-generate (self-test, harness mode).
rust_build() {
  local out="$1" file="$2" stem
  stem=$(stem_of "$file")
  rustc "${rust_flags[@]}" -C overflow-checks=on --crate-type lib --crate-name "$stem" \
    "$file" -o "$out/lib$stem.rlib"
}

# harness_flags OPT CHECKS: the rustc flags of a harness build. Optimisation and overflow
# checking are independent settings, and both are always passed explicitly rather than left
# to rustc's defaults for -O. An #[inline] or generic function of the library is
# code-generated in the harness, and keeps the overflow checks of the library's MIR only if
# the harness is built with -C overflow-checks=on (self-test); both crates need it.
harness_flags() {
  local opt="$1" checks="$2"
  case "$opt" in
    release) printf '%s\n' -O ;;
    none) printf '%s\n' -C opt-level=0 ;;
    3) printf '%s\n' -C opt-level=3 ;;
    *) echo "check-generated.sh: --opt must be release, none or 3, not '$opt'" >&2; return 2 ;;
  esac
  case "$checks" in
    on | off) printf '%s\n' -C "overflow-checks=$checks" ;;
    *) echo "check-generated.sh: --overflow-checks must be on or off, not '$checks'" >&2; return 2 ;;
  esac
}

# The emitted WESL uses no WESL-only feature (no imports, no conditional compilation), so it
# is plain WGSL. naga does not recognise the .wesl extension; --input-kind wgsl makes it
# parse the file as WGSL, so any WESL-only syntax is rejected here rather than skipped.
wgsl_validate() {
  naga --input-kind wgsl "$1"
}

# expect_reject RC LOG PATTERN WHAT: require that a command exited with a nonzero status RC
# and wrote PATTERN to LOG.
expect_reject() {
  local rc="$1" log="$2" pattern="$3" what="$4"
  if [ "$rc" -eq 0 ] || ! grep -q -- "$pattern" "$log"; then
    cat "$log" >&2
    echo "check-generated.sh: not rejected as expected ($pattern): $what" >&2
    exit 1
  fi
}

mode="${1:-}"
[ -n "$mode" ] || usage
shift

case "$mode" in
  rust)
    [ "$#" -ge 2 ] || usage
    require rustc
    out="$1"; shift
    mkdir -p "$out"
    for f in "$@"; do
      rust_build "$out" "$f"
      echo "$f: rustc ${rust_flags[*]} -C overflow-checks=on --crate-type lib ok"
    done
    ;;

  harness)
    [ "$#" -ge 1 ] || usage
    require rustc
    src="$1"; shift
    bin="" opt=release checks=on externs=()
    while [ "$#" -gt 0 ]; do
      [ "$#" -ge 2 ] || usage
      case "$2" in --*) usage ;; esac
      case "$1" in
        --extern) externs+=(--extern "$2") ;;
        -o) [ -z "$bin" ] || usage; bin="$2" ;;
        --opt) [ -z "${opt_set:-}" ] || usage; opt="$2"; opt_set=1 ;;
        --overflow-checks) [ -z "${checks_set:-}" ] || usage; checks="$2"; checks_set=1 ;;
        *) usage ;;
      esac
      shift 2
    done
    [ -n "$bin" ] || usage
    flags=$(harness_flags "$opt" "$checks") || exit 2
    mapfile -t flags <<< "$flags"
    rustc "${rust_flags[@]}" "${flags[@]}" "$src" "${externs[@]}" -o "$bin"
    echo "$src: rustc ${rust_flags[*]} ${flags[*]} ok"
    ;;

  wgsl)
    [ "$#" -ge 1 ] || usage
    require naga
    for f in "$@"; do
      wgsl_validate "$f"
      echo "$f: naga --input-kind wgsl ok"
    done
    ;;

  rust-shift32)
    [ "$#" -ge 2 ] || usage
    require rustc sed grep
    out="$1"; shift
    mkdir -p "$out"
    for f in "$@"; do
      stem=$(stem_of "$f")
      variant="$out/${stem}_shift32.rs"
      sed -E '0,/<< [0-9]+/s//<< 32/' "$f" > "$variant"
      grep -q '<< 32' "$variant" \
        || { echo "check-generated.sh: could not build the shift-by-32 variant: no '<< N' in $f" >&2; exit 1; }
      set +e
      rust_build "$out" "$variant" > "$variant.log" 2>&1
      rc=$?
      set -e
      expect_reject "$rc" "$variant.log" 'arithmetic_overflow' \
        "$variant (rustc should deny a u32 shift by 32)"
      echo "$f with << 32: rejected by rustc (arithmetic_overflow)"
    done
    ;;

  wgsl-shift32)
    [ "$#" -ge 2 ] || usage
    require naga sed grep
    out="$1"; shift
    mkdir -p "$out"
    for f in "$@"; do
      stem=$(stem_of "$f")
      variant="$out/${stem}_shift32.wgsl"
      sed -E '0,/<< [0-9]+u/s//<< 32u/' "$f" > "$variant"
      grep -q '<< 32u' "$variant" \
        || { echo "check-generated.sh: could not build the shift-by-32 variant: no '<< Nu' in $f" >&2; exit 1; }
      set +e
      wgsl_validate "$variant" > "$variant.log" 2>&1
      rc=$?
      set -e
      expect_reject "$rc" "$variant.log" 'Shift amount exceeds the bit width' \
        "$variant (naga should reject a u32 shift by 32u)"
      echo "$f with << 32u: rejected by naga (Shift amount exceeds the bit width)"
    done
    ;;

  rust-rem0)
    [ "$#" -ge 2 ] || usage
    require rustc sed grep
    out="$1"; shift
    mkdir -p "$out"
    for f in "$@"; do
      stem=$(stem_of "$f")
      variant="$out/${stem}_rem0.rs"
      sed -E '\#^[[:space:]]*//#b; 0,/ % /s// % 0 * /' "$f" > "$variant"
      grep -q ' % 0 \* ' "$variant" \
        || { echo "check-generated.sh: could not build the remainder-by-0 variant: no ' % ' in $f" >&2; exit 1; }
      set +e
      rust_build "$out" "$variant" > "$variant.log" 2>&1
      rc=$?
      set -e
      expect_reject "$rc" "$variant.log" 'unconditional_panic' \
        "$variant (rustc should deny a u32 remainder by the constant 0)"
      echo "$f with % 0: rejected by rustc (unconditional_panic)"
    done
    ;;

  wgsl-rem0)
    [ "$#" -ge 2 ] || usage
    require naga sed grep
    out="$1"; shift
    mkdir -p "$out"
    for f in "$@"; do
      stem=$(stem_of "$f")
      variant="$out/${stem}_rem0.wgsl"
      sed -E '\#^[[:space:]]*//#b; 0,/ % /s// % 0u * /' "$f" > "$variant"
      grep -q ' % 0u \* ' "$variant" \
        || { echo "check-generated.sh: could not build the remainder-by-0 variant: no ' % ' in $f" >&2; exit 1; }
      set +e
      wgsl_validate "$variant" > "$variant.log" 2>&1
      rc=$?
      set -e
      expect_reject "$rc" "$variant.log" 'Division by zero' \
        "$variant (naga should reject a u32 remainder by the constant 0u)"
      echo "$f with % 0u: rejected by naga (Division by zero)"
    done
    ;;

  self-test)
    [ "$#" -eq 1 ] || usage
    require rustc naga sed grep mkdir rm cmp
    out="$1"
    # The directory is removed and recreated: refuse an empty path, the root and the current
    # directory, so that a missing argument cannot write fixtures to / or delete the work tree.
    case "$out" in
      "" | / | . | ./ | .. | ../) echo "self-test: refusing output directory '$out'" >&2; exit 2 ;;
    esac
    [ "$(cd "$(dirname -- "$out")" 2>/dev/null && pwd -P)/$(basename -- "$out")" != "$(pwd -P)" ] || {
      echo "self-test: refusing the current directory as output directory" >&2; exit 2; }
    self="${BASH_SOURCE[0]}"
    rm -rf "$out"
    mkdir -p "$out/nobin"

    # Fixtures in the form the generators emit: a u32 shift by a constant below 32.
    cat > "$out/fixture_shift.rs" <<'EOF'
pub fn fixture_step(state: u32) -> u32 {
    let mut x = state;
    x ^= x << 31u32;
    x
}
EOF
    cat > "$out/fixture_shift.wesl" <<'EOF'
fn fixture_step(state: u32) -> u32 {
    var x = state;
    x = x ^ (x << 31u);
    return x;
}
EOF

    # Fixtures with a u32 remainder by a non-zero divisor, in the form the generators emit.
    cat > "$out/fixture_rem.rs" <<'EOF'
pub fn fixture_rem(r: u32, b: u32) -> u32 {
    r % (if b == 0u32 { 1u32 } else { b })
}
EOF
    cat > "$out/fixture_rem.wesl" <<'EOF'
fn fixture_rem(r: u32, b: u32) -> u32 {
    return r % select(b, 1u, b == 0u);
}
EOF

    # A function with named temporaries, as the lowerings print it: the text that the #guard
    # in Evidentc/Ir/RustLower.lean (and Evidentc/Ir/WgslLower.lean) checks the printer prints
    # for the same IR program. A declaration that no later statement assigns is a `let`.
    cat > "$out/fixture_let.rs" <<'EOF'
pub fn f(a: u32, b: u32) -> u32 {
    let t = a ^ b;
    let mut s = t;
    for i in 0..2u32 {
        let u = s.wrapping_add(i);
        s = u ^ t;
    }
    s
}
EOF
    cat > "$out/fixture_let.wesl" <<'EOF'
fn f(a: u32, b: u32) -> u32 {
    let t = a ^ b;
    var s = t;
    for (var i = 0u; i < 2u; i++) {
        let u = s + i;
        s = u ^ t;
    }
    return s;
}
EOF

    # Integer literals with the suffix u32, as the Rust lowering prints them: the text that the
    # #guard in Evidentc/Ir/RustLower.lean checks the printer prints. Without the suffixes
    # (the variants below), rustc infers i32 for `t` and rejects 4294967295, and rejects the
    # method call on `u`.
    cat > "$out/fixture_lit.rs" <<'EOF'
pub fn f(a: u32) -> u32 {
    let t = 4294967295u32;
    let u = 5u32;
    if t == 4294967295u32 { u.wrapping_add(a) } else { a }
}
EOF

    # Two declarations with different names, and the text that the #guard in
    # Evidentc/Ir/WgslLower.lean checks the printer prints for a program that declares `x`
    # twice, which Program.checked rejects: naga rejects it as a redefinition.
    cat > "$out/fixture_decl.wesl" <<'EOF'
fn f(a: u32) -> u32 {
    let y = a;
    var x = y ^ 1u;
    x = x ^ a;
    return x;
}
EOF
    cat > "$out/fixture_redef.wesl" <<'EOF'
fn f(a: u32) -> u32 {
    let x = a;
    var x = x ^ 1u;
    x = x ^ a;
    return x;
}
EOF

    # Positive controls: the fixtures pass, so a rejection below is caused by the shift amount,
    # the divisor, the lint that the variant of fixture_let.rs or fixture_lit.rs draws, or the
    # second declaration of `x`.
    "$BASH" "$self" rust "$out" "$out/fixture_shift.rs" "$out/fixture_rem.rs" "$out/fixture_let.rs" \
      "$out/fixture_lit.rs"
    "$BASH" "$self" wgsl "$out/fixture_shift.wesl" "$out/fixture_rem.wesl" "$out/fixture_let.wesl" \
      "$out/fixture_decl.wesl"
    # Negative tests: the same fixtures with the shift amount 32, or the divisor 0, are
    # rejected.
    "$BASH" "$self" rust-shift32 "$out" "$out/fixture_shift.rs"
    "$BASH" "$self" wgsl-shift32 "$out" "$out/fixture_shift.wesl"
    "$BASH" "$self" rust-rem0 "$out" "$out/fixture_rem.rs"
    "$BASH" "$self" wgsl-rem0 "$out" "$out/fixture_rem.wesl"

    # Negative tests of -Dwarnings: fixture_let.rs with the temporary `t` bound with `let mut`
    # (unused_mut), with an assignment to `s` before the loop, so that the value `s` is
    # declared with is never read (unused_assignments), and with a temporary that nothing
    # reads (unused_variables).
    expect_lint() {
      local name="$1" lint="$2" script="$3" variant log rc
      variant="$out/$name.rs"
      log="$out/$name.log"
      sed -e "$script" "$out/fixture_let.rs" > "$variant"
      if cmp -s "$variant" "$out/fixture_let.rs"; then
        echo "check-generated.sh: could not build the variant $name of fixture_let.rs" >&2
        exit 1
      fi
      set +e
      rust_build "$out" "$variant" > "$log" 2>&1
      rc=$?
      set -e
      expect_reject "$rc" "$log" "$lint" "$variant (rustc -Dwarnings should deny $lint)"
      echo "fixture_let.rs variant $name: rejected by rustc ($lint)"
    }
    expect_lint fixture_let_mut unused_mut 's/let t = /let mut t = /'
    expect_lint fixture_unread_assign unused_assignments 's/^    let mut s = t;$/&\n    s = a;/'
    expect_lint fixture_unread_let unused_variables 's/^    let t = a ^ b;$/&\n    let w = t;/'

    # Negative tests of the printing and checking rules: fixture_lit.rs without the u32
    # suffixes of `t` (rustc infers i32 for `t` and rejects 4294967295) or of `u` (a method
    # call on a binding of unknown integer type, E0689), and with the comparison
    # `t < 0u32` or `4294967295u32 < t`, which Expr.checked rejects (unused_comparisons); fixture_redef.wesl, a second
    # declaration of `x` in one scope.
    expect_lit() {
      local name="$1" pattern="$2" script="$3" variant log rc
      variant="$out/$name.rs"
      log="$out/$name.log"
      sed -e "$script" "$out/fixture_lit.rs" > "$variant"
      if cmp -s "$variant" "$out/fixture_lit.rs"; then
        echo "check-generated.sh: could not build the variant $name of fixture_lit.rs" >&2
        exit 1
      fi
      set +e
      rust_build "$out" "$variant" > "$log" 2>&1
      rc=$?
      set -e
      expect_reject "$rc" "$log" "$pattern" "$variant (rustc -Dwarnings should reject it)"
      echo "fixture_lit.rs variant $name: rejected by rustc ($pattern)"
    }
    expect_lit fixture_lit_i32 'literal out of range for `i32`' 's/4294967295u32/4294967295/g'
    expect_lit fixture_lit_receiver 'E0689' 's/= 5u32;/= 5;/'
    expect_lit fixture_lit_cmp0 'comparison is useless due to type limits' \
      's/if t == 4294967295u32/if t < 0u32/'
    expect_lit fixture_lit_cmpmax 'comparison is useless due to type limits' \
      's/if t == 4294967295u32/if 4294967295u32 < t/'
    set +e
    wgsl_validate "$out/fixture_redef.wesl" > "$out/fixture_redef.log" 2>&1
    rc=$?
    set -e
    expect_reject "$rc" "$out/fixture_redef.log" 'redefinition of `x`' \
      "$out/fixture_redef.wesl (naga should reject a second declaration of x)"
    echo "fixture_redef.wesl: rejected by naga (redefinition of x)"

    # Overflow checks at run time, built as the experiments build: the library by rust_build,
    # the harness with -O and --extern. A `+` printed for `wrapping_add`, or a shift whose
    # `& 31u32` was dropped, must panic in the harness on (0xFFFFFFFF, 1) and on a shift by 32.
    # The checks follow the crate where a function is code-generated: a non-generic function
    # without #[inline] is code-generated in the library, so they hold only while rust_build
    # leaves the library unoptimised with overflow checks on. With an optimised library
    # (-O, or -C opt-level=1), rustc 1.97 also code-generates such functions in the -O
    # harness, which drops the checks even with -C overflow-checks=on in the library. This
    # case fails if the checks are lost.
    # One library holds the correct and the planted functions, so the case costs one library
    # build. The #[inline] and generic forms are code-generated in the harness that calls them
    # (a type parameter alone is enough), so they keep their checks only if the harness is
    # built with -C overflow-checks=on too: they are the case of the harness mode below.
    cat > "$out/fixture_wrap_ok.rs" <<'EOF'
pub fn fixture_add(a: u32, b: u32) -> u32 {
    a.wrapping_add(b)
}

pub fn fixture_shr(x: u32, s: u32) -> u32 {
    x >> (s & 31u32)
}

#[inline]
pub fn fixture_add_inline(a: u32, b: u32) -> u32 {
    a.wrapping_add(b)
}

#[inline]
pub fn fixture_shr_inline(x: u32, s: u32) -> u32 {
    x >> (s & 31u32)
}

pub fn fixture_add_generic<T>(a: u32, b: u32) -> u32 {
    a.wrapping_add(b)
}

pub fn fixture_shr_generic<T>(x: u32, s: u32) -> u32 {
    x >> (s & 31u32)
}
EOF
    sed -e 's/fn fixture_/fn planted_/' -e 's/a\.wrapping_add(b)/a + b/' -e 's/x >> (s & 31u32)/x >> s/' \
      "$out/fixture_wrap_ok.rs" > "$out/fixture_wrap_planted.rs"
    if [ "$(grep -c -e '^    a + b$' -e '^    x >> s$' "$out/fixture_wrap_planted.rs")" -ne 6 ]; then
      echo "check-generated.sh: could not plant all six defects in fixture_wrap_planted.rs" >&2
      exit 1
    fi
    cat "$out/fixture_wrap_ok.rs" "$out/fixture_wrap_planted.rs" > "$out/fixture_wrap.rs"
    cat > "$out/wrap_harness.rs" <<'EOF'
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let a: u32 = args[2].parse().unwrap();
    let b: u32 = args[3].parse().unwrap();
    let r = match args[1].as_str() {
        "fixture_add" => fixture_wrap::fixture_add(a, b),
        "fixture_shr" => fixture_wrap::fixture_shr(a, b),
        "planted_add" => fixture_wrap::planted_add(a, b),
        "planted_shr" => fixture_wrap::planted_shr(a, b),
        "fixture_add_inline" => fixture_wrap::fixture_add_inline(a, b),
        "fixture_shr_inline" => fixture_wrap::fixture_shr_inline(a, b),
        "planted_add_inline" => fixture_wrap::planted_add_inline(a, b),
        "planted_shr_inline" => fixture_wrap::planted_shr_inline(a, b),
        "fixture_add_generic" => fixture_wrap::fixture_add_generic::<()>(a, b),
        "fixture_shr_generic" => fixture_wrap::fixture_shr_generic::<()>(a, b),
        "planted_add_generic" => fixture_wrap::planted_add_generic::<()>(a, b),
        "planted_shr_generic" => fixture_wrap::planted_shr_generic::<()>(a, b),
        _ => panic!("unknown function"),
    };
    println!("{r}");
}
EOF
    rust_build "$out" "$out/fixture_wrap.rs"
    rustc --edition=2021 -Dwarnings -O "$out/wrap_harness.rs" \
      --extern fixture_wrap="$out/libfixture_wrap.rlib" -o "$out/wrap_harness"
    # The same harness through the harness mode: the verification build (its defaults) and the
    # release build that a benchmark uses.
    "$BASH" "$self" harness "$out/wrap_harness.rs" \
      --extern fixture_wrap="$out/libfixture_wrap.rlib" -o "$out/wrap_verify"
    "$BASH" "$self" harness "$out/wrap_harness.rs" --overflow-checks off \
      --extern fixture_wrap="$out/libfixture_wrap.rlib" -o "$out/wrap_release"
    # --opt 3 sets the optimisation level alone: overflow checks stay on unless turned off. On
    # rustc 1.97 -O is opt-level=3 too, so the run below checks that overflow checks survive;
    # only the printed flags tell --opt 3 from a fall-back to -O.
    "$BASH" "$self" harness "$out/wrap_harness.rs" --opt 3 \
      --extern fixture_wrap="$out/libfixture_wrap.rlib" -o "$out/wrap_o3" | tee "$out/wrap_o3.log"
    grep -qF -- "-C opt-level=3 -C overflow-checks=on ok" "$out/wrap_o3.log" || {
      echo "check-generated.sh: harness --opt 3 did not build with -C opt-level=3 -C overflow-checks=on" >&2
      exit 1
    }
    # An --opt value outside release, none and 3 is a usage error (exit code 2), not a default.
    set +e
    "$BASH" "$self" harness "$out/wrap_harness.rs" --opt 2 \
      --extern fixture_wrap="$out/libfixture_wrap.rlib" -o "$out/wrap_o2" > "$out/wrap_o2.log" 2>&1
    rc=$?
    set -e
    if [ "$rc" -ne 2 ] || [ -e "$out/wrap_o2" ] || ! grep -q -- "--opt must be release, none or 3, not '2'" "$out/wrap_o2.log"; then
      cat "$out/wrap_o2.log" >&2
      echo "check-generated.sh: harness --opt 2 exited with $rc, expected 2, a message and no binary" >&2
      exit 1
    fi
    echo "harness --opt 2: rejected with exit code 2"
    # run_wrap BIN FN A B: run FN(A, B) in the harness OUT_DIR/BIN; sets rc and log.
    run_wrap() {
      log="$out/$1_$2.log"
      set +e
      "$out/$1" "$2" "$3" "$4" > "$log" 2>&1
      rc=$?
      set -e
    }
    # expect_run [BIN] FN A B WANT: WANT is the printed result, or the panic message. BIN is
    # wrap_harness unless given.
    expect_run() {
      local bin=wrap_harness
      [ "$#" -eq 4 ] || { bin="$1"; shift; }
      local fn="$1" a="$2" b="$3" want="$4"
      run_wrap "$bin" "$fn" "$a" "$b"
      case "$want" in
        attempt*) expect_reject "$rc" "$log" "$want" "$fn($a, $b) (harness $bin should panic)" ;;
        *) if [ "$rc" -ne 0 ] || [ "$(cat "$log")" != "$want" ]; then
             cat "$log" >&2
             echo "check-generated.sh: $fn($a, $b) in harness $bin should print $want and exit 0" >&2
             exit 1
           fi ;;
      esac
      echo "fixture_wrap.rs: $fn($a, $b) in harness $bin: $want"
    }
    for form in "" _inline _generic; do
      expect_run wrap_verify "fixture_add$form" 4294967295 1 0
      expect_run wrap_verify "fixture_shr$form" 1 32 1
      expect_run wrap_verify "planted_add$form" 4294967295 1 'attempt to add with overflow'
      expect_run wrap_verify "planted_shr$form" 1 32 'attempt to shift right with overflow'
      expect_run wrap_o3 "fixture_add$form" 4294967295 1 0
      expect_run wrap_o3 "fixture_shr$form" 1 32 1
      expect_run wrap_o3 "planted_add$form" 4294967295 1 'attempt to add with overflow'
      expect_run wrap_o3 "planted_shr$form" 1 32 'attempt to shift right with overflow'
      # The release build must compute the same values with the correct functions. Whether a
      # planted defect panics there depends on where rustc code-generates the function, so
      # it is printed, not required.
      expect_run wrap_release "fixture_add$form" 4294967295 1 0
      expect_run wrap_release "fixture_shr$form" 1 32 1
      run_wrap wrap_release "planted_add$form" 4294967295 1
      echo "fixture_wrap.rs: planted_add$form(4294967295, 1) in harness wrap_release (recorded): exit $rc, $(grep -m 1 -o -e "attempt to [a-z ]*" -e "^[0-9][0-9]*$" "$log")"
      run_wrap wrap_release "planted_shr$form" 1 32
      echo "fixture_wrap.rs: planted_shr$form(1, 32) in harness wrap_release (recorded): exit $rc, $(grep -m 1 -o -e "attempt to [a-z ]*" -e "^[0-9][0-9]*$" "$log")"
    done
    expect_run fixture_add 4294967295 1 0
    expect_run fixture_shr 1 32 1
    expect_run planted_add 4294967295 1 'attempt to add with overflow'
    expect_run planted_shr 1 32 'attempt to shift right with overflow'

    # A missing tool is an error with exit code 127 and a message, not a skipped check.
    expect_missing() {
      local tool="$1" log="$out/missing_$1_$2.log" rc
      shift
      set +e
      PATH="$out/nobin" "$BASH" "$self" "$@" > "$log" 2>&1
      rc=$?
      set -e
      if [ "$rc" -ne 127 ] || ! grep -q "required tool not found: $tool" "$log"; then
        cat "$log" >&2
        echo "check-generated.sh: mode $1 without $tool on PATH exited with $rc, expected 127 and a message" >&2
        exit 1
      fi
      echo "mode $1 without $tool on PATH: exit code 127, required tool not found"
    }
    expect_missing rustc rust "$out" "$out/fixture_shift.rs"
    expect_missing rustc harness "$out/wrap_harness.rs" -o "$out/wrap_missing"
    expect_missing naga wgsl "$out/fixture_shift.wesl"
    expect_missing rustc rust-shift32 "$out" "$out/fixture_shift.rs"
    expect_missing naga wgsl-shift32 "$out" "$out/fixture_shift.wesl"
    expect_missing rustc rust-rem0 "$out" "$out/fixture_rem.rs"
    expect_missing naga wgsl-rem0 "$out" "$out/fixture_rem.wesl"

    echo "check-generated.sh self-test passed"
    ;;

  *)
    usage
    ;;
esac
