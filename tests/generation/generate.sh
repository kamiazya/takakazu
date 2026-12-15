#!/usr/bin/env bash
# Write the generated files of the reference crate into DIR (tests/generation/expected, or a
# temporary directory for the drift check of check.sh): every file of the crate except
# Cargo.toml and Cargo.lock, which are kept by hand and by cargo.
#
# From the Lean generator (`lake exe generate`, Main.lean):
#
#   src/random/xorshift32.rs              `generate rust-api` (the step and the safe API),
#                                         then the declaration of the module `host` below
#   src/random/xorshift32/host.rs         `generate rust-host` (the GPU seed buffer helper)
#   src/shaders/random/xorshift32.wesl    `generate wesl`, with `fn ` at the start of a line
#                                         made `public fn ` (WESL lets another package import
#                                         only a `public` declaration)
#   src/random/xorshift32/vectors.txt     `generate oracle`: after the `#` header, one line
#                                         `input expected` (hex) per input, expected being
#                                         Reference.step evaluated by compiled Lean
#   src/random/xorshift32/link_entry.wesl `generate entry`: imports xorshift32_step from the
#                                         WESL package
#   manifest.json                         `generate manifest COUNTS` (claims, layer
#                                         fingerprints, static cost), with COUNTS the output of
#                                         `mutants.py --counts` on the files above
#
# and, for each fixture NAME of Constructs (array_state, guarded_div):
#
#   src/fixture/NAME.rs                   `generate rust-fixture NAME`
#   src/shaders/fixture/NAME.wesl         `generate wesl-fixture NAME`, with `fn ` at the start
#                                         of a line made `public fn `
#   src/fixture/NAME/vectors.txt          `generate oracle NAME`: after the `#` header, one
#                                         line of arguments and expected words (hex) per input
#   src/fixture/NAME/link_entry.wesl      `generate entry fixture/NAME`: imports every function
#                                         of the module
#
# Written by this script (fixed text):
#
#   src/lib.rs           the module `random` behind the Cargo feature `xorshift32`, the module
#                        `fixture` behind the features `array_state` and `guarded_div`, the WESL
#                        package, and the test modules
#   src/random.rs        the module `xorshift32`
#   src/fixture.rs       the modules `array_state` and `guarded_div`, each behind its feature
#   src/fixture/NAME/tests.rs  the generated tests of each fixture: its Rust functions against
#                        vectors.txt (feature NAME), the link of link_entry.wesl (always), and
#                        each WESL function on a GPU (feature gpu-test)
#   build.rs             packages src/shaders as the WESL package `generation_reference`
#   src/test_support.rs  helpers of the generated tests
#   src/random/xorshift32/tests.rs  the generated tests: the Rust step against vectors.txt
#                        (feature xorshift32), the link of link_entry.wesl with wesl, validated
#                        with naga (always), the WESL step on a GPU with wgpu (opt-in feature
#                        gpu-test), and two exhaustive tests, ignored unless asked for
#                        (check.sh --exhaustive)
#   and, in src/random/xorshift32.rs, the doc comment and declaration of the module `host`,
#   whose doctests use gpu_seed_buffer and require that rustc rejects a &[u32] argument
#
# Usage: bash tests/generation/generate.sh DIR
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
case "$#" in
  1) dest="$1" ;;
  *) echo "usage: generate.sh DIR" >&2; exit 2 ;;
esac
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

mkdir -p "$dest"
dest="$(cd "$dest" && pwd)"
# Generate into a temporary directory first, so that a failing generator leaves DIR unchanged.
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
c="$tmp/crate"
m="$c/src/random/xorshift32"
mkdir -p "$m" "$c/src/shaders/random"

gen() { (cd "$here" && lake exe generate "$@"); }

gen rust-api > "$c/src/random/xorshift32.rs"
cat >> "$c/src/random/xorshift32.rs" <<'RS'

/// Host-side helpers for the GPU path of xorshift32.
///
/// The seeds pass through [`host::gpu_seed_buffer`] unchanged:
///
/// ```
/// use core::num::NonZeroU32;
/// use generation_reference::random::xorshift32::host::gpu_seed_buffer;
///
/// let raw = [1u32, 42, 0xdeadbeef];
/// let seeds: Vec<NonZeroU32> = raw.iter().map(|&s| NonZeroU32::new(s).unwrap()).collect();
/// assert_eq!(gpu_seed_buffer(&seeds), raw);
/// ```
///
/// A `&[u32]`, which may hold 0, is rejected by the type checker (E0308):
///
/// ```compile_fail,E0308
/// use generation_reference::random::xorshift32::host::gpu_seed_buffer;
///
/// let _ = gpu_seed_buffer(&[0u32, 1]);
/// ```
pub mod host;
RS
gen rust-host > "$m/host.rs"
gen wesl > "$tmp/xorshift32.wgsl"
sed 's/^fn /public fn /' "$tmp/xorshift32.wgsl" > "$c/src/shaders/random/xorshift32.wesl"
grep -q '^public fn ' "$c/src/shaders/random/xorshift32.wesl" \
  || { echo "generate.sh: no function in the output of generate wesl" >&2; exit 1; }
gen oracle > "$m/vectors.txt"
gen entry > "$m/link_entry.wesl"

# The fixtures of Constructs.
mkdir -p "$c/src/shaders/fixture"
for f in array_state guarded_div; do
  mkdir -p "$c/src/fixture/$f"
  gen rust-fixture "$f" > "$c/src/fixture/$f.rs"
  gen wesl-fixture "$f" > "$tmp/$f.wgsl"
  sed 's/^fn /public fn /' "$tmp/$f.wgsl" > "$c/src/shaders/fixture/$f.wesl"
  grep -q '^public fn ' "$c/src/shaders/fixture/$f.wesl" \
    || { echo "generate.sh: no function in the output of generate wesl-fixture $f" >&2; exit 1; }
  gen oracle "$f" > "$c/src/fixture/$f/vectors.txt"
  gen entry "fixture/$f" > "$c/src/fixture/$f/link_entry.wesl"
done

python3 "$here/mutants.py" --crate "$c" --counts > "$tmp/counts.txt"
gen manifest "$tmp/counts.txt" > "$c/manifest.json"

cat > "$m/tests.rs" <<'RS'
//! Tests of the model `random/xorshift32` against test vectors computed from its Lean
//! reference. Generated by takakazu; do not edit.
//!
//! `vectors.txt` is `lake exe generate oracle` of tests/generation: after the `#` header, one
//! line `input expected` (hex) per input, 64 boundary inputs and 1024 splitmix64 inputs from
//! seed 20240601, where expected is Reference.step input evaluated by compiled Lean.
//! `link_entry.wesl` is `lake exe generate entry` of tests/generation: it imports every public
//! function of the WESL module.
use crate::test_support::link;
#[cfg(any(feature = "xorshift32", feature = "gpu-test"))]
use crate::test_support::{rows, Function, Kind};

#[cfg(any(feature = "xorshift32", feature = "gpu-test"))]
const VECTORS: &str = include_str!("vectors.txt");

/// The function of the model: its argument is the first column of a row of `vectors.txt`, and
/// its result the second.
#[cfg(any(feature = "xorshift32", feature = "gpu-test"))]
const FUNCTION: Function = Function { name: "xorshift32_step", arity: 1, expected: 1, words: 1, kind: Kind::Value };

/// The Rust function equals the Lean reference on every row of `vectors.txt`.
#[cfg(feature = "xorshift32")]
#[test]
fn rust_matches_lean_vectors() {
    use crate::random::xorshift32::xorshift32_step;
    use crate::test_support::check_rust;
    let rows = rows(VECTORS, 16, 2);
    check_rust(&rows, FUNCTION, |a| vec![xorshift32_step(a[0])]);
}

/// The entry that imports every public function of the WESL module links with wesl against
/// the package, and naga validates the linked WGSL.
#[test]
fn wesl_module_links_and_validates() {
    link(include_str!("link_entry.wesl"));
}

/// The WESL function, run with wgpu on the Vulkan adapter, equals the Lean reference on every
/// row of `vectors.txt`. Without an adapter the test prints a message and checks nothing.
#[cfg(feature = "gpu-test")]
#[test]
fn wesl_on_gpu_matches_lean_vectors() {
    let rows = rows(VECTORS, 16, 2);
    crate::test_support::check_gpu("random::xorshift32", &rows, FUNCTION);
}

/// Every nonzero u32: the Rust step gives a nonzero u32, and xorshift32_next gives the same
/// value as the step. About 2^32 steps, so it runs only when asked for, in release mode.
#[cfg(feature = "xorshift32")]
#[test]
#[ignore = "exhaustive: run by tests/generation/check.sh --exhaustive, in release mode"]
fn exhaustive_nonzero_and_next() {
    use crate::random::xorshift32::{xorshift32_next, xorshift32_step};
    use core::num::NonZeroU32;
    let mut inputs = 0u64;
    for x in 1..=u32::MAX {
        let y = xorshift32_step(x);
        assert_ne!(y, 0, "xorshift32_step({x:#010x}) is 0");
        let n = xorshift32_next(NonZeroU32::new(x).unwrap());
        assert_eq!(n.get(), y, "xorshift32_next({x:#010x}) differs from xorshift32_step");
        inputs += 1;
    }
    assert_eq!(inputs, (1u64 << 32) - 1);
    println!("exhaustive: {inputs} nonzero inputs mapped to nonzero values, xorshift32_next equal to the step");
}

/// From seed 1 the Rust step returns to 1 after exactly 2^32 - 1 steps, and never reaches 0.
#[cfg(feature = "xorshift32")]
#[test]
#[ignore = "exhaustive: run by tests/generation/check.sh --exhaustive, in release mode"]
fn exhaustive_period_from_seed_1() {
    use crate::random::xorshift32::xorshift32_step;
    let mut x = 1u32;
    let mut steps = 0u64;
    loop {
        x = xorshift32_step(x);
        steps += 1;
        if x == 1 {
            break;
        }
        assert!(x != 0, "reached zero after {steps} steps");
        assert!(steps < 1u64 << 32, "no return to 1 within 2^32 steps");
    }
    assert_eq!(steps, (1u64 << 32) - 1, "period from seed 1");
    println!("exhaustive: period from seed 1: {steps}");
}
RS

cat > "$c/src/fixture/array_state/tests.rs" <<'RS'
//! Tests of the fixture `fixture/array_state` against test vectors computed from its Lean value
//! model. Generated by takakazu; do not edit.
//!
//! `vectors.txt` is `lake exe generate oracle array_state` of tests/generation: after the `#`
//! header, one line `s0 s1 s2 s3 n0 n1 n2 n3` (hex) per state, where n0 to n3 are the words of
//! Constructs.ArrayState.next of the state s0 to s3, evaluated by compiled Lean.
//! `link_entry.wesl` is `lake exe generate entry fixture/array_state` of tests/generation: it
//! imports every public function of the WESL module.
use crate::test_support::link;
#[cfg(any(feature = "array_state", feature = "gpu-test"))]
use crate::test_support::{rows, Function, Kind};

#[cfg(any(feature = "array_state", feature = "gpu-test"))]
const VECTORS: &str = include_str!("vectors.txt");

/// The functions of the fixture: the arguments are the first four columns of a row of
/// `vectors.txt`, and the four words of the result the last four. `array_state_next` returns
/// them as an array; `array_state_advance` stores them through its pointer (reference) to the
/// array that holds the arguments.
#[cfg(any(feature = "array_state", feature = "gpu-test"))]
const NEXT: Function = Function { name: "array_state_next", arity: 4, expected: 4, words: 4, kind: Kind::Array };
#[cfg(any(feature = "array_state", feature = "gpu-test"))]
const ADVANCE: Function = Function { name: "array_state_advance", arity: 4, expected: 4, words: 4, kind: Kind::InPlace };

/// The Rust functions equal the Lean reference on every row of `vectors.txt`.
#[cfg(feature = "array_state")]
#[test]
fn rust_matches_lean_vectors() {
    use crate::fixture::array_state::{array_state_advance, array_state_next};
    use crate::test_support::check_rust;
    let rows = rows(VECTORS, 16, 8);
    check_rust(&rows, NEXT, |a| array_state_next(a[0], a[1], a[2], a[3]).to_vec());
    check_rust(&rows, ADVANCE, |a| {
        let mut s = [a[0], a[1], a[2], a[3]];
        array_state_advance(&mut s);
        s.to_vec()
    });
}

/// The entry that imports every public function of the WESL module links with wesl against
/// the package, and naga validates the linked WGSL.
#[test]
fn wesl_module_links_and_validates() {
    link(include_str!("link_entry.wesl"));
}

/// The WESL function `array_state_next`, run with wgpu on the Vulkan adapter, returns the
/// Lean reference on every row of `vectors.txt`. Without an adapter the test prints a message
/// and checks nothing.
#[cfg(feature = "gpu-test")]
#[test]
fn wesl_next_on_gpu_matches_lean_vectors() {
    let rows = rows(VECTORS, 16, 8);
    crate::test_support::check_gpu("fixture::array_state", &rows, NEXT);
}

/// The WESL function `array_state_advance`, run with wgpu on the Vulkan adapter on a
/// function-scope array that holds the arguments, leaves the Lean reference in that array on
/// every row of `vectors.txt`. Without an adapter the test prints a message and checks nothing.
#[cfg(feature = "gpu-test")]
#[test]
fn wesl_advance_on_gpu_matches_lean_vectors() {
    let rows = rows(VECTORS, 16, 8);
    crate::test_support::check_gpu("fixture::array_state", &rows, ADVANCE);
}
RS

cat > "$c/src/fixture/guarded_div/tests.rs" <<'RS'
//! Tests of the fixture `fixture/guarded_div` against test vectors computed from its Lean value
//! model. Generated by takakazu; do not edit.
//!
//! `vectors.txt` is `lake exe generate oracle guarded_div` of tests/generation: after the `#`
//! header, one line `a0 a1 a2 a3 a4 a5 a6 a7 d q r` (hex) per input, where [q, r] is
//! Constructs.GuardedDiv.divRem of the input, evaluated by compiled Lean.
//! `link_entry.wesl` is `lake exe generate entry fixture/guarded_div` of tests/generation: it
//! imports every public function of the WESL module.
use crate::test_support::link;
#[cfg(any(feature = "guarded_div", feature = "gpu-test"))]
use crate::test_support::{rows, Function, Kind};

#[cfg(any(feature = "guarded_div", feature = "gpu-test"))]
const VECTORS: &str = include_str!("vectors.txt");

/// The function of the fixture: its nine arguments are the first nine columns of a row of
/// `vectors.txt`, and the two words of its array result the last two.
#[cfg(any(feature = "guarded_div", feature = "gpu-test"))]
const FUNCTION: Function = Function { name: "guarded_div_rem", arity: 9, expected: 9, words: 2, kind: Kind::Array };

/// The Rust function equals the Lean reference on every row of `vectors.txt`.
#[cfg(feature = "guarded_div")]
#[test]
fn rust_matches_lean_vectors() {
    use crate::fixture::guarded_div::guarded_div_rem;
    use crate::test_support::check_rust;
    let rows = rows(VECTORS, 16, 11);
    check_rust(&rows, FUNCTION, |a| guarded_div_rem(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8]).to_vec());
}

/// The entry that imports every public function of the WESL module links with wesl against
/// the package, and naga validates the linked WGSL.
#[test]
fn wesl_module_links_and_validates() {
    link(include_str!("link_entry.wesl"));
}

/// The WESL function, run with wgpu on the Vulkan adapter, returns the Lean reference on every
/// row of `vectors.txt`. Without an adapter the test prints a message and checks nothing.
#[cfg(feature = "gpu-test")]
#[test]
fn wesl_on_gpu_matches_lean_vectors() {
    let rows = rows(VECTORS, 16, 11);
    crate::test_support::check_gpu("fixture::guarded_div", &rows, FUNCTION);
}
RS

cat > "$c/src/lib.rs" <<'RS'
//! The reference output of tests/generation: the model xorshift32, generated by takakazu from
//! a Lean model, for Rust and WGSL, and two fixtures of constructs of the lowerings.
//! Generated by takakazu; do not edit.
//!
//! Rust: the module `random::xorshift32`, behind the Cargo feature `xorshift32`; the fixtures
//! `fixture::array_state` and `fixture::guarded_div`, behind the features `array_state` and
//! `guarded_div`.
//!
//! WESL: the same model and fixtures as the WESL package `generation_reference`, modules
//! `random::xorshift32` (`src/shaders/random/xorshift32.wesl`), `fixture::array_state` and
//! `fixture::guarded_div` (`src/shaders/fixture/`), whatever the features. Add
//! [`shaders::PACKAGE`] to the `wesl` compiler and import single items, as in
//! `import generation_reference::random::xorshift32::xorshift32_step;`.
//!
//! What is proven, tested and assumed about the model is listed in `manifest.json`, each
//! claim with its target (`rust`, `wesl` or `shared`) and layer.
//!
//! Tests (`cargo test`): `src/random/xorshift32/tests.rs` compares the Rust step (with the
//! feature `xorshift32`) with `vectors.txt`, test vectors printed by the Lean generator from
//! the model, and links an entry that imports the WESL step with `wesl` and validates the
//! linked WGSL with `naga`. With the opt-in feature `gpu-test`, it also runs the WESL step
//! with `wgpu` (Vulkan backend) and compares the output with `vectors.txt`; when no Vulkan
//! adapter is found, that test writes a message to standard error and checks nothing. The
//! vectors are finite samples of the inputs. Two exhaustive tests are ignored unless asked
//! for (`cargo test --release --features xorshift32 -- --ignored`). The tests of the fixtures,
//! `src/fixture/*/tests.rs`, do the same for their functions, without exhaustive tests.

#[cfg(feature = "xorshift32")]
pub mod random;

#[cfg(any(feature = "array_state", feature = "guarded_div"))]
pub mod fixture;

wesl_core::wesl_pkg!(
    /// The WESL package `generation_reference`, built from `src/shaders` by the build script.
    pub shaders,
    "generation_reference.rs"
);

#[cfg(test)]
mod test_support;

#[cfg(test)]
#[path = "random/xorshift32/tests.rs"]
mod random_xorshift32_tests;

#[cfg(test)]
#[path = "fixture/array_state/tests.rs"]
mod fixture_array_state_tests;

#[cfg(test)]
#[path = "fixture/guarded_div/tests.rs"]
mod fixture_guarded_div_tests;
RS

cat > "$c/src/fixture.rs" <<'RS'
//! Fixtures of constructs of the lowerings of Evidentc.Ir, for the tests of tests/generation.
//! Generated by takakazu; do not edit.

#[cfg(feature = "array_state")]
pub mod array_state;

#[cfg(feature = "guarded_div")]
pub mod guarded_div;
RS

cat > "$c/src/random.rs" <<'RS'
//! Random number generation. Generated by takakazu; do not edit.

pub mod xorshift32;
RS

cat > "$c/build.rs" <<'RS'
//! Packages the WESL modules under src/shaders as the WESL package `generation_reference`, in
//! OUT_DIR/generation_reference.rs, which src/lib.rs includes. Generated by takakazu; do not
//! edit.

fn main() {
    println!("cargo::rerun-if-changed=src/shaders");
    wesl::PackageBuilder::new("generation_reference")
        .scan_root("src/shaders")
        .expect("failed to scan the WESL modules in src/shaders")
        .validate()
        .expect("a WESL module in src/shaders is not valid")
        .build_artifact()
        .expect("failed to write the WESL package");
}
RS

cat > "$c/src/test_support.rs" <<'RS'
//! Helpers of the generated tests (`src/random/xorshift32/tests.rs`,
//! `src/fixture/*/tests.rs`). Generated by takakazu; do not edit.
use std::borrow::Cow;

use wesl::resolver::PackageResolver;
use wesl::syntax::{ModulePath, PathOrigin};

/// How a function gives its result words. Each variant is built only by the tests of the
/// features that have such a function, so with another feature alone it is not built.
#[cfg(any(feature = "xorshift32", feature = "array_state", feature = "guarded_div", feature = "gpu-test"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    /// One u32 result.
    #[cfg_attr(not(any(feature = "xorshift32", feature = "gpu-test")), allow(dead_code))]
    Value,
    /// An array result, `[u32; N]` in Rust and `array<u32, N>` in WESL.
    #[cfg_attr(not(any(feature = "array_state", feature = "guarded_div", feature = "gpu-test")), allow(dead_code))]
    Array,
    /// A store of the whole array that holds the arguments, through `&mut [u32; N]` in Rust and
    /// `ptr<function, array<u32, N>>` in WESL.
    #[cfg_attr(not(any(feature = "array_state", feature = "gpu-test")), allow(dead_code))]
    InPlace,
}

/// A function of a model: its name, the number of its u32 arguments, which are the first
/// columns of a row of test vectors, the first column of its expected result, the number of
/// words of the result (the columns from `expected` on), and how it gives them.
#[cfg(any(feature = "xorshift32", feature = "array_state", feature = "guarded_div", feature = "gpu-test"))]
#[derive(Clone, Copy)]
pub(crate) struct Function {
    pub name: &'static str,
    pub arity: usize,
    pub expected: usize,
    pub words: usize,
    pub kind: Kind,
}

/// The rows of test vectors printed by a Lean generator: one row per line of `width` numbers
/// in base `radix` separated by single spaces; lines that start with `#` are comments.
/// Panics on a malformed line, and when there is no row.
#[cfg(any(feature = "xorshift32", feature = "array_state", feature = "guarded_div", feature = "gpu-test"))]
pub(crate) fn rows(text: &str, radix: u32, width: usize) -> Vec<Vec<u32>> {
    let mut rows = Vec::new();
    for (n, line) in text.lines().enumerate() {
        if line.starts_with('#') {
            continue;
        }
        let row: Vec<u32> = line
            .split(' ')
            .map(|f| {
                u32::from_str_radix(f, radix)
                    .unwrap_or_else(|e| panic!("vectors line {}: {f:?}: {e}", n + 1))
            })
            .collect();
        assert_eq!(row.len(), width, "vectors line {}: {line:?}", n + 1);
        rows.push(row);
    }
    assert!(!rows.is_empty(), "no test vectors");
    rows
}

/// Checks the Rust function `rust` of `f`, which returns the words of the result, on every
/// row.
#[cfg(any(feature = "xorshift32", feature = "array_state", feature = "guarded_div"))]
pub(crate) fn check_rust(rows: &[Vec<u32>], f: Function, rust: impl Fn(&[u32]) -> Vec<u32>) {
    for (n, row) in rows.iter().enumerate() {
        let args = &row[..f.arity];
        assert_eq!(
            rust(args),
            &row[f.expected..f.expected + f.words],
            "{} ({:?}) on vector {n}, arguments {args:#010x?}",
            f.name,
            f.kind
        );
    }
}

/// Resolves the main module to `entry`, and every other module from the WESL package of
/// this crate.
struct EntryResolver<'a> {
    entry: &'a str,
    packages: PackageResolver,
}

impl wesl::Resolver for EntryResolver<'_> {
    fn resolve_source<'b>(&'b self, path: &ModulePath) -> Result<Cow<'b, str>, wesl::error::ResolveError> {
        if path.origin == PathOrigin::Absolute && path.components.is_empty() {
            Ok(Cow::Borrowed(self.entry))
        } else {
            self.packages.resolve_source(path)
        }
    }
}

/// Links the WESL module `entry`, which imports from the package `generation_reference`, with
/// the wesl compiler (default `CompileOptions`) against [`crate::shaders::PACKAGE`], checks
/// that naga parses and validates the linked WGSL (`ValidationFlags::all()`, no optional
/// capabilities), and returns it.
pub(crate) fn link(entry: &str) -> String {
    let mut packages = PackageResolver::new();
    packages.add_package(&crate::shaders::PACKAGE);
    let wgsl = wesl::Compiler::new_with_resolver(
        wesl::CompileOptions::default(),
        EntryResolver { entry, packages },
    )
    .compile_root()
    .unwrap_or_else(|e| panic!("wesl failed to link the entry:\n{e}\n{entry}"))
    .to_string();
    let module = naga::front::wgsl::parse_str(&wgsl)
        .unwrap_or_else(|e| panic!("naga cannot parse the linked WGSL:\n{}", e.emit_to_string(&wgsl)));
    naga::valid::Validator::new(naga::valid::ValidationFlags::all(), naga::valid::Capabilities::empty())
        .validate(&module)
        .unwrap_or_else(|e| panic!("naga rejects the linked WGSL:\n{}", e.emit_to_string(&wgsl)));
    wgsl
}

/// Runs the function `f`, from the WESL module `module` (`<domain>::<model>`), as a compute
/// shader with wgpu on the first Vulkan adapter, on the arguments of every row, and checks
/// each output word against the expected columns: the result of a `Value` function, the words
/// of the array of an `Array` function, and the words that an `InPlace` function leaves in a
/// function-scope `var` that holds the arguments. When there is no Vulkan adapter, writes a
/// message through the test harness's capture (check.sh shows it with --show-output) and
/// checks nothing.
#[cfg(feature = "gpu-test")]
pub(crate) fn check_gpu(module: &str, rows: &[Vec<u32>], f: Function) {
    let instance = wgpu::Instance::new(wgpu::InstanceDescriptor {
        backends: wgpu::Backends::VULKAN,
        ..wgpu::InstanceDescriptor::new_without_display_handle()
    });
    let adapter = match pollster::block_on(instance.request_adapter(&Default::default())) {
        Ok(adapter) => adapter,
        Err(e) => {
            // Through the test harness's capture (eprint!), not straight to stderr: check.sh
            // runs the tests with --show-output, so the harness prints the line whole, after the
            // tests, where its own `test ... ok` lines cannot split it.
            let line = format!(
                "generation-reference gpu-test: SKIPPED, no Vulkan adapter ({e}): the WESL function {module}::{} was not run\n",
                f.name
            );
            eprint!("{line}");
            return;
        }
    };
    let info = adapter.get_info();
    let (device, queue) = pollster::block_on(adapter.request_device(&Default::default()))
        .unwrap_or_else(|e| panic!("cannot create a device on {:?}: {e}", info.name));
    let args = (0..f.arity).map(|k| format!("input[{}u * i + {k}u]", f.arity)).collect::<Vec<_>>().join(", ");
    let stores = |result: &str| {
        (0..f.words).map(|k| format!("        output[{}u * i + {k}u] = {result}[{k}u];\n", f.words)).collect::<String>()
    };
    let (count, body) = match f.kind {
        Kind::Value => ("arrayLength(&output)".to_string(), format!("        output[i] = {}({args});\n", f.name)),
        Kind::Array => (
            format!("arrayLength(&output) / {}u", f.words),
            format!("        let r = {}({args});\n{}", f.name, stores("r")),
        ),
        Kind::InPlace => (
            format!("arrayLength(&output) / {}u", f.words),
            format!("        var s = array<u32, {}>({args});\n        {}(&s);\n{}", f.words, f.name, stores("s")),
        ),
    };
    let entry = format!(
        "import generation_reference::{module}::{name};

@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {{
    let i = gid.x;
    if i < {count} {{
{body}    }}
}}
",
        name = f.name
    );
    let wgsl = link(&entry);
    let input: Vec<u32> = rows.iter().flat_map(|r| r[..f.arity].iter().copied()).collect();
    let output = run(&device, &queue, &wgsl, &input, rows.len() * f.words);
    for (n, row) in rows.iter().enumerate() {
        assert_eq!(
            &output[n * f.words..(n + 1) * f.words],
            &row[f.expected..f.expected + f.words],
            "{module}::{} on the GPU ({:?}), vector {n}, arguments {:#010x?}",
            f.name,
            info.name,
            &row[..f.arity]
        );
    }
    let line = format!(
        "generation-reference gpu-test: {module}::{} matched {} vectors on {:?} ({:?}, driver {:?})\n",
        f.name,
        rows.len(),
        info.name,
        info.backend,
        info.driver_info
    );
    eprint!("{line}");
}

/// Runs the compute entry point `main` of `wgsl` on `input` (binding 0) and returns the
/// `words` words of the output buffer (binding 1).
#[cfg(feature = "gpu-test")]
fn run(device: &wgpu::Device, queue: &wgpu::Queue, wgsl: &str, input: &[u32], words: usize) -> Vec<u32> {
    use wgpu::util::DeviceExt;
    let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
        label: None,
        source: wgpu::ShaderSource::Wgsl(wgsl.into()),
    });
    let pipeline = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
        label: None,
        layout: None,
        module: &module,
        entry_point: Some("main"),
        compilation_options: Default::default(),
        cache: None,
    });
    let bytes: Vec<u8> = input.iter().flat_map(|w| w.to_le_bytes()).collect();
    let input_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &bytes,
        usage: wgpu::BufferUsages::STORAGE,
    });
    let size = (words * 4) as u64;
    let output_buf = device.create_buffer(&wgpu::BufferDescriptor {
        label: None,
        size,
        usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
        mapped_at_creation: false,
    });
    let read_buf = device.create_buffer(&wgpu::BufferDescriptor {
        label: None,
        size,
        usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
        mapped_at_creation: false,
    });
    let bind = device.create_bind_group(&wgpu::BindGroupDescriptor {
        label: None,
        layout: &pipeline.get_bind_group_layout(0),
        entries: &[
            wgpu::BindGroupEntry { binding: 0, resource: input_buf.as_entire_binding() },
            wgpu::BindGroupEntry { binding: 1, resource: output_buf.as_entire_binding() },
        ],
    });
    let mut encoder = device.create_command_encoder(&Default::default());
    {
        let mut pass = encoder.begin_compute_pass(&Default::default());
        pass.set_pipeline(&pipeline);
        pass.set_bind_group(0, &bind, &[]);
        pass.dispatch_workgroups((words as u32).div_ceil(64), 1, 1);
    }
    encoder.copy_buffer_to_buffer(&output_buf, 0, &read_buf, 0, size);
    queue.submit([encoder.finish()]);
    let slice = read_buf.slice(..);
    slice.map_async(wgpu::MapMode::Read, |r| r.expect("mapping the output buffer failed"));
    device
        .poll(wgpu::PollType::Wait { submission_index: None, timeout: None })
        .expect("waiting for the GPU failed");
    let output: Vec<u32> = slice
        .get_mapped_range()
        .expect("cannot read the output buffer")
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
        .collect();
    read_buf.unmap();
    output
}
RS

# Replace the generated files of DIR, keeping Cargo.toml, Cargo.lock and cargo's target/.
rm -rf "$dest/src" "$dest/build.rs" "$dest/manifest.json"
mv "$c/src" "$c/build.rs" "$c/manifest.json" "$dest/"
