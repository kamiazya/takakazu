#!/usr/bin/env bash
# Runs the tool on two functions, in Rust and in WGSL, tries its failures, and gives its results to `#generate_with_evidence`.
# Exit code 0 means that everything is as stated here. On the first failure, print what failed and exit with a nonzero code.
#
# Usage: bash check.sh [--without-lean]
#   --without-lean   leaves out step 5, the reading of the results in Lean; the last line says so (mutants.sh uses it).
#   WORK=NEW_DIR     where everything but the Lean library is built (default: out/check, which is replaced).
#   LVP_ICD=FILE     the Vulkan driver (default: Mesa lavapipe). A missing driver is a failure, not a skipped step.
# Needs cargo and rustc, python3, sha256sum, the Vulkan loader and lavapipe, and for step 5 lake (elan).
set -euo pipefail
case "$#:${1:-}" in
  0:) lean=yes;;
  1:--without-lean) lean=no;;
  *) echo "usage: check.sh [--without-lean]" >&2; exit 2;;
esac
cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then export PATH="$HOME/.elan/bin:$PATH"; fi
trap 'code=$?; [ "$code" = 0 ] || echo "FAIL: evidence-runner (exit code $code)" >&2' EXIT
[ -n "${WORK:-}" ] || { rm -rf out/check; mkdir -p out; WORK=out/check; }
mkdir "$WORK"
WORK="$(realpath "$WORK")" d="$PWD/samples"
icd="${LVP_ICD:-/usr/share/vulkan/icd.d/lvp_icd.json}"
export VK_DRIVER_FILES="$icd" VK_ICD_FILENAMES="$icd" CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$WORK/target}"
cargo build --locked --release -j2
cargo test --locked --release -j2 -q
tool="$CARGO_TARGET_DIR/release/evidence-runner"
wrong() { echo "FAILED: $*" >&2; exit 1; }
sha() { sha256sum < "$1" | cut -d' ' -f1; }

rustc -O --edition 2021 -o "$WORK/inputs" "$d/inputs.rs"
mix_range=a=3..1000,b=0..4294967295,c=7..70000
"$WORK/inputs" 1100000 3 1000 0 4294967295 7 70000 > "$WORK/many.in"
"$WORK/inputs" 100000 3 1000 0 4294967295 7 70000 > "$WORK/mix.in"
"$WORK/inputs" 100000 0 4294967295 > "$WORK/xorshift.in"

# The arguments that a control does not give are those of mix3 in Rust. A later one replaces an earlier one here.
run() {  # OUT KEY=VALUE..
  local -A a=([text]="$d/mix3.rs" [name]=mix3 [range]="$mix_range" [inputs]="$WORK/mix.in" [planned]=100125 [entry]=mix3.exact
    [reference]="$d/mix3_reference.rs" [from]=">> 7u" [to]=">> 8u" [about]="ends and random rows" [seed]=20261223
    [against]="the formula of mix3 in 128-bit integers")
  local given=() k
  for k in "${@:2}"; do a[${k%%=*}]="${k#*=}"; done
  case "${a[text]}" in *.wgsl) k="wgsl, Vulkan, Cpu";; *) k="rust, Cpu";; esac
  a[environment]="${a[environment]:-$k}"
  for k in "${!a[@]}"; do given+=("$k=${a[$k]}"); done
  "$tool" "${given[@]}" "out=$WORK/$1"
}
has() { grep -qx -- "$2" "$WORK/$1/result.txt" || wrong "$1: no line $2"; }

# 1. Three arguments and many rows: the whole result is the one that samples/mix3_expected.py computes from the inputs.
rustc="$(rustc --version), option -O,"
version() { cargo tree --locked -i "$1" --depth 0 --prefix none | sed -n "s/^$1 v//p"; }
tool_of() {  # LANGUAGE: a pattern, since the driver is the machine's
  if [ "$1" = rs ]; then echo "$rustc for the text and the reference"
  else echo "wgpu $(version wgpu) with naga $(version naga), Vulkan, llvmpipe (.*), llvmpipe .*, for the text, and $rustc for the reference"; fi
}
for l in rust:rs wgsl:wgsl; do
  e="${l#*:}"
  run "many-$e" "text=$d/mix3.$e" "inputs=$WORK/many.in" planned=1100125
  python3 -I "$d/mix3_expected.py" "${l%:*}" "$d/mix3.$e" "$d/mix3_reference.rs" "$WORK/many.in" "$WORK/many-$e/found" > "$WORK/many-$e.expected"
  diff "$WORK/many-$e.expected" <(grep -v '^program_sha256=\|^tool=' "$WORK/many-$e/result.txt") || wrong "many-$e"
  has "many-$e" "tool=$(tool_of "$e")"
  has "many-$e" "program_sha256=$(cat src/main.rs Cargo.toml Cargo.lock | sha256sum | cut -d' ' -f1)"
done
echo "1. mix3: $(grep '^samples\|^control_differ' "$WORK/many-rs/result.txt" | paste -sd' '), as computed from the inputs"

# 2. One argument: the values agree, and the two languages give the same. The arguments that are copied to the result are not those
# of mix3, so that a line with fixed words is found.
step=(name=xorshift32_step "range=state=0..4294967295" "inputs=$WORK/xorshift.in" planned=100004 "reference=$d/xorshift32_reference.rs"
  "from=<< 5u" "to=<< 6u")
for e in rs wgsl; do
  run "xorshift-$e" "text=$d/xorshift32_step.$e" "${step[@]}" entry=xorshift32_step.exact "about=other rows" seed=7 "against=another reference"
  has "xorshift-$e" differ=0; has "xorshift-$e" "entry=xorshift32_step.exact"
  has "xorshift-$e" "range=state=0..4294967295"; has "xorshift-$e" seed=7
  has "xorshift-$e" "inputs=other rows, 100004 rows with the sha256 $(sha "$WORK/xorshift.in")"
  has "xorshift-$e" "against=another reference: 0 of 100004 values differ from it, FNV-1a 64 of the values [0-9a-f]\{16\}"
  has "xorshift-$e" "reference_sha256=$(sha "$d/xorshift32_reference.rs")"
done
cmp "$WORK/xorshift-rs/found" "$WORK/xorshift-wgsl/found"
echo "2. xorshift32: $(grep '^samples\|^control_differ' "$WORK/xorshift-rs/result.txt" | paste -sd' ')"

# 3. Differences are reported. A reference with one other answer; the first input is 3,0,7.
for e in rs wgsl; do run "mix-$e" "text=$d/mix3.$e"; done
sed 's/^pub fn expected(\[a, b, c\]: \[u32; 3\]) -> u32 {$/&\n    if (a, b, c) == (3, 0, 7) { return 1 << 16; }/' "$d/mix3_reference.rs" > "$WORK/one-other.rs"
for e in rs wgsl; do
  run "one-other-$e" "text=$d/mix3.$e" "reference=$WORK/one-other.rs" 2> "$WORK/one-other.log"
  has "one-other-$e" differ=1; has "one-other-$e" first=3,0,7
  cmp "$WORK/one-other-$e/found" "$WORK/mix-$e/found" || wrong "one-other-$e: found is not what the text gave"
done
# A text whose fault the change repairs: the difference is still reported.
sed 's/>> 7u/>> 8u/' "$d/mix3.rs" > "$WORK/faulty.rs"
run repaired "text=$WORK/faulty.rs" "from=>> 8u" "to=>> 7u" 2> "$WORK/repaired.log"
has repaired "$(grep '^control_differ=' "$WORK/mix-rs/result.txt" | sed 's/^control_//')"; has repaired control_differ=0
# a ^ 5 for a = 0..65571, with other values at some rows; the reference is written without ^.
python3 -I -c 'import array, sys; array.array("I", range(65572)).tofile(sys.stdout.buffer)' > "$WORK/rows.in"
echo 'pub fn expected([a]: [u32; 1]) -> u32 { a / 8 * 8 + [5, 4, 7, 6, 1, 0, 3, 2][(a % 8) as usize] }' > "$WORK/xor5.rs"
rows=(name=f range=a=0..65571 "inputs=$WORK/rows.in" planned=65572 "reference=$WORK/xor5.rs" "from=^ 5u" "to=^ 4u")
wrong_at() {  # OUT CONDITION BITS DIFFER FIRST: in both languages, a text that is wrong by BITS where CONDITION holds
  echo "pub fn f(a: u32) -> u32 { if !($2) { a ^ 5u32 } else { a ^ 5u32 ^ $3u32 } }" > "$WORK/$1.rs"
  echo "fn f(a: u32) -> u32 { if (!($2)) { return a ^ 5u; } return a ^ 5u ^ $3u; }" > "$WORK/$1.wgsl"
  for e in rs wgsl; do
    run "$1-$e" "text=$WORK/$1.$e" "${rows[@]}" 2> "$WORK/$1.log"
    has "$1-$e" "differ=$4"; has "$1-$e" "first=$5"
  done
}
wrong_at last-row "a == 65571" 2 1 65571
wrong_at top-bit "a == 777" 2147483648 1 777
wrong_at some-rows "a == 777 || a == 40000 || a == 65571" 2 3 777
# Only the first place of `from` is changed: here the one that 100 rows reach.
echo "pub fn f(a: u32) -> u32 { if a < 100 { a ^ 5u32 } else { a ^ 5u32 } }" > "$WORK/first-place.rs"
echo "fn f(a: u32) -> u32 { if (a < 100u) { return a ^ 5u; } return a ^ 5u; }" > "$WORK/first-place.wgsl"
for e in rs wgsl; do
  run "first-place-$e" "text=$WORK/first-place.$e" "${rows[@]}"
  has "first-place-$e" differ=0; has "first-place-$e" control_differ=100
done
# Values of 0 at the rows of the last group of 64, which is not full: a row that is not run is a difference.
echo "fn f(a: u32) -> u32 { if (a < 64u) { return 1u; } return 0u; }" > "$WORK/tail.wgsl"
echo "pub fn expected([a]: [u32; 1]) -> u32 { (a < 64) as u32 }" > "$WORK/tail-reference.rs"
run tail "text=$WORK/tail.wgsl" "${rows[@]}" "reference=$WORK/tail-reference.rs" "from=return 1u" "to=return 2u"
has tail differ=0
# The option that the result names is the one in use: it turns the assertions of a debug build off.
echo "pub fn f(a: u32) -> u32 { if cfg!(debug_assertions) { a } else { a ^ 5u32 } }" > "$WORK/optimized.rs"
run optimized "text=$WORK/optimized.rs" "${rows[@]}"
has optimized differ=0
echo "3. differences are reported"

# 4. Names, and what is refused. A function with a name that the tool uses itself, or could use.
for n in main inputs found at text words w; do
  for e in rs wgsl; do
    sed "s/xorshift32_step/$n/" "$d/xorshift32_step.$e" > "$WORK/named-$n.$e"
    run "named-$n-$e" "text=$WORK/named-$n.$e" "${step[@]}" "name=$n"
    has "named-$n-$e" differ=0
  done
done
echo "names: any of these runs"
# Two functions in one text: the results name the one that ran.
for e in rs wgsl; do
  { cat "$d/xorshift32_step.$e"; echo; sed 's/xorshift32_step/other_step/; s/b ^ (b << \(5u[32]*\))/(b << \1) ^ b/' "$d/xorshift32_step.$e"; } > "$WORK/two.$e"
  run "two-first-$e" "text=$WORK/two.$e" "${step[@]}" "from=b ^ (b << 5u" "to=b ^ (b << 6u"
  run "two-second-$e" "text=$WORK/two.$e" "${step[@]}" name=other_step "from=(b << 5u" "to=(b << 6u" 2> "$WORK/two.log" && wrong "the change was in the other function"
  run "two-other-$e" "text=$WORK/two.$e" "${step[@]}" name=other_step "from=$(sed -n 's/.*\((b << 5u[32]*) ^ b\).*/\1/p' "$WORK/two.$e")" "to=b"
  has "two-first-$e" 'control=the function xorshift32_step, the first "b ^ (b << 5u" of the text changed to "b ^ (b << 6u", the same inputs'
  grep -q '^control=the function other_step, ' "$WORK/two-other-$e/result.txt" || wrong "two-other-$e does not name its function"
  has "two-first-$e" differ=0; has "two-other-$e" differ=0
done
echo "two functions: the result names the one that ran"

refused() {  # OUT PATTERN KEY=VALUE..: fails, says PATTERN, and leaves no result
  if run "$1" "${@:3}" 2> "$WORK/$1.log"; then wrong "$1 passed"; fi
  [ ! -e "$WORK/$1/result.txt" ] || wrong "$1 left a result"
  grep -q -- "$2" "$WORK/$1.log" || { cat "$WORK/$1.log" >&2; wrong "$1: another reason"; }
  echo "refused: $1"
}
head -c -4 "$WORK/mix.in" > "$WORK/short.in"
: > "$WORK/empty.in"
sed 's/^pub fn expected.*{$/&\n    if b == 0 { print!("abcd"); }/' "$d/mix3_reference.rs" > "$WORK/extra-answers.rs"
sed 's/a: u32/a: u33/' "$d/mix3.rs" > "$WORK/bad.rs"
sed 's/a: u32/a: u33/' "$d/mix3.wgsl" > "$WORK/bad.wgsl"
head -c 24 "$WORK/mix.in" > "$WORK/cut.in"
printf 'fn reads(state: u32) -> u32 {\n    return inputs[0] ^ (state << 5u);\n}\n' > "$WORK/reads.wgsl"
refused cut-short "100125 inputs are planned, but 2 are given" "inputs=$WORK/cut.in"
refused reads-the-inputs "no definition in scope for identifier" "text=$WORK/reads.wgsl" "${step[@]}" name=reads
# A text that reads the output, by the name of the tool or by its own; one that hides the entry point of the tool behind a comment.
# That the values do not depend on what the output held is tried by a unit test of src/main.rs, which these texts do not reach.
echo 'fn f(a: u32) -> u32 { return ~Runner_Found[a] ^ 5u; }' > "$WORK/reads-output.wgsl"
refused reads-the-output "no definition in scope for identifier: .Runner_Found" "text=$WORK/reads-output.wgsl" "${rows[@]}"
{ echo '@group(0) @binding(1) var<storage, read_write> mine: array<u32>;'; sed 's/Runner_Found/mine/' "$WORK/reads-output.wgsl"; } > "$WORK/declares-output.wgsl"
refused declares-the-output "Bindings for .* conflict with other resource" "text=$WORK/declares-output.wgsl" "${rows[@]}"
{ cat "$WORK/last-row.wgsl"; echo '@compute @workgroup_size(64) fn Runner_Main() {} /*'; } > "$WORK/open-comment.wgsl"
refused open-comment "comment" "text=$WORK/open-comment.wgsl" "${rows[@]}"
refused half-row "not rows of 3 words" "inputs=$WORK/short.in"
refused no-inputs "not rows of 3 words" "inputs=$WORK/empty.in"
refused too-many-answers "not one word for each input" "reference=$WORK/extra-answers.rs"
cat "$WORK/mix.in" <(head -c 12 "$WORK/mix.in") > "$WORK/twice.in"
refused twice "is given twice" planned=100126 "inputs=$WORK/twice.in"
refused more-than-planned "100124 inputs are planned, but 100125 are given" planned=100124
# Each end of each argument, one step too narrow.
i=0
for r in a=4..1000,b=0..4294967295,c=7..70000 a=3..999,b=0..4294967295,c=7..70000 a=3..1000,b=1..4294967295,c=7..70000 \
  a=3..1000,b=0..4294967294,c=7..70000 a=3..1000,b=0..4294967295,c=8..70000 a=3..1000,b=0..4294967295,c=7..69999; do
  i=$((i + 1))
  refused "outside-$i" "is outside $r" "range=$r"
done
# A name that the text, or the broken copy, does not define: a function of WGSL would answer for it.
echo "pub fn expected([a]: [u32; 1]) -> u32 { a.count_ones() }" > "$WORK/ones.rs"
builtin=("text=$d/xorshift32_step.wgsl" "${step[@]}" name=countOneBits "reference=$WORK/ones.rs")
refused built-in "the text has the function countOneBits 0 times" "${builtin[@]}"
refused built-in-hijack "the text has the function countOneBits 0 times" "${builtin[@]}" "from=fn xorshift32_step" "to=fn countOneBits"
sed 's/xorshift32_step/abs/' "$d/xorshift32_step.wgsl" > "$WORK/abs.wgsl"
refused built-in-in-the-copy "the broken copy has the function abs 0 times" "text=$WORK/abs.wgsl" "${step[@]}" name=abs "from=fn abs" "to=fn other"
{ cat "$d/xorshift32_step.rs"; echo; echo "// fn xorshift32_step(state)"; } > "$WORK/named-twice.rs"
refused named-twice "has the function xorshift32_step 2 times" "text=$WORK/named-twice.rs" "${step[@]}"
# A definition in a comment is none: in a line, in a block, made by the change, and unmade by it.
printf '// fn countOneBits(x: u32) -> u32 { return x; }\nfn other(x: u32) -> u32 { return x; }\n' > "$WORK/line.wgsl"
printf '/* fn countOneBits(x: u32) -> u32 { return x; } // */\nfn other(x: u32) -> u32 { return x; }\n' > "$WORK/block.wgsl"
printf 'fn abs(a: u32) -> u32 { return a ^ 5u; }\n' > "$WORK/abs-line.wgsl"
refused name-in-a-line "the text has the function countOneBits 0 times" "${builtin[@]}" "text=$WORK/line.wgsl" "from=// fn" "to=fn"
refused name-in-a-block "the text has the function countOneBits 0 times" "${builtin[@]}" "text=$WORK/block.wgsl" "from=/* fn" "to=fn"
refused name-into-a-comment "the broken copy has the function abs 0 times" "text=$WORK/abs-line.wgsl" "${rows[@]}" name=abs "from=fn abs" "to=// fn abs"
# In Rust the comment is counted, but no other function answers.
printf '// fn f(a)\npub fn g(a: u32) -> u32 { a ^ 5u32 }\n' > "$WORK/comment.rs"
refused name-in-a-comment-rs "cannot find function .f. in module .text" "text=$WORK/comment.rs" "${rows[@]}"
printf '// Not fn f(a), but:\nfn f (a: u32) -> u32 { return a ^ 5u; }\n' > "$WORK/spelled.wgsl"
run spelled "text=$WORK/spelled.wgsl" "${rows[@]}"
has spelled differ=0
# A text that stops at one input, whichever way: not only the missing values are seen.
echo 'pub fn f(a: u32) -> u32 { if a == 9 { panic!("no") } a ^ 5u32 }' > "$WORK/panics.rs"
refused panics "exit status: 101" "text=$WORK/panics.rs" "${rows[@]}"
refused other-device-wgsl "the run was in .*wgsl, Vulkan, Cpu.*, not in .*wgsl, Vulkan, DiscreteGpu" "text=$d/mix3.wgsl" "environment=wgsl, Vulkan, DiscreteGpu"
refused other-device-rs "the run was in .*rust, Cpu.*, not in .*wgsl, Vulkan, Cpu" "environment=wgsl, Vulkan, Cpu"
refused nothing-to-break "nothing is changed" "from=>> 9u"
for e in rs wgsl; do
  refused "not-seen-$e" "do not see the change" "text=$d/mix3.$e" from=2654435769u to=0x9e3779b9u
done
# The number of arguments, first in the reference and then in the text alone (one argument, called with three).
refused wrong-count-reference "expected an array with a size of 3, found one with a size of 1" range=a=0..4294967295 "inputs=$WORK/xorshift.in" planned=100004
three=(name=xorshift32_step "from=<< 5u" "to=<< 6u")
refused wrong-count-rs "this function takes 1 argument but 3 arguments were supplied" "text=$d/xorshift32_step.rs" "${three[@]}"
refused wrong-count-wgsl "Requires 1 arguments, but 3 are provided" "text=$d/xorshift32_step.wgsl" "${three[@]}"
refused line-break "about has a control character" "about=$(printf 'a\ndiffer=0')"
refused carriage-return "about has a control character" "about=$(printf 'a\rb')"
# What the reader refuses in a file, or reads as empty, is not written: U+2028, U+2029 and U+0085 as UTF-8, and nothing or spaces.
refused line-separator "seed has a control character or a line or paragraph separator" "seed=$(printf 'a\xe2\x80\xa8b')"
refused paragraph-separator "against has a control character or a line or paragraph separator" "against=$(printf 'a\xe2\x80\xa9b')"
refused next-line "about has a control character" "about=$(printf 'a\xc2\x85b')"
refused empty "seed is empty" seed=
refused only-spaces "against is empty" "against=  "
# Each argument once, and no other.
refused_arguments() {  # OUT PATTERN ARGUMENT..: the arguments of a run that passes, changed
  local out="$1" pattern="$2"
  shift 2
  if "$tool" "$@" "out=$WORK/$out" 2> "$WORK/$out.log"; then wrong "$out passed"; fi
  [ ! -e "$WORK/$out" ] || wrong "$out left a directory"
  grep -q -- "$pattern" "$WORK/$out.log" || { cat "$WORK/$out.log" >&2; wrong "$out: another reason"; }
  echo "refused: $out"
}
good=("text=$d/mix3.rs" name=mix3 "range=$mix_range" "inputs=$WORK/mix.in" planned=100125 entry=mix3.exact "environment=rust, Cpu"
  "reference=$d/mix3_reference.rs" "from=>> 7u" "to=>> 8u" "about=ends and random rows" seed=1 "against=the formula")
"$tool" "${good[@]}" "out=$WORK/good"
has good differ=0
refused_arguments given-twice "an argument is unknown or given twice" "${good[@]}" seed=2
refused_arguments unknown "an argument is unknown or given twice" "${good[@]}" colour=red
i=0
for a in "${good[@]}"; do
  refused_arguments "missing-${a%%=*}" "${a%%=*}=... is missing" "${good[@]:0:i}" "${good[@]:i+1}"
  i=$((i + 1))
done
if "$tool" "${good[@]}" 2> "$WORK/missing-out.log"; then wrong "missing-out passed"; fi
grep -q "out=... is missing" "$WORK/missing-out.log" || wrong "missing-out: another reason"
echo "refused: missing-out"
refused no-compile-rs "u33" "text=$WORK/bad.rs"
refused no-compile-wgsl "u33" "text=$WORK/bad.wgsl"
VK_DRIVER_FILES=/nonexistent VK_ICD_FILENAMES=/nonexistent \
  refused no-adapter "no Vulkan adapter" "text=$d/mix3.wgsl"
if run mix-rs 2> "$WORK/again.log"; then wrong "an old result was written over"; fi
echo "refused: a directory that is there"
mkdir "$WORK/there"
refused there "must be a new directory"
echo "4. the failures are refused"

# 5. The two results of step 1, read by the command of the library, and the same with a difference written into them or cut short.
if [ "$lean" = no ]; then
  echo "all as stated, without step 5"
  exit
fi
root="$(cd ../.. && pwd)"  # the repository, whose library reads the results
# Every Lean process under 3 GiB of resident memory; the bound of virtual memory only stops a runaway allocation.
lean_mem() { (cd "$root" && MALLOC_ARENA_MAX=2 python3 -I scripts/lean-mem.py 3145728 --vm-kib 67108864 -- "$@"); }
lean_mem lake build Evidentc.Frontend.Reify Evidentc.Realization.Evidence.Gate > "$WORK/library.log" 2>&1 || { cat "$WORK/library.log" >&2; wrong "the library does not build"; }
read_results() {  # DIR SED: what the command says of the two results with this change
  mkdir "$WORK/$1"
  cp "$d/Read.lean" "$WORK/$1"
  for e in rs wgsl; do sed "$2" "$WORK/many-$e/result.txt" > "$WORK/$1/$e.txt"; done
  lean_mem lake env lean "$WORK/$1/Read.lean" > "$WORK/$1/said" 2>&1
}
read_results read "" || { cat "$WORK/read/said" >&2; wrong "the results are not read"; }
for f in xorshift32_step.rs xorshift32_step.wgsl mix3.rs mix3.wgsl; do
  grep -qx "text $f: $(sha "$d/$f")" "$WORK/read/said" || wrong "samples/$f is not what the library prints"
done
for l in rust:rs wgsl:wgsl; do
  grep "^accept Read.${l%:*}: generated .*: sha256:$(sha "$d/mix3.${l#*:}");" "$WORK/read/said" | cut -d';' -f1 ||
    wrong "the ${l%:*} text is not accepted"
done
not_read() {  # DIR SED REASON: both are refused, for this reason
  if read_results "$1" "$2" || grep -q "^accept" "$WORK/$1/said"; then wrong "$1 was accepted"; fi
  for l in rust wgsl; do grep -q "^$l: .*$3" "$WORK/$1/said" || { cat "$WORK/$1/said" >&2; wrong "$1, $l: another reason"; }; done
  echo "refused by the library: $1"
}
not_read read-differ 's/^differ=0$/differ=1/' "the text differs from the reference"
not_read read-cut '$d' "no end=ok: the file is truncated"
echo "5. #generate_with_evidence accepts both results"
echo "all as stated"
