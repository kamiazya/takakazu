#!/usr/bin/env bash
# Runs check.sh, without its step 5, on copies of the tool with one fault each. Usage: [WORK=NEW_DIR] bash mutants.sh
# Exit 0 only when check.sh passes on the unchanged tool, before and after the others, and on the copies marked `passes`, and fails on
# every other one with the words that are given for it: a machine without the device fails too, but with other words.
# WORK is where everything is built (default: out/mutants, which is replaced).
set -uo pipefail
cd "$(dirname "$0")" || exit 1
here="$PWD"
[ -n "${WORK:-}" ] || { rm -rf out/mutants; mkdir -p out; WORK=out/mutants; }
mkdir "$WORK" || exit 1
WORK="$(realpath "$WORK")" bad=0
export CARGO_TARGET_DIR="$WORK/target"
mkdir "$WORK/tool" && cp -r Cargo.toml Cargo.lock check.sh src samples "$WORK/tool" || exit 1
m() {  # EXPECTED(passes|WORDS) NAME (OLD NEW)..
  python3 -I - "$here/src/main.rs" "$WORK/tool/src/main.rs" "${@:3}" <<'P' || { echo "$2: not applied"; bad=1; return; }
import sys
text = open(sys.argv[1]).read()
for old, new in zip(sys.argv[3::2], sys.argv[4::2]):
    assert old in text, old
    text = text.replace(old, new, 1)
open(sys.argv[2], "w").write(text)
P
  local code=0 said log="$WORK/$2.log"
  WORK="$WORK/check" bash "$WORK/tool/check.sh" --without-lean > "$log" 2>&1 || code=$?
  rm -rf "$WORK/check"
  # A copy that does not compile shows nothing.
  if grep -q '^error: could not compile `evidence-runner`' "$log"; then said="DOES NOT COMPILE"
  elif [ $code = 0 ]; then said=passes
  elif grep -qaF -- "$1" "$log"; then said="found: $1"
  else said="FAILS WITH OTHER WORDS: $(grep -a '^FAILED\|^Error\|^[<>] \|panicked at src' "$log" | head -2 | cut -c1-140 | paste -sd'~')"; fi
  [ "$said" = "$1" ] || [ "$said" = "found: $1" ] || { bad=1; said="NOT AS EXPECTED: $said"; }
  echo "$2: $said"
}
m passes unchanged
[ $bad = 0 ] || { echo "the unchanged tool does not pass: nothing is learned from the others" >&2; exit 1; }

m "row 4992 depends on what the output held" dispatch-one-group-less 'div_ceil(64), 1, 1' 'div_ceil(64).max(2) - 1, 1, 1'
m "row 4992 depends on what the output held" dispatch-floor '(size as u32 / 4).div_ceil(64)' 'size as u32 / 4 / 64'
m "row 1088000 depends on what the output held" dispatch-clamped '(size as u32 / 4).div_ceil(64)' '(size as u32 / 4).div_ceil(64).min(17000)'
m "row 4999 depends on what the output held" gpu-size-guard-off-by-one 'Runner_At.x < arrayLength(&Runner_Found)' 'Runner_At.x + 1u < arrayLength(&Runner_Found)'
m "> control_differ=1099986" compare-low-16 'values[i] != expected[i]' 'values[i] as u16 != expected[i] as u16'
m "> control_differ=1100074" compare-not-last '(0..rows.len()).filter' '(0..rows.len() - 1).filter'
m "> control_differ=99980" compare-first-100000 '(0..rows.len()).filter' '(0..rows.len().min(100000)).filter'
m "outside-1 passed" range-no-lower 'w < lo || w > hi' '{ let _ = lo; w > hi }'
m "outside-3 passed" range-first-argument-only 'r.iter().zip(&bounds).any' 'r.iter().zip(&bounds).take(1).any'
m "outside-2 passed" range-upper-plus-one 'w < lo || w > hi' 'w < lo || *w > hi.saturating_add(1)'
m "twice passed" twice-adjacent-only 'sorted.sort_unstable();' 'sorted.reverse();'
m "repaired: no line control_differ=0" control-against-found 'differing(&control).len()' '(0..rows.len()).filter(|&i| control[i] != found[i]).count()'
m "many-rs: no line program_sha256=" program-digest-constant 'let program = sha256(' 'let program = "0".repeat(64); let _ = sha256('
m 'left: "wgsl, Vulkan, Cpu"' device-type-cpu 'format!("wgsl, {backend:?}, {device_type:?}")' '{ let _ = device_type; format!("wgsl, {backend:?}, Cpu") }'
m "some-rows-rs: no line first=777" first-is-last 'differ.first()' 'differ.last()'
m "panics: another reason" rust-panics-ignored 'if !out.status.success()' 'if !out.status.success() && false'
m "optimized: no line differ=0" no-optimization '"-O", "--edition"' '"--edition"'
m "first-place-rs: no line control_differ=100" replace-all 'source.replacen(from, to, 1)' 'source.replace(from, to)'

m "built-in: another reason" name-not-checked 'if defined != 1' 'if defined != 1 && false'
m "built-in: another reason" name-not-checked-in-the-text '[("the text", &source), ("the broken copy", &broken)]' '[("the broken copy", &broken)]'
m "built-in-in-the-copy passed" name-not-checked-in-the-copy '[("the text", &source), ("the broken copy", &broken)]' '[("the text", &source)]'
m "named-twice passed" name-twice-accepted 'if defined != 1' 'if defined == 0'
m 'left: ("new", "new")' result-written-in-place 'out.join("result.part"), result)' 'out.join("result.txt"), result)' \
  'Ok(fs::rename(out.join("result.part"), out.join("result.txt"))?)' 'Ok(())'
m "other-device-wgsl passed" environment-not-compared 'if environment != measured' 'if environment != measured && false'
m "outside-2 passed" range-lower-only 'w < lo || w > hi' '{ let _ = hi; w < lo }'
m "outside-5 passed" range-not-last-argument 'r.iter().zip(&bounds).any' 'r.iter().zip(&bounds[..bounds.len().max(2) - 1]).any'
m "many-wgsl: no line tool=wgpu" version-of-another-package 'locked("wgpu")' 'locked("pollster")'

m "a text that reads the output" both-outputs-start-at-0 'run(0xff)?' 'run(0)?'
m "a text that reads the output" the-two-runs-not-compared 'zeros[i] != ones[i]' 'zeros[i] != ones[i] && false'
m "a row left as it was" the-two-runs-compared-at-first-rows '(0..zeros.len()).find' '(0..zeros.len().min(100)).find'
m "reads-the-output: another reason" wgsl-names-counted-as-characters 'if !wgsl {' 'if !wgsl || true {'
m 'left: "wgsl, Vulkan, Cpu"' environment-fixed-words 'format!("wgsl, {backend:?}, {device_type:?}")' '{ let _ = device_type; "wgsl, Vulkan, Cpu".to_string() }'
m "other-device-wgsl passed" environment-as-asked 'measured = place;' '{ let _ = place; measured = environment.to_string(); }'
m "xorshift-rs: no line entry=xorshift32_step.exact" entry-constant 'entry={entry}' 'entry=mix3.exact'
m "xorshift-rs: no line range=" range-constant 'range={range}' 'range=a=3..1000,b=0..4294967295,c=7..70000'
m "xorshift-rs: no line seed=7" seed-constant 'seed={seed}' 'seed=20261223'
m "xorshift-rs: no line inputs=" inputs-constant 'inputs={about},' 'inputs=ends and random rows,'
m "xorshift-rs: no line against=" against-constant 'against={against}:' 'against=the formula of mix3 in 128-bit integers:'
m "xorshift-rs: no line reference_sha256=" reference-digest-constant 'reference_sha256={reference_sha256}' "reference_sha256=$(sha256sum < samples/mix3_reference.rs | cut -d' ' -f1)"
m "one-other-rs: found is not what the text gave" found-holds-the-answers 'let bytes: Vec<u8> = found.iter()' 'let bytes: Vec<u8> = expected.iter()'
m "more-than-planned passed" more-rows-than-planned 'planned.parse() != Ok(rows.len())' 'planned.parse::<usize>().map_or(true, |p| p > rows.len())'
m "carriage-return passed" only-line-feed-refused 'c.is_control()' "c == '\\n'"
m "line-separator passed" separators-accepted "c.is_control() || matches!(c, '\\u{2028}' | '\\u{2029}')" 'c.is_control()'
m "paragraph-separator passed" paragraph-separator-accepted "'\\u{2028}' | '\\u{2029}'" "'\\u{2028}'"
m "next-line passed" only-ascii-control-refused 'c.is_control()' 'c.is_ascii_control()'
m "only-spaces passed" spaces-accepted "value.trim_matches(' ').is_empty()" 'value.is_empty()'
m "empty passed" empty-accepted "value.trim_matches(' ').is_empty()" 'false'
m "given-twice passed" more-arguments-accepted 'if given.len() != KEYS.len()' 'if given.len() < KEYS.len()'
m "missing-text: another reason" missing-argument-filled 'value.ok_or(format!("{key}=... is missing"))?' 'value.unwrap_or("7")'
m "there passed" old-directory-accepted 'fs::create_dir(out).map_err' 'fs::create_dir_all(out).map_err'
m "< end=ok" no-last-line $'nothing is said of them\nend=ok' 'nothing is said of them'
# Not found: fixed words where the unit test does not reach; every device of this machine is a Cpu. See Limits.
m passes environment-fixed-words-in-main 'measured = place;' '{ let _ = place; measured = "wgsl, Vulkan, Cpu".to_string(); }'
# Equivalent as long as Cargo.lock has the same version of both.
m passes naga-version-of-wgpu 'locked("naga")' 'locked("wgpu")'

m "sha256_of_every_length_to_three_blocks" sha256-padding 'bytes.len() + 9' 'bytes.len() + 8'
m "sha256_of_every_length_to_three_blocks" sha256-length-in-bytes 'bytes.len() as u64 * 8' 'bytes.len() as u64'
m "sha256_of_every_length_to_three_blocks" sha256-one-constant '0xc671_78f2' '0xc671_78f3'
m "> subject=rust: sha256:" subject-of-the-broken-copy 'sha256(source.as_bytes())' 'sha256(broken.as_bytes())'

m passes unchanged-at-the-end
[ $bad = 0 ] && echo "all as expected"
exit $bad
