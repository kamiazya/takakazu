#!/usr/bin/env bash
# The pre-run checks of the second registration of the confirmation (CONFIRMATION-2.md, which
# reuses CONFIRMATION.md's "Pre-run checks" with the changes it lists): PR1 inputs and
# environment, PR2 the parse-only gate, PR3 resources. Every git command whose output is compared
# runs with the options and settings that fix its text (full blob ids, no renames, Myers, no
# colour, no column, POSIX df), and PR1 fails when the git configuration could change check.sh's
# own text comparisons. They build no project module and
# elaborate no registered row; they do not run check.sh. Every output goes under
# $TRIAL_TMPDIR/prerun-<UTC time>/, outside the checkout (run.sh tests the unfiltered `git status`).
#
#   LC_ALL=C LEAN_NUM_THREADS=1 TRIAL_CACHE_HOME=<abs dir> TRIAL_TMPDIR=<abs dir> confirmation-2/prerun.sh
#
# Run it, and then run.sh, from the same shell with LC_ALL=C: run.sh sorts the file list with
# `sort -z` under the caller's locale, and run 2's list is in C order. Each attempt writes to a
# new directory $TRIAL_TMPDIR/prerun-<UTC time>; earlier attempts are kept.
#
# Prints `PRE PASS <what>` or `PRE FAIL <what>` per check, then `PRERUN: PASS` (exit 0) or
# `PRERUN: FAIL (<n>)` (exit 1). Exit 2 when it cannot run. A FAIL means run.sh is not started.
set -uo pipefail
caller_git_env=$(env | grep -o '^GIT_[A-Za-z0-9_]*' | LC_ALL=C sort -u | tr '\n' ' ')
caller_lc_all=${LC_ALL:-}
caller_lang=${LANG:-}
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here"
[ -d "$HOME/.elan/bin" ] && export PATH="$HOME/.elan/bin:$PATH"
export LC_ALL=C
top=$(git rev-parse --show-toplevel)
for v in TRIAL_TMPDIR TRIAL_CACHE_HOME; do
  d=${!v:-}
  case "$d" in /*) ;; *) echo "$v must be set to an absolute path" >&2; exit 2 ;; esac
  case "$d/" in "$top"/*) echo "$v is inside the checkout" >&2; exit 2 ;; esac
done
stamp=$(date -u +%Y%m%dT%H%M%SZ)
out="${TRIAL_TMPDIR:?}/prerun-$stamp"
[ -e "$out" ] && { echo "$out exists" >&2; exit 2; }
mkdir -p "$out"
TDIR=research/selection-own-properties-trial-6
CODE=ad8902670f21d1e3e13b0cead5affd9b32a603da
BASE=dae03448c1546c253dbd49a2bb802d5ef7b115e6
REG1=a2b075257cb703a2e1d0391f1268ade87a3841f7
RUN1=52eec87cc30e0fed7505e116c8ae4814c328d504
EP=b64ae728afa2c8b8702df9f1d35c2fee06b2f264
E=eb2b02f8156515ef665b7b2bde70d38dd0d526eb
T5=92b53fdcba4c94e97e37fae30015d37b948e66c5
nfail=0
ok() { echo "PRE PASS $*"; }
no() { echo "PRE FAIL $*"; nfail=$((nfail + 1)); }
chk() { local what=$1; shift; if "$@"; then ok "$what"; else no "$what"; fi; }
# git with the settings that fix the text of what it prints (independent of the configuration)
G() { git -c core.quotePath=false -c color.ui=never -c grep.column=false -c grep.lineNumber=false \
  -c grep.fullName=false -c diff.noprefix=false -c diff.mnemonicPrefix=false -c diff.relative=false \
  -c diff.suppressBlankEmpty=false "$@"; }
FD=(diff --no-color --no-ext-diff --no-textconv --no-renames --full-index --diff-algorithm=myers
  --indent-heuristic --inter-hunk-context=0 --src-prefix=a/ --dst-prefix=b/ -U3)

main() {
  echo "prerun attempt $stamp"
  echo "caller's LC_ALL: '${caller_lc_all}'; LANG: '${caller_lang}'"
  chk "the caller's locale is LC_ALL=C (run.sh's sort -z then lists the files in C order)" [ "$caller_lc_all" = C ]
  echo "names of GIT_ variables in the caller's environment: ${caller_git_env:-none}"
  chk "no GIT_ variable is set (GIT_DIFF_OPTS, GIT_CONFIG_* and the like change or evade what git prints)" \
    [ -z "$caller_git_env" ]
  local xig; xig=${XDG_CONFIG_HOME:-$HOME/.config}/git/ignore
  chk "no global excludes file: core.excludesFile is unset and the default global ignore file is absent" \
    eval '[ -z "$(git config --get core.excludesFile)" ] && [ ! -e "$xig" ]'
  echo "== PR1: the registration commit R2, the lapse-record commit L, the first registration"
  local head l; head=$(git rev-parse HEAD); echo "HEAD (R2) $head"
  git --version
  l=$(git rev-parse HEAD^@ | tr '\n' ' '); echo "parents of R2: $l"
  l=${l% }
  chk "R2 has one parent, L" eval '[ -n "$l" ] && [ "${l#* }" = "$l" ]'
  chk "L's only parent is the first registration a2b0752" [ "$(git rev-parse "$l^@" 2>/dev/null | tr '\n' ' ')" = "$REG1 " ]
  chk "the first registration's only parent is dae0344" [ "$(git rev-parse "$REG1^@" | tr '\n' ' ')" = "$BASE " ]
  G -C "$top" diff --no-renames --name-status "$REG1" "$l" | tee "$out/l-files.txt"
  chk "L changes only CONFIRMATION.md and adds only results/CONFIRMATION-1-LAPSED.md" python3 -I - "$out/l-files.txt" "$TDIR" <<'PY'
import sys
rows = sorted(tuple(l.split("\t")) for l in open(sys.argv[1], encoding="utf-8").read().splitlines() if l)
t = sys.argv[2] + "/"
sys.exit(0 if rows == [("A", t + "results/CONFIRMATION-1-LAPSED.md"), ("M", t + "CONFIRMATION.md")] else 1)
PY
  chk "L's CONFIRMATION.md is a2b0752's with only the line '(none)' of Amendments replaced by appended text" \
    python3 -I - "$REG1" "$l" "$TDIR" <<'PY'
import subprocess, sys
show = lambda c: subprocess.run(["git", "show", f"{c}:{sys.argv[3]}/CONFIRMATION.md"], capture_output=True, check=True).stdout
a, b = show(sys.argv[1]), show(sys.argv[2])
head = b"\n## Amendments\n\n"
ok = a.endswith(head + b"(none)\n") and b.startswith(a[: -len(b"(none)\n")]) and len(b) > len(a) - len(b"(none)\n")
ok = ok and b"(none)" not in b[len(a) - len(b"(none)\n"):]
sys.exit(0 if ok else 1)
PY
  G -C "$top" diff --no-renames --name-status "$l" HEAD | tee "$out/r-files.txt"
  chk "R2 only adds CONFIRMATION-2.md and files under confirmation-2/" python3 -I - "$out/r-files.txt" "$TDIR" <<'PY'
import sys
rows = [l.split("\t") for l in open(sys.argv[1], encoding="utf-8").read().splitlines() if l]
t = sys.argv[2] + "/"
good = bool(rows) and all(r[0] == "A" and (r[1] == t + "CONFIRMATION-2.md" or r[1].startswith(t + "confirmation-2/")) for r in rows)
sys.exit(0 if good and any(r[1] == t + "CONFIRMATION-2.md" for r in rows) else 1)
PY
  echo "== PR1: the files of confirmation-2/ (CONFIRMATION-2.md) and of confirmation/ (CONFIRMATION.md)"
  local doc dir
  for doc in CONFIRMATION-2.md:confirmation-2 CONFIRMATION.md:confirmation; do
    dir=${doc#*:}; doc=${doc%%:*}
    chk "every file of $dir/ is listed in $doc with its SHA-256, and matches" python3 -I - "$doc" "$dir" <<'PY'
import hashlib, pathlib, re, subprocess, sys
doc, d = sys.argv[1], sys.argv[2]
table = {}
for line in open(doc, encoding="utf-8"):
    m = re.match(r"\| `(" + re.escape(d) + r"/[^`]+)` \|.*\| `([0-9a-f]{64})` \|\s*$", line)
    if m: table[m.group(1)] = m.group(2)
files = subprocess.run(["git", "-c", "core.quotePath=false", "ls-files", "-z", d],
                       capture_output=True, text=True, check=True).stdout.split("\0")
files = [f for f in files if f]
bad = 0
for f in files:
    got = hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest()
    want = table.get(f)
    print(f"{f}: {got} {'ok' if want == got else 'expected ' + str(want)}")
    bad += want != got
extra = sorted(set(table) - set(files))
if extra: print("listed but not committed:", extra); bad += 1
sys.exit(0 if files and not bad else 1)
PY
  done
  chk "confirmation/ is unchanged since the first registration" git diff --quiet "$REG1" HEAD -- confirmation
  echo "== PR1: the 41 trial-code blobs (equal to ad89026's)"
  G ls-tree -r --full-tree HEAD -- "$TDIR" | awk -F'\t' '{split($1, a, " "); print a[3] "  " $2}' \
    | sed "s#  $TDIR/#  #" | grep -v -E '  (results/|CONFIRMATION(-2)?\.md$|confirmation(-2)?/)' > "$out/blobs-R.txt"
  chk "the trial-code blobs at R2 are the registered list" cmp -s "$out/blobs-R.txt" - <<'BLOBS'
b4df00a9b3c0d696df130eca3f20ce1a0f7d1395  .gitignore
0225fe841fe1e0bf58d0f884dd6c92471433d8ba  ANALYSIS.md
e50cbd435041e6e44ae47c5d3c86e3ae49946613  OfferTrial/T6.lean
68ef090e0e588dc04dcf656d86c8db0c494a116f  OfferTrial/T6Scratch.lean
8e65d9a943ae1f61461129b7ef51e5ef6186456e  OfferTrial/T6Spec.lean
d90bf8bf8c76ea815f7d6ac69b6fb7c412efbb35  PREREGISTRATION.md
e6444b45db20c72d1ae53f8df9f47a147413d0cc  amendment-0/NOTES.md
8ecf3d325df1c8f757d58a05f3ad4f31c9b8bca9  amendment-0/axioms-five.txt
65d31a50bf5a982f7c97cbc26f67ad07288a846e  amendment-0/blobs.txt
7659af54e61876f52fdeb5e062afe6aa54cf4181  amendment-0/logs/build-E-2.log
8302051ffc6248e01ee7a6ed2426f32d21f50f43  amendment-0/logs/build-E.log
01e1caf1cf58987d7b0b6a012114ec70f38df342  amendment-0/logs/build-Ep-select.log
489682c85657f1fb269d62539d23e4c9715e65a6  amendment-0/logs/build-Ep.log
98ca2300032fd6ce653393e6867f666499e84196  amendment-0/logs/library-check-update-Ep.log
26c392d20a333aad1db16019d4d4ebc8f5983274  amendment-0/logs/resources.log
e69de29bb2d1d6434b8b29ae775ad8c2e48c5391  amendment-0/logs/t6spec-elab.log
9d512cbfd6456fc96abfe5cbc7bec8166cd3fdc9  amendment-0/toolE/generated-E.txt
9d512cbfd6456fc96abfe5cbc7bec8166cd3fdc9  amendment-0/toolE/generated-E′.txt
3387b969df2a5db938a9787b89ec657d99b4ce90  amendment-0/toolE/patterns.txt
e69de29bb2d1d6434b8b29ae775ad8c2e48c5391  amendment-0/toolE/stmtdiff-S-E.err
6211c57091b2b550948f5468e7c6f6714d113603  amendment-0/toolE/stmtdiff-S-E.txt
e69de29bb2d1d6434b8b29ae775ad8c2e48c5391  amendment-0/toolE/stmtdiff-S-E′.err
cdd8f5c90a796e54703d7682d760ef3ba1ab2ddb  amendment-0/toolE/stmtdiff-S-E′.txt
83603d312fd4a9dd60bd342fa318d1358273b851  amendment-0/toolE/toolE-diff-E-E′.txt
7faa2b5a57894f17a9f877a866bf25221ddac643  amendment-0/tools/bytecheck.py
8d44f31237a1b3af07120685fefdb8ee5a9a4627  amendment-0/tools/hunkcheck.py
6fa24b93358bbcd1859d5d2686f0d5b30d310d7b  amendment-0/tools/make_select.py
edf29b5e5678afad41010a0a953c68bcf3cc9ac6  amendment-0/tools/memrun.py
0611999783140dcb486207a4afdf6fc42eaed967  check.sh
cceb2d6c291d07be87944614b2c575fc8de48ac0  expected/P1-generated.txt
eb5cace3532f32b04b299de2e3ef40cb23c4a1b6  expected/P1.txt
9205655bd01f652535e6be0a2eee4809d62f3f89  expected/es_selftest.txt
9a7c8cb4033a5190de0798bd8f0bb9a17f646726  expected/hunks-E-E′.diff
4e0f9bdd6b7c5564af2536f32d53f82428f175da  mains/T6Meta.lean
88d4f7204c05042e38a78782742e0c3c91924692  run.sh
4987c2ef41342ba9cd84b6a8967e037193d86c23  tools/classify.py
bd6fc420b660637c3ce72535cdb3dfe2600e3dda  tools/errset.py
513d12cb9a63a3dbb3d0dff0c57d4181c32b9ae5  tools/identity.py
b5062fa2f38ac3268acecdd63008bf266c7eb1bd  tools/judge.py
91bc14d9d245177b818719f51315e5e7247bf944  tools/mutate.py
d5f33af0eac8fbb01e53d7f690418ad5fef801a0  tools/package.py
BLOBS
  G ls-tree -r --full-tree "$CODE" -- "$TDIR" | awk -F'\t' '{split($1, a, " "); print a[3] "  " $2}' \
    | sed "s#  $TDIR/#  #" | grep -v '  results/' > "$out/blobs-code.txt"
  chk "the trial-code blobs at R2 equal those at ad89026" cmp -s "$out/blobs-R.txt" "$out/blobs-code.txt"
  chk "outside the trial directory, R2's tree equals ad89026's" git -C "$top" diff --quiet "$CODE" HEAD -- . ":(exclude)$TDIR"
  chk "check.sh has its pinned SHA-256" [ "$(sha256sum check.sh | cut -d' ' -f1)" = 6f1ce20a5a19cf8abe0bac826033fe28175bd37f998625e8df5a58b8b9581b70 ]
  chk "run.sh has its pinned SHA-256" [ "$(sha256sum run.sh | cut -d' ' -f1)" = a2c9df59ebbe11b323705b99606ed47918af802a78ed4c3e8f3153c3f5537604 ]
  echo "== PR1: FX1 to FX3, the four-line fix"
  G -C "$top" "${FD[@]}" "$RUN1" "$CODE" -- "$TDIR" ":(exclude)$TDIR/results" > "$out/fix.diff"
  chk "FX1: git diff --full-index 52eec87 ad89026 of the trial code equals confirmation-2/fix-52eec87-ad89026.full-index.diff" \
    cmp -s "$out/fix.diff" confirmation-2/fix-52eec87-ad89026.full-index.diff
  chk "FX1: its SHA-256 is 6536ff8a…" [ "$(sha256sum "$out/fix.diff" | cut -d' ' -f1)" = 6536ff8ab98db89b4155a49a7c0a3c43943ab2916e65bae75b54c8a287737037 ]
  chk "FX1: nothing outside the trial directory changed between 52eec87 and ad89026" \
    git -C "$top" diff --quiet "$RUN1" "$CODE" -- . ":(exclude)$TDIR"
  chk "FX2: the judgment files are equal at 52eec87 and R2" git diff --quiet "$RUN1" HEAD -- check.sh run.sh tools expected \
    mains/T6Meta.lean OfferTrial/T6Spec.lean PREREGISTRATION.md ANALYSIS.md amendment-0 .gitignore
  chk "FX3: T6.lean only gains three 'set_option maxRecDepth 8192 in' lines" python3 -I - "$out/fix.diff" <<'PY'
import sys
lines = open(sys.argv[1], encoding="utf-8").read().splitlines()
cur, plus, minus = None, [], []
for l in lines:
    if l.startswith("+++ b/"): cur = l[6:]
    elif l.startswith("+") and not l.startswith("+++"): plus.append((cur, l[1:]))
    elif l.startswith("-") and not l.startswith("---"): minus.append((cur, l[1:]))
t6 = [x for f, x in plus if f.endswith("OfferTrial/T6.lean")]
ok = t6 == ["set_option maxRecDepth 8192 in"] * 3 and not [1 for f, _ in minus if f.endswith("OfferTrial/T6.lean")]
sc_p = [x for f, x in plus if f.endswith("T6Scratch.lean")]; sc_m = [x for f, x in minus if f.endswith("T6Scratch.lean")]
ok = ok and len(sc_p) == 1 and len(sc_m) == 1 and sc_p[0].split() == sc_m[0].split()
ok = ok and {f for f, _ in plus + minus} <= {f for f, _ in plus if f.endswith(("OfferTrial/T6.lean", "T6Scratch.lean"))}
sys.exit(0 if ok else 1)
PY
  chk "FX3: git diff -w of T6Scratch.lean between 52eec87 and ad89026 is empty" git diff -w --quiet "$RUN1" "$CODE" -- OfferTrial/T6Scratch.lean
  chk "F1's statement texts in confirmation/FixNeutral.lean equal T6.lean's (white space runs as one space)" python3 -I - <<'PY'
import re, sys
t6 = open("OfferTrial/T6.lean", encoding="utf-8").read()
fx = open("confirmation/FixNeutral.lean", encoding="utf-8").read()
norm = lambda s: " ".join(s.split())
bad = 0
for n in ["P50_T3m_P3a", "P50_T8_P8c", "NK1_T4a"]:
    a = re.search(rf"^theorem {n} :(.*?) :=", t6, re.S | re.M)
    b = re.search(rf"^def ty_{n} : Prop :=(.*?)\n(?=\S|\n)", fx, re.S | re.M)
    x, y = (norm(a.group(1)) if a else None), (norm(b.group(1)) if b else None)
    print(f"{n}: T6.lean {x!r}; FixNeutral.lean {y!r}: {'equal' if x and x == y else 'DIFFER'}")
    bad += not (x and x == y)
sys.exit(0 if bad == 0 else 1)
PY
  echo "== PR1: commits, toolchain, clean start, remote"
  local c allc=1
  for c in e810e5fdea59cacabd15fd3dce3c9fbca098f7b6 "$E" "$EP" d6403347e396090ccfd7bb992151797efe19bcaf "$T5" \
    d4950261401d14675335b93e8b84001152a289ce 5511130e6a4169244aadc24919516f8c227b21dd "$RUN1" "$CODE" "$BASE" "$REG1"; do
    git cat-file -e "$c^{commit}" 2>/dev/null || { echo "missing $c"; allc=0; }
  done
  chk "the pinned commits are present, and E′'s parent is E" eval '[ "$allc" = 1 ] && [ "$(git rev-parse "$EP^")" = "$E" ]'
  lean --version; lake --version; python3 -I --version
  chk "lean --version is the pinned line" [ "$(lean --version)" = "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)" ]
  chk "lake --version is the pinned line" [ "$(lake --version)" = "Lake version 5.0.0-src+611c117 (Lean version 4.36.0)" ]
  chk "python3 is 3.13.18" [ "$(python3 -I --version)" = "Python 3.13.18" ]
  chk "LEAN_NUM_THREADS=1" [ "${LEAN_NUM_THREADS:-}" = 1 ]
  echo "git status --porcelain:"; git status --porcelain
  echo "git status --porcelain --ignored -- .:"; git status --porcelain --ignored -- .
  echo "git worktree list:"; git worktree list
  chk "git status --porcelain is empty" [ -z "$(git status --porcelain)" ]
  chk "nothing ignored exists in the trial directory (no out/, .work/, .lake/)" [ -z "$(git status --porcelain --ignored -- .)" ]
  chk "git worktree list shows the clone only" [ "$(git worktree list --porcelain | grep -c '^worktree ')" = 1 ]
  echo "== PR1: git settings that change the text check.sh compares (P1b′'s hunks, the logged diffs)"
  echo "settings that could change diff, status, grep or colour output:"
  git config --show-origin --get-regexp '^(diff|color|grep|status|interactive|log|format|core\.(abbrev|pager|quotepath))\.?' || echo none
  chk "no git setting of diff, colour, grep, status, log or format is in effect" \
    eval '! git config --get-regexp "^(diff|color|grep|status|interactive|log|format)\." > /dev/null'
  chk "core.abbrev is 7, set in the clone's own configuration (check.sh's diffs abbreviate blob ids)" \
    eval '[ "$(git config --local --get core.abbrev)" = 7 ] && [ "$(git config --get-all core.abbrev | wc -l)" = 1 ]'
  local bl abl allab=1
  for bl in eef01c020130270207bcb00c6cea703484f4af9f aac7d40736077505544d78e54fdfa58970e12d9c \
    ba445c5a9e7068d8a2821e7dd6db26fd405c2ac9 2fc628e6695730e0faca5299f96be1aa75bbc6a4; do
    abl=$(git rev-parse --short "$bl^{blob}" 2>/dev/null || echo missing); echo "abbreviation of $bl: $abl"
    [ "${#abl}" = 7 ] || allab=0
  done
  chk "the four blob ids in the index lines of expected/hunks-E-E′.diff abbreviate to 7 characters here" [ "$allab" = 1 ]
  local branch remote
  branch=$(sed -n 's/^BRANCH=//p' check.sh)
  remote=$(git ls-remote origin "refs/heads/$branch" 2>/dev/null | cut -f1)
  echo "remote head of the research branch: ${remote:-<nothing>}"
  if [ -n "$remote" ] && ! git cat-file -e "$remote^{commit}" 2>/dev/null; then git fetch -q origin "refs/heads/$branch" 2>/dev/null || true; fi
  chk "the remote research branch answers, with E′ as an ancestor" eval '[ -n "$remote" ] && git merge-base --is-ancestor "$EP" "$remote"'
  chk "R2 is on the remote research branch (it was pushed before the run)" eval '[ -n "$remote" ] && git merge-base --is-ancestor HEAD "$remote"'
  echo "== PR2: the parse-only gate"
  G -C "$top" grep -nE '^\s*(scoped |local )?(syntax|notation|macro|infix|infixl|infixr|prefix|postfix|declare_syntax_cat|macro_rules|elab)\b' \
    "$EP" -- 'Evidentc/*.lean' 'std/*.lean' > "$out/syntax-library.txt"
  chk "the syntax declared in the library at E′ is the known list" cmp -s "$out/syntax-library.txt" - <<'SYN'
b64ae728afa2c8b8702df9f1d35c2fee06b2f264:Evidentc/Backend/Capability.lean:292:macro "table_simp" : tactic =>
b64ae728afa2c8b8702df9f1d35c2fee06b2f264:Evidentc/Backend/Split.lean:477:macro "issue_simp" : tactic =>
b64ae728afa2c8b8702df9f1d35c2fee06b2f264:Evidentc/Frontend/Reify.lean:374:syntax (name := modelFrontend) "model_frontend " ident " from " ident : command
b64ae728afa2c8b8702df9f1d35c2fee06b2f264:Evidentc/Outcomes/Dsl.lean:22:macro has no proof of its own.
b64ae728afa2c8b8702df9f1d35c2fee06b2f264:Evidentc/Outcomes/Dsl.lean:41:syntax (name := declareOutcomes) "declare_outcomes " ident " : " term " where"
b64ae728afa2c8b8702df9f1d35c2fee06b2f264:Evidentc/Outcomes/Dsl.lean:48:macro_rules
b64ae728afa2c8b8702df9f1d35c2fee06b2f264:Evidentc/Realization/Plan.lean:147:syntax tree (`eval`); that the printed text means that value in the target language is the
b64ae728afa2c8b8702df9f1d35c2fee06b2f264:Evidentc/Realization/SelectControls.lean:116:elab "#private_names_exist " m:ident " [" names:ident,* "]" : command => do
SYN
  local parsed=(OfferTrial/T6.lean OfferTrial/T6Scratch.lean OfferTrial/T6Spec.lean mains/T6Meta.lean confirmation/FixNeutral.lean)
  chk "no file of trials 4, 5 and 6 declares syntax" eval '! G -C "$top" grep -qE "^\s*(scoped |local )?(syntax|notation|macro|infix|infixl|infixr|prefix|postfix|declare_syntax_cat|macro_rules|elab)\b" "$T5" -- "research/realization-offer-trial/*.lean" "research/realization-offer-trial-2/*.lean" && ! grep -qE "^\s*(scoped |local )?(syntax|notation|macro|infix|infixl|infixr|prefix|postfix|declare_syntax_cat|macro_rules|elab)\b" "${parsed[@]}"'
  chk "no parsed file uses the library's syntax" eval '! grep -nE "table_simp|issue_simp|model_frontend|declare_outcomes|#private_names_exist" "${parsed[@]}"'
  lean --run confirmation/ParseOnly.lean "${parsed[@]}" 2>&1 | tee "$out/gate.txt"
  chk "the parse-only gate reports no parse error (exit ${PIPESTATUS[0]})" [ "${PIPESTATUS[0]}" -eq 0 ]
  echo "== PR3: resources"
  local d free
  for d in / "$here" "$TRIAL_CACHE_HOME" "$TRIAL_TMPDIR"; do
    free=$(df -P -m "$d" | awk 'NR==2 {print $4}')
    echo "free disk at $d: $free MB"
    chk "at least 1000 MB free at $d" [ "$free" -ge 1000 ]
  done
  chk "df -m / prints one data line (check.sh's disk stop reads its second line, field 4)" \
    eval '[ "$(df -m / | wc -l)" = 2 ] && [ "$(df -m / | awk "NR==2 {print \$4}")" = "$(df -P -m / | awk "NR==2 {print \$4}")" ]'
  local mem; mem=$(awk '/^MemAvailable:/ {print $2}' /proc/meminfo)
  echo "MemAvailable: $mem kB"
  chk "MemAvailable is at least 4 GiB" [ "$mem" -ge 4194304 ]
  echo "lean or lake processes:"; pgrep -a -x 'lean|lake' || echo none
  chk "no other Lean build is running on the machine" eval '! pgrep -x "lean|lake" > /dev/null'
  echo "== recorded (descriptive)"
  echo "TRIAL_CACHE_HOME: $TRIAL_CACHE_HOME"
  du -sm "$TRIAL_CACHE_HOME/.lake" "$TRIAL_CACHE_HOME/std/.lake" 2>&1
  echo "TRIAL_TMPDIR: $TRIAL_TMPDIR"
  uname -srm
  echo
  if [ "$nfail" -eq 0 ]; then echo "PRERUN: PASS"; else echo "PRERUN: FAIL ($nfail)"; fi
}

main 2>&1 | sed -e "s#$here#<trial>#g" -e "s#$top#<clone>#g" -e "s#$TRIAL_CACHE_HOME#<cache>#g" -e "s#$TRIAL_TMPDIR#<tmp>#g" -e "s#$HOME#~#g" \
  | tee "$out/prerun.txt"
grep -qx 'PRERUN: PASS' "$out/prerun.txt"
