#!/usr/bin/env bash
# Self-test of oracle.py: a correct output and mutants, all generated with python3 -I.
set -u
here="$(cd "$(dirname "$0")" && pwd)"
oracle="$here/oracle.py"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

gen() { # gen <file> <python expression for y in terms of x> [post-processing python]
  python3 -I -c "
import sys
ls = ['%d %d' % (x, $2) for x in range(65537)]
${3:-pass}
sys.stdout.write(''.join(l + '\n' for l in ls))
" > "$1"
}

gen "$tmp/correct" '7*x//10'
gen "$tmp/eight" '8*x//10'
gen "$tmp/plus1_65535" '7*x//10 + (1 if x == 65535 else 0)'
gen "$tmp/drop1000" '7*x//10' 'del ls[1000]'
gen "$tmp/swap10_11" '7*x//10' 'ls[10], ls[11] = ls[11], ls[10]'
gen "$tmp/extra" '7*x//10' "ls.append('65537 45875')"
gen "$tmp/y2pow32" '(2**32 if x == 500 else 7*x//10)'
gen "$tmp/off2" '7*x//10 + (2 if x % 3 == 0 else 0)'
gen "$tmp/off3" '7*x//10 + (3 if x == 40000 else 0)'
gen "$tmp/last_differs" '(0 if x == 65536 else 7*x//10)'

fails=0
check() { # check <want exit> <file> <accuracy>
  python3 -I "$oracle" --accuracy "$3" --name "$2" < "$tmp/$2" > "$tmp/$2.out"
  got=$?
  head -n 2 "$tmp/$2.out"
  if [ "$got" -ne "$1" ]; then
    echo "SELFTEST MISMATCH: $2 ($3) exit $got, expected $1"
    fails=$((fails + 1))
  fi
}

check 0 correct exact
check 0 correct within:2
check 1 eight exact
check 1 plus1_65535 exact
check 1 drop1000 exact
check 1 swap10_11 exact
check 1 extra exact
check 1 y2pow32 within:2
check 0 off2 within:2
check 1 off2 exact
check 1 off3 within:2
check 0 last_differs exact

python3 -I "$oracle" --accuracy fuzzy --name x < /dev/null > /dev/null 2>&1
[ $? -eq 2 ] || { echo "SELFTEST MISMATCH: usage error not exit 2"; fails=$((fails + 1)); }

if [ "$fails" -eq 0 ]; then echo "SELFTEST OK"; else echo "SELFTEST FAILED: $fails"; exit 1; fi
