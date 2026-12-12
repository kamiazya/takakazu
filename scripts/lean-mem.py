#!/usr/bin/env python3
"""Run a command under a bound of resident memory, for the Lean processes of a check.sh.

Usage: lean-mem.py RSS_KIB [--vm-kib N] -- COMMAND [ARG...]
       lean-mem.py self-test

Runs COMMAND with a bound of N KiB of virtual memory (RLIMIT_AS, as `ulimit -v N`; default
16 GiB), waits for it, and then compares the largest resident set (RSS) of any process it
started and waited for with RSS_KIB. The exit code is COMMAND's when it failed; otherwise 3
when the largest resident set was over RSS_KIB, with one line on standard error:

    lean-mem: the largest process used X GiB of resident memory, over the bound of Y GiB

and 0 otherwise. Standard input, output and error are COMMAND's own. Exit code 2: wrong usage.

Why both bounds: Lean 4.36 reserves address space when it starts, so `ulimit -v 4194304`
alone stops it before it does any work, while the memory it uses stays under 2 GiB
(home's measurements of 2026-12-12). The virtual bound stops a runaway process; the resident
bound is the one a check.sh states. The resident bound is checked after the command ends, so a
process over it runs to its end (or to the virtual bound) before the check fails.

What it sees: the largest resident set among the processes that the command started and that
were waited for, at any depth (getrusage(RUSAGE_CHILDREN)): `lake` waits for each `lean` it
starts. A process left running after the command ends is not seen.

`self-test` runs the check on small Python processes and fails unless each is accepted or
rejected as stated.
"""
import resource
import subprocess
import sys

VM_DEFAULT_KIB = 16 * 1024 * 1024
OVER = 3


def gib(kib):
    return f"{kib / 1048576:.2f}"


def run(rss_kib, vm_kib, command):
    """Run `command`; return its exit code, or OVER when it passed but its largest resident
    set was over `rss_kib`."""
    def limit():
        resource.setrlimit(resource.RLIMIT_AS, (vm_kib * 1024, vm_kib * 1024))

    code = subprocess.run(command, preexec_fn=limit).returncode
    # On Linux, ru_maxrss is in KiB.
    used = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    if code != 0:
        return code
    if used > rss_kib:
        print(f"lean-mem: the largest process used {gib(used)} GiB of resident memory, over the "
              f"bound of {gib(rss_kib)} GiB", file=sys.stderr, flush=True)
        return OVER
    return 0


def touch(mib):
    """A Python command that allocates and writes `mib` MiB, then exits with code 0."""
    return [sys.executable, "-I", "-c",
            f"b = bytearray({mib} << 20)\nfor i in range(0, len(b), 4096): b[i] = 1"]


# Each case: a name, the arguments of this script, and the exit code expected. Each runs in a
# fresh process of this script, so that the largest resident set is that case's alone.
CASES = [
    ("under the resident bound", ["262144", "--", *touch(32)], 0),
    ("over the resident bound", ["65536", "--", *touch(160)], OVER),
    ("the exit code of a failing command is kept",
     ["262144", "--", sys.executable, "-I", "-c", "raise SystemExit(7)"], 7),
    ("the virtual bound stops an allocation beyond it",
     ["4194304", "--vm-kib", "1048576", "--", *touch(2048)], 1),
    ("no command", ["262144", "--"], 2),
    ("a bound that is not a number", ["lots", "--", *touch(1)], 2),
]


def self_test():
    failed = 0
    for name, args, expected in CASES:
        got = subprocess.run([sys.executable, "-I", __file__, *args],
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode
        if got != expected:
            print(f"self-test: {name}: expected exit code {expected}, got {got}", file=sys.stderr)
            failed += 1
    if failed:
        return 1
    print(f"lean-mem.py self-test passed ({len(CASES)} cases)")
    return 0


def main(argv):
    if argv == ["self-test"]:
        return self_test()
    usage = "usage: lean-mem.py RSS_KIB [--vm-kib N] -- COMMAND [ARG...] | lean-mem.py self-test"
    if "--" not in argv:
        print(usage, file=sys.stderr)
        return 2
    i = argv.index("--")
    options, command = argv[:i], argv[i + 1:]
    vm_kib = VM_DEFAULT_KIB
    if len(options) == 3 and options[1] == "--vm-kib":
        options, vm = options[:1], options[2]
        vm_kib = int(vm) if vm.isdigit() else -1
    if len(options) != 1 or not options[0].isdigit() or vm_kib <= 0 or not command:
        print(usage, file=sys.stderr)
        return 2
    return run(int(options[0]), vm_kib, command)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
