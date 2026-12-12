#!/usr/bin/env python3
"""Run a command under a bound of resident memory, for the Lean processes of a check.sh.

Usage: lean-mem.py RSS_KIB [--vm-kib N] -- COMMAND [ARG...]
       lean-mem.py self-test

Runs COMMAND with a bound of N KiB of virtual memory (RLIMIT_AS, as `ulimit -v N`; default
16 GiB) and a bound of RSS_KIB on the resident set (RSS) of each of its processes. While the
command runs, the resident set of every process in its session (COMMAND and the processes it
starts, at any depth, unless one starts a session of its own) is read from /proc every 0.1 s;
when one is over RSS_KIB, every process of the session is killed (SIGKILL), also one in a process
group of its own. Swapped-out memory (VmSwap) counts with the resident set (the self-test does
not cover it: it needs a machine that swaps). When the command ends, the
largest resident set of the processes that were waited for (getrusage(RUSAGE_CHILDREN)) is
compared too, for a peak shorter than the interval. The exit code is 3 when a process was over
RSS_KIB, with one line on standard error:

    lean-mem: the largest process used X GiB of resident memory, over the bound of Y GiB

otherwise COMMAND's own (for a command ended by a signal, as subprocess reports it: the negative
signal number, which the shell sees as 256 minus it). Exit code 2: wrong usage; 127: COMMAND
cannot be started. Standard input, output and error are COMMAND's own.

Why both bounds: Lean 4.36 reserves address space when it starts, so `ulimit -v 4194304`
alone stops it before it does any work, while the memory it uses stays under 2 GiB
(measurements of 2026-12-12). The resident bound is the one a check.sh states; the virtual
bound only stops a runaway allocation between two readings. Stopping a process as soon as it is
over the resident bound keeps a control that is meant to exceed it short, and keeps it from
using the machine's memory.

What it does not see: a process that starts a session of its own, or one left running after
the command ends; and a peak shorter than the interval in a process that is not waited for.

`self-test` runs the check on small Python processes and fails unless each is accepted or
rejected as stated.
"""
import os
import re
import resource
import shlex
import signal
import subprocess
import sys
import time

VM_DEFAULT_KIB = 16 * 1024 * 1024
OVER = 3


def gib(kib):
    return f"{kib / 1048576:.2f}"


POLL_SECONDS = 0.1


def session_processes(sid):
    """The processes of session `sid`, as (pid, KiB of resident and swapped memory) pairs. Swap
    counts too, so that a process whose pages the kernel moved out is not under the bound by
    that alone."""
    found = []
    for entry in os.listdir("/proc"):
        if not entry.isdigit():
            continue
        try:
            with open(f"/proc/{entry}/stat") as f:
                fields = f.read().rpartition(")")[2].split()
            # A zombie (state Z) has ended and holds no memory; its parent has not reaped it yet.
            if int(fields[3]) != sid or fields[0] == "Z":
                continue
            used = 0
            with open(f"/proc/{entry}/status") as f:
                for line in f:
                    if line.startswith(("VmRSS:", "VmSwap:")):
                        used += int(line.split()[1])
            found.append((int(entry), used))
        except (OSError, ValueError, IndexError):
            continue  # the process ended while it was read
    return found


def kill_session(sid):
    """Kill every process of session `sid`, also one that moved to a process group of its own,
    until none is left."""
    for _ in range(50):
        pids = [pid for pid, _ in session_processes(sid)]
        if not pids:
            return
        for pid in pids:
            try:
                os.kill(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        time.sleep(POLL_SECONDS)


def run(rss_kib, vm_kib, command):
    """Run `command`; return OVER when one of its processes was over `rss_kib` (it is then
    stopped), and its exit code otherwise."""
    def limit():
        resource.setrlimit(resource.RLIMIT_AS, (vm_kib * 1024, vm_kib * 1024))

    try:
        child = subprocess.Popen(command, preexec_fn=limit, start_new_session=True)
    except OSError as e:
        print(f"lean-mem: cannot run {command[0]}: {e}", file=sys.stderr)
        return 127
    used = 0
    while True:
        try:
            code = child.wait(timeout=POLL_SECONDS)
            break
        except subprocess.TimeoutExpired:
            used = max([used] + [kib for _, kib in session_processes(child.pid)])
            if used > rss_kib:
                kill_session(child.pid)
                code = child.wait()
                break
    # On Linux, ru_maxrss is in KiB.
    used = max(used, resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if used > rss_kib:
        print(f"lean-mem: the largest process used {gib(used)} GiB of resident memory, over the "
              f"bound of {gib(rss_kib)} GiB", file=sys.stderr, flush=True)
        return OVER
    return code


def touch(mib, hold=0):
    """A Python command that allocates and writes `mib` MiB, keeps it `hold` seconds, then exits
    with code 0."""
    return [sys.executable, "-I", "-c",
            f"import time\nb = bytearray({mib} << 20)\nfor i in range(0, len(b), 4096): b[i] = 1\n"
            f"time.sleep({hold})"]


# Each case: a name, the arguments of this script, and the exit code expected. Each runs in a
# fresh process of this script, so that the largest resident set is that case's alone.
CASES = [
    ("under the resident bound", ["262144", "--", *touch(32)], 0),
    ("over the resident bound", ["65536", "--", *touch(160)], OVER),
    ("the exit code of a failing command is kept",
     ["262144", "--", sys.executable, "-I", "-c", "raise SystemExit(7)"], 7),
    ("the virtual bound stops an allocation beyond it",
     ["4194304", "--vm-kib", "1048576", "--", *touch(2048)], 1),
    ("a process over the resident bound is stopped before it ends",
     ["65536", "--", *touch(160, hold=60)], OVER),
    ("a grandchild over the resident bound is seen and stopped",
     ["65536", "--", "sh", "-c", shlex.join(touch(160, hold=60)) + "; true"],
     OVER),
    ("a grandchild in a process group of its own is stopped too",
     ["65536", "--", sys.executable, "-I", "-c",
      "import os, subprocess\nsubprocess.run(" + repr(touch(160, hold=60))
      + ", preexec_fn=lambda: os.setpgid(0, 0))"],
     OVER),
    ("no command", ["262144", "--"], 2),
    ("a bound that is not a number", ["lots", "--", *touch(1)], 2),
]


# A case that holds its memory 60 s must be stopped well before that.
STOPPED_WITHIN_SECONDS = 20


def self_test():
    failed = 0
    for name, args, expected in CASES:
        start = time.monotonic()
        # Standard output is a pipe that run() reads to its end: a process of the case that is
        # left running keeps it open, so a case whose processes are not all stopped takes 60 s.
        done = subprocess.run([sys.executable, "-I", __file__, *args],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        got = done.returncode
        took = time.monotonic() - start
        said = re.search(r"^lean-mem: the largest process used [0-9.]+ GiB of resident memory, "
                         r"over the bound of [0-9.]+ GiB$", done.stderr, re.M)
        if got != expected:
            print(f"self-test: {name}: expected exit code {expected}, got {got}", file=sys.stderr)
            failed += 1
        elif bool(said) != (expected == OVER):
            print(f"self-test: {name}: the line over the bound is {'there' if said else 'missing'}",
                  file=sys.stderr)
            failed += 1
        elif took > STOPPED_WITHIN_SECONDS:
            print(f"self-test: {name}: took {took:.0f} s, not stopped", file=sys.stderr)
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
