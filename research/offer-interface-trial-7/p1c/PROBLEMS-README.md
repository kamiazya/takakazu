# How P1c calibration is run

1. Environment of every command: `env -i HOME="$HOME" PATH="$HOME/.elan/bin:/usr/bin:/bin" LEAN_NUM_THREADS=1 LC_ALL=C TRIAL_TMPDIR=<scratch dir>`. No `GIT_*`, `LAKE_*` or `ELAN_*` variable is passed.
2. Only one Lean build or elaboration runs on the machine at a time. Each runs under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0` (where that is not available, the run is recorded as unbounded and its maximum RSS is checked against 8 GiB, as PROBLEMS.md 5.4 says).
3. Before each build: `test "$(df -B1M --output=avail "$TRIAL_TMPDIR" | tail -1)" -ge 350 || exit 3`.
4. Worktrees: `git worktree add --detach "$TRIAL_TMPDIR/main" fee578cefa04ec2d875954e787448a3b29d0167f` and `git worktree add --detach "$TRIAL_TMPDIR/F" 49b2f4250ec34c67722acd4ef473ab8b8286e6da`. They are scratch and never committed.
5. Builds (PROBLEMS.md 5.1): `cd <wt> && rm -rf .lake/build std/.lake/build && /usr/bin/time -v lake build` (cold), then `/usr/bin/time -v lake build` (warm), then BF-part-X for each X in Range, Offer, Select, Feasible.
6. Problems (PROBLEMS.md 3 and 4): `cd "$TRIAL_TMPDIR/main" && /usr/bin/time -v lake env lean <abs path>/p1c/lean/Cal<Group>.lean > <abs path>/p1c/out/Cal<Group>.out 2>&1`, for the groups R, A, S, K, G and H in that order.
7. Dry run (PROBLEMS.md 5.2): `setsid nohup bash p1c/dry/run.sh > p1c/out/dry.log 2>&1 < /dev/null &`, for N in 1, 1000, 20000 and 100000. Then the self-tests of PROBLEMS.md 5.3, with the commands cited there.
8. Each output and log is kept as written, with its SHA-256. The record and the values of PROBLEMS.md 6 are committed with P3. The list in PROBLEMS.md is not extended.
