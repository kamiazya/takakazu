# Reproducing the run

The package file is committed as `lakefile.toml.in`. It is the `lakefile.toml` of the working tree from which `results/check-59c8a22.log` was produced. That file was not hashed in the log. The rename that made it a template is byte-identical (`git diff -M` reports `R100`).

It is kept as a template because, under its real name, the repository's placement collector reads this directory as a Lake package of the repository. Its layout (a library `Trial` with top-level modules and a path dependency on a worktree `t`) is not one the collector accepts. The earlier trial under `research/` keeps its package files as templates for the same reason.

Which run is registered and which is supplementary is stated in `results/summary.txt`, together with which files of this directory have their hashes in the logs. Only the oracle, `Copy/Path.lean` and `Mutants/*.lean` do.

To run `check.sh` again:

1. Check out T (`f6dfa9cea42aee6228ea9835e89c692baf9d3eb0`, tree `03fd883e331cf04efce00e08d2559e7ceba5306f`) as a clean worktree. `check.sh` stops if the worktree is at another commit or tree, or has changes. It links the worktree as `t` itself.
2. `cp lakefile.toml.in lakefile.toml`
3. Run the script, with `<dir>` a scratch directory for the grid chunks being compared and the copies used by the axiom controls:

   ```sh
   T_WORKTREE=<that worktree> SCRATCH=<dir> LEAN_NUM_THREADS=1 ./check.sh
   ```

   `WORKERS` sets the number of harness processes (default 4).
