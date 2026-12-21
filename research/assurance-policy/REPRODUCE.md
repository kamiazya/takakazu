# Reproducing the run

The package file is committed as `lakefile.toml.in`, byte for byte the file the registered run used. Under its real name the repository's placement collector reads this directory as a Lake package of the repository, and its layout (a library `Trial` with top-level modules, a path dependency on a worktree `t`) is not one the collector accepts. The earlier trial under `research/` keeps its package files as templates for the same reason.

To run `check.sh` again:

1. Check out T (`f6dfa9cea42aee6228ea9835e89c692baf9d3eb0`) as a worktree and link it as `t` here.
2. `cp lakefile.toml.in lakefile.toml`
3. Run `check.sh` as its header describes.

Nothing else in this directory differs from the files of the run.
