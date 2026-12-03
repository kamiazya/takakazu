# ir-fuzz

A fuzz of the checked lowerings of the evidentc IR. It generates random programs of every kind (`Ir.Program`, `Ir.ArrayProgram` as an array and in place, `Ir.F32Program`, `Ir.IndexedProgram`, `Ir.F32IndexedProgram`), keeps those that the checks accept (`checked`, `inPlaceChecked`, `stateChecked`), prints their Rust and WGSL, and requires that rustc accepts every Rust function with `-D warnings` and naga validates every WGSL function.

The lowering theorems (`Ir.Program.toRust_eval`, `Ir.IndexedProgram.toWgsl_run` and the others) are about the target ASTs, not about the text that rustc and naga read; the checks also carry rules that are only about the printed text (names, unread values, repeated declarations, scope). This fuzz tests those rules on the printed text. It is a test over finitely many programs from one seed, not a proof that every checked program compiles.

## Run

```sh
bash experiments/ir-fuzz/check.sh
```

`check.sh` builds the shared library (whose `#guard` tests run during the build), checks the theorems about `Evidentc.Ir.U64.mixHiRewritten`, a name for the rewrite of an `Ir.Program` with 17 `u32` products, again in a file of their own with the Lean process limited to 4 GiB of virtual memory (`ulimit -v`); they are checked without the kernel evaluating the rewrite, since `Ir.Program.rewrite` returns a pair whose first component is the constant `rewritten` applied to the program. As a negative control, `decide +kernel` on `mixHiRewritten.checked`, which does evaluate the rewrite, must run out of memory under the same bound. It then builds the generator, and runs:

1. the teeth: programs that the checks reject because of scope (an assignment to a parameter, to a loop counter and to a loaded value, and reads of names that are not in scope, each in a loop of count `0`, which the IR never runs), printed without the check; rustc must reject each Rust function and naga each WGSL function (the assignment to a loop counter has no WGSL function: the printed WGSL counter is a `var`, so naga accepts the assignment);
2. the fuzz: 60000 rounds from seed 1 (`lake exe fuzz out/fuzz 60000 1`), each with one random program of every kind (two indexed programs: statements from `genIStmts`, and a loop over a run of loads and stores from `genRun`, counted apart); every program that the checks accept goes through rustc and naga (`compile.py check out/fuzz`), and so does every accepted `Ir.Program` and `Ir.ArrayProgram` that the rewrites of `Evidentc.Ir.Rewrite` (constant folding, shared subexpressions) change, rewritten (`rw_prog_*`, `rw_arr_*`), and every accepted in-place program, `Ir.IndexedProgram` and `Ir.F32IndexedProgram` that the rewrites of `Evidentc.Ir.IndexedRewrite` change (`rw_inpl_*`, `rw_idx_*`, `rw_ridx_*`, `rw_fidx_*`; the generator also fails if a rewritten program does not pass the check of its lowering);
3. at least 100 accepted programs of every kind, and at least 100 rewritten programs of each of those six kinds (indexed programs from each of the two generators counted apart).

The indexed programs of `genRunIndexed` are a loop whose body is a run of loads and stores at the indices `i + d` (`genRun`), so that indices repeat within a run and the shared subexpressions of `Evidentc.Ir.IndexedRewrite` bind indices (`let cse_0 = i + 1;` read as `state[cse_0]`); half of the `f32` indexed programs have an index written as a `select` of literals, which constant folding folds.

The generator (`Main.lean`) is deterministic. It mostly reads names in scope and assigns mutable variables, and sometimes reads or assigns any name of a small pool on purpose: a parameter, a loop counter, a loaded value, an `f32` name, or an unbound name, often in a loop of count `0`. Names come from small pools, so repeated declarations, shadowing and unread values are frequent too.

`compile.py` concatenates the programs into batches of 50, runs `rustc --edition=2021 --crate-type lib -Dwarnings` (a full build, as `scripts/check-generated.sh` does) and `naga --input-kind wgsl` on each batch, and maps every error back to its program. A WGSL batch that naga rejects is validated again program by program.

## Allowances

rustc's `unused_variables` lint on a parameter that nothing reads (on the `pub fn` line, or, for an in-place program, on the `let` that reads the parameter from the state) or on a loop counter that nothing reads (on the `for` line) is counted and not a failure: the checks do not reject unread parameters and loop counters (see `Ir.Program.checked` and `Ir.ArrayProgram.inPlaceChecked`). Every other rustc error and every naga error fails the check.

## Versions

CI runs it with rustc 1.97.1 and naga-cli 30.0.2, the versions pinned in the experiments workflow (`ci.json` selects `rust-toolchain` and `naga-cli`).
