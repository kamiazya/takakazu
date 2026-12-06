# heat-grid

Generate one explicit step of the 1-D heat equation on a small grid of `u32` cells, in fixed point, as Rust and WESL functions, with a stability condition that is proven in Lean and that the generator enforces when a requirement asks for it.

```rust
pub fn heat_step(u0: u32, u1: u32, u2: u32, u3: u32, u4: u32, u5: u32, u6: u32, u7: u32) -> [u32; 8]
pub fn heat_advance(state: &mut [u32; 8])
```

```wgsl
fn heat_step(u0: u32, u1: u32, u2: u32, u3: u32, u4: u32, u5: u32, u6: u32, u7: u32) -> array<u32, 8>
fn heat_advance(state: ptr<function, array<u32, 8>>)
```

## Model

The forward-Euler, central-difference step of `∂u/∂t = κ ∂²u/∂x²` on `n` cells, with the ratio `r = κ Δt / Δx²` written as `p / 2^s`:

```
u'[i] = (p * u[i-1] + (2^s - 2p) * u[i] + p * u[i+1]) >> s
```

on `u32` cells, with `+` and `*` modulo `2^32` and a logical right shift (the exact quotient rounded down). The step size is the pair `(p, s)`. The boundary rule is a parameter:

- `held` (Dirichlet): the end cells `u[0]` and `u[n-1]` keep their values; every other cell is updated with its two neighbours.
- `reflecting` (zero flux): every cell is updated, and the missing neighbour of an end cell is the cell itself (`u[-1] = u[0]`, `u[n] = u[n-1]`).

Two Lean functions build programs of the IR from the parameters `(n, p, s, boundary)`:

- `HeatGrid.program` (`HeatGrid/Model.lean`), a straight-line program with several result words (`Evidentc.Ir.ArrayProgram`): the `n` cells are its parameters, and the `n` cells of the next state its results. The generator rewrites it with `Evidentc.Ir.ArrayProgram.rewrite` (constant folding; polynomials in one variable in Horner's form where that lowers the static cost: with reflecting ends, cell `0` reads `u[0]` as its own left neighbour, and the sum `p * u[0] + (2^s - 2p) * u[0]` is written `u[0] * (2^s - p)`, one addition fewer; the sum is of degree one, so here Horner's form only collects like terms and no multiplication is saved (at cell `n - 1` the sum is written in the other order, `(p * u[n-2] + (2^s - 2p) * u[n-1]) + p * u[n-1]`, and has no such subexpression); and subexpressions that occur more than once computed once: the product `u[j] * p` that cells `j - 1` and `j + 1` both read is bound by a `let`), and the checked lowerings of the evidentc library turn the rewritten program into `heat_step`, which returns the next state.
- `HeatGrid.loopProgram` (`HeatGrid/Loop.lean`), an indexed program (`Evidentc.Ir.IndexedProgram`) that updates the array of cells in place with a loop over the interior cells: in iteration `i` it reads cells `i + 1` and `i + 2`, writes cell `i + 1`, and carries the old value of the left neighbour in a variable, since that cell was already replaced. The boundary rule is written out with accesses at constant indices: held ends are not written; with reflecting ends, the old end cells and their neighbours are read before the loop and the two end cells are written after it. The generator rewrites it with `Evidentc.Ir.IndexedProgram.rewrite` (the index `i + 1`, which the loop body reads and writes, is computed once into `cse_0`; the check of the IR records its bound for the rest of its run of loads and stores, so `cse_0` is an index proven in range as `i + 1` is), and the checked lowerings of indexed programs turn the rewritten program into `heat_advance`. Its size does not grow with the grid.

The shipped parameters (`HeatGrid.defaultParams`) are 8 cells, `p = 64`, `s = 8` (`r = 1/4`), held ends; `generate` takes `--n`, `--p`, `--s` and `--boundary` to change them (`1 ≤ n ≤ 64`, `s < 32`; the bound on `n` is that of the unrolled `heat_step`, whose parameter names are proven distinct by evaluation up to 64 cells). With the shipped parameters, `generate rust` prints (doc comments left out):

```rust
pub fn heat_step(u0: u32, u1: u32, u2: u32, u3: u32, u4: u32, u5: u32, u6: u32, u7: u32) -> [u32; 8] {
    let cse_0 = u2.wrapping_mul(64u32);
    let cse_1 = u3.wrapping_mul(64u32);
    let cse_2 = u4.wrapping_mul(64u32);
    let cse_3 = u5.wrapping_mul(64u32);
    [u0, u0.wrapping_mul(64u32).wrapping_add(u1.wrapping_mul(128u32)).wrapping_add(cse_0) >> 8u32, u1.wrapping_mul(64u32).wrapping_add(u2.wrapping_mul(128u32)).wrapping_add(cse_1) >> 8u32, cse_0.wrapping_add(u3.wrapping_mul(128u32)).wrapping_add(cse_2) >> 8u32, cse_1.wrapping_add(u4.wrapping_mul(128u32)).wrapping_add(cse_3) >> 8u32, cse_2.wrapping_add(u5.wrapping_mul(128u32)).wrapping_add(u6.wrapping_mul(64u32)) >> 8u32, cse_3.wrapping_add(u6.wrapping_mul(128u32)).wrapping_add(u7.wrapping_mul(64u32)) >> 8u32, u7]
}

pub fn heat_advance(state: &mut [u32; 8]) {
    let first = state[0];
    let mut prev = first;
    for i in 0..6u32 {
        let cse_0 = i.wrapping_add(1u32);
        let c = state[cse_0 as usize];
        let r = state[i.wrapping_add(2u32) as usize];
        state[cse_0 as usize] = prev.wrapping_mul(64u32).wrapping_add(c.wrapping_mul(128u32)).wrapping_add(r.wrapping_mul(64u32)) >> 8u32;
        prev = c;
    }
}
```

and `generate --boundary reflecting wesl` prints, for `heat_advance`:

```wgsl
fn heat_advance(state: ptr<function, array<u32, 8>>) {
    let first = (*state)[0u];
    let second = (*state)[1u];
    let penult = (*state)[6u];
    let last = (*state)[7u];
    var prev = first;
    for (var i = 0u; i < 6u; i++) {
        let cse_0 = i + 1u;
        let c = (*state)[cse_0];
        let r = (*state)[i + 2u];
        (*state)[cse_0] = (((prev * 64u) + (c * 128u)) + (r * 64u)) >> 8u;
        prev = c;
    }
    (*state)[0u] = (((first * 64u) + (first * 128u)) + (second * 64u)) >> 8u;
    (*state)[7u] = (((penult * 64u) + (last * 128u)) + (last * 64u)) >> 8u;
}
```

## Theorems

| Theorem | Statement |
|---|---|
| `program_eval` | for every parameters with `n ≤ 64` and every state `u` of `n` cells, the program returns `next P u`, the step above on `BitVec 32`, including wraparound |
| `loopProgram_run` | for every parameters with `1 ≤ n < 2^32` and every array `u` of `n` cells, the loop program leaves `next P u` in the array, with held and with reflecting ends |
| `loopProgram_eq_program` | for `1 ≤ n ≤ 64`, the loop program and the unrolled program agree on every list of words |
| `default_rewrites_checked` | the rewritten programs are checked for the shipped parameters, with held and with reflecting ends (`Evidentc.Ir.ArrayProgram.rewrite_checked` and `Evidentc.Ir.IndexedProgram.rewrite_stateChecked`: a checked program stays checked) |
| `stepRust_eval`, `stepWgsl_eval`, `advanceRust_run`, `advanceWgsl_run` | whenever the checked lowerings succeed, the Rust and WGSL ASTs of `heat_step`, lowered from the rewritten program (`Evidentc.Ir.ArrayProgram.rewrite_eval`: the rewritten program returns what the program returns, on every list of arguments), return, and those of `heat_advance`, lowered from the rewritten indexed program (`Evidentc.Ir.IndexedProgram.rewrite_runWith`: it leaves the words that the program leaves, under every behavior out of range), leave in the array, `next P u` on every state `u` of `n` cells (with `Evidentc.Ir.ArrayProgram.toRust?_eval`, `Evidentc.Ir.IndexedProgram.toRust?_run` and their siblings); the WGSL `heat_advance` does so for every outcome of an out-of-bounds access that WGSL allows, because the check of the IR proves every index below `n` (`Evidentc.Ir.IndexedProgram.runWith_eq_run`), and the Rust one panics on no index |
| `cellNext_toNat` | under the side condition `2p ≤ 2^s` (`r ≤ 1/2`) and `s < 32`, on a state whose cells are all below `2^(32 - s)`, every cell of the `u32` step equals the exact step over the naturals (`idealCell`): no wraparound |
| `maxPrinciple` | under the same conditions, if every cell lies in `[m, M]` with `M < 2^(32 - s)`, every cell of the next state lies in `[m, M]` (the discrete maximum principle) |
| `maxPrinciple_steps` | the same after any number of steps, each step exact |
| `violating_example` | with `p = 9`, `s = 4` (`2p > 2^s`), held ends and 8 cells, a single cell of value 1 becomes `0x0FFFFFFF`: without the side condition the principle fails |
| `defaultParams_stable`, `default_lowerings` | the shipped step size meets the side condition, and its programs pass the checks of the lowerings, with held and with reflecting ends; changing `defaultParams` to a step size with `2p > 2^s` fails the build |

The side condition makes the three weights `p`, `2^s - 2p`, `p` non-negative with sum `2^s`, so each new cell is a weighted mean of old cells, rounded down; the bound on the cells keeps the weighted sum below `2^32`. The proofs use Lean core only and no `bv_decide`; none trusts `Lean.ofReduceBool`. Lean core has no injectivity theorem for `Nat.repr` (searched in `Init/Data/Nat`, `Init/Data/List` and `Init/Data/Repr.lean` of Lean v4.19.0), so the distinct parameter names are proven by evaluation for `n ≤ 64` (`names_nodup`).

Not proven: that the AST semantics agree with rustc and with WGSL implementations on this subset, and that the printers print text that parses back to the same AST (claims `rust_semantics_faithful`, `wgsl_semantics_faithful`, `rust_printer_faithful`, `wgsl_printer_faithful`, all assumed). The model is the discrete scheme; nothing here relates it to the solution of the differential equation.

## Requirements and the side condition

The manifest also records the static cost of the emitted functions (`generate cost`; the operations of each kind in each Rust and WGSL function, and per call with the loop of `heat_advance` counted per iteration; a static measure, not a benchmark, see `Evidentc/Target/Cost.lean`). For the default parameters it is committed as `cost-held.json` and `cost-reflecting.json` (`lake exe generate --boundary held cost > cost-held.json`, and the same with `reflecting`), and `check.sh` fails when the generator produces something else (`scripts/cost-check.py`), so a change of the emitted code that changes the counts shows in the diff. As negative controls, the committed cost with one count changed, and the cost of the code generated for 9 cells, must fail that comparison. With the shipped parameters, sharing the products `u[j] * p` lowers the multiplications of `heat_step`, Horner's form lowers the additions of `heat_step` with reflecting ends by one, and sharing the index `i + 1` lowers the additions of `heat_advance` by one per iteration; the counts are `u32.mul` and `u32.add` of `heat_step` and `u32.add` of `heat_advance` in `cost-held.json` and `cost-reflecting.json`.

The manifest also records the rewrites applied to `heat_step` and `heat_advance` (member `rewrites`: the number of folded operations, the number of shared subexpressions and the names bound to them, and, where Horner's form was kept, the number of polynomials written in it). `check.sh` compares the record with the declarations of the emitted Rust and WGSL (`scripts/rewrites-check.py`), and, as negative controls, a manifest that records one shared subexpression fewer in `heat_step`, and one that records one fewer in `heat_advance`, must each fail that comparison (as must, inside the script, a record with one more for each function). The number of folded operations leaves no trace in the text and is not compared.

The manifest (`generate manifest`) records the claim `stability`. Its status depends on the chosen step size:

- `proven` when `2p ≤ 2^s`, with the evidence `HeatGrid.maxPrinciple`, `HeatGrid.maxPrinciple_steps` and `HeatGrid.cellNext_toNat`; the generator decides the side condition for the given `p` and `s`, and the theorems hold for every parameters that meet it.
- `refuted` when `2p > 2^s` and one step on a state with a single cell of value 1 leaves a cell above 1; the generator evaluates `HeatGrid.next` on such states and records the state it finds.
- `unknown` otherwise (for example held ends with fewer than 3 cells, where no cell is updated).

`--require SPEC` (`claim=level,...`, level `proven` or `tested`) makes every command print nothing and exit with 1 when the claims do not meet `SPEC`:

```console
$ lake exe generate --p 9 --s 4 --require stability=proven rust
requirements unmet for 8 cells, r = p / 2^s with p = 9, s = 4, boundary rule held; nothing generated:
  stability: required proven, actual refuted (the next state is [0, 268435455, 0, 0, 0, 0, 0, 0], with a cell above 1, the largest old cell: the discrete maximum principle fails for this step size)
```

`generate check SPEC` reports the same without generating code. Claims of status `tested` hold for the parameters that `check.sh` tests (the shipped ones, with held and with reflecting ends); for other parameters they are `unknown`.

## Checks

`bash experiments/heat-grid/check.sh` builds the proofs, prints the axioms of 53 theorems (and fails on `sorryAx` or `Lean.ofReduceBool`), and then, for held and for reflecting ends, under `--require stability=proven,...`: generates `out/<boundary>/heat_grid.rs`, `heat_grid.wesl`, `vectors.txt` and `manifest.json`, compiles the Rust with rustc and validates the WESL with naga through `scripts/check-generated.sh`, checks the 1012 Lean reference vectors (12 edge cases, 500 states with every cell below `2^(32 - s)` and 500 with arbitrary words; a row is a state and the next state) against the Python implementation in `check_vectors.py`, which also checks the maximum principle on the in-range rows, and runs the compiled `heat_step` and `heat_advance` on them. It also compiles and validates the emitted code for grids of 1 to 4 cells with both boundary rules, which take the branches of `loopProgram` without a loop. Last, it checks the refusal: `p = 9, s = 4` and `p = 129, s = 8` must exit with 1 and print nothing under `stability=proven`, while `p = 128, s = 8` (`2p = 2^s`) is accepted and `p = 129` without the requirement generates.

`experiments/gpu-conformance/run-heat.sh`, run by hand after `check.sh`, runs the WGSL functions on Mesa lavapipe and compares every output word with the Rust functions (claim `cpu_gpu_agreement_rust`, `cpu_gpu_agreement_wesl`; see the README there).
