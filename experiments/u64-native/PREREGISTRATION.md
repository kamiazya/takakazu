# u64-native, phase 2: pre-registration

This document is written before any definition, proof, script or code of the work it describes,
and is committed alone. It fixes the question, the definitions, the hypotheses, the controls,
what would refute each hypothesis, the stopping rule and the records, so that the results in
`README.md` can be read against it. It is not updated as the work changes; a later deviation is
recorded in `README.md` with its reason.

This is the second phase of the experiment `u64-native`. The first phase was pre-registered in
the experiment's `README.md` ("Pre-registration") and is not changed by this document.

Issues are named by their number and their subject:

- #424, the Rust output of 64-bit programs computes pairs of 32-bit words and is 2.5 to 10 times
  slower than native `u64` (the question of this phase);
- #374, target support is implicit in individual lowerings (a capability interface for targets);
- #373, compiler architecture consolidation (shared contracts between compiler layers);
- #419, the list of the areas of the compiler under architectural rework.

"Kernel-decided" means proven by `decide` or `rfl` in the Lean kernel, without `native_decide`
and without `bv_decide`.

## 0. Background: what exists at commit f17a826

Checked by reading the repository at that commit.

1. **The rework list.** #419 lists six areas under rework. The one that touches this work is
   "shared contracts between compiler layers" (#373): the contracts between the IR, the
   lowerings, the printers and the assurance of each step. `Evidentc/Ir/U64.lean` and the Rust
   lowering are not named as areas of their own. #419 lists #424 under "open to feature work",
   with the note that it changes a lowering and is therefore also reviewed by the architecture
   work; a change to `Evidentc/Ir*`, the lowerings or the printers is a layer-boundary change.
   No file under `docs/` or `governance/` holds a rework list (searched for "rework");
   `docs/compiler-architecture-inventory.md` is an inventory, not a list of areas under rework.
   #419 also lists, as an area of its own, "moving results of experiments into the shared
   compiler"; the placement reading of section 7 falls under it. This phase changes nothing under
   `Evidentc/`, so it does not touch a reworked area; moving its result into `Evidentc/` later is
   a layer-boundary change and a move of an experiment's result, and needs that review.
2. **The kernels of #424.** The experiment `experiments/u64-native` already exists. It
   reproduces two of the four 64-bit rows of #424: the SplitMix64 mix (`mix64`) and the
   xoshiro128++ seeding (two SplitMix64 outputs), from `Splitmix64.mix`, `Splitmix64.next` and
   `Splitmix64.outputs` (`experiments/splitmix64/Splitmix64/Model.lean`). Its README records
   that the xorshift64 row is not reproduced ("no public experiment of this repository defines
   a 64-bit xorshift step") and that the `unit_of` row is not reproduced ("this table row has
   no public definition"). A search for `xorshift64`, `unit_of` and `unitOf` in `.lean`, `.md`,
   `.rs` and `.json` files finds no definition of either; the only other hit is a seed helper in
   `experiments/graph-representations/bench.rs`, which is not a model. The benchmark exists:
   `experiments/u64-native/bench.sh` and `bench_cpu.rs` (rustc 1.97.1, `-C opt-level=3`, 2^22
   calls on 4096 states, one untimed run, 31 timed runs interleaved, median), recorded in
   `records/timing.json` (one run, 2026-12-06): native / hand-written 0.97 for `mix64` and 1.00
   for the seeding; pairs / hand-written 8.82 and 5.16. The README states that this prediction
   was written after a draft result had been seen once, so it is not a blind test.
3. **The pair representation and the theorems.** `Evidentc.Ir.U64.Pair` is a structure of two
   `u32` IR expressions `hi` and `lo`, with value `hi ++ lo : BitVec 64`. Its operations are
   `Pair.var`, `Pair.lit`, `Pair.decl`, `Pair.xor`, `Pair.add` (carry by `select` on an unsigned
   comparison of the lower sum, `carryExpr`), `Pair.mul` (upper word of the lower product from
   four 16-bit partial products, `mulHiExpr`), and `Pair.shr`, `Pair.shl` by a constant. There
   is no rotation and no comparison of `u64` values. Each operation has a theorem against the
   `BitVec 64` operation: `Pair.eval_xor`, `Pair.eval_add`, `Pair.eval_mul` (no condition),
   `Pair.eval_shr`, `Pair.eval_shl` (operand has a value, `k < 64`). The library's lowering
   theorem is `Ir.ArrayProgram.toRust?_eval` (`Evidentc/Ir/RustLower.lean`): whenever the checked
   lowering succeeds, `f.eval args = p.eval args` for every list of `u32` arguments. The
   experiment adds a native Rust AST over `BitVec 64` (`U64Native/Target.lean`: `var`, `lit`,
   `xor`, `shr`, `shl`, `add` printed as `wrapping_add`, `mul` printed as `wrapping_mul`), the
   general theorem `Rust.FnDef.toPairProgram_eval` (for every checked native function `f`,
   `(f.eval args).map halves = f.toPairProgram.eval (halves args)`), and the lowering
   `toNative?`, which reads the pair program back, accepts the result only when the native
   function is checked and its pair program is the given program, and has `toNative?_eval` as a corollary. The choice of printing is the
   option `U64Repr` (`pairs` or `native`) of `rustText`. A printed native function:

   ```rust
   pub fn splitmix64_mix(z: u64) -> [u64; 1] {
       let a = z ^ (z >> 30u32);
       let b = a.wrapping_mul(13787848793156543929u64);
       let c = b ^ (b >> 27u32);
       let d = c.wrapping_mul(10723151780598845931u64);
       [d ^ (d >> 31u32)]
   }
   ```

   The pair printing of the same kernel has the signature
   `pub fn splitmix64_mix(z_hi: u32, z_lo: u32) -> [u32; 2]`.

What remains of the conditions of #424 at f17a826:

- condition 1 (native printing with a theorem): met inside the experiment, not in `Evidentc/`;
- condition 2 (WGSL keeps pairs, CPU and GPU return the same bits): WGSL keeps pairs; the
  WGSL functions are validated by naga and evaluated in Lean, but are not run on a GPU
  (`gpu_values` is unknown);
- condition 3 (within 1.2 times on the four kernels): observed for two kernels in one run that
  was not blind; two rows have no public definition.

## 1. Question

Does the native printing of `u64-native`, unchanged, lower a third 64-bit kernel that it was not
written for, the xorshift64 step, and is the printed native function of each of the three
kernels within 1.2 times the hand-written `u64` function, in a run whose protocol is fixed here,
with the xorshift64 kernel measured blind? Does the value of the native Rust function equal the
value of the WGSL function, as a theorem over the two target semantics?

Out of scope: any change to `Evidentc/`, `std/`, `crates/` or another experiment; the `unit_of`
row of #424 (no public definition; see section 3.5); a GPU run (section 5, H5); a capability
interface for targets (#374); a `u64` type in the IR.

## 2. Searched before writing

- `Evidentc/Ir/U64.lean`: the operations and theorems of section 0, item 3. The shift
  expressions of `Pair.shr` and `Pair.shl` by `0 < k < 32` are those that `toNative?` accepts:
  `liftExpr` in `U64Native/Lower.lean` reads a shift back, and the comparison of `toNative?` with
  the given program accepts it for amounts 1 to 31.
- `experiments/u64-native`: the lowering, its theorems, the benchmark, the faults of the
  printer (`Fault` in `U64Native/Target.lean`: the carry dropped, the words of each literal
  exchanged).
- `experiments/splitmix64`: the reference definitions and the 1017 vector states (17 known
  values and edge cases, 1000 xorshift32-spread states).
- The xorshift64 step with the shift triple (13, 7, 17) is the 64-bit generator of the 2003
  article "Xorshift RNGs" (Journal of Statistical Software, volume 8, issue 14). It needs `^`,
  `<<` and `>>` by constants below 32 only, which the pair operations and `toNative?` already
  cover. #424 does not give the shift triple of the kernel it measured, so whether this step is
  that kernel is not known; as for `unit_of` (section 3.5), that is for #424 to say. The same
  triple is compiled as a seed helper in `experiments/graph-representations/bench.rs` (line 10),
  which is not a model.
- `experiments/gpu-conformance`: runs WESL functions of `crates/evident-kernels` on Mesa
  lavapipe, a CPU Vulkan driver. Adding the kernels of this phase there needs a change to the
  crate, which is out of scope.

## 3. Decisions compared

Each decision is a proposal of this document. The recommendation is given with the facts it
rests on.

### 3.1 Where the correspondence theorem lives

- **A. Per lowering.** Each native lowering states that the Rust value it prints equals the
  value of the pair program it came from.
- **B. Once, between semantics.** State once that the native `u64` semantics and the pair
  semantics agree, and state each Rust lowering against the native semantics.

Facts: the per-operation equalities are already stated once, at the value level, in
`Evidentc.Ir.U64` (`Pair.eval_*` against `BitVec 64`). `Rust.FnDef.toPairProgram_eval` composes
them once, for every checked native function: this is B, with the native Rust AST's semantics
over `BitVec 64` as the native semantics. The lowering `toNative?` is translation validation
against that theorem (it accepts `f` only when `f.toPairProgram = p`), so `toNative?_eval` is a
short corollary and no kernel needs a lowering theorem of its own. A separate native `u64`
semantics, distinct from the Rust AST, would be a `u64` IR: the design that the header of
`Evidentc/Ir/U64.lean` rejected, and a change at the IR boundary under rework (#373).

**Recommendation: B, in the form already built.** Keep one general theorem
(`toPairProgram_eval`) and the validated lowering; each kernel proves only facts about its own
values (H1). H1 tests the recommendation: a third kernel must lower with no new lowering code.

### 3.2 Whether each operation's native form is proven equal to its pair form

Facts: `Pair.eval_xor`, `Pair.eval_add`, `Pair.eval_mul`, `Pair.eval_shr` and `Pair.eval_shl`
already prove each pair form equal to the `BitVec 64` operation, and the native AST evaluates
`add` and `mul` as `BitVec 64` `+` and `*`. What is not proven is that rustc's `wrapping_add`,
`wrapping_mul`, `^`, `>>` and `<<` on `u64` are those `BitVec 64` operations: in phase 1 this is
the assumed claim `native_semantics_faithful`, tested by the compiled vectors.

**Recommendation: no new per-operation proof.** Keep the target assumption as an assumption,
named and tested (H3). U64 has no rotation and no comparison; none is added in this phase,
since the xorshift64 step needs neither. A later kernel that needs one adds it as a new pair
operation with its own `Pair.eval_*` theorem.

### 3.3 How the 1.2-times criterion is measured

**Recommendation:** the phase-1 protocol, unchanged in its parameters (section 6): rustc
1.97.1, `-C opt-level=3` (Cargo's release level), 31 timed runs, median, ratio of the medians of
the generated native function and the hand-written `u64` function. The criterion is per kernel
and must hold for every kernel of the phase (three); a kernel that fails is refuted for that
kernel, and the others are reported as they are. The times are one run on one machine. In the
status vocabulary of the repository (`EvidentStd.Assurance.Status`: proven, tested, assumed,
unknown, refuted; there is no separate status for an observation), they are recorded as
`tested`, scoped to that run, machine and compiler, as phase 1 records `native_time`; they are
not a guarantee for other machines.

### 3.4 Native printing per program, or as a capability of the Rust target

- **Per program.** The caller chooses `pairs` or `native` for each program; `toNative?` refuses
  a program it cannot read back, and the caller sees the refusal.
- **Per target.** The Rust target declares native `u64` as a capability, and every pair program
  is printed natively where possible.

Facts: phase 1 has the per-program option (`U64Repr`, `rustText`). #374 asks for a capability
interface that rejects unsupported requests with "no implicit fallback or weaker profile", and
names the `u64` pair representation as an example of a capability difference; the contracts
between layers are under rework (#373, as listed in #419). A per-target default would need
either a fallback to pairs for refused programs, which #374 rules out, or a refusal of programs
that are valid today.

**Recommendation: per program, explicit, no fallback.** The option stays a lowering option of
the Rust target chosen by the caller. Whether it becomes a declared capability is left to #374;
this phase records the native printing as a measured instance of the capability difference that
#374 names, and changes no interface.

### 3.5 The `unit_of` row

The row has no public definition in this repository or in #424. This phase does not invent one.
Condition 3 of #424 names four kernels; with this phase, three have a public definition. Whether
three kernels can close condition 3, or a public definition of `unit_of` is to be supplied, is a
decision for #424, not of this experiment.

## 4. Definitions fixed now

In `U64Native/Xorshift64.lean`:

- `step (x : BitVec 64) : BitVec 64`: `x₁ = x ^ (x << 13)`, `x₂ = x₁ ^ (x₁ >> 7)`,
  `x₃ = x₂ ^ (x₂ << 17)`, result `x₃`;
- `stepProgram : ArrayProgram`: parameters `x_hi`, `x_lo`; body
  `Pair.decl "a" ((Pair.var "x").xor ((Pair.var "x").shl 13))`,
  `Pair.decl "b" ((Pair.var "a").xor ((Pair.var "a").shr 7))`; results the halves of
  `(Pair.var "b").xor ((Pair.var "b").shl 17)`, upper first;
- the native AST it is predicted to lower to, printed as

  ```rust
  pub fn xorshift64_step(x: u64) -> [u64; 1] {
      let a = x ^ (x << 13u32);
      let b = a ^ (a >> 7u32);
      [b ^ (b << 17u32)]
  }
  ```

  (spacing and literal suffixes as the existing printer gives them; a difference in those alone
  is not a refutation of H1, and is recorded).

The vectors are the 1017 states of `experiments/splitmix64` (`generate vectors`), unchanged.

## 5. Hypotheses

### H1. A third kernel lowers with no new lowering code (proven)

- **Statement.** `stepProgram` passes `ArrayProgram.checked`; `toNative? "xorshift64_step"
  stepProgram` returns the AST of section 4 (kernel-decided); that AST returns `[step x]` for
  every `x`; `stepProgram` returns `halves [step x]` on `halves [x]` (from the two and
  `toNative?_eval`); the library's pair Rust AST and WGSL AST of `stepProgram` return the same
  halves (`rewrite_toRust?_eval`, `rewrite_toWgsl?_eval`).
- **Prediction.** 0 lines of `U64Native/Lower.lean` and of `U64Native/Target.lean` change (the
  faults of H3 are in `Faults.lean`). The printed native and pair
  Rust of `mix64` and the seeding are byte-identical to their output at f17a826.
- **Negative controls** (kernel-decided; each program passes the IR check):
  1. `stepProgram` with the two halves of the declaration `a` exchanged: `toNative?` refuses it,
     predicted at the read-back (`liftExpr`), as phase 1's `mixSwapped`;
  2. `stepProgram` with the lower word of one read of `x` replaced by a read of `x_hi` (the
     pair `.var "x_hi"`, `.var "x_hi"`): the read-back takes it as `x`, whose pair program reads
     `x_lo` there, so `toNative?` refuses it at the comparison with the given program. This control
     shows that the comparison, not only the read-back, refuses.
- **Refuted if** `toNative?` refuses `stepProgram` as written, or lowering it needs a change to
  `Lower.lean` or to `Target.lean`. Such a change is
  then not made in this phase; it is recorded.
- **Cap.** 200 Lean lines (section 8).
- **Planned status.** proven.

### H2. Predicted values (proven, kernel-decided)

- **Prediction.** Written now, before any code, and checked once by 64-bit arithmetic
  independent of the Lean code:

  | `x` | `step x` |
  |---|---|
  | `0x0000000000000000` | `0x0000000000000000` |
  | `0x0000000000000001` | `0x0000000040822041` |
  | `0x8000000000000000` | `0x8100000000000000` |
  | `0x00000000FFFFFFFF` | `0x3F81E3C0C1801FC0` |
  | `0xFFFFFFFFFFFFFFFF` | `0x000000003F801FC0` |

  Each is proven for `step`, for the native AST and for `stepProgram` (on the halves). The fourth
  and fifth rows move bits across the boundary of the two words; the third does not (its one bit
  is shifted out or stays in the upper word).
- **Refuted if** the kernel does not confirm a row. Each missed row is recorded with the value
  found; H2 holds only if every row is confirmed. No row is rewritten.
- **Cap.** 80 Lean lines.
- **Planned status.** proven, or refuted with the missed rows.

### H3. Bits on the CPU, and printer faults that the vectors must catch (tested)

- **Statement.** On the 1017 states, the compiled native and pair Rust functions of the three
  kernels (rustc 1.97.1, `-C opt-level=3`) return the bits of the reference (`Splitmix64.mix`,
  the two outputs, `step`); 0 mismatched words.
- **Negative controls** (each a fault of the native printer, compiled and run on the same
  states; each must be caught, that is, differ from the reference on at least one state):
  1. carry dropped (phase 1): predicted to differ on at least 1000 of 1017 states for the
     seeding; 0 for `mix64` and the xorshift64 step, which have no addition (recorded, not a
     failure of the control);
  2. the two 32-bit words of each literal exchanged (phase 1): at least 1000 of 1017 for `mix64`
     and the seeding; not applicable to the xorshift64 step, which has no literal;
  3. new: the two 32-bit words of each parameter exchanged on entry (each parameter `x` read as
     `x.rotate_left(32)`): at least 1000 of 1017 for each of the three kernels;
  4. new: the bits that a shift moves between the two words dropped (each `x >> k` and `x << k`
     printed as the shifts of the two halves taken separately, joined again): at least 1000 of
     1017 for each of the three kernels.
- **Refuted if** a compiled function differs from the reference on a state, or a control is not
  caught on a kernel where it is predicted to be. A control whose count is below the predicted
  1000 but above 0 is caught, and the count is recorded as a missed prediction.
- **Assumed, not tested beyond these vectors.** That the semantics of the native AST is rustc's
  (`native_semantics_faithful`) and that the printer prints the AST (`native_printer_faithful`).
- **Cap.** 120 Lean lines; 120 added or changed lines of `vectors_cpu.rs`; 60 of `check.sh`.
- **Planned status.** tested.

### H4. Time: within 1.2 times the hand-written `u64` function (tested, one machine)

- **Prediction.** In the run of section 6, for each of the three kernels, the median time per
  call of the generated native function is at most 1.2 times that of the hand-written `u64`
  function. For the xorshift64 step this prediction is blind: no native or hand-written
  xorshift64 function of this experiment has been compiled or timed before this document. For
  `mix64` and the seeding it is a replication of phase 1 under a protocol fixed in advance, not
  a blind test.
- **Detectability control.** In the same run, the pair function of each kernel takes more than
  1.5 times the hand-written one (#424 reports 2.5 for xorshift64 and 6.1 to 10.3 for the
  others). A kernel where the pair ratio is at most 1.5 shows that the run cannot tell the two
  printings apart there; H4 is then recorded unknown for that kernel, not supported.
- **Refuted if,** for a kernel, the native ratio is above 1.2 in that run. It is recorded as
  refuted for that kernel; the run is not repeated to obtain a better ratio.
- **Cap.** 100 added lines of `bench_cpu.rs`; 30 of `bench.sh`; the generator's output is in
  `Main.lean`, under its own cap (section 8).
- **Planned status.** tested, scoped to the one run, machine and compiler.

### H5. The native Rust value equals the WGSL value (proven, a corollary); a GPU run (unknown)

- **Statement.** For each of the three kernels and every `u64` argument list `args`, the halves
  of the value of the native AST equal the value of the WGSL AST that the library's lowering
  gives for the rewritten pair program, on `halves args`. It is a corollary of `toNative?_eval`
  and `rewrite_toWgsl?_eval`, with no new semantics; it is stated so that the second condition
  of #424 has a theorem, not as a hypothesis that is likely to fail.
- **Not claimed.** That a GPU computes the WGSL AST's semantics. A run on lavapipe or on GPU
  hardware is not made in this phase (section 2); the claim `gpu_values` stays unknown, and the
  second condition of #424 is met only relative to the two target semantics.
- **Refuted if** the statement has no proof from the cited theorems (recorded, not worked
  around by new lowering code).
- **Cap.** 60 Lean lines.
- **Planned status.** proven (CPU-native against WGSL AST); unknown (GPU execution).

## 6. Time measurement protocol

As phase 1, fixed here before the run: one Rust program (`bench_cpu.rs`) holds, as modules of
one crate, the generated native function, the generated pair function and the hand-written
`u64` function of each kernel; it is compiled by rustc 1.97.1 with `-C opt-level=3` and run on
one x86_64 Linux machine by hand. For each kernel and implementation, one run calls the function
on 2^22 inputs, cycling through 4096 64-bit states of a fixed SplitMix64 sequence, each input
and each result through `std::hint::black_box`, timed by `std::time::Instant`; the time per call
is the elapsed time divided by 2^22. Each implementation has one untimed run, then 31 timed
runs, interleaved across the implementations of the kernel. The value is the median of the 31;
the ratios are of medians. The identity function is timed the same way and reported.

The hand-written xorshift64 function is written from section 4's definition, in the form

```rust
fn xorshift64_step(mut x: u64) -> u64 { x ^= x << 13; x ^= x >> 7; x ^= x << 17; x }
```

before the generated one is printed. The first complete run is the one recorded, in a new file
`records/timing-phase2.json`; `records/timing.json`, the README's phase-1 table and its tested
claim stay as they are. A run that stops
before it completes is recorded as such in `README.md`, with its reason, and the next complete
run is the one used.

## 7. Design and placement

- Modules of this phase: `U64Native/Xorshift64.lean` (section 4, H1),
  `U64Native/Xorshift64Values.lean` (H2), `U64Native/Faults.lean` (H3: the two new faults, as a
  printer of their own; `Target.lean`, a module of the unit `u64-native/lowering`, is not
  changed), `U64Native/Wgsl.lean` (H5), additions to `Main.lean` (the generator and the
  manifest), `vectors_cpu.rs` (H3), `bench_cpu.rs` and `bench.sh` (H4), `check.sh` (H3).
- `Main.lean` proves nothing of H1–H5: its additions print the new kernel, the faults and the
  manifest claims, and name theorems proven in the modules above. Lean core, evident-std and evidentc only, as phase 1.
- **Placement: a proposal, not a decision.** The unit `u64-native/lowering`
  (`governance/units/u64-native/lowering.json`) stays as it is, proposed for `evidentc-core` by
  incubation. The kernels of this phase stay in the experiment and get no unit.
- **The small addition to a shared core** (`docs/placement-policy.md`, Destinations): a small
  addition counts as incubated when experiments already use a workaround for it, and is exactly
  one new operation, or definitions on what the core already has, with nothing else in the same
  pull request. The native lowering adds a target AST, its semantics, its printer, a lowering and
  an option: more than one operation, and not only definitions on what the core has. No
  experiment other than `u64-native` was found that works around the missing native printing;
  the experiments that use `Ir.U64` print pairs. As read here, the move of the lowering is
  therefore not a small addition, and would go by incubation through the existing unit, with
  every item that the policy asks of a move. Moving the lowering into `Evidentc/` is also a
  layer-boundary change and a move of an experiment's result into the shared compiler, both
  areas of #419, reviewed by the architecture work. This reading is a proposal
  for the assessment, not the assessment.

## 8. Counting convention and stopping rule

**Counting convention**, fixed now:

- Counted: the physical lines (comments and blank lines included) of the files written or
  changed for this phase. For a file that exists at f17a826 (`Main.lean`, `check.sh`, `bench.sh`,
  `bench_cpu.rs`, `vectors_cpu.rs`, `U64Native.lean`), the lines added against f17a826 as
  `git diff --numstat f17a826` counts them (a changed line counts as added). `Axioms.lean` and
  `lakefile.toml` are not counted.
- `Main.lean` counts toward no hypothesis. Its added lines have a cap of their own, 150. If it is
  reached, the claims that `Main.lean` prints and that are not yet printed are recorded unknown.
- Each hypothesis counts the lines of its own modules (section 7) and of the root module
  `U64Native.lean`. The modules it imports are not counted.
- A definition goes in the module of the first hypothesis (in the order H1 to H5) that uses it;
  the definitions of section 4 are in `U64Native/Xorshift64.lean`. A definition placed in
  another hypothesis's module counts that whole module toward each hypothesis that uses the
  definition.
- Where the convention allows more than one reading, the count is made under each reading and
  each count is recorded. If any reading exceeds a cap, the hypothesis is recorded unknown.
- Lines are counted and logged in `README.md` when each module is first written, before the next
  one is started, and again after every later change to a counted file; a cap is reached when
  any count reaches it.

**Caps.** As in section 5: H1 200, H2 80, H3 120, H5 60 Lean lines; H4 has no Lean module of its
own (its Lean is the generator's output in `Main.lean`). `Main.lean`: 150 added lines. Package cap
for this phase: 450 Lean lines in total, counted once per file, `Main.lean` included. Rust: 220
added lines in total (`vectors_cpu.rs` and `bench_cpu.rs`); shell: 90 (`check.sh` and
`bench.sh`). A Lean process that needs more than 4 GiB of virtual memory (`ulimit -v 4194304`)
is a cap as well. If the package cap is reached, work stops on every hypothesis not yet
complete, and each is recorded unknown.

**At a cap.** Work on that hypothesis stops at once; its statement stays as written and is
recorded unknown; what is proven of it is reported, not claimed. No weaker statement is put in
its place. A hypothesis that depends on it (H2, H3, H4 and H5 on the definitions of H1) is
stated with the unknown one as an explicit premise, or recorded unknown with it. No cap is
raised after the results are seen, and none is raised after work starts.

## 9. Claims and status (planned)

| Claim | Planned status | Basis |
|---|---|---|
| `xorshift64_native_lowering` (H1) | proven | kernel-decided lowering; `toNative?_eval` |
| `xorshift64_refuses_swapped` (H1) | proven | kernel-decided refusals, at the read-back and at the comparison |
| `xorshift64_predicted` (H2) | proven, or refuted with the missed rows | kernel-decided |
| `cpu_matches_reference` (H3, three kernels) | tested | compiled Rust, 1017 states |
| `native_negative_controls` (H3, four faults) | tested | counts of differing states |
| `native_semantics_faithful`, `native_printer_faithful` | assumed | as phase 1 |
| `native_time` (H4, three kernels) | tested, one run on one machine | `records/timing.json` |
| `native_matches_wgsl_ast` (H5) | proven | corollary of existing theorems |
| `gpu_values` | unknown | not run |
| the `unit_of` row of #424 | not claimed | no public definition |

`scripts/tested-claims.py` checks that each tested claim states what the check observed.

## 10. Records

`records/timing.json`: the run of section 6. `check.sh` writes its counts to `out/`, which is
not tracked. No GPU record.
