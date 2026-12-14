# block-scan

Generate, from a Lean model, one step of a block-wise scanner for quoted, separated text (CSV, TSV and the like) as Rust and WESL functions:

```rust
pub fn block_step(q: u32, sep: u32, nl: u32, s: u32) -> [u32; 3]
```

```wgsl
fn block_step(q: u32, sep: u32, nl: u32, s: u32) -> array<u32, 3>
```

A block is 32 positions (bytes). `q`, `sep` and `nl` are the masks of its quotes, separators and line breaks (bit `i` for position `i`), and `s` is the incoming state, inside quotes exactly when `s` is not zero. The function returns the masks of the structural separators and line breaks and the outgoing state, the word `0` or `1`, so the outgoing word of one call can be passed as `s` to the call on the next block.

## The rule

The state is one bit, inside or outside quotes. The toggle rule, read over the bytes in order:

- a quote flips the state;
- a separator or a line break is structural exactly when the state after the byte is outside quotes;
- every other byte leaves the state as it is and is not structural.

There is one quote character and no escape. The rule does not look at the byte before or after a quote, so:

- A quote in the middle of a field that is not enclosed (`a"b,c`) opens a quoted region like any other quote. The separators and line breaks after it are not structural until the next quote.
- A doubled quote `""` flips the state twice. No byte lies between the two quotes, so after the pair the state, and every structural position, is what it would be without the pair. Inside an enclosed field this is RFC 4180's escaped quote as far as structural positions go. The rule does not tell an escaped quote from a closing quote followed by an opening one; it gives the same positions for both.
- A position in two classes (the masks need not be disjoint) is handled in the same order: the quote flips the state first. Masks built from bytes with three distinct characters are disjoint.

### Relation to RFC 4180

`BlockScan.Rfc4180.step` is a byte-by-byte recognizer of the quoting rules of RFC 4180 (§ 2, rules 5 to 7), with four states: at the start of a field, in a field that is not enclosed, in an enclosed field, and just after a double quote in an enclosed field. A byte that the rules do not allow (a double quote in a field that is not enclosed, or any byte other than a double quote, a separator or a line break right after a closing quote) leaves it without a state, and the input does not conform from there on. That the recognizer encodes RFC 4180 is an assumption of the model, with these departures: the line break is one byte (not CRLF), the three characters are any distinct bytes, and the range of the other bytes, the header and the number of fields per record are not checked.

- Input that conforms: `toggle_eq_rfc` proves that, for every dialect with three distinct characters, while the recognizer has a state, the toggle rule marks the same separators and line breaks as structural, and it is inside quotes exactly when the recognizer is in an enclosed field. A block entered in any state of the recognizer agrees the same way (`scanBytes_eq_rfc`). The examples `doubled_quote` (`"a""b",c` and a line break) and `empty_quoted` (`"",x`) are evaluated in the kernel.
- Input that does not conform: RFC 4180 gives no structural positions, and the toggle rule gives its own. `stray_quote` (`a"b,c`, a line break, `d"`): the quote at position 1 opens a quoted region, and neither the separator nor the line break is structural. `text_after_closing_quote` (`"a"b,c`): the separator at position 4 is structural. `unterminated_quote` (`"a,b` and a line break): nothing is structural and the outgoing state is inside quotes; the recognizer ends in an enclosed field, which RFC 4180 does not allow at the end of the input.

### An escape rule

A backslash that escapes the next byte, as in JSON strings, fits the same shape of block step. The step would take one more mask (the backslashes) and pass one more state bit, but it needs more than the prefix XOR. Whether a quote is escaped depends on the length of the run of backslashes just before it: an odd run escapes it. Such a run can start in an earlier block. So the step must first compute the mask of escaped positions, which needs:

- a computation along runs of backslashes that carries from bit to bit, for example an addition of masks whose carry runs along each run, as in simdjson (Langdale and Lemire, "Parsing Gigabytes of JSON per Second", 2019);
- a second state bit, set when the first byte of the next block is escaped.

When the escape acts only on quotes, as in JSON strings, the quote mask with the escaped quotes removed then goes through the step here unchanged. In formats where a backslash also escapes a separator or a line break, even outside quotes (Python's `csv` with an `escapechar`, or `\t` in some TSV variants), the separator and line-break masks need the escaped positions removed as well. The per-block summary would map each of the two values of the incoming escape bit to a flip of the quote state and an outgoing escape bit. Functions under composition are still a monoid, but no longer the `xor` of one bit. This rule is not generated or proven here.

## The program

`BlockScan.program` reuses the prefix XOR of `experiments/prefix-xor` (a Lake dependency): the statements of `PrefixXor.program` compute the prefix mask `m` of the quotes from the state. The complement `o` of `m` is kept with `&` for each class, and the outgoing state is bit 31 of `m`. Only xor, and, shifts by a constant, the complement and `select` of the IR of the evidentc library are used (`Evidentc/Ir.lean`). The lowerings print it as follows (from `generate rust` and `generate wesl`, the doc comments left out):

```rust
pub fn block_step(q: u32, sep: u32, nl: u32, s: u32) -> [u32; 3] {
    let x1 = q ^ (q << 1u32);
    let x2 = x1 ^ (x1 << 2u32);
    let x3 = x2 ^ (x2 << 4u32);
    let x4 = x3 ^ (x3 << 8u32);
    let x5 = x4 ^ (x4 << 16u32);
    let m = if s == 0u32 { x5 } else { x5 ^ 4294967295u32 };
    let o = m ^ 4294967295u32;
    [sep & o, nl & o, m >> 31u32]
}
```

```wgsl
fn block_step(q: u32, sep: u32, nl: u32, s: u32) -> array<u32, 3> {
    let x1 = q ^ (q << 1u);
    let x2 = x1 ^ (x1 << 2u);
    let x3 = x2 ^ (x2 << 4u);
    let x4 = x3 ^ (x3 << 8u);
    let x5 = x4 ^ (x4 << 16u);
    let m = select(x5 ^ 4294967295u, x5, s == 0u);
    let o = m ^ 4294967295u;
    return array<u32, 3>(sep & o, nl & o, m >> 31u);
}
```

The static cost (`cost.json`, `Evidentc.Cost`): 7 xor (the two complements included), 2 and, 5 shifts left, 1 shift right, 1 comparison and 1 `select`.

## Reference and equivalence

The reference (`BlockScan/Reference.lean`, Lean core and `PrefixXor.Reference` only) is the byte-by-byte loop of the toggle rule, `scanWith`, for every width `n`. `blockRef q sep nl s` runs it over masks, and `scanBytes n d b s` over the bytes `b 0`, ..., `b (n - 1)` with the characters of a dialect `d`.

| Theorem | Statement |
|---|---|
| `scanBytes_eq_blockRef` (from `scanWith_congr`, `getLsbD_classMask`) | the loop over bytes equals the loop over their class masks |
| `blockRef_eq` (from `getLsbD_scanWith_sep`, `getLsbD_scanWith_nl`, `scanWith_inQuote`) | the reference returns `sep &&& ~~~p`, `nl &&& ~~~p` and the outgoing state of the prefix XOR, where `p` is the mask of `PrefixXor.prefixXor q s` |
| `blockRef_append` (from `PrefixXor.prefixXor_append`) | for all widths, the reference over `hi ++ lo` from `s` is the reference over `lo` from `s`, followed by the reference over `hi` from the outgoing state of `lo` |
| `scanBytes_add`, `scanBytes_64` (from `classMask_add`) | the same on bytes: the scan of 64 bytes is the scan of the first 32, then of the next 32 from its outgoing state |
| `reference_vectors` | known values, by evaluation in the kernel (`decide`) |
| `combine_assoc`, `false_combine`, `combine_false`, `act_combine`, `Block.scan_inQuote` | the summary of a block, its outgoing state from `false`, gives its outgoing state from every state (`xor`); summaries combine by `xor`, associative with the identity `false` (a monoid), and the combination of two acts as the first, then the second |
| `scanBlocks_eq`, `Tree.reduce_eq` (from `fold_append`), `scanBlocks_tree` | the sequential scan of a list of blocks scans block `j` from the incoming state acted on by the fold of the summaries before it, and ends in the incoming state acted on by the fold of all of them; every binary tree whose leaves are the blocks in order gives that fold, whatever its shape |
| `Rfc4180.toggle_eq_rfc` (from `Rfc4180.step_toggle`), `Rfc4180.scanBytes_eq_rfc` | on input that conforms, the toggle rule and the RFC 4180 recognizer mark the same structural positions |
| `Rfc4180.doubled_quote`, `empty_quoted`, `stray_quote`, `text_after_closing_quote`, `unterminated_quote` | the values on conforming and non-conforming inputs given above (`decide`) |
| `program_checked` | the program passes `Evidentc.Ir.ArrayProgram.checked` (`decide`) |
| `program_eval`, `program_bytes` | the program returns the words of `blockRef q sep nl (s != 0)` on every four words, and of `scanBytes 32 d b (s != 0)` on the class masks of every 32 bytes |
| `program_chain`, `program_chain_bytes` | if the program returns `[a₁, b₁, c₁]` on the lower block from `s` and `[a₂, b₂, c₂]` on the upper block from `c₁`, the reference over the 64 positions (or bytes) from `s != 0` is `(a₂ ++ a₁, b₂ ++ b₁, c₂ != 0)` |
| `program_summary` | the summary of a block is the outgoing state word of the program from the state `0` |
| `blockStepRust_eval`, `blockStepRust_chain`, and the same for WGSL | the Rust and WGSL ASTs return the same, and chain the same (from the lowering theorems `Evidentc.Ir.ArrayProgram.toRust?_eval`, `toWgsl?_eval`) |
| `blockStepWgsl_noConstArith` | no `+` or `*` of the WGSL function is a const-expression |

The monoid laws are stated as theorems and as instances of Lean core's `Std.Associative` and `Std.LawfulIdentity`; the package does not depend on mathlib, whose `Monoid` they match (the monoid is `ZMod 2` under addition).

No proof uses `bv_decide`; `check.sh` fails if any theorem depends on `Lean.ofReduceBool`.

Not proven: that the AST semantics agree with rustc and with WGSL implementations on this subset (the list with each assumption is in `Evidentc/Target/Rust.lean` and `Evidentc/Target/Wgsl.lean`), that the printers print text that parses back to the same AST, and that the recognizer encodes RFC 4180.

## Checks

`bash experiments/block-scan/check.sh` builds the proofs with every Lean process limited to 3 GiB of resident memory (`scripts/lean-mem.py`, which stops the command as soon as one of its processes is over the bound). There are two negative controls of the statement. `decide` must refute it for the program with the complement of the prefix mask left out, on the input `(1, 2, 4, 0)`: a quote at position 0 hides the separator and the line break after it. It must also refute it for the program with the outgoing state taken from bit 30, on `(0x80000000, 0, 0, 0)`: a single quote at position 31. On the same inputs, `decide` must fail to refute it for the program itself.

Then `check.sh` does the following:

- prints the axioms of the theorems;
- generates the Rust, the WESL, the vectors and the manifest, and compares the static cost with `cost.json`;
- compiles the Rust with rustc and validates the WESL with naga (`scripts/check-generated.sh`);
- checks the vectors against a Python implementation that walks the positions one at a time (`check_vectors.py`, which also checks the known values and requires both outgoing states, state words `0`, `1` and others, disjoint and overlapping classes, and a quoted region that crosses the boundary of the two blocks);
- runs the compiled Rust on the vectors, on one block and chained over two (`vectors_cpu.rs`). It also compares the Rust with native byte-by-byte and bit-by-bit implementations on 2^24 pseudo-random blocks, and on 2^16 texts of 256 bytes: chained over 8 blocks, and in the parallel form (summaries from the state `0`, combined in a balanced tree, then every block from its combined incoming state);
- verifies the tested claims of the manifest (`tested-claims.txt`).

The vectors (`generate vectors`, 15 fields per line: the inputs `q_hi q_lo sep_hi sep_lo nl_hi nl_lo s`, the result on the lower block, and the result on both blocks) are 12 edge triples of masks with 4 state words each, 1000 pseudo-random texts of 64 bytes and 1000 triples of pseudo-random masks. Five of the edge triples are written as masks and seven come from texts, among them a quoted field and a doubled quote across the boundary of the two blocks.

The GPU run is by hand: `bash experiments/gpu-conformance/run-block-scan.sh` (after this check, which leaves the generated files in `out/`). It runs the WESL function twice in a row, with the state passed, on Mesa lavapipe, a Vulkan driver that runs on the CPU. It compares every output word with the Rust function, with two negative controls (see the README of `experiments/gpu-conformance`). Its record is `experiments/gpu-conformance/records/block-scan.json`, which the claims `cpu_gpu_agreement_rust` and `cpu_gpu_agreement_wesl` name and `check.sh` verifies. No GPU hardware or other driver is tested.

The claims about the generated code, each with its status, evidence and scope, are in the manifest (`lake exe generate manifest`). `check.sh` verifies the tested ones against what it and the GPU record observed.

## Out of scope

- CR and CRLF line breaks.
- The escape rule above.
- Building the class masks from bytes in generated code. `experiments/swar-byte-eq` compares four bytes of a word at a time, but assembling its 4-bit results into 32-bit masks is not generated here; the checks build the masks from bytes on the CPU.
- Compacting the structural positions into an output array, which needs a prefix sum and atomics.
- Workgroup shared memory and barriers: the parallel form, with summaries combined across invocations or workgroups, is proven for the reference and run on the CPU, not generated or run on a GPU.
