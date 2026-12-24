# evidence-runner

A command line tool that runs the text of a generated function and writes a result file, the evidence that `#generate_with_evidence` reads (`Evidentc/Realization/Evidence/Result.lean` defines the format). It is a verification tool for users of evidentc, not a part of the library: neither library depends on it, and it depends on neither.

The function takes one or more `u32` and returns one `u32`, in Rust (run with rustc) or WGSL (run with wgpu on a Vulkan device). The tool runs the text and a copy of it with one place changed, compares the values of both with those of a reference, and writes what it saw. It knows nothing about any one function: `samples/` holds two, for the tool's own check.

## Use

```sh
cargo install --locked --path tests/evidence-runner

evidence-runner text=F.rs name=F entry=CLAIM environment='rust, Cpu' range=A=0..9,B=0..4294967295 \
  inputs=WORDS planned=1000 reference=R.rs from='>> 4u' to='>> 3u' \
  about='which inputs' seed='of the inputs' against='what the reference is' out=NEW_DIR
```

Install with `--locked`: the result names the versions of wgpu and naga from the `Cargo.lock` beside `Cargo.toml`, and without the option cargo may build others.

Every argument is given exactly once. A value that is empty or only spaces, or that has a control character or a line or paragraph separator (U+2028, U+2029), is refused: a line break would add a line to the result, and the reader refuses a result with an empty value or with one of the other characters, except a tab.

| Argument | Meaning |
| --- | --- |
| `text` | the function, a file `.rs` or `.wgsl` |
| `name` | its name. The text has to define it exactly once, and the changed copy too; without that a call could reach a built-in function of WGSL. WGSL is read by the naga that wgpu uses, without the tool's own part, so the text has to be complete by itself. In Rust the characters `fn NAME(` are counted: the same ones in a comment or a string stop the tool although nothing is wrong |
| `from`, `to` | the change that makes the broken copy, at the first place of `from` |
| `entry` | the id of the claim that the run is for, copied to the result |
| `environment` | where the run is meant to be: `rust, Cpu`, or `wgsl`, the backend and the type of the device, as in `wgsl, Vulkan, Cpu`. The tool finds out where it ran and fails when that differs |
| `range` | one interval `NAME=LO..HI` for each argument of the function, in order; the number of arguments is taken from it. The names are not compared with those in the text |
| `inputs` | a file of little-endian `u32`, row after row, each row in the range and given once |
| `planned` | the number of rows. Write it down, do not count it in the file, or a file that was cut short is not found |
| `reference` | one Rust file with `pub fn expected(input: [u32; N]) -> u32` |
| `about`, `seed`, `against` | sentences for the result: how the inputs were chosen, their seed, what the reference is |
| `out` | a directory that does not exist yet |

`rustc` is the one on the path, for the text and for the reference; the result names its version. The Vulkan loader chooses the device (`VK_DRIVER_FILES`).

`NEW_DIR/result.txt` is the result and `NEW_DIR/found` holds the values. **Exit code 0 means that a result was written, not that the values agree**: a difference is a result (`differ`, `first`), which the reader turns into a refutation. The last line, `end=ok`, says that the file was written to its end; a result with `differ=1` has it too. The file is written as `result.part` and then renamed, so a run that was stopped leaves no `result.txt`. A directory that is there is refused, and an earlier `result.txt` stays in it, so look at the exit code.

## Design

- **The tool runs the reference; it takes no list of answers.** With a list, `reference_sha256` would be only the caller's word: a list made from another file, or from the generated function, gives the same result file. The tool reads the reference once, compiles and runs those bytes, and writes their digest. The cost is that a reference has to be Rust.
- **A repeated input is refused, not counted.** The number of rows is read as "S of N inputs", which is right only for distinct inputs.
- **The answers are not given to the device, and WGSL runs twice**, on an output of zeros and on one of ones. A value that differs between the two was not written, or depends on what was there, and the tool stops.
- **The package is its own workspace root**, so that its `Cargo.lock` is beside its `Cargo.toml`, where `program_sha256` (the digest of `src/main.rs`, `Cargo.toml` and `Cargo.lock`) and the versions are read from.
- **SHA-256 is computed by a function of `src/main.rs`**, without a further crate or a command that some systems lack.

## Check

```sh
bash tests/evidence-runner/check.sh    # the tool on its samples, its failures, and the reading of its results in Lean
bash tests/evidence-runner/mutants.sh  # check.sh, without Lean, on copies of the tool with one fault each
```

Both need cargo and rustc, python3, sha256sum, the Vulkan loader and Mesa lavapipe (`LVP_ICD` names another driver file); `check.sh` also needs elan. A missing Vulkan driver is a failure, not a skipped step. They write to `out/`, or to a new directory `WORK`.

`check.sh` runs:

1. `mix3`, three arguments and 1100125 rows, in both languages: the whole result, but for the lines `tool` and `program_sha256`, equals what `samples/mix3_expected.py` computes from the inputs in Python, and these two lines are checked on their own (the version of the driver only by its form);
2. `xorshift32_step`, one argument and 100004 rows, in both languages, with the same values in both, and with other arguments than those of step 1: the lines `entry`, `range`, `seed`, `inputs`, `against` and `reference_sha256` of the result hold them;
3. differences, which have to be reported: one other answer of the reference, a fault in the last row, in the top bit or in some rows, a fault that the change repairs;
4. names that the tool uses itself, and the failures, each of which has to be refused for its own reason and leave no result: among them each argument left out, one given twice, an unknown one, and the values that the reader would not accept;
5. `samples/Read.lean`: `#generate_with_evidence` accepts both results of step 1, and refuses both with `differ=1` written into them and both without their last line. It also compares the texts in `samples/` with what the library prints. The model of `mix3` there is the program itself: this is about reading the results.

Tested with rustc 1.97.1 and 1.100.1, wgpu 30.0.2 and lavapipe of Mesa 25.2.8 on x86_64 Linux: `check.sh` passes; with rustc 1.97.1, `mutants.sh` finds 55 faults, each with the words stated for it, and two copies pass (see Limits). These are samples, not proofs, and the list of faults is no ground to call the check sufficient.

## Limits

- The digest covers one file. A reference that includes or reads another is not found out, nor whether it is independent of the generated code: a person has to read it. `about`, `seed` and `against` are not checked either.
- `coverage` is always `sampled`, also when every input of a small range ran.
- WGSL runs in one dispatch, of at most 65535 x 64 = 4194240 rows, and with the default limits of wgpu a buffer of at most 128 MiB: from 9 arguments on, 33554432 words divided by the number of arguments. More rows fail without a result. `check.sh` does not try these limits.
- All rows, values and answers are held in memory at once, in Rust too, which has no other limit of the number.
- There is no limit of time: a text that loops for ever has to be stopped from outside, with the program that it started.
- The type of the device is tested on a `Cpu` only. That another type is named is tested only for the function that makes the words (`wgsl_place`); fixed words in `main` in place of its answer are not found (`environment-fixed-words-in-main` in `mutants.sh`). A GPU that is not software has not been tried.
- The version of naga in the result is not told from that of wgpu as long as `Cargo.lock` has the same version of both (`naga-version-of-wgpu` in `mutants.sh`).
- Rust runs with `-O` only: an ordinary `*` or `+` that overflows, and panics in a debug build, is not seen.
- **A text that intends to deceive is not stopped, and it runs with the rights of the user**: run only text and references that you would run yourself. Rust can read the files beside it, the reference among them, or write answers and call `exit(0)`; a name may also stand in a comment while `use` or a macro defines the function. For WGSL three ways to the output are refused: the tool's name for it, a binding of the text's own, and an entry point of the text's own before an open comment. Other ways were not searched for.
- A result written by hand is found only by running again, which does not find a fault of the tool.
