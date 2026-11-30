import IntegerPrng

/-!
Generator. Code is produced from the operation list `xorshift32`, not from a
hand-written function. Every operation maps to one statement in each target.
-/

open IntegerPrng

/-! ## SHA-256

Lean 4.19 core has no SHA-256, so it is implemented here (FIPS 180-4) to put layer
fingerprints in the manifest. The `#guard`s below check standard test vectors at build
time, and `check.sh` cross-checks every layer fingerprint with `sha256sum`. -/

namespace Sha256

def k : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def h0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- Message padding: 0x80, zeros, then the bit length as a 64-bit big-endian word. -/
def pad (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := (msg.size * 8).toUInt64
  let mut b := msg.push 0x80
  while b.size % 64 != 56 do
    b := b.push 0
  for i in [0:8] do
    b := b.push (bitLen >>> (8 * (7 - i)).toUInt64).toUInt8
  return b

def compress (h : Array UInt32) (b : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := #[]
  for t in [0:16] do
    let i := off + 4 * t
    w := w.push ((b[i]!.toUInt32 <<< 24) ||| (b[i+1]!.toUInt32 <<< 16) |||
      (b[i+2]!.toUInt32 <<< 8) ||| b[i+3]!.toUInt32)
  for t in [16:64] do
    let s0 := rotr w[t-15]! 7 ^^^ rotr w[t-15]! 18 ^^^ (w[t-15]! >>> 3)
    let s1 := rotr w[t-2]! 17 ^^^ rotr w[t-2]! 19 ^^^ (w[t-2]! >>> 10)
    w := w.push (w[t-16]! + s0 + w[t-7]! + s1)
  let mut a := h[0]!
  let mut b' := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut hh := h[7]!
  for t in [0:64] do
    let S1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := (e &&& f) ^^^ (~~~e &&& g)
    let t1 := hh + S1 + ch + k[t]! + w[t]!
    let S0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let maj := (a &&& b') ^^^ (a &&& c) ^^^ (b' &&& c)
    let t2 := S0 + maj
    hh := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b'
    b' := a
    a := t1 + t2
  return #[h[0]! + a, h[1]! + b', h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

def hex32 (x : UInt32) : String :=
  let s := (Nat.toDigits 16 x.toNat).asString
  "".pushn '0' (8 - s.length) ++ s

/-- Lowercase hex SHA-256 of the UTF-8 bytes of `s`. -/
def hex (s : String) : String := Id.run do
  let b := pad s.toUTF8
  let mut h := h0
  for i in [0:b.size / 64] do
    h := compress h b (64 * i)
  return String.join (h.toList.map hex32)

end Sha256

#guard Sha256.hex "" = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard Sha256.hex "abc" = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard Sha256.hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" =
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

/-! ## Mapping: from the model and the contract to target code

The mapping layer is everything the generator adds between the model (`xorshift32`) and
the contract (`stepContract`) on one side and the emitted text on the other.

* Rust step: the model is lowered to the core IR (`IntegerPrng.Ir.lower`), the IR to a
  Rust AST (`IntegerPrng.Ir.Program.toRust`, checked by `IntegerPrng.rustStepOf`), and
  the AST is printed by `IntegerPrng.Rust.FnDef.print` through its templates. The
  function body is printed from the AST; only the doc comment line is a template here.
* Rust API, Rust host helper and WESL: templates with `$` placeholders. WESL is still
  produced from one template per operation.
* Contract predicates: their Rust type and their WESL text.

`mappingText` is the canonical text of the mapping layer; see its doc comment for what it
contains. -/

def weslShlTemplate : String := "    x = x ^ (x << $ku);"
def weslShrTemplate : String := "    x = x ^ (x >> $ku);"

def Op.wesl : Op → String
  | .xorShl k => weslShlTemplate.replace "$k" (toString k)
  | .xorShr k => weslShrTemplate.replace "$k" (toString k)

/-- The shift amounts, as in "13, 17, 5"; used in headers so they follow the model. -/
def shiftsText (ops : List Op) : String := ", ".intercalate (ops.map (toString ·.shift))

def rustStepDocTemplate : String :=
  "/// One step of xorshift32 ($shifts). Generated by takakazu; do not edit."
/-- The doc comment line followed by the printed Rust AST. -/
def rustStepTemplate : String := "$doc\n$fn"
def rustApiHeaderTemplate : String :=
  "//! xorshift32 ($shifts). Generated by takakazu; do not edit."
def rustApiTemplate : String :=
  "$header\n" ++
  "use core::num::$requires_type;\n\n" ++
  "$step\n\n" ++
  "/// Next state. Requires a nonzero state; the result is nonzero.\n" ++
  "///\n/// The result type is justified by the Lean theorem `IntegerPrng.stepContract_sound`.\n" ++
  "pub fn xorshift32_next(state: $requires_type) -> $ensures_type {\n" ++
  "    let x = xorshift32_step(state.get());\n" ++
  "    debug_assert!(x != 0);\n" ++
  "    // SAFETY: IntegerPrng.stepContract_sound proves step x != 0 for every x != 0.\n" ++
  "    unsafe { $ensures_type::new_unchecked(x) }\n}"
def rustHostTemplate : String :=
  "//! Host-side helpers for the GPU path of xorshift32. Generated by takakazu; do not edit.\n" ++
  "use core::num::$requires_type;\n\n" ++
  "/// Builds the seed buffer to upload for the WGSL `xorshift32_step`.\n" ++
  "///\n" ++
  "/// The WGSL function requires `$wesl_requires` for every state, but WGSL has no type\n" ++
  "/// that can express this. This function only accepts `$requires_type` seeds, so every word\n" ++
  "/// of the returned buffer satisfies `$wesl_requires` by the Rust type system. Build GPU\n" ++
  "/// seed buffers only through this function; a buffer written by other means bypasses\n" ++
  "/// the check.\n" ++
  "pub fn gpu_seed_buffer(seeds: &[$requires_type]) -> Vec<u32> {\n" ++
  "    seeds.iter().map(|s| s.get()).collect()\n}"
def weslTemplate : String :=
  "// One step of xorshift32 ($shifts). Generated by takakazu; do not edit.\n" ++
  "// requires: $wesl_requires (enforced on the Rust host path by the parameter type of\n" ++
  "// gpu_seed_buffer; an assumption for any caller that writes the buffer directly)\n" ++
  "// ensures: result != 0u (proven: IntegerPrng.stepContract_sound)\n" ++
  "fn xorshift32_step(state: u32) -> u32 {\n    var x = state;\n$ops\n    return x;\n}"

/-- How a contract predicate becomes a Rust type. -/
def IntegerPrng.StatePred.rustType : StatePred → String
  | .nonzero => "NonZeroU32"

def IntegerPrng.StatePred.weslText : StatePred → String
  | .nonzero => "state != 0u"

/-- Every contract predicate, so `mappingText` covers each one. -/
def allPreds : List StatePred := [.nonzero]
example : ∀ p : StatePred, p ∈ allPreds := by intro p; cases p <;> decide

/-- A fixed operation list with one operation of each kind. It is not the model: it is
used only to put the output of the lowerings and of the printer into `mappingText`. -/
def mappingProbe : List Op := [.xorShl 1, .xorShr 2]

/-- The Rust AST of `mappingProbe`, through the same lowerings as the model. -/
def mappingProbeRust : Rust.FnDef := (Ir.lower mappingProbe).toRust "xorshift32_step"

/-- Canonical text of the mapping layer:

* the lowerings, as their output on `mappingProbe`: the IR program (`reprStr`), the Rust
  AST (`reprStr`) and the printed Rust function;
* the Rust printer rules: every printer template and the token of every operator and
  type;
* the remaining fixed text: Rust step doc line and step template, Rust API and host
  templates, WESL templates, and the Rust and WESL text of every contract predicate.

The lowerings are covered through a probe, not through their source: a change that
alters their output only on operation lists unlike `mappingProbe` (for example only for
some shift amounts) would not change this text. Their meaning is fixed by proof
(`IntegerPrng.Ir.eval_lower`, `IntegerPrng.rustStepOf_eval`). -/
def mappingText : String :=
  let sec (name body : String) := s!"## {name}\n{body}\n"
  String.join [
    sec "lower.probe.model" (reprStr mappingProbe),
    sec "lower.probe.ir" (reprStr (Ir.lower mappingProbe)),
    sec "lower.probe.rust-ast" (reprStr mappingProbeRust),
    sec "lower.probe.rust-text" mappingProbeRust.print,
    sec "rust.print.fn" Rust.fnTemplate, sec "rust.print.stmt-line" Rust.stmtLineTemplate,
    sec "rust.print.let-mut" Rust.letMutTemplate, sec "rust.print.op-assign" Rust.opAssignTemplate,
    sec "rust.print.bin" Rust.binTemplate, sec "rust.print.paren" Rust.parenTemplate] ++
  String.join (Rust.allBinOps.map fun o => sec s!"rust.print.binop.{reprStr o}" o.token) ++
  String.join (Rust.allTys.map fun t => sec s!"rust.print.ty.{reprStr t}" t.token) ++
  String.join [
    sec "rust.step.doc" rustStepDocTemplate, sec "rust.step" rustStepTemplate,
    sec "rust.api.header" rustApiHeaderTemplate, sec "rust.api" rustApiTemplate,
    sec "rust.host" rustHostTemplate,
    sec "wesl.op.xorShl" weslShlTemplate, sec "wesl.op.xorShr" weslShrTemplate,
    sec "wesl.step" weslTemplate] ++
  String.join (allPreds.map fun p =>
    sec s!"pred.{reprStr p}.rust" p.rustType ++ sec s!"pred.{reprStr p}.wesl" p.weslText)

/-! ## Generation

Each output is a function of a model (operation list) and a contract, through the
templates above. The published outputs use `xorshift32` and `stepContract`; mutation
testing passes altered operation lists with the same contract. -/

/-- The Rust step for an operation list: the doc line and the printed Rust AST from the
checked lowering `rustStepOf`. Fails if a shift amount is 32 or more. -/
def rustOf (doc : String) (ops : List Op) : Except String String := do
  let f ← rustStepOf ops
  pure (Rust.fill rustStepTemplate [("doc", doc), ("fn", f.print)])

def rustDocOf (ops : List Op) : String := rustStepDocTemplate.replace "$shifts" (shiftsText ops)

def rust : Except String String := rustOf (rustDocOf xorshift32) xorshift32

/-- The safe API derived from contract `c`. The output type carries the `ensures`
predicate without a runtime check, justified by `stepContract_sound`. -/
def rustApiOf (c : Contract) (header : String) (step : String) : String :=
  rustApiTemplate.replace "$requires_type" c.requires.rustType
    |>.replace "$ensures_type" c.ensures.rustType
    |>.replace "$step" step |>.replace "$header" header

def rustApi : Except String String :=
  rustApiOf stepContract (rustApiHeaderTemplate.replace "$shifts" (shiftsText xorshift32)) <$> rust

def rustHostOf (c : Contract) : String :=
  rustHostTemplate.replace "$requires_type" c.requires.rustType
    |>.replace "$wesl_requires" c.requires.weslText

def rustHost : String := rustHostOf stepContract

def weslOf (c : Contract) (ops : List Op) : String :=
  weslTemplate.replace "$ops" ("\n".intercalate (ops.map Op.wesl))
    |>.replace "$wesl_requires" c.requires.weslText |>.replace "$shifts" (shiftsText ops)

def wesl : String := weslOf stepContract xorshift32

/-! ## Layer fingerprints

Three layers, each with a canonical text and its SHA-256:

* model: `reprStr` of the operation list;
* contract: `reprStr` of the contract;
* mapping: `mappingText`.

`generate layer NAME` prints the canonical text (without a trailing newline), so the
fingerprint can be recomputed outside Lean. -/

def layerTexts (ops : List Op) (c : Contract) : List (String × String) :=
  [("model", reprStr ops), ("contract", reprStr c), ("mapping", mappingText)]

def layerSources : List (String × String) :=
  [("model", "reprStr IntegerPrng.xorshift32"), ("contract", "reprStr IntegerPrng.stepContract"),
   ("mapping", "mappingText in Main.lean: lowerings and Rust AST printer on a probe operation list, Rust printer templates, Rust step, API, host and WESL templates, predicate texts")]

def fingerprintsOf (ops : List Op) (c : Contract) : List (String × String) :=
  (layerTexts ops c).map fun (n, t) => (n, Sha256.hex t)

def printFingerprints (fs : List (String × String)) : IO UInt32 := do
  for (n, h) in fs do IO.println s!"{n} {h}"
  pure 0

/-! ## Oracle inputs

The oracle is the model itself: `generate oracle` evaluates `IntegerPrng.step` in
compiled Lean on a list of inputs and prints `input expected` in hex. The inputs are
boundary values plus pseudo-random words from splitmix64, a generator unrelated to
xorshift32, so the test inputs do not come from the code under test. -/

def boundaryInputs : List Nat :=
  ([0, 1, 2, 0x7fffffff, 0x80000000, 0xffffffff] ++
    (List.range 32).map (2 ^ ·) ++ (List.range 32).map (2 ^ · - 1)).eraseDups

/-- One splitmix64 step: the next generator state and a 64-bit output. -/
def splitmix64 (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, z ^^^ (z >>> 31))

/-- `count` 32-bit words: the upper half of each splitmix64 output from `seed`. -/
def randomInputs (seed : UInt64) (count : Nat) : List Nat := Id.run do
  let mut s := seed
  let mut out : Array Nat := #[]
  for _ in [0:count] do
    let (s', z) := splitmix64 s
    s := s'
    out := out.push (z >>> 32).toNat
  return out.toList

def oracleDefaultSeed : Nat := 20240601
def oracleDefaultCount : Nat := 100000

/-! ## Mutants

Small changes to the operation list: shift amount +1 or -1 (kept in 0..31), shift
direction flipped, one operation deleted, and two adjacent operations swapped. Lists
equal to the model are dropped, so every mutant differs syntactically from the model. -/

def IntegerPrng.Op.withShift : Op → Nat → Op
  | .xorShl _, k => .xorShl k
  | .xorShr _, k => .xorShr k

def IntegerPrng.Op.flip : Op → Op
  | .xorShl k => .xorShr k
  | .xorShr k => .xorShl k

/-- The Rust statement an operation lowers to, as in `x ^= x << 13;`. -/
def IntegerPrng.Op.text (op : Op) : String := (Ir.lowerOp op).toRust.print

def swapAdjacent (ops : List Op) (i : Nat) : List Op :=
  match ops.drop i with
  | a :: b :: rest => ops.take i ++ b :: a :: rest
  | _ => ops

def mutants : List (String × List Op) :=
  let ops := xorshift32
  let perOp := (List.range ops.length).flatMap fun i =>
    match ops[i]? with
    | none => []
    | some op =>
      let k := op.shift
      let name := s!"op {i + 1} `{op.text}`"
      (if k < 31 then [(s!"{name}: shift {k} -> {k + 1}", ops.set i (op.withShift (k + 1)))] else []) ++
      (if k > 0 then [(s!"{name}: shift {k} -> {k - 1}", ops.set i (op.withShift (k - 1)))] else []) ++
      [(s!"{name}: direction flipped", ops.set i op.flip),
       (s!"{name}: deleted", ops.eraseIdx i)]
  let swaps := (List.range (ops.length - 1)).map fun i =>
    (s!"ops {i + 1} and {i + 2} swapped", swapAdjacent ops i)
  (perOp ++ swaps).filter (·.2 != ops)

/-- A mutant as the generator sees it: an operation list and a contract. Only the
operation list is mutated; the contract is `stepContract`. Both the mutant's code and its
fingerprints are computed from this pair. -/
def mutantSpec (i : Nat) : Option (String × List Op × Contract) := do
  let (desc, ops) ← mutants[i]?
  pure (desc, ops, stepContract)

/-- Rust API source for mutant `i` (0-based); same shape as `rustApi`. -/
def mutantRustApi (i : Nat) : Option String := do
  let (desc, ops, c) ← mutantSpec i
  let header := s!"//! MUTANT {i}: {desc}. Generated by takakazu for mutation testing; NOT the model."
  (rustOf s!"/// Mutated step ({desc})." ops).toOption.map (rustApiOf c header)

def mutantFingerprints (i : Nat) : Option (List (String × String)) := do
  let (_, ops, c) ← mutantSpec i
  pure (fingerprintsOf ops c)

-- Evidence names must exist; the build fails if a theorem is renamed or removed.
example := @step_injective
example := @step_zero
example := @step_ne_zero
example := @stepContract_sound
example := @Ir.eval_lower
example := @rustStepOf_eval
example := @rustStepOf_ok_iff
example := @xorshift32Rust_eval

def claims : List (String × String × String × String) := [
  ("step_injective", "proven", "IntegerPrng.step_injective (bv_decide; trusts the Lean.ofReduceBool axiom)",
    "over all 32-bit states, step a = step b implies a = b"),
  ("zero_fixed", "proven", "IntegerPrng.step_zero", "step 0 = 0, so seeds must be nonzero"),
  ("nonzero_preserved", "proven", "IntegerPrng.step_ne_zero (bv_decide; trusts the Lean.ofReduceBool axiom)", "a nonzero state never becomes 0"),
  ("ir_lowering_exact", "proven", "IntegerPrng.Ir.eval_lower",
    "for every operation list, the core IR program lowered from it computes evalOps on every 32-bit input; no bound on the shifts is needed"),
  ("rust_ast_denotes_model", "proven", "IntegerPrng.rustStepOf_eval, IntegerPrng.rustStepOf_ok_iff, IntegerPrng.xorshift32Rust_eval",
    "for every operation list whose shifts are all below 32, the checked lowering succeeds and the Rust AST it produces returns evalOps on every input under the semantics IntegerPrng.Rust.FnDef.eval; for xorshift32 it returns IntegerPrng.step. Lists with a shift of 32 or more are refused"),
  ("rust_semantics_faithful", "assumed", "Rust reference",
    "IntegerPrng.Rust.FnDef.eval agrees with rustc on the emitted subset: u32 xor, u32 << and >> by a constant below 32 (logical shifts), let mut, compound assignment, tail expression"),
  ("rust_printer_faithful", "assumed", "none: IntegerPrng.Rust.FnDef.print is not proven to print text that parses back to the same AST",
    "the printed Rust step is the AST that the proofs are about; check.sh only checks that rustc parses and type-checks the printed files"),
  ("rust_output_parses", "tested", "check.sh: rustc --edition=2021 --crate-type lib -Dwarnings (full library build) on `generate rust`, `generate rust-api` and `generate rust-host`",
    "the emitted Rust files parse and type-check without warnings on the rustc used"),
  ("wesl_output_validates", "tested", "check.sh: naga --input-kind wgsl (naga-cli 30.0.2, the WGSL front end and validator of wgpu) on `generate wesl`; the same file with a shift amount replaced by 32u must be rejected",
    "the emitted WESL uses no WESL-only syntax and parses and validates as a WGSL module with the naga version used. Says nothing about other WGSL implementations (for example a browser's) or about the values computed on a GPU"),
  ("wgsl_lowering_exact", "assumed", "WGSL rules",
    "WGSL u32 shifts by constants below 32 and xor are exact and identical to BitVec 32; the WESL step is produced from templates, not from an AST"),
  ("period_full", "tested", "period_cpu.rs (check.sh --exhaustive)",
    "from seed 1 the sequence returns to 1 after exactly 2^32 - 1 steps on the CPU"),
  ("cpu_matches_lean", "tested", "compare against `generate reference`", "first 1024 outputs from seeds 1, 42, 0xdeadbeef"),
  ("cpu_step_matches_oracle", "tested",
    "oracle_cpu.rs against `generate oracle` (the oracle is IntegerPrng.step evaluated by compiled Lean)",
    s!"generated Rust xorshift32_step equals the model on {boundaryInputs.length} boundary inputs (0, 1, 2, 0x7fffffff, 0x80000000, 0xffffffff, 2^k and 2^k - 1 for k = 0..31) and {oracleDefaultCount} splitmix64 inputs from seed {oracleDefaultSeed}; not checked on other inputs by default"),
  ("contract_output_nonzero", "proven", "IntegerPrng.stepContract_sound",
    "xorshift32_next: for a nonzero input the output is nonzero, so the Rust result type NonZeroU32 needs no runtime check"),
  ("contract_input_enforced", "assumed",
    "Rust type system: core::num::NonZeroU32 cannot hold 0 outside unsafe code. check.sh compiles the generated `rust-host` (gpu_seed_buffer) with -Dwarnings and checks that rustc rejects a &[u32] argument (E0308)",
    "Rust callers only: xorshift32_next and gpu_seed_buffer accept only NonZeroU32, so on these paths the contract's requires (state != 0) is enforced by the type of the parameter, not by a runtime check. Holds unless unsafe code (e.g. NonZeroU32::new_unchecked(0)) breaks the NonZeroU32 invariant"),
  ("contract_input_wgsl_direct", "assumed", "none: WGSL cannot express state != 0u in a type",
    "a caller that writes the GPU seed buffer without gpu_seed_buffer must ensure state != 0u itself; nothing checks it. The GPU test in this experiment (gpu.html.in, seeds 1, 42, 0xdeadbeef written from JavaScript) takes this direct path"),
  ("host_helper_compiles", "tested", "check.sh: rustc --edition=2021 --crate-type lib -Dwarnings on `generate rust-host`; host_cpu.rs links it",
    "the generated gpu_seed_buffer compiles without warnings on the rustc used, and returns the seeds 1, 42, 0xdeadbeef unchanged as u32 words"),
  ("generated_code_keeps_nonzero", "tested", "oracle_cpu.rs on the oracle inputs (default); api_cpu.rs on every nonzero u32 (check.sh --exhaustive)",
    "the emitted Rust step maps each tested nonzero u32 to a nonzero u32, and xorshift32_next agrees with the raw step on the same inputs"),
  ("oracle_tests_detect_mutants", "tested", "check.sh mutation step: `generate mutants`, `generate mutant I`, oracle_cpu.rs",
    s!"each of the {mutants.length} mutants of the operation list (shift +1/-1, direction flipped, operation deleted, adjacent operations swapped) fails the oracle tests; check.sh fails unless all are detected. Says nothing about mutations outside this list"),
  ("mutants_change_only_model_layer", "tested", "check.sh mutation step: `generate fingerprints` and `generate mutant-fingerprints I`",
    s!"for each of the {mutants.length} mutants, the model fingerprint differs from the model's and the contract and mapping fingerprints are equal to the model's. Fingerprints are SHA-256 of the canonical layer texts; equal fingerprints are read as equal texts (a SHA-256 collision is not ruled out)"),
  ("gpu_matches_lean", "tested", "run_gpu.mjs + compare_gpu.py (Google Chrome 153.0.8010.52, WebGPU: SwiftShader and AMD RDNA 2 via Vulkan)",
    "first 1024 outputs from seeds 1, 42, 0xdeadbeef are bit-identical to the Lean reference")
]

def jsonStr (s : String) : String := "\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"") ++ "\""

def manifest : String :=
  let cs := claims.map fun (n, st, ev, sc) =>
    "    {\"claim\": " ++ jsonStr n ++ ", \"status\": " ++ jsonStr st ++ ", \"evidence\": " ++
    jsonStr ev ++ ", \"scope\": " ++ jsonStr sc ++ "}"
  let fs := fingerprintsOf xorshift32 stepContract
  let ls := fs.map fun (n, h) =>
    "    " ++ jsonStr n ++ ": {\"sha256\": " ++ jsonStr h ++ ", \"source\": " ++
    jsonStr ((layerSources.lookup n).getD "") ++ "}"
  "{\n  \"model\": " ++ jsonStr s!"xorshift32 ({shiftsText xorshift32})" ++ ",\n  \"state\": \"u32\",\n" ++
  "  \"layers\": {\n" ++ ",\n".intercalate ls ++ "\n  },\n" ++
  "  \"claims\": [\n" ++ ",\n".intercalate cs ++ "\n  ]\n}"

def hex (x : BitVec 32) : String :=
  let s := (Nat.toDigits 16 x.toNat).asString
  "".pushn '0' (8 - s.length) ++ s

/-- Print the oracle: a header recording the seed and counts, then `input expected` lines. -/
def oracle (seed count : Nat) : IO UInt32 := do
  let random := randomInputs (UInt64.ofNat seed) count
  IO.println "# xorshift32 oracle: each line is `input expected` in hex, expected = IntegerPrng.step input"
  IO.println "# random inputs: upper 32 bits of splitmix64 outputs"
  IO.println s!"# seed {seed}"
  IO.println s!"# boundary {boundaryInputs.length}"
  IO.println s!"# random {count}"
  for x in boundaryInputs ++ random do
    let v := BitVec.ofNat 32 x
    IO.println s!"{hex v} {hex (step v)}"
  pure 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["rust"] => IO.println (← IO.ofExcept rust); pure 0
  | ["wesl"] => IO.println wesl; pure 0
  | ["rust-api"] => IO.println (← IO.ofExcept rustApi); pure 0
  | ["manifest"] => IO.println manifest; pure 0
  | ["rust-host"] => IO.println rustHost; pure 0
  | ["fingerprints"] => printFingerprints (fingerprintsOf xorshift32 stepContract)
  | ["layer", name] =>
    let some t := (layerTexts xorshift32 stepContract).lookup name
      | throw (IO.userError s!"no layer {name}")
    IO.print t; pure 0
  | ["reference", seed, n] =>
    let some s := seed.toNat? | throw (IO.userError s!"bad seed {seed}")
    let some k := n.toNat? | throw (IO.userError s!"bad count {n}")
    for v in sequence (BitVec.ofNat 32 s) k do IO.println (hex v)
    pure 0
  | ["oracle"] => oracle oracleDefaultSeed oracleDefaultCount
  | ["oracle", seed, n] =>
    let some s := seed.toNat? | throw (IO.userError s!"bad seed {seed}")
    let some k := n.toNat? | throw (IO.userError s!"bad count {n}")
    if s ≥ 2 ^ 64 then throw (IO.userError "seed must be below 2^64")
    oracle s k
  | ["mutants"] =>
    for (i, (desc, _)) in (List.range mutants.length).zip mutants do IO.println s!"{i}\t{desc}"
    pure 0
  | ["mutant", idx] =>
    let some i := idx.toNat? | throw (IO.userError s!"bad mutant index {idx}")
    let some src := mutantRustApi i | throw (IO.userError s!"no mutant {i}")
    IO.println src; pure 0
  | ["mutant-fingerprints", idx] =>
    let some i := idx.toNat? | throw (IO.userError s!"bad mutant index {idx}")
    let some fs := mutantFingerprints i | throw (IO.userError s!"no mutant {i}")
    printFingerprints fs
  | _ =>
    IO.eprintln ("usage: generate (rust | rust-api | rust-host | wesl | manifest | fingerprints" ++
      " | layer (model | contract | mapping) | reference SEED COUNT | oracle [SEED COUNT]" ++
      " | mutants | mutant INDEX | mutant-fingerprints INDEX)")
    pure 2
