import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import Evidentc.Ir.IndexedLower
import Evidentc.Ir.F32IndexedLower
import Evidentc.Ir.Rewrite
import Evidentc.Ir.IndexedRewrite
import Evidentc.Ir.F32Rewrite
import Evidentc.Ir.F32DivRecip

/-!
# A fuzz of the checked lowerings

Generates random programs of every kind of the IR (`Ir.Program`, `Ir.ArrayProgram` with its
array and in-place lowerings, `Ir.F32Program`, `Ir.IndexedProgram`, `Ir.F32IndexedProgram`),
keeps those that the checks accept, and writes the Rust and WGSL that the lowerings print, one
file per program and target, for `compile.py` to compile with rustc and validate with naga.

The generator is deterministic: a linear congruential generator from a seed given on the
command line. It mostly reads names in scope and assigns mutable variables, and sometimes
(on purpose) reads or assigns any name of a small pool: a parameter, a loop counter, a loaded
value, an `f32` name or an unbound name, often in a loop of count `0`, which the IR never runs.
Names are drawn from small pools, so repeated declarations, shadowing and unread values are
frequent too.

Usage: `fuzz OUT_DIR COUNT SEED` writes the files of `COUNT` rounds (one program of each kind
per round) to `OUT_DIR` and prints how many programs of each kind the checks accepted, and how
many accepted programs the rewrites changed (each written once more, rewritten):
`Ir.Program`s and `Ir.ArrayProgram`s (`Evidentc.Ir.Rewrite`), in-place programs,
`Ir.IndexedProgram`s and `Ir.F32IndexedProgram`s (`Evidentc.Ir.IndexedRewrite`), and
`Ir.F32Program`s (`Evidentc.Ir.F32Rewrite`), and in how many of the `f32` ones a division by a
power of two was replaced; then how many accepted `Ir.F32Program`s the division by a rounded
reciprocal (`Evidentc.Ir.F32DivRecip`) changed, and in how many of them the rounding changed (a
replaced reciprocal that is not exact).
Each round also writes, from a stream of its own, a program with a polynomial in one variable
(`genPoly`), and, where the rewrite keeps Horner's form, its rewrite, and counts how many were
accepted, how many were rewritten in Horner's form, and in how many Horner's form applies but
is not kept.
`fuzz --oracle OUT_DIR COUNT SEED` writes the same programs and, for the `u32` programs, the
vectors of the oracle (see below) to `OUT_DIR/oracle`.
`fuzz --teeth OUT_DIR` writes programs that the checks reject, printed without the check, which
rustc and naga must reject.
-/

open Evidentc Evidentc.Ir

abbrev G := StateM Nat

instance : Inhabited Expr := ⟨.lit 0⟩
instance : Inhabited FExpr := ⟨.lit 0 0⟩
instance : Inhabited CmpOp := ⟨.eq⟩

/-- The next 31 pseudo-random bits (a 64-bit linear congruential generator, high bits). -/
def next : G Nat := do
  let s' := ((← get) * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  set s'
  return s' / 2 ^ 33

def pick {α : Type} [Inhabited α] (xs : List α) : G α := do
  return xs[(← next) % xs.length]!

/-- True with probability `k` percent. -/
def chance (k : Nat) : G Bool := do return (← next) % 100 < k

/-- Every name that the generator uses, in scope or not. -/
def anyName : List String := ["a", "b", "c", "w", "x", "y", "t", "s", "i", "j", "_k", "v", "zz"]

/-- A name in scope (`inScope`, if any) or, sometimes, any name. -/
def nameFrom (inScope : List String) : G String := do
  if inScope.isEmpty || (← chance 4) then pick anyName else pick inScope

def lits : List Nat :=
  [0, 1, 2, 3, 5, 7, 31, 32, 255, 65535, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFE, 0xFFFFFFFF]

def genLit : G Expr := do
  let v ← if ← chance 70 then pick lits else next
  return .lit (BitVec.ofNat 32 v)

def leafE (vars : List String) : G Expr := do
  if ← chance 60 then return .var (← nameFrom vars) else genLit

/-- A `u32` expression of depth at most `d` over the variables `vars`. -/
partial def genExpr (vars : List String) : Nat → G Expr
  | 0 => leafE vars
  | d + 1 => do
    let k := (← next) % 19
    let a ← genExpr vars d
    let b ← genExpr vars d
    let c ← genExpr vars d
    let e ← genExpr vars d
    let r ← next
    let l ← pick lits
    let op ← pick [CmpOp.eq, .lt]
    let divisor : Expr := match r % 3 with
      | 0 => .lit (BitVec.ofNat 32 (l + 1))
      | 1 => .select .eq b (.lit 0) (.lit 1) b
      | _ => .select .lt b c (.lit 3) (.lit 0xFFFFFFFF)
    -- Amounts of a shift by an expression: some that `Expr.below32` admits (a mask, a
    -- remainder, a literal below 32), and some that it rejects (a mask or a remainder that lets
    -- 32 or more through, the literal 32, an unbounded expression).
    let amount : Expr := match r / 3 % 5 with
      | 0 => .and b (.lit (BitVec.ofNat 32 (r % 32)))
      | 1 => .rem b (.lit (BitVec.ofNat 32 (l % 33)))
      | 2 => .lit (BitVec.ofNat 32 (r % 33))
      | 3 => .select .lt b c (.lit (BitVec.ofNat 32 (r % 32))) (.and c (.lit (BitVec.ofNat 32 l)))
      | _ => b
    return match k with
    | 0 | 1 => a
    | 2 => .xor a b
    | 3 => .shl a (r % 32)
    | 4 => .shr a (r % 32)
    | 5 => .add a b
    | 6 => .mul a b
    | 7 => .rotl a (r % 31 + 1)
    | 8 => .rem a divisor
    | 9 => .and a b
    | 10 => .or a b
    | 11 => .not a
    | 12 => .div a divisor
    | 13 => .shlBy a amount
    | 14 => .shrBy a amount
    | 15 => .sub a b
    | _ => .select op a b c e

def declPool : List String := ["x", "y", "t", "a", "s"]
def ctrPool : List String := ["i", "j", "_k", "x"]

/-- An assignment target: a mutable variable in scope (`muts`) or, sometimes, any name. -/
def target (muts : List String) : G String := do
  if muts.isEmpty || (← chance 10) then pick anyName else pick muts

/-- `n` statements with loops nested at most `d` deep, over the variables `vars`, of which
`muts` are mutable. -/
partial def genStmts (vars muts : List String) : Nat → Nat → G (List Stmt)
  | 0, _ => return []
  | n + 1, d => do
    let k := (← next) % 6
    let s ← match d, decide (k ≥ 5) with
      | d' + 1, true => do
        let i ← pick ctrPool
        let count := (← next) % 4
        let body ← genStmts (i :: vars) (muts.filter (· != i)) ((← next) % 3 + 1) d'
        pure (Stmt.loop i count body)
      | _, _ =>
        if k ≥ 2 then do pure (Stmt.assign (← target muts) (← genExpr vars 2))
        else do pure (Stmt.decl (← pick declPool) (← genExpr vars 2))
    let (vars', muts') := match s with
      | .decl m _ => (m :: vars, m :: muts)
      | _ => (vars, muts)
    return s :: (← genStmts vars' muts' n d)

/-- The names that the statements declare at the top level of their block. -/
def topDecls (ss : List Stmt) : List String := ss.filterMap fun | .decl n _ => some n | _ => none

def xorAll : List String → Expr
  | [] => .lit 0
  | [v] => .var v
  | v :: vs => .xor (.var v) (xorAll vs)

/-- A result: often the xor of every variable in scope, so that most declarations are read. -/
def genResult (vars : List String) : G Expr := do
  if ← chance 50 then return xorAll vars.eraseDups else genExpr vars 3

def genProgram : G Program := do
  let ps := ["a", "b", "c"].take ((← next) % 3 + 1)
  let body ← genStmts ps [] ((← next) % 5 + 1) 2
  let r ← genResult (ps ++ topDecls body)
  return ⟨ps, body, .xor r (xorAll ps)⟩

def genArray : G ArrayProgram := do
  let ps := ["a", "b", "c"].take ((← next) % 3 + 1)
  let body ← genStmts ps [] ((← next) % 5 + 1) 2
  let vs := ps ++ topDecls body
  let mut rs := []
  for _ in [0:(← next) % 3 + 1] do
    rs := rs ++ [← genResult vs]
  return ⟨ps, body, rs⟩

/-- Divisors for `/`: powers of two that `Evidentc.Ir.F32Rewrite` rewrites as multiplications by
their reciprocals (`2`, `4`, `8`, `16`, `1024`, `1`, `0.5`, `0.25`, `0.125`, `0.0625`, and the
extremes `2^28` and `2^-28`), and five that it does not (`2^29`, whose reciprocal literal has 21
digits, `3`, `1000`, `0.1` and `7`), which `Evidentc.Ir.F32DivRecip` rewrites as multiplications
by their rounded reciprocals (as it does the powers of two, with exact reciprocals). Seventeen
literals, so that each of the 17 values of the power drawn for `pow` picks one. -/
def divisorLits : List (Nat × Nat) :=
  [(2, 0), (4, 0), (8, 0), (16, 0), (1024, 0), (1, 0), (5, 1), (25, 2), (125, 3), (625, 4),
    (2 ^ 28, 0), (5 ^ 28, 28), (2 ^ 29, 0), (3, 0), (1000, 0), (1, 1), (7, 0)]

/-- An `f32` expression of depth at most `d`, over the `u32` variables `us` and the `f32`
variables `fs`. Half of the divisions (by the parity of the shift drawn for a word) are by a
literal of `divisorLits`, so that the division by a power of two of `Evidentc.Ir.F32Rewrite`
applies; the literal is chosen from the power drawn for `pow`, so no draw is added. -/
partial def genFExpr (us fs : List String) : Nat → G FExpr
  | d => do
    let j := (← next) % 4
    let m := (← next) % 100000
    let ex := (← next) % 6
    let ue ← genExpr us 1
    let fv ← nameFrom fs
    let leaf : FExpr := if j == 0 then .lit m ex else if j == 1 || fs.isEmpty then .ofU32 ue else .var fv
    match d with
    | 0 => return leaf
    | d' + 1 => do
      let a ← genFExpr us fs d'
      let b ← genFExpr us fs d'
      let pn := (← next) % 17
      let sk := (← next) % 33
      let w : FWord := if sk == 0 then .ofF32 fv else .shl (.ofF32 fv) sk
      return match (← next) % 10 with
      | 0 | 1 => leaf
      | 2 => .add a b
      | 3 => .sub a b
      | 4 => .mul a b
      | 5 =>
        if sk % 2 == 0 then
          let (m, e) := divisorLits[pn % divisorLits.length]!
          .div a (.lit m e)
        else .div a b
      | 6 => .sqrt a
      | 7 => .trunc a
      | 8 => if fs.isEmpty then leaf else .ofBits w
      | _ => if fs.isEmpty then leaf else .pow fv pn

def genF32 : G F32Program := do
  let ps : List (String × Ty) := [("a", .u32), ("w", .f32), ("b", .u32)].take ((← next) % 3 + 1)
  let us := (ps.filter (·.2 == .u32)).map (·.1)
  let fs := (ps.filter (·.2 == .f32)).map (·.1)
  let body ← genStmts us [] ((← next) % 4) 2
  let us' := us ++ topDecls body
  let mut fv := fs
  let mut decls := []
  for _ in [0:(← next) % 3] do
    let n ← pick ["f", "g", "x", "w", "h"]
    decls := decls ++ [(n, ← genFExpr us' fv 2)]
    fv := fv ++ [n]
  let r ← genFExpr us' fv 2
  let r := fs.foldl (fun acc f => FExpr.add acc (.var f)) r
  let r := if us.isEmpty then r else .add r (.ofU32 (xorAll us))
  return ⟨ps, body, decls, r⟩

/-- An index into an array of `len` words: a constant, a counter, a counter plus `1` (which
repeats within a run, for the shared subexpressions of `Evidentc.Ir.IndexedRewrite`), a
remainder, or a clamp, sometimes of a comparison of literals (which constant folding folds). -/
def genIdx (len : Nat) (ctrs vars : List String) : G Expr := do
  let k := (← next) % 7
  let r ← next
  let cv ← nameFrom ctrs
  let a ← genExpr vars 1
  let b ← genExpr vars 1
  return match k with
  | 0 => .lit (BitVec.ofNat 32 (r % len))
  | 1 => if ctrs.isEmpty then .lit 0 else .var cv
  | 2 => .rem a (.lit (BitVec.ofNat 32 len))
  | 3 | 4 => if ctrs.isEmpty then .lit 0 else .add (.var cv) (.lit 1)
  | 5 => .select .lt (.xor (.lit (BitVec.ofNat 32 (r % 7))) (.lit 3)) b (.lit 0)
    (.lit (BitVec.ofNat 32 (len - 1)))
  | _ => .select .lt a b (.lit 0) (.lit (BitVec.ofNat 32 (len - 1)))

partial def genIStmts (len : Nat) (ctrs vars muts : List String) : Nat → Nat → G (List IStmt)
  | 0, _ => return []
  | n + 1, d => do
    let k := (← next) % 7
    let s ← match d, k with
      | d' + 1, 6 => do
        let i ← pick ctrPool
        let count := (← next) % (len + 1)
        let body ← genIStmts len (i :: ctrs) (i :: vars) (muts.filter (· != i)) ((← next) % 3 + 1) d'
        pure (IStmt.loop i count body)
      | _, 0 => do pure (IStmt.load (← pick declPool) (← genIdx len ctrs vars))
      | _, 3 => do pure (IStmt.stmt (.decl (← pick declPool) (← genExpr vars 2)))
      | _, 4 | _, 5 => do pure (IStmt.stmt (.assign (← target muts) (← genExpr vars 2)))
      | _, _ => do pure (IStmt.store (← genIdx len ctrs vars) (← genExpr vars 2))
    let (vars', muts') := match s with
      | .stmt (.decl m _) => (m :: vars, m :: muts)
      | .load m _ => (m :: vars, muts.filter (· != m))
      | _ => (vars, muts)
    return s :: (← genIStmts len ctrs vars' muts' n d)

/-- `n` loads and stores at the indices `i + d`, `d` below `3`, ending with a store of the xor
of the loaded values: a run in which indices repeat, for the shared subexpressions of
`Evidentc.Ir.IndexedRewrite` (whose bounds the check then records for the rest of the run). -/
def genRun (loaded : List String) : Nat → G (List IStmt)
  | 0 => do return [.store (.add (.var "i") (.lit (BitVec.ofNat 32 ((← next) % 3)))) (xorAll loaded)]
  | n + 1 => do
    let idx : Expr := .add (.var "i") (.lit (BitVec.ofNat 32 ((← next) % 3)))
    if ← chance 50 then
      let m ← pick declPool
      return .load m idx :: (← genRun (m :: loaded) n)
    else
      return .store idx (← genExpr loaded 1) :: (← genRun loaded n)

/-- An indexed program of statements from `genIStmts`. -/
def genIndexed : G IndexedProgram := do
  let len := (← next) % 4 + 1
  let body ← genIStmts len [] [] [] ((← next) % 5 + 1) 2
  return ⟨len, body⟩

/-- An indexed program that is one loop whose body is a run of `genRun`. Generated in every
round besides `genIndexed`, and counted apart, so that it does not thin the other stream. -/
def genRunIndexed : G IndexedProgram := do
  let len := (← next) % 4 + 1
  let count := (← next) % len
  return ⟨len, [.loop "i" count (← genRun [] ((← next) % 4 + 1))]⟩

partial def genFIStmts (len : Nat) (ctrs fs : List String) : Nat → Nat → G (List FIStmt)
  | 0, _ => return []
  | n + 1, d => do
    let k := (← next) % 5
    let arr := (← next) % 2
    let s ← match d, k with
      | d' + 1, 4 => do
        let i ← pick ctrPool
        let count := (← next) % (len + 1)
        pure (FIStmt.loop i count (← genFIStmts len (i :: ctrs) fs ((← next) % 3 + 1) d'))
      | _, 0 | _, 1 => do pure (FIStmt.load (← pick ["x", "y", "v", "a"]) arr (← genIdx len ctrs ctrs))
      | _, _ => do pure (FIStmt.store arr (← genIdx len ctrs ctrs) (← genFExpr ctrs fs 2))
    let fs' := match s with | .load m _ _ => m :: fs | _ => fs
    return s :: (← genFIStmts len ctrs fs' n d)

/-- An `f32` indexed program over a read-only `src` and a writable `dst`; the last two
statements read `src` and write `dst`, so that both parameters are read. Half the time, the
index `0` of the last load is written as a `select` of literals, which constant folding folds
(`Evidentc.Ir.IndexedRewrite`), and, independently, half the time the last stored value is the
loaded value divided by a literal of `divisorLits` (the division by a power of two of
`Evidentc.Ir.F32Rewrite`). -/
def genF32Indexed : G F32IndexedProgram := do
  let len := (← next) % 4 + 1
  let body ← genFIStmts len [] [] ((← next) % 5 + 1) 2
  let zero : Expr :=
    if ← chance 50 then .select .lt (.xor (.lit 1) (.lit 3)) (.lit 1) (.lit 0) (.lit 0) else .lit 0
  let dv ← next
  let (m, e) := divisorLits[dv / 2 % divisorLits.length]!
  let last : FExpr := if dv % 2 == 0 then .div (.var "zz") (.lit m e) else .var "zz"
  return ⟨len, [("src", false), ("dst", true)],
    body ++ [.load "zz" 0 zero, .store 1 (.lit 0) last]⟩

/-- A term `c·aᵏ` of a polynomial in `a`, written as the product `a * a * ... * c` (the
literal last, or left out when it is `1`), with `k` from 1 to 4. -/
def genPolyTerm : G Expr := do
  let k := (← next) % 4 + 1
  let c := BitVec.ofNat 32 (← pick lits)
  let pow := (List.range (k - 1)).foldl (fun e _ => Expr.mul e (.var "a")) (.var "a")
  return if c == 1 then pow else .mul pow (.lit c)

/-- An `Ir.ArrayProgram` over `a` and `b` with a polynomial in `a` written as a sum of two to
four terms (`genPolyTerm`) and sometimes a constant, which Horner's form of
`Evidentc.Ir.Horner` rewrites: in a result, in a declaration, or in an assignment in a loop
body; sometimes with a second result `a * a`, which sharing would compute once with the powers
of the polynomial, so that Horner's form is not always kept. -/
def genPoly : G ArrayProgram := do
  let n := (← next) % 3 + 2
  let mut e ← genPolyTerm
  for _ in [0:n - 1] do
    e := .add e (← genPolyTerm)
  if ← chance 50 then e := .add e (← genLit)
  let extra : List Expr := if ← chance 30 then [.mul (.var "a") (.var "a")] else []
  let b : Expr := .var "b"
  let count := (← next) % 3
  return match (← next) % 3 with
    | 0 => ⟨["a", "b"], [.decl "y" e], .xor (.var "y") b :: extra⟩
    | 1 => ⟨["a", "b"], [.decl "s" (.lit 0), .loop "i" count [.assign "s" (.xor (.var "s") e)]],
        .xor (.var "s") b :: extra⟩
    | _ => ⟨["a", "b"], [], .xor e b :: extra⟩

/-- The expressions of the statements, loop bodies included. -/
partial def stmtExprs : List Stmt → List Expr
  | [] => []
  | .decl _ e :: ss | .assign _ e :: ss => e :: stmtExprs ss
  | .loop _ _ body :: ss => stmtExprs body ++ stmtExprs ss

/-- Which of `/`, `<<` by an expression, `>>` by an expression and `-` occur in the
expressions. -/
def opsUsed (es : List Expr) : Bool × Bool × Bool × Bool :=
  let subs := es.flatMap Expr.subterms
  (subs.any (fun | .div .. => true | _ => false), subs.any (fun | .shlBy .. => true | _ => false),
    subs.any (fun | .shrBy .. => true | _ => false), subs.any (fun | .sub .. => true | _ => false))

/-- Count an accepted program whose expressions `es` use `/`, `<<` or `>>` by an expression, or
`-`, in the counters 18, 19, 20 and 24. -/
def countOps (counts : Array Nat) (es : List Expr) : Array Nat :=
  let (d, l, r, s) := opsUsed es
  let c := if d then counts.modify 18 (· + 1) else counts
  let c := if l then c.modify 19 (· + 1) else c
  let c := if r then c.modify 20 (· + 1) else c
  if s then c.modify 24 (· + 1) else c

/-- Arguments on which a program in Horner's form is compared with the program as written (a
test on samples; the proof is `Ir.ArrayProgram.rewrite_eval`). -/
def hornerArgs : List (List (BitVec 32)) :=
  [[0, 0], [1, 2], [2, 0xFFFFFFFF], [0x12345, 7], [0xFFFFFFFF, 1], [0x80000000, 3]]

/-- Write `text` to `dir/name.ext`. -/
def emit (dir name ext text : String) : IO Unit :=
  IO.FS.writeFile s!"{dir}/{name}.{ext}" (text ++ "\n")

/-! ## The oracle (`fuzz --oracle`)

For every `u32` program in scope (`prog_*`, `arr_*`, `inpl_*`, `hp_*` and their rewrites), the
words that `Ir.Program.eval` or `Ir.ArrayProgram.eval` of the program *as generated* (before any
rewrite and any printing) returns on a list of argument tuples, written in decimal by `Nat`
printing (not by `litTemplate` or `Expr.print`) to `oracle/NAME.vec`, the arguments in the order
of the IR's parameter list. A rewrite gets the vectors of the program it rewrites.
`oracle/manifest.tsv` lists every program in scope with its status (`run`, `checker-refusal`,
`evaluator-refusal`) and the constructs it executes, for `compile.py run`. -/

/-- Words at the edges of `u32`. -/
def boundary : List Nat := [0, 1, 31, 32, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF]

/-- A random word: often one of `lits`, else 32 random bits. -/
def genWord : G Nat := do
  if ← chance 30 then pick lits else return (← next) * 2 + (← next) % 2

/-- The random tuples of one round (`n` tuples of three words for each of four programs). -/
def genTuples (n : Nat) : G (List (List (List Nat))) :=
  (List.range 4).mapM fun _ => (List.range n).mapM fun _ => (List.range 3).mapM fun _ => genWord

/-- The argument tuples of a program with `n` parameters, each tagged: `b`, the boundary tuples
(the rotations of `boundary`, so that every position takes every boundary word, `0` included,
and the positions differ); `e`, a boundary word in every position (kept, but not counted as
boundary tuples); `r`, the random tuples. A tuple already listed is left out. -/
def oracleArgs (n : Nat) (random : List (List Nat)) : List (String × List Nat) :=
  let rot := (List.range boundary.length).map fun r =>
    ("b", (List.range n).map fun j => boundary[(r + j) % boundary.length]!)
  let eq := boundary.map fun v => ("e", List.replicate n v)
  let rnd := random.map fun t => ("r", t.take n)
  (rot ++ eq ++ rnd).foldl (fun acc (t, a) => if acc.any (·.2 == a) then acc else acc ++ [(t, a)]) []

/-- The text of a vectors file: a header `SHAPE PARAMS RESULTS`, then one line per tuple,
`TAG ARGS : WORDS`, or `none` if `eval` returns nothing on a tuple (an evaluator refusal). -/
def vectorsText (shape : String) (n m : Nat) (args : List (String × List Nat))
    (f : List (BitVec 32) → Option (List (BitVec 32))) : Option String := do
  let lines ← args.mapM fun (t, a) => do
    let r ← f (a.map (BitVec.ofNat 32))
    pure s!"{t} {" ".intercalate (a.map toString)} : {" ".intercalate (r.map (toString ·.toNat))}"
  pure (s!"{shape} {n} {m}\n" ++ "\n".intercalate lines ++ "\n")

/-- The expressions that run: those of the statements, except in loops of count `0`. -/
partial def liveExprs : List Stmt → List Expr
  | [] => []
  | .decl _ e :: ss | .assign _ e :: ss => e :: liveExprs ss
  | .loop _ n body :: ss => (if n ≥ 1 then liveExprs body else []) ++ liveExprs ss

/-- The constructs that a program runs (`liveExprs`), for the minimum counts of the oracle. -/
def constructs (body : List Stmt) (results : List Expr) : List String :=
  let subs := (results ++ liveExprs body).flatMap Expr.subterms
  let has (f : Expr → Bool) := subs.any f
  let tags : List (String × Bool) := [
    ("div", has fun | .div .. => true | _ => false),
    ("shl", has fun | .shl .. | .shlBy .. => true | _ => false),
    ("shlBy", has fun | .shlBy .. => true | _ => false),
    ("shr", has fun | .shr .. | .shrBy .. => true | _ => false),
    ("shrBy", has fun | .shrBy .. => true | _ => false),
    ("sub", has fun | .sub .. => true | _ => false),
    ("rotl", has fun | .rotl .. => true | _ => false),
    ("select", has fun | .select .. => true | _ => false),
    ("loop1", body.any fun | .loop _ n _ => n ≥ 1 | _ => false)]
  tags.filterMap fun (t, b) => if b then some t else none

/-- Record a program in scope of the oracle: its vectors, or an evaluator refusal (`none`). -/
def oracleRecord (h : IO.FS.Handle) (out name : String) (cons : List String) :
    Option String → IO Unit
  | some v => do
    IO.FS.writeFile s!"{out}/oracle/{name}.vec" v
    h.putStrLn s!"{name}\trun\t{",".intercalate cons}"
  | none => h.putStrLn s!"{name}\tevaluator-refusal\t{",".intercalate cons}"

/-- Record a program that the check refuses. -/
def oracleRefused (oracle : Option IO.FS.Handle) (name : String) : IO Unit := do
  if let some h := oracle then h.putStrLn s!"{name}\tchecker-refusal\t"

/-- The vectors of an `Ir.Program`. -/
def programVectors (p : Program) (random : List (List Nat)) : Option String :=
  vectorsText "scalar" p.params.length 1 (oracleArgs p.params.length random)
    fun a => (p.eval a).map ([·])

/-- The vectors of an `Ir.ArrayProgram`, as an array (`array`) or in place (`inplace`). -/
def arrayVectors (shape : String) (q : ArrayProgram) (random : List (List Nat)) : Option String :=
  vectorsText shape q.params.length q.results.length (oracleArgs q.params.length random) q.eval

/-- One round: one program of each kind; write those that the checks accept, and count them.
For an accepted `Ir.Program` or `Ir.ArrayProgram` that the rewrites of `Evidentc.Ir.Rewrite`
change, also write the lowering of the rewritten program (`rw_prog_*`, `rw_arr_*`), and count
it; the rewritten program must be checked (`Ir.Program.rewrite_checked`,
`Ir.ArrayProgram.rewrite_checked`). The same for the rewrites of `Evidentc.Ir.IndexedRewrite`
of an accepted in-place program (`rw_inpl_*`, which must pass `inPlaceChecked`), indexed
program (`rw_idx_*`, and `rw_ridx_*` for the runs of `genRunIndexed`, which must pass
`stateChecked`; it is changed when the record of the rewrite is not empty) and `f32` indexed program
(`rw_fidx_*`, rewritten by `F32IndexedProgram.rewriteDivPow2`, the folding of the indices and
the division by a power of two, which must be checked), and of an accepted `Ir.F32Program` that
`F32Program.rewriteDivPow2` of `Evidentc.Ir.F32Rewrite` (the division by a power of two, then
powers as product trees and shared subexpressions) changes (`rw_f32_*`, which must be checked),
and, separately, that `F32Program.rewriteDivRecip` of `Evidentc.Ir.F32DivRecip` (the division by
a literal as a multiplication by its rounded reciprocal, which changes the rounding, then the
same exact rewrites) changes (`rr_f32_*`, which must be checked). The programs in which a
division was replaced are counted too, and for `rewriteDivRecip` those in which a replaced
reciprocal is not exact.
With `oracle` (`fuzz --oracle`), the `u32` programs in scope are also recorded for the oracle
(`oracleRecord`, `oracleRefused`); the tuples come from a stream of their own, seeded from the
state as `genPoly`'s is, so the programs are those of the same seed without the oracle. -/
def round (out : String) (k : Nat) (counts : Array Nat) (oracle : Option IO.FS.Handle := none) :
    G (IO (Array Nat)) := do
  let p ← genProgram
  let q ← genArray
  let f ← genF32
  let ip ← genIndexed
  let fp ← genF32Indexed
  let rp ← genRunIndexed
  -- The polynomial programs come from a stream of their own, seeded from the state, so that
  -- the programs of the other kinds are those of the same seed without them.
  let hp := genPoly.run' ((← get) ^^^ 0x5DEECE66D)
  let s ← get
  let rnd := if oracle.isSome then (genTuples 8).run' (s ^^^ 0x2545F4914F6CDD1D) else []
  let (rp0, rq, rh) := (rnd.getD 0 [], rnd.getD 1 [], rnd.getD 2 [])
  return do
    let mut counts := counts
    if p.checked then
      counts := counts.modify 0 (· + 1)
      counts := countOps counts (p.result :: stmtExprs p.body)
      emit out s!"prog_{k}" "rs" (p.toRust s!"prog_{k}").print
      emit out s!"prog_{k}" "wgsl" (p.toWgsl s!"prog_{k}").print
      let pv := if oracle.isSome then programVectors p rp0 else none
      if let some h := oracle then oracleRecord h out s!"prog_{k}" (constructs p.body [p.result]) pv
      let r := p.rewrite.1
      if r != p then
        unless r.checked do throw (IO.userError s!"the rewrite of prog_{k} is not checked")
        counts := counts.modify 6 (· + 1)
        emit out s!"rw_prog_{k}" "rs" (r.toRust s!"rw_prog_{k}").print
        emit out s!"rw_prog_{k}" "wgsl" (r.toWgsl s!"rw_prog_{k}").print
        if let some h := oracle then
          oracleRecord h out s!"rw_prog_{k}" (constructs r.body [r.result]) pv
    else oracleRefused oracle s!"prog_{k}"
    if q.checked then
      counts := counts.modify 1 (· + 1)
      counts := countOps counts (q.results ++ stmtExprs q.body)
      emit out s!"arr_{k}" "rs" (q.toRust s!"arr_{k}").print
      emit out s!"arr_{k}" "wgsl" (q.toWgsl s!"arr_{k}").print
      let qv := if oracle.isSome then arrayVectors "array" q rq else none
      if let some h := oracle then oracleRecord h out s!"arr_{k}" (constructs q.body q.results) qv
      let r := q.rewrite.1
      if r != q then
        unless r.checked do throw (IO.userError s!"the rewrite of arr_{k} is not checked")
        counts := counts.modify 7 (· + 1)
        emit out s!"rw_arr_{k}" "rs" (r.toRust s!"rw_arr_{k}").print
        emit out s!"rw_arr_{k}" "wgsl" (r.toWgsl s!"rw_arr_{k}").print
        if let some h := oracle then
          oracleRecord h out s!"rw_arr_{k}" (constructs r.body r.results) qv
    else oracleRefused oracle s!"arr_{k}"
    if q.inPlaceChecked "state" then
      counts := counts.modify 2 (· + 1)
      emit out s!"inpl_{k}" "rs" (q.toRustInPlace s!"inpl_{k}" "state").print
      emit out s!"inpl_{k}" "wgsl" (q.toWgslInPlace s!"inpl_{k}" "state").print
      let iv := if oracle.isSome then arrayVectors "inplace" q rq else none
      if let some h := oracle then oracleRecord h out s!"inpl_{k}" (constructs q.body q.results) iv
      let r := (q.rewriteInPlace "state").1
      if r != q then
        unless r.inPlaceChecked "state" do
          throw (IO.userError s!"the in-place rewrite of inpl_{k} does not pass inPlaceChecked")
        counts := counts.modify 8 (· + 1)
        emit out s!"rw_inpl_{k}" "rs" (r.toRustInPlace s!"rw_inpl_{k}" "state").print
        emit out s!"rw_inpl_{k}" "wgsl" (r.toWgslInPlace s!"rw_inpl_{k}" "state").print
        if let some h := oracle then
          oracleRecord h out s!"rw_inpl_{k}" (constructs r.body r.results) iv
    else oracleRefused oracle s!"inpl_{k}"
    if f.checked then
      counts := counts.modify 3 (· + 1)
      emit out s!"f32_{k}" "rs" (f.toRust s!"f32_{k}").print
      emit out s!"f32_{k}" "wgsl" (f.toWgsl s!"f32_{k}").print
      let (r, log, divs) := f.rewriteDivPow2
      if log != {} || divs != 0 then
        unless r.checked do throw (IO.userError s!"the rewrite of f32_{k} is not checked")
        counts := counts.modify 13 (· + 1)
        if divs != 0 then counts := counts.modify 14 (· + 1)
        emit out s!"rw_f32_{k}" "rs" (r.toRust s!"rw_f32_{k}").print
        emit out s!"rw_f32_{k}" "wgsl" (r.toWgsl s!"rw_f32_{k}").print
      let (r, log, sites) := f.rewriteDivRecip
      if log != {} || sites != [] then
        unless r.checked do throw (IO.userError s!"the reciprocal rewrite of f32_{k} is not checked")
        counts := counts.modify 16 (· + 1)
        if sites.any (!·.exact) then counts := counts.modify 17 (· + 1)
        emit out s!"rr_f32_{k}" "rs" (r.toRust s!"rr_f32_{k}").print
        emit out s!"rr_f32_{k}" "wgsl" (r.toWgsl s!"rr_f32_{k}").print
    if ip.stateChecked "state" then
      counts := counts.modify 4 (· + 1)
      emit out s!"idx_{k}" "rs" (ip.toRust s!"idx_{k}" "state").print
      emit out s!"idx_{k}" "wgsl" (ip.toWgsl s!"idx_{k}" "state").print
      let (r, log) := ip.rewrite "state"
      if log != {} then
        unless r.stateChecked "state" do
          throw (IO.userError s!"the rewrite of idx_{k} does not pass stateChecked")
        counts := counts.modify 9 (· + 1)
        emit out s!"rw_idx_{k}" "rs" (r.toRust s!"rw_idx_{k}" "state").print
        emit out s!"rw_idx_{k}" "wgsl" (r.toWgsl s!"rw_idx_{k}" "state").print
    if rp.stateChecked "state" then
      counts := counts.modify 11 (· + 1)
      emit out s!"ridx_{k}" "rs" (rp.toRust s!"ridx_{k}" "state").print
      emit out s!"ridx_{k}" "wgsl" (rp.toWgsl s!"ridx_{k}" "state").print
      let (r, log) := rp.rewrite "state"
      if log != {} then
        unless r.stateChecked "state" do
          throw (IO.userError s!"the rewrite of ridx_{k} does not pass stateChecked")
        counts := counts.modify 12 (· + 1)
        emit out s!"rw_ridx_{k}" "rs" (r.toRust s!"rw_ridx_{k}" "state").print
        emit out s!"rw_ridx_{k}" "wgsl" (r.toWgsl s!"rw_ridx_{k}" "state").print
    if hp.checked then
      counts := counts.modify 21 (· + 1)
      emit out s!"hp_{k}" "rs" (hp.toRust s!"hp_{k}").print
      emit out s!"hp_{k}" "wgsl" (hp.toWgsl s!"hp_{k}").print
      let hv := if oracle.isSome then arrayVectors "array" hp rh else none
      if let some h := oracle then oracleRecord h out s!"hp_{k}" (constructs hp.body hp.results) hv
      let (r, log) := hp.rewrite
      -- Horner's form applies, but the program shared without it is not more costly.
      if log.horner == 0 && hp.foldConstants.hornerCount != 0 then counts := counts.modify 23 (· + 1)
      if log.horner != 0 then
        unless r.checked do throw (IO.userError s!"the rewrite of hp_{k} is not checked")
        unless hornerArgs.all (fun args => r.eval args == hp.eval args) do
          throw (IO.userError s!"the rewrite of hp_{k} returns another value")
        unless r.cheaper hp do
          throw (IO.userError s!"the rewrite of hp_{k} is not below it in the static cost measure")
        counts := counts.modify 22 (· + 1)
        emit out s!"rw_hp_{k}" "rs" (r.toRust s!"rw_hp_{k}").print
        emit out s!"rw_hp_{k}" "wgsl" (r.toWgsl s!"rw_hp_{k}").print
        if let some h := oracle then
          oracleRecord h out s!"rw_hp_{k}" (constructs r.body r.results) hv
    else oracleRefused oracle s!"hp_{k}"
    if fp.checked then
      counts := counts.modify 5 (· + 1)
      emit out s!"fidx_{k}" "rs" (fp.toRust s!"fidx_{k}").print
      emit out s!"fidx_{k}" "wgsl" (fp.toWgsl s!"fidx_{k}").print
      let (r, log, divs) := fp.rewriteDivPow2
      if log != {} || divs != 0 then
        unless r.checked do throw (IO.userError s!"the rewrite of fidx_{k} is not checked")
        counts := counts.modify 10 (· + 1)
        if divs != 0 then counts := counts.modify 15 (· + 1)
        emit out s!"rw_fidx_{k}" "rs" (r.toRust s!"rw_fidx_{k}").print
        emit out s!"rw_fidx_{k}" "wgsl" (r.toWgsl s!"rw_fidx_{k}").print
    return counts

/-- Programs that the checks reject for scope alone, each with a statement in a loop of count
`0`: printed without the check, rustc must reject every one, and naga every WGSL file. The
assignment to a loop counter has no WGSL file: the printed WGSL counter is a `var`, so naga
accepts the assignment (and the loop would then run differently from the IR's). -/
def teeth (out : String) : IO Unit := do
  let ps : List (String × Program) := [
    ("teeth_assign_param", ⟨["a"], [.decl "s" (.var "a"),
      .loop "_k" 0 [.assign "a" (.xor (.var "a") (.lit 1))]], .xor (.var "s") (.var "a")⟩),
    ("teeth_read_unbound", ⟨["a"], [.decl "s" (.var "a"), .loop "_k" 0 [.assign "s" (.var "zz")]],
      .var "s"⟩),
    ("teeth_assign_counter", ⟨["a"], [.decl "s" (.var "a"),
      .loop "i" 0 [.assign "i" (.xor (.var "i") (.var "s"))]], .var "s"⟩)]
  for (n, p) in ps do
    if p.checked then throw (IO.userError s!"{n} is checked")
    emit out n "rs" (p.toRust n).print
    if n != "teeth_assign_counter" then emit out n "wgsl" (p.toWgsl n).print
  let ip : IndexedProgram := ⟨2, [.load "x" (.lit 0), .loop "_k" 0 [.stmt (.assign "x" (.lit 1))],
    .store (.lit 1) (.var "x")]⟩
  if ip.stateChecked "state" then throw (IO.userError "teeth_assign_load is checked")
  emit out "teeth_assign_load" "rs" (ip.toRust "teeth_assign_load" "state").print
  emit out "teeth_assign_load" "wgsl" (ip.toWgsl "teeth_assign_load" "state").print
  let fp : F32IndexedProgram := ⟨2, [("dst", true)], [.loop "_k" 0 [.store 0 (.lit 0) (.var "zz")]]⟩
  if fp.checked then throw (IO.userError "teeth_f32_unbound is checked")
  emit out "teeth_f32_unbound" "rs" (fp.toRust "teeth_f32_unbound").print
  emit out "teeth_f32_unbound" "wgsl" (fp.toWgsl "teeth_f32_unbound").print

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--teeth", out] => teeth out; return 0
  | [out, count, seed] | ["--oracle", out, count, seed] =>
    let (some count, some seed) := (count.toNat?, seed.toNat?)
      | IO.eprintln "COUNT and SEED must be natural numbers"; return 2
    let oracle ← if args.head? == some "--oracle" then do
        IO.FS.createDirAll s!"{out}/oracle"
        pure (some (← IO.FS.Handle.mk s!"{out}/oracle/manifest.tsv" .write))
      else pure none
    let mut state := seed
    let mut counts : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    for k in [0:count] do
      let (act, s) := (round out k counts oracle).run state
      counts ← act
      state := s
    if let some h := oracle then h.flush
    IO.println s!"accepted: program {counts[0]!}, array {counts[1]!}, in place {counts[2]!}, \
      f32 {counts[3]!}, indexed {counts[4]!}, f32 indexed {counts[5]!}, \
      indexed runs {counts[11]!}"
    IO.println s!"rewritten: program {counts[6]!}, array {counts[7]!}, in place {counts[8]!}, \
      indexed {counts[9]!}, f32 indexed {counts[10]!}, indexed runs {counts[12]!}, f32 {counts[13]!}"
    IO.println s!"divided by a power of two: f32 {counts[14]!}, f32 indexed {counts[15]!}"
    IO.println s!"divided by a rounded reciprocal: f32 {counts[16]!}, rounding changed {counts[17]!}"
    IO.println s!"accepted u32 programs and arrays with: / {counts[18]!}, << by an expression \
      {counts[19]!}, >> by an expression {counts[20]!}, - {counts[24]!}"
    IO.println s!"polynomials: accepted {counts[21]!}, in Horner's form {counts[22]!}, \
      Horner's form not kept {counts[23]!}"
    return 0
  | _ => IO.eprintln "usage: fuzz [--oracle] OUT_DIR COUNT SEED | fuzz --teeth OUT_DIR"; return 2
