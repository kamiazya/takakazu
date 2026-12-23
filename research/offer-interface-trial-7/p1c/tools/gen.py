#!/usr/bin/env python3
"""Write the P1c calibration files p1c/lean/Cal<Group>.lean from PROBLEMS.md section 3.

Usage: python3 -I tools/gen.py OUTDIR

Each problem of PROBLEMS.md section 3 is written out with every literal in full. It appears
once under maxRecDepth 262144 (heartbeats measured, PROBLEMS.md 4.1) and once per level of the
maxRecDepth ladder (PROBLEMS.md 4.2), always with maxHeartbeats 0, each inside `#cal`. The
header (CalMeta.lean) is the same in every file. Deterministic: no clock, no randomness.
"""
import sys
from pathlib import Path

LADDER = [512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144]
SPLIT_RUST_LEN = 119  # main Examples.lean:215-216
PAD_UNIT = "// pad\n"

HEADER = r'''import Lean
import Evidentc.Realization.Examples

/-! P1c calibration (research/offer-interface-trial-7/p1c/PROBLEMS.md). Imports `main` only.
Nothing here is a declaration of F, and every problem is an `example`. -/

set_option Elab.async false

open Lean Elab Command

/-- `#cal id in cmd`: elaborate `cmd` and print its heartbeats, wall time in ms, whether it
had an error, and the first line of its first error (PROBLEMS.md 4.1). -/
syntax (name := calCmd) "#cal " ident " in " command : command

@[command_elab calCmd] def elabCal : CommandElab := fun stx => do
  let id := stx[1].getId
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  let h0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  elabCommand stx[3]
  let t1 ← IO.monoNanosNow
  let h1 ← IO.getNumHeartbeats
  let msgs := (← get).messages
  let errs := msgs.toList.filter (·.severity == .error)
  let first ← match errs with
    | [] => pure ""
    | m :: _ => do
      let s ← m.data.toString
      pure ((s.splitOn "\n").headD "")
  modify fun s => { s with messages := before ++ msgs }
  logInfo m!"CAL {id} heartbeats={h1 - h0} ms={(t1 - t0) / 1000000} ok={errs.isEmpty} err={first}"

namespace Cal
open Evident.Verification Evidentc Evidentc.Realization Evidentc.Realization.Examples

/-- Each interval of `r` inside the one of `d` at its position, and as many (PROBLEMS.md R1). -/
def sub (r d : List Assurance.Interval) : Bool :=
  r.length == d.length && (r.zip d).all (fun p => p.1.sub p.2)

inductive Reason | domain | accuracy | site
  deriving DecidableEq

inductive Decision | fits | unknown (r : Reason) | unfit (r : Reason)
  deriving DecidableEq

/-- `fits` when all three hold, else the first failing in the order domain, accuracy, site. -/
def decideF (a b s : Bool) : Decision :=
  if !a then .unknown .domain else if !b then .unfit .accuracy else if !s then .unfit .site
  else .fits

/-- `decideF` with `accuracy` in place of `domain` in one arm. -/
def decideF' (a b s : Bool) : Decision :=
  if !a then .unknown .accuracy else if !b then .unfit .accuracy else if !s then .unfit .site
  else .fits

inductive Acc | exact | within (t : Nat)
  deriving DecidableEq

def bound : Acc → Nat
  | .exact => 0
  | .within t => t

def bound' : Acc → Nat
  | .exact => 1
  | .within t => t

def Acc.le (a b : Acc) : Bool := decide (bound a ≤ bound b)
def Acc.le' (a b : Acc) : Bool := decide (bound' a ≤ bound' b)

def accs : List Acc := [.exact, .within 0, .within 1, .within 2]

/-- The lexicographic order of keys, a proper prefix first. -/
def lex : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a = b then lex as bs else false

def least (ks : List (List Nat)) : Option (List Nat) :=
  match ks with
  | [] => none
  | a :: l => some (l.foldl (fun x y => if lex x y then x else y) a)

def least' (ks : List (List Nat)) : Option (List Nat) :=
  match ks with
  | [] => none
  | a :: l => some (l.foldl (fun x y => if lex x y then y else x) a)

inductive Site | a | b
  deriving DecidableEq

def encode (s : Site) (k : List Nat) : List Nat :=
  (match s with | .a => 0 | .b => 1) :: k

def insertStr (s : String) : List String → List String
  | [] => [s]
  | t :: ts => if decide (s < t) then s :: t :: ts else t :: insertStr s ts

def sortStr (ls : List String) : List String := ls.foldr insertStr []

def insertKey (k : List Nat) : List (List Nat) → List (List Nat)
  | [] => [k]
  | j :: js => if lex k j then k :: j :: js else j :: insertKey k js

/-- Each key that occurs more than once, with the sorted labels of all its offers; the keys
sorted by `lex`. -/
def collisions (os : List (List Nat × String)) : List (List Nat × List String) :=
  let keys := ((os.map (·.1)).eraseDups).foldr insertKey []
  keys.filterMap fun k =>
    let ls := (os.filter (·.1 == k)).map (·.2)
    if ls.length > 1 then some (k, sortStr ls) else none

end Cal

open Evident.Verification Evidentc Evidentc.Realization Evidentc.Realization.Examples
'''


def lstr(s):
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def code(L):
    """The code text whose Rust subject has length L (PROBLEMS.md group A)."""
    if L == 125:
        return "splitRust"
    k = L - 125
    pad = (PAD_UNIT * (k // len(PAD_UNIT) + 1))[:k]
    return f"(splitRust ++ {lstr(pad)})"


def req(cid, L, site=".rust", required=".proven", lo=0, hi=65535):
    return (f"{{ claim := {lstr(cid)}, required := {required}, "
            f"subject := some (subject {site} {code(L)}), domain := some (inputs {lo} {hi}) }}")


def claim(cid, L, site=".rust", lo=0, hi=65535):
    return f"provenAbout {lstr(cid)} {site} {code(L)} {lo} {hi}"


def lst(items, sep=",\n    "):
    return "[" + sep.join(items) + "]"


def ids(n):
    out = ["code-link-cal"]
    if n > 1:
        out.append("entry-cal-1")
    out += [f"further-cal-{i}" for i in range(1, n - 1)]
    return out[:n]


def extra_claims(first, L):
    return [claim("other-cal", L), claim(first, L, site=".wgsl"),
            claim(first, L, lo=613566756, hi=4294967295)]


def iv(lo, hi):
    return f"⟨{lo}, {hi}⟩"


problems = {}  # group -> list of (id, statement, proof)


def add(group, pid, stmt, proof="by decide"):
    problems.setdefault(group, []).append((pid, stmt, proof))


# --- Group R -------------------------------------------------------------------------------
OUTER = [(0, 4294967295), (0, 613566756), (9, 65536)]
for n in (1, 2, 4, 8):
    d = [OUTER[(n - 1 - i) % 3] for i in range(n)]  # the last interval is ⟨9, 65536⟩
    r = [(10, 65535)] * n
    rdis = r[:-1] + [(613566756, 4294967295)]
    dlong = d + [(0, 4294967295)]
    D = lst([iv(*x) for x in d], ", ")
    add("R", f"R1_equal_n{n}", f"Cal.sub ({D} : List Assurance.Interval) {D} = true")
    add("R", f"R1_nested_n{n}",
        f"Cal.sub ({lst([iv(*x) for x in r], ', ')} : List Assurance.Interval) {D} = true")
    add("R", f"R1_disjoint_n{n}",
        f"Cal.sub ({lst([iv(*x) for x in rdis], ', ')} : List Assurance.Interval) "
        f"{lst([iv(*x) for x in dlong], ', ')} = false")
VARS = ["x", "y", "z", "w"]
for c in (1, 2, 4):
    inner = lst([f'({lstr(VARS[i])}, {iv(10, 65535)})' for i in range(c)], ", ")
    outer = lst([f'({lstr(VARS[i])}, {iv(0, 4294967295)})' for i in range(c)], ", ")
    outer2 = lst([f'({lstr(VARS[i])}, {iv(0, 4294967295) if i < c - 1 else iv(0, 613566756)})'
                  for i in range(c)], ", ")
    add("R", f"R2_sub_c{c}",
        f"Assurance.Domain.sub (⟨{inner}⟩ : Assurance.Domain) ⟨{outer}⟩ = true")
    add("R", f"R2_same_c{c}",
        f"Assurance.Domain.same (⟨{outer}⟩ : Assurance.Domain) ⟨{outer2}⟩ = false")
add("R", "R3_fits", "∀ a b s : Bool, (Cal.decideF a b s == .fits) = (a && b && s)")
add("R", "R3_neg", "¬ ∀ a b s : Bool, Cal.decideF' a b s = Cal.decideF a b s")
add("R", "R4_le", "∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le a b = decide (Cal.bound a ≤ Cal.bound b)")
add("R", "R4_neg",
    "¬ ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le' a b = decide (Cal.bound a ≤ Cal.bound b)")


# --- Group A -------------------------------------------------------------------------------
def profile_claims(n, L, last_wgsl=False):
    names = ids(n)
    reqs = [req(x, L) for x in names]
    cls = [claim(x, L, site=(".wgsl" if (last_wgsl and i == n - 1) else ".rust"))
           for i, x in enumerate(names)]
    return reqs, cls + extra_claims(names[0], L)


for n in (1, 3, 6, 12):
    for L in (125, 256, 512):
        rs, cs = profile_claims(n, L)
        add("A", f"A1_n{n}_L{L}",
            f"Assurance.check (({lst(cs)}) : List Assurance.Claim)\n    {lst(rs)} = .met")
for n in (1, 3, 6, 12):
    for L in (125, 256, 512):
        rs, cs = profile_claims(n, L, last_wgsl=True)
        add("A", f"A2_n{n}_L{L}",
            f"Assurance.check (({lst(cs)}) : List Assurance.Claim)\n    {lst(rs)} ≠ .met")
for L in (125, 256, 512):
    add("A", f"A3_L{L}",
        f"Assurance.Requirement.Satisfied (claims ++ [{claim('code-link-cal', L)}])\n"
        f"    {req('code-link-cal', L)}")
for k in (3, 6):
    for L in (125, 512):
        profs, cls = [], []
        for j in range(1, k + 1):
            names = [f"code-link-cal-{j}", f"entry-cal-{j}", f"further-cal-{j}"]
            profs.append(lst([req(x, L) for x in names]))
            cls += [claim(x, L) for x in names]
        cls += extra_claims("code-link-cal-1", L)
        add("A", f"A4_k{k}_L{L}",
            f"(({lst(profs)}) : List Assurance.Profile).all\n"
            f"    (fun p => Assurance.check ({lst(cls)}) p == .met) = true")
for L in (125, 512):
    r1, r2 = req("code-link-cal", L), req("entry-cal-1", L)
    r1s = req("code-link-cal", L, site=".wgsl")
    r1t = req("code-link-cal", L, required=".tested")
    add("A", f"A5_site_L{L}", f"([{r1}, {r2}] : List Assurance.Requirement) ≠ [{r1s}, {r2}]")
    add("A", f"A5_required_L{L}", f"([{r1}, {r2}] : List Assurance.Requirement) ≠ [{r1t}, {r2}]")
for m in (1, 4):
    p = [req("code-link-cal", 125), req("entry-cal-1", 125)]
    q = [req(f"further-cal-{i}", 125) for i in range(1, m + 1)]
    add("A", f"A6_m{m}",
        f"(({lst(p)}) ++ ({lst(q)}) : List Assurance.Requirement) ≠ ({lst(q)}) ++ ({lst(p)})")
for L in (125, 512):
    r1, r2 = req("code-link-cal", L), req("entry-cal-1", L)
    add("A", f"A7_L{L}", f"([{r2}] : List Assurance.Requirement) ≠ [{r1}, {r2}]")

# --- Group S -------------------------------------------------------------------------------
add("S", "S1",
    "∀ (cs : List Assurance.Claim) (a b : Assurance.Profile), Assurance.failing cs (a ++ b) = "
    "Assurance.failing cs a ++ Assurance.failing cs b",
    "by intro cs a b; simp only [Assurance.failing, List.filter_append]")
add("S", "S2",
    "∀ (f g : Assurance.Requirement → Assurance.Requirement) (a b : Assurance.Profile), "
    "((a ++ b).map f).map g = a.map (g ∘ f) ++ b.map (g ∘ f)",
    "by intro f g a b; simp only [List.map_map, List.map_append]")
for n in (3, 12):
    rs, cs = profile_claims(n, 125)
    add("S", f"S3_n{n}",
        f"Assurance.check (({lst(cs)}) : List Assurance.Claim)\n    {lst(rs)} = .met",
        "by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide")
profs, cls = [], []
for j in range(1, 4):
    names = [f"code-link-cal-{j}", f"entry-cal-{j}", f"further-cal-{j}"]
    profs.append(lst([req(x, 125) for x in names]))
    cls += [claim(x, 125) for x in names]
cls += extra_claims("code-link-cal-1", 125)
add("S", "S4_k3",
    f"(({lst(profs)}) : List Assurance.Profile).all\n"
    f"    (fun p => Assurance.check ({lst(cls)}) p == .met) = true",
    "by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]; decide")


# --- Group K -------------------------------------------------------------------------------
def keys(count, length):
    """`count` keys of `length` numbers sharing all but the last; entries ≤ 4294967295."""
    base = [(i * 45875 + 65536) % 4294967296 for i in range(length - 1)]
    base[0] = 4294967295
    lasts = [(j * 7 + 3) % 4294967296 for j in range(count)]
    order = sorted(range(count), key=lambda j: (j * 5 + 2) % count)  # a fixed shuffle
    return [base + [lasts[j]] for j in order]


def nl(k):
    return "[" + ", ".join(str(x) for x in k) + "]"


def kl(ks):
    return "[" + ",\n    ".join(nl(k) for k in ks) + "]"


for c in (2, 4, 8):
    for length in (32, 64):
        ks = keys(c, length)
        add("K", f"K1_c{c}_l{length}", f"Cal.least {kl(ks)} = some {nl(min(ks))}")
for c in (2, 4, 8):
    for length in (32, 64):
        ks = keys(c, length)
        add("K", f"K2_c{c}_l{length}", f"Cal.least' {kl(ks)} ≠ some {nl(min(ks))}")
for c in (4, 8):
    for length in (32, 64):
        ks = keys(c, length)
        add("K", f"K3_nodup_c{c}_l{length}", f"({kl(ks)} : List (List Nat)).Nodup")
        dup = ks[:-1] + [ks[0]]
        add("K", f"K3_dup_c{c}_l{length}", f"¬ ({kl(dup)} : List (List Nat)).Nodup")
add("K", "K4", "¬ Function.Injective (fun _ : Cal.Site => (0 : Nat))",
    "by intro h; exact absurd (h (a₁ := .a) (a₂ := .b) rfl) (by decide)")
k64 = nl(keys(1, 64)[0])
add("K", "K5", "¬ Function.Injective (fun p : Cal.Site × List Nat => p.2)",
    f"by intro h; exact absurd (h (a₁ := (.a, {k64})) (a₂ := (.b, {k64})) rfl) (by decide)")
add("K", "K6", f"Cal.encode .a {k64} ≠ Cal.encode .b {k64}")


# --- Group G -------------------------------------------------------------------------------
def label(i):
    return ("label-" + "abcdefghij"[i % 10] * 10)[:16] if i < 10 else f"label-{i:010d}"[:16]


def offers(count, kind):
    ks = keys(count, 32)
    os = [(ks[i], label(i)) for i in range(count)]
    if kind == "label":
        os[-1] = (ks[0], label(count))  # one key twice, differing in label
    else:
        os[-1] = os[0]  # an exact duplicate
    return os


def collisions_py(os):
    seen = []
    for k, _ in os:
        if k not in seen:
            seen.append(k)
    out = []
    for k in sorted(seen):
        ls = [l for kk, l in os if kk == k]
        if len(ls) > 1:
            out.append((k, sorted(ls)))
    return out


def ol(os):
    return "[" + ",\n    ".join(f"({nl(k)}, {lstr(l)})" for k, l in os) + "]"


def cl(cs):
    return "([" + ", ".join(f"({nl(k)}, [{', '.join(lstr(x) for x in ls)}])" for k, ls in cs) + \
        "] : List (List Nat × List String))"


for count in (3, 6):
    for kind in ("label", "exact"):
        os = offers(count, kind)
        add("G", f"G1_{kind}_o{count}", f"Cal.collisions {ol(os)} = {cl(collisions_py(os))}")
for c in (2, 4, 8):
    ls = [label(i) for i in range(c)][::-1]
    add("G", f"G2_l{c}",
        f"Cal.sortStr [{', '.join(lstr(x) for x in ls)}] = [{', '.join(lstr(x) for x in sorted(ls))}]")
for count in (3, 6):
    os = offers(count, "label")
    add("G", f"G3_o{count}", f"Cal.collisions {ol(os)} = Cal.collisions ({ol(os)}).reverse")

# --- Group H -------------------------------------------------------------------------------
rs, cs = profile_claims(24, 1024)
add("H", "H1", f"Assurance.check (({lst(cs)}) : List Assurance.Claim)\n    {lst(rs)} = .met")
ks = keys(16, 128)
add("H", "H2", f"Cal.least {kl(ks)} = some {nl(min(ks))}")

EXPECTED = {"R": 22, "A": 39, "S": 5, "K": 23, "G": 9, "H": 2}


def main():
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    (out / "CalMeta.lean").write_text(HEADER, encoding="utf-8")
    for g, n in EXPECTED.items():
        assert len(problems[g]) == n, (g, len(problems[g]))
        parts = [HEADER]
        for pid, stmt, proof in problems[g]:
            parts.append(f"#cal {pid}_hb in set_option maxRecDepth 262144 in "
                         f"set_option maxHeartbeats 0 in\nexample : {stmt} :=\n  {proof}\n")
            for lv in LADDER:
                parts.append(f"#cal {pid}_r{lv} in set_option maxRecDepth {lv} in "
                             f"set_option maxHeartbeats 0 in\nexample : {stmt} :=\n  {proof}\n")
        (out / f"Cal{g}.lean").write_text("\n".join(parts), encoding="utf-8")
    print("problems:", sum(EXPECTED.values()), {g: len(p) for g, p in problems.items()})


if __name__ == "__main__":
    main()
