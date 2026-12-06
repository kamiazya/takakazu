import DerivedReuse.Model

/-!
# Two variants of the contract, refuted

H8 of PREREGISTRATION.md: two variants of `transition`, each different in one branch, are refuted
by a concrete sequence decided by the kernel, on which the variant answers a value other than
the one the contract answers (which `query_value` proves to be the reference `ref`).

* `ignoresDependency`: a query compares the stamps of an entry with the current stamps with the
  stamp of `mask` (dependency 2) left out.
* `publishStale`: `publish` of a completed computation records the stamps current at publication,
  not those at submission, and so never fails with `stale_version`.

The variants of the CPU host (`host.rs --mutant`) are written independently of these.
-/

namespace DerivedReuse

inductive Variant where
  | ignoresDependency
  | publishStale
  deriving Repr, DecidableEq

/-- The stamps with that of `mask` (position 2) replaced by `0`. -/
def withoutMask (st : List Nat) : List Nat := st.set 2 0

/-- The variant: `transition` except in one branch. -/
def transitionV (m : Variant) (c : Comp) (op : Op) : Except Failure (Comp × Obs) :=
  match m, op with
  | .ignoresDependency, .query id x y p => c.withLive id fun i =>
    if i.inRange x y then
      match c.cache.find? (fun e => e.hasKey id x y p &&
          decide (withoutMask e.stamps = withoutMask (i.cur x y))) with
      | some e => .ok (c, .value e.value true)
      | none => .ok ({ c with cache := insert c.cache ⟨id, x, y, p, i.cur x y, ref i x y p⟩ },
          .value (ref i x y p) false)
    else .error .outOfRange
  | .publishStale, .publish id t => c.withLive id fun i => withJob i t fun j =>
    match j.phase with
    | .completed r =>
      .ok ({ c.set id (.live { i with jobs := dropJob i.jobs t }) with
        cache := insert c.cache ⟨id, j.x, j.y, j.prof, i.cur j.x j.y, r⟩ }, .published t)
    | .submitted => .error .notCompleted
    | .faulted => .error .stepFailed
  | _, op => transition c op

def applyV (m : Variant) (c : Comp) (op : Op) : Comp × Except Failure Obs :=
  match transitionV m c op with
  | .ok (c', o) => (c', .ok o)
  | .error e => (c, .error e)

def resultsV (m : Variant) : Comp → List Op → List (Except Failure Obs)
  | _, [] => []
  | c, op :: ops => (applyV m c op).2 :: resultsV m (applyV m c op).1 ops

/-- The pattern bit of the pixel is set, every lane selected, scale 1, amplitude 20. -/
def variantValues : List Nat := [0x80000000, 0, 15, 1, 20, 0x10101010]

/-- A query, then `mask` set to 0 (no lane moves), then the same query. -/
def dependencySeq : List Op :=
  [.init 1 1 variantValues, .query 0 0 0 .exact, .set 0 .mask 0, .query 0 0 0 .exact]

/-- The variant serves the value computed under the old `mask`; the contract recomputes the pixel
unchanged. -/
theorem ignoresDependency_refuted :
    resultsV .ignoresDependency Comp.empty dependencySeq =
      [.ok (.created 0), .ok (.value 0x24242424 false), .ok .updated, .ok (.value 0x24242424 true)] ∧
    results Comp.empty dependencySeq =
      [.ok (.created 0), .ok (.value 0x24242424 false), .ok .updated, .ok (.value 0x10101010 false)] :=
  ⟨rfl, rfl⟩

/-- A computation submitted, completed, then the pixel written, then the computation published,
then the same query. -/
def publishSeq : List Op :=
  [.init 1 1 variantValues, .submit 0 0 0 .exact, .complete 0 0 true, .write 0 0 0 0x20202020,
    .publish 0 0, .query 0 0 0 .exact]

/-- The variant publishes the result of the old pixel under the new stamps and serves it; the
contract refuses the publication and recomputes. -/
theorem publishStale_refuted :
    resultsV .publishStale Comp.empty publishSeq =
      [.ok (.created 0), .ok (.submitted 0), .ok (.completed 0), .ok .updated, .ok (.published 0),
        .ok (.value 0x24242424 true)] ∧
    results Comp.empty publishSeq =
      [.ok (.created 0), .ok (.submitted 0), .ok (.completed 0), .ok .updated,
        .error .staleVersion, .ok (.value 0x34343434 false)] :=
  ⟨rfl, rfl⟩

end DerivedReuse
