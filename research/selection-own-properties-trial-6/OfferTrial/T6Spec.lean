import Evident.Verification.Assurance

open Evident.Verification

namespace Trial6

/-- Each requirement of `p`, in its order, asked about `s`: a requirement that states no
subject is given the subject `s`; one that states a subject keeps it. -/
def askedOf (s : String) : Assurance.Profile → Assurance.Profile
  | [] => []
  | r :: rs => { r with subject := some (r.subject.getD s) } :: askedOf s rs

/-- The profile asked of a candidate whose own requirements are `own` and whose subject is
`s`: `own` as written, then each element of `p`, those without a subject retargeted to `s`. -/
def profileSpec (own p : Assurance.Profile) (s : String) : Assurance.Profile :=
  own.foldr (fun r acc => r :: acc) (Trial6.askedOf s p)

end Trial6
