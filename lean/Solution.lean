import Statement
import Hyp.Main

/-!
# Proofs of the statements of `Statement.lean`, from the development in `Hyp/`
-/

namespace Solution

open Statement

/-- The statement {name}`Statement.AllHypercyclic` holds: on $`\ell^2(\mathbb N, \mathbb C)` there is a
bounded operator such that the orbit of every non-zero vector is dense. -/
@[blueprint (uses := ["Statement.AllHypercyclic"])]
theorem allHypercyclic : AllHypercyclic :=
  Hyp.exists_all_hypercyclic

/-- The statement {name}`Statement.OnL2` holds: on $`\ell^2(\mathbb N, \mathbb C)` there is a bounded
operator whose only closed invariant subsets are $`\emptyset`, $`\{0\}` and the whole space. -/
@[blueprint (uses := ["Statement.OnL2"])]
theorem onL2 : OnL2 :=
  Hyp.exists_no_invariant_subset

end Solution
