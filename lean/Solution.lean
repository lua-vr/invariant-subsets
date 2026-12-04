module

public import Statement
public import Hyp.Main

@[expose] public section

/-!
# Proofs of the statements of `Statement.lean`, from the development in `Hyp/`
-/

namespace Solution

open Statement

/-- Every non-zero vector is hypercyclic. -/
theorem allHypercyclic : AllHypercyclic :=
  Hyp.exists_all_hypercyclic

/-- No non-trivial closed invariant subset, on `ℓ²(ℕ, ℂ)`. -/
theorem onL2 : OnL2 :=
  Hyp.exists_no_invariant_subset

end Solution
