import Statement
import Subset.SharpMain

/-!
# Proofs of the statements of `Statement.lean`, from the development in `Subset/`
-/

namespace Solution

open Statement

/-- The statement {name}`Statement.AllHypercyclic` holds: on $`\ell^2(\mathbb N, \mathbb C)` there is a
bounded operator such that the orbit of every non-zero vector is dense. -/
theorem allHypercyclic : AllHypercyclic := by
  obtain ⟨T, -, hT, -⟩ := Subset.exists_hypercyclic_operator 1 one_pos
  exact ⟨T, fun x hx => (hT x hx).1⟩

/-- The statement {name}`Statement.OnL2` holds: on $`\ell^2(\mathbb N, \mathbb C)` there is a bounded
operator whose only closed invariant subsets are $`\emptyset`, $`\{0\}` and the whole space. -/
theorem onL2 : OnL2 := by
  obtain ⟨T, -, hT, -⟩ := Subset.exists_universallyHypercyclic 1 one_pos
  use T
  intro C hC hinv
  exact C.eq_empty_or_nonempty.imp_right fun h => hT C hC h hinv

end Solution
