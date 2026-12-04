import HypStatement

/-! What is claimed: the theorems of HypSolution.lean, with sorry in place of their proofs, for the tool Comparator.
This file imports HypStatement.lean alone, and that file imports Mathlib alone. Nothing imports this file. -/

namespace HypSolution

open HypStatement

theorem allHypercyclic : AllHypercyclic := by
  sorry

theorem onL2 : OnL2 := by
  sorry

theorem not_ISubsetP : ¬ ISubsetP := by
  sorry

theorem hilbert_space_form : HilbertSpaceForm := by
  sorry

end HypSolution
