module

public import HypStatement
public import Hyp.Main
public import Minimal.Main

@[expose] public section

/-!
# Proofs of the statements of `HypStatement.lean`, from the development in `Hyp/`

(`Minimal.Main` is imported only for the two facts that `ℓ²` is separable and not finite-dimensional.)
-/

namespace HypSolution

open HypStatement

/-- Every non-zero vector is hypercyclic. -/
theorem allHypercyclic : AllHypercyclic :=
  Hyp.exists_all_hypercyclic

/-- No non-trivial closed invariant subset, on `ℓ²(ℕ, ℂ)`. -/
theorem onL2 : OnL2 :=
  Hyp.exists_no_invariant_subset

/-- The invariant subset problem, as posed in `HypStatement.ISubsetP`, has a negative answer. -/
theorem not_ISubsetP : ¬ ISubsetP := by
  intro h
  obtain ⟨T, hT⟩ := Hyp.exists_no_invariant_subset
  have := IspMinimal.ℓ2_separable
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := h L2 IspMinimal.ℓ2_not_finiteDimensional T
  rcases hT C h1 h5 with h | h | h
  · exact h2 h
  · exact h3 h
  · exact h4 h

/-- The existential form. -/
theorem hilbert_space_form : HilbertSpaceForm :=
  ⟨L2, inferInstance, inferInstance, inferInstance, IspMinimal.ℓ2_separable,
    IspMinimal.ℓ2_not_finiteDimensional, Hyp.exists_no_invariant_subset⟩

end HypSolution
