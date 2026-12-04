/-
# The invariant subset problem for Hilbert space

There is a bounded linear operator `T` on `ℓ²(ℕ, ℂ)` such that the orbit `{Tⁿ x : n ≥ 0}` of every non-zero
vector `x` is dense.  Equivalently: the only closed subsets `C ⊆ ℓ²` with `T C ⊆ C` are `∅`, `{0}` and `ℓ²`.
-/
module

public import Hyp.GLimit
public import Hyp.Construction

@[expose] public section

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (ℓ2)

/-- There is a bounded operator on `ℓ²` all of whose non-zero vectors are hypercyclic. -/
theorem exists_all_hypercyclic :
    ∃ T : ℓ2 →L[ℂ] ℓ2, ∀ x : ℓ2, x ≠ 0 → Dense (Set.range fun n : ℕ => (T ^ n) x) := by
  obtain ⟨𝔗⟩ := exists_tower
  exact 𝔗.exists_hypercyclic

/-- There is a bounded operator on `ℓ²` without non-trivial closed invariant subsets. -/
theorem exists_no_invariant_subset :
    ∃ T : ℓ2 →L[ℂ] ℓ2, ∀ C : Set ℓ2, IsClosed C → (∀ x ∈ C, T x ∈ C) →
      C = ∅ ∨ C = {0} ∨ C = Set.univ := by
  obtain ⟨T, hT⟩ := exists_all_hypercyclic
  exact ⟨T, fun C hC hinv => no_invariant_subset_of T hT C hC hinv⟩

end Hyp
