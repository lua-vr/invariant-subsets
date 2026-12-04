module

public import Mathlib

@[expose] public section

/-!
# A bounded operator on ℓ² without non-trivial closed invariant subsets: what is claimed

The trusted challenge module for Comparator.  It imports Mathlib only.  The definitions below are a
verbatim copy of `HypStatement.lean`, which `HypSolution.lean` imports; the theorems are those of
`HypSolution.lean` with `sorry` in place of their proofs.

The *invariant subset problem* asks whether every bounded linear operator `T` on a separable
infinite-dimensional complex Hilbert space `H` has a closed subset `C ⊆ H`, other than `∅`, `{0}` and `H`,
with `T C ⊆ C`.  Equivalently: is there always a non-zero vector whose orbit `{Tⁿ x : n ≥ 0}` is not dense?
-/

namespace HypStatement

/-- The Hilbert space of square-summable complex sequences. -/
abbrev L2 : Type := ↥(lp (fun _ : ℕ => ℂ) 2)

/-- On `ℓ²(ℕ, ℂ)` there is a bounded operator such that the orbit of every non-zero vector is dense
(every non-zero vector is hypercyclic). -/
def AllHypercyclic : Prop :=
  ∃ T : L2 →L[ℂ] L2, ∀ x : L2, x ≠ 0 → Dense (Set.range fun n : ℕ => (T ^ n) x)

/-- On `ℓ²(ℕ, ℂ)` there is a bounded operator whose only closed invariant subsets are `∅`, `{0}` and
the whole space. -/
def OnL2 : Prop :=
  ∃ T : L2 →L[ℂ] L2, ∀ C : Set L2, IsClosed C → (∀ x ∈ C, T x ∈ C) → C = ∅ ∨ C = {0} ∨ C = Set.univ

/-- The invariant subset problem as usually posed: every bounded operator on every separable
infinite-dimensional complex Hilbert space has a closed invariant subset other than `∅`, `{0}` and the
whole space. -/
def ISubsetP : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ C : Set H, IsClosed C ∧ C ≠ ∅ ∧ C ≠ {0} ∧ C ≠ Set.univ ∧ ∀ x ∈ C, T x ∈ C

/-- Existential form: some separable infinite-dimensional complex Hilbert space carries a bounded
operator without non-trivial closed invariant subsets. -/
def HilbertSpaceForm : Prop :=
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H ∧
      ∃ T : H →L[ℂ] H, ∀ C : Set H,
        IsClosed C → (∀ x ∈ C, T x ∈ C) → C = ∅ ∨ C = {0} ∨ C = Set.univ

end HypStatement

namespace HypSolution

open HypStatement

/-- On `ℓ²(ℕ, ℂ)` there is a bounded operator all of whose non-zero vectors have dense orbits. -/
theorem allHypercyclic : AllHypercyclic := by
  sorry

/-- On `ℓ²(ℕ, ℂ)` there is a bounded operator without non-trivial closed invariant subsets. -/
theorem onL2 : OnL2 := by
  sorry

/-- The invariant subset problem on separable infinite-dimensional complex Hilbert space has a negative
answer. -/
theorem not_ISubsetP : ¬ ISubsetP := by
  sorry

/-- Some separable infinite-dimensional complex Hilbert space carries a bounded operator without
non-trivial closed invariant subsets. -/
theorem hilbert_space_form : HilbertSpaceForm := by
  sorry

end HypSolution
