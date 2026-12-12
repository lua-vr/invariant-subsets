/-
Cyclic and hypercyclic vectors (`overleaf/subset.tex`, §1.a).
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

open Polynomial

namespace Subset

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- `x` is *hypercyclic* for `T`: its orbit `{T^n x : n ≥ 0}` is dense. -/
def IsHypercyclicVector (T : H →L[ℂ] H) (x : H) : Prop :=
  Dense (Set.range fun n : ℕ => (T ^ n) x)

/-- `x` is *cyclic* for `T`: the linear span of its orbit is dense. -/
def IsCyclicVector (T : H →L[ℂ] H) (x : H) : Prop :=
  Dense (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) : Set H)

/-- `T` is *hypercyclic*: it has a hypercyclic vector. -/
def IsHypercyclic (T : H →L[ℂ] H) : Prop := ∃ x, IsHypercyclicVector T x

/-- `T` is *cyclic*: it has a cyclic vector. -/
def IsCyclic (T : H →L[ℂ] H) : Prop := ∃ x, IsCyclicVector T x

/-- `T` is *universally hypercyclic*: its only non-empty closed invariant sets are `{0}` and `H`. -/
def IsUniversallyHypercyclic (T : H →L[ℂ] H) : Prop :=
  ∀ F : Set H, IsClosed F → F.Nonempty → Set.MapsTo T F F → F = {0} ∨ F = Set.univ

/-- The linear span of the orbit of `x` is `{p(T)x : p ∈ ℂ[z]}`. -/
theorem span_orbit_eq (T : H →L[ℂ] H) (x : H) :
    (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) : Set H) =
      Set.range fun p : ℂ[X] => aeval T p x := by
  ext y
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, rfl⟩ := hy
      exact ⟨X ^ n, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨p, rfl⟩ := hy
      obtain ⟨q, rfl⟩ := hz
      exact ⟨p + q, by simp⟩
    | smul c y _ hy =>
      obtain ⟨p, rfl⟩ := hy
      exact ⟨c • p, by simp⟩
  · rintro ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, add_apply]
      exact Submodule.add_mem _ hp hq
    | monomial n a =>
      simp only
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_apply]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨n, rfl⟩)

theorem isCyclicVector_iff (T : H →L[ℂ] H) (x : H) :
    IsCyclicVector T x ↔ Dense (Set.range fun p : ℂ[X] => aeval T p x) := by
  rw [IsCyclicVector, span_orbit_eq]

/-- If every non-zero vector is hypercyclic, `T` is universally hypercyclic: a closed invariant set
containing `x` contains the closure of the orbit of `x`. -/
theorem isUniversallyHypercyclic_of_forall (T : H →L[ℂ] H)
    (h : ∀ x : H, x ≠ 0 → IsHypercyclicVector T x) : IsUniversallyHypercyclic T := by
  intro F hF hne hT
  by_cases h0 : ∃ x ∈ F, x ≠ 0
  · obtain ⟨x, hx, hx0⟩ := h0
    right
    have horb : Set.range (fun n : ℕ => (T ^ n) x) ⊆ F := by
      rintro _ ⟨n, rfl⟩
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        simp only at ih ⊢
        rw [pow_succ']
        exact hT ih
    exact Set.eq_univ_of_univ_subset ((h x hx0).closure_eq ▸ closure_minimal horb hF)
  · left
    push Not at h0
    obtain ⟨y, hy⟩ := hne
    exact Set.eq_singleton_iff_unique_mem.2 ⟨h0 y hy ▸ hy, h0⟩

end Subset
