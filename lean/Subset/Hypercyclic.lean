/-
Cyclic and hypercyclic vectors (`overleaf/subset.tex`, §1.a).
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import VersoBlueprint

open Polynomial

namespace Subset

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

set_option doc.verso true in
/-- A vector $`x \in H` is _hypercyclic_ for $`T` if its orbit
$`\mathcal O_T(x) = \{T^n x : n = 0, 1, 2, \ldots\}` is dense in $`H`. -/
@[blueprint "def:hypercyclic"]
def IsHypercyclicVector (T : H →L[ℂ] H) (x : H) : Prop :=
  Dense (Set.range fun n : ℕ => (T ^ n) x)

set_option doc.verso true in
/-- A vector $`x \in H` is _cyclic_ for $`T` if the linear span of $`\mathcal O_T(x)` is dense in
$`H`. -/
@[blueprint "def:cyclic"]
def IsCyclicVector (T : H →L[ℂ] H) (x : H) : Prop :=
  Dense (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) : Set H)

set_option doc.verso true in
/-- The operator $`T` is _hypercyclic_ if it has a hypercyclic vector. -/
@[blueprint "def:hypercyclic-operator"]
def IsHypercyclic (T : H →L[ℂ] H) : Prop := ∃ x, IsHypercyclicVector T x

set_option doc.verso true in
/-- The operator $`T` is _cyclic_ if it has a cyclic vector. -/
@[blueprint "def:cyclic-operator"]
def IsCyclic (T : H →L[ℂ] H) : Prop := ∃ x, IsCyclicVector T x

set_option doc.verso true in
/-- The operator $`T` is _universally hypercyclic_ if its only non-empty closed invariant sets are
$`\{0\}` and $`H`; here a set $`F` is invariant if $`T(F) \subseteq F`. -/
@[blueprint "def:universally-hypercyclic"]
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
