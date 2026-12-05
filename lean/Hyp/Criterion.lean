/-
The hypercyclicity criterion.

If the space is infinite-dimensional, every non-zero vector is cyclic for `T` (in the weak form: no
non-zero `y` is orthogonal to all `p(T) x`), and the closure of the orbit of every `x` contains `N(T) x`
for every polynomial `N` with `N(0) = 0`, i.e. `N = X q`, then every non-zero vector has a dense orbit.

Proof: for `x ≠ 0` also `T x ≠ 0` (otherwise `p(T) x = p(0) x` for all `p`, and a non-zero `y ⊥ x` would
contradict the cyclicity of `x`).  So `ℂ[T] (T x) = {(X q)(T) x}` is dense (cyclicity of `T x`), and it
lies in the closure of the orbit of `x`.
-/

import Mathlib
import VersoBlueprint

open Polynomial
open scoped InnerProductSpace

noncomputable section

namespace Hyp

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The orbit $`\operatorname{Orb}(T,x) = \{T^n x : n \ge 0\}` of a vector $`x` under an operator
$`T`. -/
@[blueprint]
def orbit (T : H →L[ℂ] H) (x : H) : Set H := Set.range fun n : ℕ => (T ^ n) x

omit [CompleteSpace H] in
/-- For every polynomial $`q`, $`(Xq)(T)x = q(T)(Tx)`: the vectors $`N(T)x` with $`N(0) = 0` are
exactly the vectors of the polynomial orbit of $`Tx`. -/
@[blueprint]
theorem aeval_X_mul_apply (T : H →L[ℂ] H) (q : ℂ[X]) (x : H) :
    aeval T (X * q) x = aeval T q (T x) := by
  rw [mul_comm, map_mul, aeval_X]
  rfl

omit [CompleteSpace H] in
/-- If $`H` is infinite-dimensional, then for every $`x \in H` there is a non-zero $`y \in H` with
$`\langle y, x\rangle = 0`. -/
@[blueprint]
theorem exists_orth_ne_zero (hH : ¬ FiniteDimensional ℂ H) (x : H) :
    ∃ y : H, y ≠ 0 ∧ ⟪y, x⟫_ℂ = 0 := by
  have h1 : (ℂ ∙ x) ≠ ⊤ := fun h => hH ⟨h ▸ Submodule.fg_span_singleton x⟩
  have h2 : (ℂ ∙ x)ᗮ ≠ ⊥ := fun h => h1 (Submodule.orthogonal_eq_bot_iff.1 h)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
  refine ⟨y, hy0, ?_⟩
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy
  rw [inner_eq_zero_symm]
  exact hy

/-- *The hypercyclicity criterion.* Let $`T` be a bounded operator on an infinite-dimensional
complex Hilbert space $`H`. Assume that
1. for all non-zero $`x, y \in H` there is a polynomial $`p` with
   $`\langle y, p(T)x \rangle \ne 0`, and
2. $`Tq(T)x \in \overline{\operatorname{Orb}}(T,x)` for all $`x \in H` and all polynomials
   $`q`.

Then the orbit of every non-zero vector is dense in $`H`.

Let $`x \ne 0`. If $`Tx = 0`, then $`p(T)x = p(0)x` for every $`p`, and a non-zero $`y` orthogonal
to $`x` contradicts the first hypothesis for $`x`; so $`Tx \ne 0`. By the first hypothesis for
$`Tx`, the vectors $`q(T)Tx = (Xq)(T)x` are dense in $`H`, and by the second they lie in the closed
set $`\overline{\operatorname{Orb}}(T,x)`. -/
@[blueprint]
theorem dense_orbit_of (T : H →L[ℂ] H) (hH : ¬ FiniteDimensional ℂ H)
    (hcyc : ∀ x y : H, x ≠ 0 → y ≠ 0 → ∃ p : ℂ[X], ⟪y, aeval T p x⟫_ℂ ≠ 0)
    (hconv : ∀ (x : H) (q : ℂ[X]), aeval T (X * q) x ∈ closure (orbit T x)) :
    ∀ x : H, x ≠ 0 → Dense (orbit T x) := by
  intro x hx
  -- `T x ≠ 0`
  have hTx : T x ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hyx⟩ := exists_orth_ne_zero hH x
    obtain ⟨p, hp⟩ := hcyc x y hx hy0
    apply hp
    rw [← X_mul_divX_add p, map_add, add_apply, aeval_X_mul_apply, h0, map_zero, zero_add, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, inner_smul_right, hyx, mul_zero]
  -- the cyclic subspace `ℂ[T] (T x)`
  let M : Submodule ℂ H :=
    { carrier := {y | ∃ p : ℂ[X], aeval T p (T x) = y}
      add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p + q, by rw [map_add, add_apply]⟩
      zero_mem' := ⟨0, by rw [map_zero, zero_apply]⟩
      smul_mem' := by
        rintro c _ ⟨p, rfl⟩
        exact ⟨c • p, by rw [map_smul, smul_apply]⟩ }
  have hM : (M : Set H) ⊆ closure (orbit T x) := by
    rintro _ ⟨p, rfl⟩
    rw [← aeval_X_mul_apply]
    exact hconv x p
  have hMc : (M.topologicalClosure : Set H) ⊆ closure (orbit T x) := by
    rw [Submodule.topologicalClosure_coe]
    exact closure_minimal hM isClosed_closure
  have hMtop : M.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    by_contra hy0
    obtain ⟨p, hp⟩ := hcyc (T x) y hTx hy0
    exact hp ((Submodule.mem_orthogonal' M y).1 hy _ ⟨p, rfl⟩)
  intro y
  refine hMc ?_
  rw [hMtop]
  exact Submodule.mem_top

omit [CompleteSpace H] in
/-- A $`T`-invariant set contains the orbit of each of its points. -/
theorem orbit_subset_of_invariant (T : H →L[ℂ] H) (C : Set H) (hinv : ∀ x ∈ C, T x ∈ C)
    {x : H} (hx : x ∈ C) : orbit T x ⊆ C := by
  have key : ∀ n : ℕ, (T ^ n) x ∈ C := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hinv _ ih
  rintro _ ⟨n, rfl⟩
  exact key n

-- `[CompleteSpace H]` is not used by the proof; it is deliberately kept (rather than `omit`ted) so
-- that the signature stays exactly the one the other files are written against.
set_option linter.unusedSectionVars false in
/-- If every non-zero vector has a dense orbit under $`T`, then every closed set $`C` with
$`T(C) \subseteq C` is $`\emptyset`, $`\{0\}` or $`H`: if $`C` contains some $`x \ne 0`, then
$`C \supseteq \overline{\operatorname{Orb}}(T,x) = H`. -/
@[blueprint]
theorem no_invariant_subset_of (T : H →L[ℂ] H) (h : ∀ x : H, x ≠ 0 → Dense (orbit T x))
    (C : Set H) (hC : IsClosed C) (hinv : ∀ x ∈ C, T x ∈ C) :
    C = ∅ ∨ C = {0} ∨ C = Set.univ := by
  by_cases hex : ∃ x ∈ C, x ≠ 0
  · obtain ⟨x, hxC, hx0⟩ := hex
    right
    right
    have hcl : closure (orbit T x) ⊆ C :=
      closure_minimal (orbit_subset_of_invariant T C hinv hxC) hC
    rw [(h x hx0).closure_eq] at hcl
    exact Set.univ_subset_iff.1 hcl
  · have hsub : C ⊆ {0} := by
      intro x hx
      by_contra hx0
      exact hex ⟨x, hx, hx0⟩
    rcases Set.subset_singleton_iff_eq.1 hsub with h0 | h0
    · left
      exact h0
    · right
      left
      exact h0

end Hyp
