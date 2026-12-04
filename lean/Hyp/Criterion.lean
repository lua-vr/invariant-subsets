/-
The hypercyclicity criterion.

If every non-zero vector is cyclic for `T` (in the weak form: no non-zero `y` is orthogonal to all
`p(T) x`) and the closure of every orbit is invariant under all `a + b T` with `|a| + |b| ≤ 2`,
then every non-zero vector has a dense orbit.

Proof idea: `𝒜 = {A : A x ∈ closure (orbit x) for all x}` is a multiplicative semigroup containing `T`
and all `a + bT`, `|a| + |b| ≤ 2`; hence all constants, all `T − λ`, and so all polynomials in `T`
(ℂ is algebraically closed).  So `closure (orbit x) ⊇ ℂ[T] x`, which is dense by cyclicity.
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
/-- $`T^n` maps the closure of the orbit of $`x` into itself. -/
theorem pow_apply_mem_closure_orbit (T : H →L[ℂ] H) (n : ℕ) {x y : H}
    (hy : y ∈ closure (orbit T x)) : (T ^ n) y ∈ closure (orbit T x) := by
  have hmaps : Set.MapsTo (T ^ n) (orbit T x) (orbit T x) := by
    rintro _ ⟨m, rfl⟩
    exact ⟨n + m, by simp only [pow_add, mul_apply_eq_comp]⟩
  exact hmaps.closure (T ^ n).continuous hy

omit [CompleteSpace H] in
/-- If $`y \in \overline{\operatorname{Orb}}(T,x)`, then
$`\overline{\operatorname{Orb}}(T,y) \subseteq \overline{\operatorname{Orb}}(T,x)`: each $`T^n` is
continuous and maps $`\operatorname{Orb}(T,x)` into itself. -/
@[blueprint]
theorem closure_orbit_subset_of_mem_closure (T : H →L[ℂ] H) {x y : H}
    (hy : y ∈ closure (orbit T x)) : closure (orbit T y) ⊆ closure (orbit T x) := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨n, rfl⟩
  exact pow_apply_mem_closure_orbit T n hy

/-- The set $`\mathcal A` of bounded operators $`A` with $`Ax \in \overline{\operatorname{Orb}}(T,x)`
for every $`x \in H`. It contains the identity and is closed under products, since
$`ABx \in \overline{\operatorname{Orb}}(T,Bx) \subseteq \overline{\operatorname{Orb}}(T,x)`. -/
@[blueprint]
def orbitMonoid (T : H →L[ℂ] H) : Submonoid (H →L[ℂ] H) where
  carrier := {A | ∀ x, A x ∈ closure (orbit T x)}
  one_mem' := fun x => subset_closure ⟨0, by simp⟩
  mul_mem' := fun {_ B} hA hB x => closure_orbit_subset_of_mem_closure T (hB x) (hA (B x))

omit [CompleteSpace H] in
theorem mem_orbitMonoid {T A : H →L[ℂ] H} :
    A ∈ orbitMonoid T ↔ ∀ x, A x ∈ closure (orbit T x) := Iff.rfl

omit [CompleteSpace H] in
/-- Assume that $`ax + bTx \in \overline{\operatorname{Orb}}(T,x)` for all $`x` and all
$`a, b \in \mathbb C` with $`|a| + |b| \le 2`. Then $`p(T) \in \mathcal A` for every polynomial
$`p`: the monoid $`\mathcal A` contains all constants and all $`T - \lambda`, and every polynomial
splits into linear factors over $`\mathbb C`. -/
@[blueprint]
theorem aeval_mem_orbitMonoid (T : H →L[ℂ] H)
    (hP1 : ∀ (x : H) (a b : ℂ), ‖a‖ + ‖b‖ ≤ 2 → a • x + b • T x ∈ closure (orbit T x))
    (p : ℂ[X]) : aeval T p ∈ orbitMonoid T := by
  -- all `a + b T` with `|a| + |b| ≤ 2`
  have hab : ∀ a b : ℂ, ‖a‖ + ‖b‖ ≤ 2 → a • (1 : H →L[ℂ] H) + b • T ∈ orbitMonoid T := by
    intro a b h x
    simpa using hP1 x a b h
  -- constants of modulus `≤ 2`
  have hconst2 : ∀ c : ℂ, ‖c‖ ≤ 2 → c • (1 : H →L[ℂ] H) ∈ orbitMonoid T := by
    intro c hc
    have h := hab c 0 (by simpa using hc)
    rwa [zero_smul, add_zero] at h
  -- the constants `2 ^ k`
  have hpow2 : ∀ k : ℕ, ((2 : ℂ) ^ k) • (1 : H →L[ℂ] H) ∈ orbitMonoid T := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, one_smul]
      exact (orbitMonoid T).one_mem
    | succ k ih =>
      have h2 := hconst2 2 (by simp)
      have h3 := (orbitMonoid T).mul_mem h2 ih
      have e : ((2 : ℂ) ^ (k + 1)) • (1 : H →L[ℂ] H)
          = ((2 : ℂ) • (1 : H →L[ℂ] H)) * (((2 : ℂ) ^ k) • (1 : H →L[ℂ] H)) := by
        rw [smul_mul_smul_comm, one_mul, pow_succ']
      rw [e]
      exact h3
  -- all constants
  have hconst : ∀ c : ℂ, c • (1 : H →L[ℂ] H) ∈ orbitMonoid T := by
    intro c
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖c‖ (one_lt_two : (1 : ℝ) < 2)
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have h1 : (c / 2 ^ k) • (1 : H →L[ℂ] H) ∈ orbitMonoid T := by
      refine hconst2 _ ?_
      rw [norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ h2k]
      linarith
    have h3 := (orbitMonoid T).mul_mem h1 (hpow2 k)
    have e : c • (1 : H →L[ℂ] H)
        = ((c / 2 ^ k) • (1 : H →L[ℂ] H)) * (((2 : ℂ) ^ k) • (1 : H →L[ℂ] H)) := by
      rw [smul_mul_smul_comm, one_mul, div_mul_cancel₀ _ (pow_ne_zero k two_ne_zero)]
    rw [e]
    exact h3
  -- all `T − μ`
  have hsub : ∀ μ : ℂ, T - μ • (1 : H →L[ℂ] H) ∈ orbitMonoid T := by
    intro μ
    by_cases hμ : ‖μ‖ ≤ 1
    · have h1 := hab (-μ) 1 (by rw [norm_neg, norm_one]; linarith)
      have e : T - μ • (1 : H →L[ℂ] H) = (-μ) • (1 : H →L[ℂ] H) + (1 : ℂ) • T := by
        rw [one_smul, neg_smul]
        abel
      rw [e]
      exact h1
    · have hμ1 : 1 ≤ ‖μ‖ := (not_le.1 hμ).le
      have hμ0 : μ ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hμ1
        linarith
      have h1 := hab 1 (-μ⁻¹) (by
        rw [norm_neg, norm_one, norm_inv]
        have : ‖μ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ1
        linarith)
      have h3 := (orbitMonoid T).mul_mem (hconst (-μ)) h1
      have e : T - μ • (1 : H →L[ℂ] H)
          = ((-μ) • (1 : H →L[ℂ] H)) * ((1 : ℂ) • (1 : H →L[ℂ] H) + (-μ⁻¹) • T) := by
        rw [smul_mul_assoc, one_mul, smul_add, smul_smul, smul_smul, mul_one, neg_mul_neg,
          mul_inv_cancel₀ hμ0, one_smul, neg_smul]
        abel
      rw [e]
      exact h3
  -- products of linear factors
  have hroots : ∀ m : Multiset ℂ, aeval T (m.map fun a => X - C a).prod ∈ orbitMonoid T := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, map_one]
      exact (orbitMonoid T).one_mem
    | cons a m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
      refine (orbitMonoid T).mul_mem ?_ ih
      rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      exact hsub a
  -- every polynomial splits
  rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one]
  exact (orbitMonoid T).mul_mem (hconst _) (hroots _)

/-- *The hypercyclicity criterion.* Let $`T` be a bounded operator on a complex Hilbert space
$`H`. Assume that
1. for all non-zero $`x, y \in H` there is a polynomial $`p` with
   $`\langle y, p(T)x \rangle \ne 0`, and
2. $`ax + bTx \in \overline{\operatorname{Orb}}(T,x)` for all $`x \in H` and all
   $`a, b \in \mathbb C` with $`|a| + |b| \le 2`.

Then the orbit of every non-zero vector is dense in $`H`. -/
@[blueprint]
theorem dense_orbit_of (T : H →L[ℂ] H)
    (hcyc : ∀ x y : H, x ≠ 0 → y ≠ 0 → ∃ p : ℂ[X], ⟪y, aeval T p x⟫_ℂ ≠ 0)
    (hP1 : ∀ (x : H) (a b : ℂ), ‖a‖ + ‖b‖ ≤ 2 → a • x + b • T x ∈ closure (orbit T x)) :
    ∀ x : H, x ≠ 0 → Dense (orbit T x) := by
  intro x hx
  -- the cyclic subspace `ℂ[T] x`
  let M : Submodule ℂ H :=
    { carrier := {y | ∃ p : ℂ[X], aeval T p x = y}
      add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p + q, by rw [map_add, add_apply]⟩
      zero_mem' := ⟨0, by rw [map_zero, zero_apply]⟩
      smul_mem' := by
        rintro c _ ⟨p, rfl⟩
        exact ⟨c • p, by rw [map_smul, smul_apply]⟩ }
  have hM : (M : Set H) ⊆ closure (orbit T x) := by
    rintro _ ⟨p, rfl⟩
    exact aeval_mem_orbitMonoid T hP1 p x
  have hMc : (M.topologicalClosure : Set H) ⊆ closure (orbit T x) := by
    rw [Submodule.topologicalClosure_coe]
    exact closure_minimal hM isClosed_closure
  have hMtop : M.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    by_contra hy0
    obtain ⟨p, hp⟩ := hcyc x y hx hy0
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
