/-
Appendix A of `subset.tex`, proof of Proposition A.2 (`prop:reis-cstep`): the norm of `S^c` as the
Euclidean norm of the bounds for its restrictions to three mutually orthogonal subspaces spanning `E`
(`JK`; the gaps and the heads of the rows `1 ≤ s < m`; the head of row `m`).
-/

import Subset.AppAPow

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

set_option linter.unusedSectionVars false

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)
open Hyp (tab tab_apply tab_single eq_tab ext_single)

/-- If the coordinates are divided into three classes and `‖A x‖ ≤ a_i ‖x‖` for the vectors `x`
supported in the class `i`, then `‖A‖ ≤ (a_0² + a_1² + a_2²)^{1/2}`. -/
theorem norm_le_sqrt_of_three {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : EuclideanSpace ℂ ι →L[ℂ] F) (k : ι → Fin 3)
    (a : Fin 3 → ℝ)
    (h : ∀ (i : Fin 3) (x : EuclideanSpace ℂ ι), (∀ p, k p ≠ i → x p = 0) → ‖A x‖ ≤ a i * ‖x‖) :
    ‖A‖ ≤ Real.sqrt (∑ i, a i ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  let y : Fin 3 → EuclideanSpace ℂ ι := fun i => WithLp.toLp 2 (fun p => if k p = i then x p else 0)
  have hy : ∀ i p, y i p = if k p = i then x p else 0 := fun i p => rfl
  have hsum : x = ∑ i, y i := by
    ext p
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [hy, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hnorm : ∑ i, ‖y i‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, hy]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (k p)]
    · rw [ite_eq_left rfl]
    · intro i _ hi
      rw [ite_eq_right (Ne.symm hi), norm_zero, zero_pow two_ne_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have h1 : ‖A x‖ ≤ ∑ i, a i * ‖y i‖ := by
    conv_lhs => rw [hsum, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i (y i) fun p hp => ?_)
    rw [hy, ite_eq_right hp]
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a (fun i => ‖y i‖)
  rw [hnorm, Real.sqrt_sq (norm_nonneg x)] at h2
  exact h1.trans h2

theorem tab_eq_zero_of {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (f : ι → F) (x : EuclideanSpace ℂ ι) (h : ∀ p, x p = 0 ∨ f p = 0) :
    tab f x = 0 := by
  rw [tab_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rcases h p with h' | h'
  · rw [h', zero_smul]
  · rw [h', smul_zero]

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

variable {t : K →L[ℂ] K} {e : K} {α β : ℂ} {ϱ ρ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊" => affGrid t e α β ϱ ρ Γ m γ c
local notation "hh" => d + 1

theorem affGrid_Ja_eq_zero (hdc : d ≤ c) (x : (𝔊).E)
    (h : ∀ p : Fin (𝔊).rstar × Fin (𝔊).c, (p.1 : ℕ) = 0 → (p.2 : ℕ) < d → x p = 0) :
    (𝔊).Ja 0 x = 0 := by
  rw [Grid.Ja_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : (i : ℕ) < (𝔊).c := lt_of_lt_of_le i.2 hdc
  rw [(𝔊).inner_φ_left (Nat.succ_pos m) hi, h _ rfl i.2, zero_smul]

/-- **The norm of `S^c`** (proof of Proposition A.2): the restrictions of `S^c` to `JK`, to the sum of
the gaps and of the heads of the rows `1 ≤ s < m`, and to the head of row `m` have norms at most
`‖S^c J‖`, `ϑ = 2ϱ` and `ϱ ‖Υ_m‖/G_m`; these subspaces are mutually orthogonal and span `E`, so
`‖S^c‖` is at most the Euclidean norm of the three bounds. -/
theorem norm_affGrid_Sc_le_sqrt (P : AffPar t e α β ϱ ρ Γ m γ c) :
    ‖(𝔊).S ^ c‖ ≤ Real.sqrt (‖((𝔊).S ^ c) ∘L (𝔊).J 0‖ ^ 2 + (2 * ϱ) ^ 2 +
      (ϱ * ‖(𝔊).Υ hh m‖ / convG Γ (2 * ϱ) m) ^ 2) := by
  classical
  have hc := P.c_ge
  have hdc : d ≤ c := by omega
  have hm := P.one_le_m
  let k : Fin (𝔊).rstar × Fin (𝔊).c → Fin 3 := fun p =>
    if (p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < d then 0 else if (p.1 : ℕ) = m ∧ (p.2 : ℕ) < d then 2 else 1
  have hk0 : ∀ p, (p.1 : ℕ) = 0 → (p.2 : ℕ) < d → k p = 0 := fun p h1 h2 => ite_eq_left ⟨h1, h2⟩
  have hk2 : ∀ p, (p.1 : ℕ) = m → (p.2 : ℕ) < d → k p = 2 := fun p h1 h2 => by
    show (if _ then _ else _) = _
    rw [ite_eq_right (fun h => by omega), ite_eq_left ⟨h1, h2⟩]
  have hk1 : ∀ p, ¬((p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < d) → ¬((p.1 : ℕ) = m ∧ (p.2 : ℕ) < d) → k p = 1 :=
    fun p h1 h2 => by
      show (if _ then _ else _) = _
      rw [ite_eq_right h1, ite_eq_right h2]
  have key := norm_le_sqrt_of_three ((𝔊).S ^ c) k
    ![‖((𝔊).S ^ c) ∘L (𝔊).J 0‖, 2 * ϱ, ϱ * ‖(𝔊).Υ hh m‖ / convG Γ (2 * ϱ) m] ?_
  · have e : ∑ i, (![‖((𝔊).S ^ c) ∘L (𝔊).J 0‖, 2 * ϱ,
        ϱ * ‖(𝔊).Υ hh m‖ / convG Γ (2 * ϱ) m] : Fin 3 → ℝ) i ^ 2 =
        ‖((𝔊).S ^ c) ∘L (𝔊).J 0‖ ^ 2 + (2 * ϱ) ^ 2 +
          (ϱ * ‖(𝔊).Υ hh m‖ / convG Γ (2 * ϱ) m) ^ 2 := by
      rw [Fin.sum_univ_three]; rfl
    rw [e] at key
    exact key
  have hS : ∀ x : (𝔊).E, ((𝔊).S ^ c) x = ((𝔊).S ^ c) ((𝔊).J 0 ((𝔊).Ja 0 x)) +
      affA' t e α β ϱ ρ Γ m γ c x + affL t e α β ϱ ρ Γ m γ c x := fun x => by
    conv_lhs => rw [affGrid_Sc_eq P]
    rfl
  have hL : ∀ x : (𝔊).E, affR t e α β ϱ ρ Γ m γ c x = 0 → affL t e α β ϱ ρ Γ m γ c x = 0 :=
    fun x hx => by
      rw [affL, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hx, map_zero, map_zero, smul_zero]
  intro i x hx
  fin_cases i
  · -- `JK`
    have hA : affA' t e α β ϱ ρ Γ m γ c x = 0 := by
      refine tab_eq_zero_of _ x fun p => ?_
      by_cases hp : (p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < d
      · right
        rw [ite_eq_left hp.2, ite_eq_left (Or.inl hp.1), Complex.ofReal_zero, zero_smul]
      · left
        refine hx p ?_
        by_cases hp2 : (p.1 : ℕ) = m ∧ (p.2 : ℕ) < d
        · rw [hk2 p hp2.1 hp2.2]; decide
        · rw [hk1 p hp hp2]; decide
    have hR : affR t e α β ϱ ρ Γ m γ c x = 0 := by
      refine tab_eq_zero_of _ x fun p => ?_
      by_cases hp2 : (p.1 : ℕ) = m ∧ (p.2 : ℕ) < d
      · left
        refine hx p ?_
        rw [hk2 p hp2.1 hp2.2]; decide
      · right
        rw [ite_eq_right hp2]
    rw [hS x, hA, hL x hR, add_zero, add_zero]
    have h1 := (((𝔊).S ^ c) ∘L (𝔊).J 0).le_opNorm ((𝔊).Ja 0 x)
    have h2 := (𝔊).norm_Ja_le 0 x
    have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (((𝔊).S ^ c) ∘L (𝔊).J 0))
    exact h1.trans h3
  · -- the gaps and the heads of the rows `1 ≤ s < m`
    have hJ : (𝔊).Ja 0 x = 0 := affGrid_Ja_eq_zero hdc x fun p h1 h2 => hx p (by
      rw [hk0 p h1 h2]; decide)
    have hR : affR t e α β ϱ ρ Γ m γ c x = 0 := by
      refine tab_eq_zero_of _ x fun p => ?_
      by_cases hp2 : (p.1 : ℕ) = m ∧ (p.2 : ℕ) < d
      · left
        refine hx p ?_
        rw [hk2 p hp2.1 hp2.2]; decide
      · right
        rw [ite_eq_right hp2]
    rw [hS x, hJ, map_zero, map_zero, zero_add, hL x hR, add_zero]
    exact ContinuousLinearMap.le_of_opNorm_le _ (norm_affA'_le P.one_lt_ϑ.le) x
  · -- the head of row `m`
    have hJ : (𝔊).Ja 0 x = 0 := affGrid_Ja_eq_zero hdc x fun p h1 h2 => hx p (by
      rw [hk0 p h1 h2]; decide)
    have hA : affA' t e α β ϱ ρ Γ m γ c x = 0 := by
      refine tab_eq_zero_of _ x fun p => ?_
      by_cases hp : (p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < d
      · left
        refine hx p ?_
        rw [hk0 p hp.1 hp.2]; decide
      · by_cases hp2 : (p.1 : ℕ) = m ∧ (p.2 : ℕ) < d
        · right
          rw [ite_eq_left hp2.2, ite_eq_left (Or.inr hp2.1), Complex.ofReal_zero, zero_smul]
        · left
          refine hx p ?_
          rw [hk1 p hp hp2]; decide
    rw [hS x, hJ, map_zero, map_zero, zero_add, hA, zero_add]
    exact ContinuousLinearMap.le_of_opNorm_le _ (norm_affL_le P) x

end Subset
