/-
§4 of `subset.tex`, proof of Proposition 4.1 (`prop:conversion`), "The row shift", second part:
the Cauchy–Schwarz step on the intermediate heads and (4.6) `eq:taper-error`.
-/

import Subset.ConvShift

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

set_option linter.unusedSectionVars false

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)
open Hyp (tab tab_apply tab_single eq_tab ext_single)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

variable {t : K →L[ℂ] K} {e : K}

namespace Grid

variable (G : Grid t e)

/-- The expansion of a vector in the coordinates, indexed by `ℕ × ℕ`. -/
theorem sum_range_inner_smul_φ (x : G.E) :
    ∑ r ∈ Finset.range G.rstar, ∑ i ∈ Finset.range G.c, ⟪G.φ r i, x⟫_ℂ • G.φ r i = x := by
  conv_rhs => rw [← G.sum_smul_φ x, Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range
    (fun r => ∑ i ∈ Finset.range G.c, ⟪G.φ r i, x⟫_ℂ • G.φ r i) G.rstar]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i => ⟪G.φ r i, x⟫_ℂ • G.φ r i) G.c]
  exact Finset.sum_congr rfl fun i _ => by rw [G.inner_φ_left r.2 i.2]

/-- The norm of a vector in the coordinates, indexed by `ℕ × ℕ`. -/
theorem sum_range_norm_inner_sq (x : G.E) :
    ∑ r ∈ Finset.range G.rstar, ∑ i ∈ Finset.range G.c, ‖⟪G.φ r i, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range
    (fun r => ∑ i ∈ Finset.range G.c, ‖⟪G.φ r i, x⟫_ℂ‖ ^ 2) G.rstar]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i => ‖⟪G.φ r i, x⟫_ℂ‖ ^ 2) G.c]
  exact Finset.sum_congr rfl fun i _ => by rw [G.inner_φ_left r.2 i.2]

end Grid

variable {q : ℂ[X]} {ϑ τ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊" => convGrid t e q ϑ τ Γ m γ c
local notation "hh" => d + convL q
local notation "𝔄" => convA t e q ϑ τ Γ m γ c

/-- The restriction of `S^c - A` to the head of a row `1 ≤ s < m` has norm at most `M K₁/(m - 1)`:
for `y` in the span of `e'_0, …, e'_{d-1}`, the vector `-(1/((m-1) G_s)) Υ_s q(F) y` has norm at most
`(M K₁/(m - 1)) ‖y‖` (by (4.2) and (4.4)). -/
theorem norm_head_error_le (P : ConvPar t e q ϑ τ Γ m γ c) (h43 : γ * rho τ d ^ hh ≤ Γ)
    (hΓ1 : Γ ≤ 1) (hM : dnorm q < ϑ) {s : ℕ} (hs1 : 1 ≤ s) (hs : s < m)
    (y : EuclideanSpace ℂ (Fin hh)) :
    ‖((-(1 / (((m : ℝ) - 1) * convG Γ ϑ s)) : ℝ) : ℂ) • (𝔊).Υ hh s (aeval (truncShift hh) q y)‖ ≤
      dnorm q * convK₁ t e q ϑ Γ / ((m : ℝ) - 1) * ‖y‖ := by
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast P.two_le_m
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hG := convG_pos P.Γ_pos P.ϑ_pos s
  have hK := convK₁_pos t e P.ϑ_pos hM P.Γ_pos
  have h1 : ‖(𝔊).Υ hh s (aeval (truncShift hh) q y)‖ ≤
      convK₁ t e q ϑ Γ * convG Γ ϑ s * (dnorm q * ‖y‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (norm_convΥ_le P h43 hΓ1 hM hs1 hs.le)
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_aeval_truncShift_le _ q) (norm_nonneg _)))
      (norm_nonneg _) (mul_nonneg hK.le hG.le))
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  calc 1 / (((m : ℝ) - 1) * convG Γ ϑ s) * ‖(𝔊).Υ hh s (aeval (truncShift hh) q y)‖
      ≤ 1 / (((m : ℝ) - 1) * convG Γ ϑ s) * (convK₁ t e q ϑ Γ * convG Γ ϑ s * (dnorm q * ‖y‖)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = dnorm q * convK₁ t e q ϑ Γ / ((m : ℝ) - 1) * ‖y‖ := by
        field_simp

/-- The Cauchy–Schwarz step: on the orthogonal complement of the old head, `S^c - A` has norm at most
`M K₁/√(m - 1)` (it vanishes on the gaps and on the last head, and the `m - 1` intermediate heads are
mutually orthogonal). -/
theorem norm_Sc_sub_convA_apply_le (P : ConvPar t e q ϑ τ Γ m γ c) (h43 : γ * rho τ d ^ hh ≤ Γ)
    (hΓ1 : Γ ≤ 1) (hM : dnorm q < ϑ) {x : (𝔊).E} (hx : (𝔊).Ja 0 x = 0) :
    ‖((𝔊).S ^ c - 𝔄) x‖ ≤ dnorm q * convK₁ t e q ϑ Γ / Real.sqrt ((m : ℝ) - 1) * ‖x‖ := by
  have hm2 := P.two_le_m
  have hc := P.lt_c
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast P.two_le_m
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hK := convK₁_pos t e P.ϑ_pos hM P.Γ_pos
  have hM0 := dnorm_nonneg q
  set cx : ℕ → ℕ → ℂ := fun r i => ⟪(𝔊).φ r i, x⟫_ℂ with hcx
  set y : ℕ → EuclideanSpace ℂ (Fin hh) := fun r =>
    ∑ i ∈ Finset.range c, if i < d then cx r i • stdv hh i else 0 with hy
  set C₀ : ℝ := dnorm q * convK₁ t e q ϑ Γ / ((m : ℝ) - 1) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  -- the coordinates of `x` on the old head vanish
  have hx0 : ∀ i, i < d → cx 0 i = 0 := by
    intro i hi
    have h1 : ∀ r ∈ (𝔊).copies, (𝔊).Ja r x = 0 := by
      intro r hr
      rw [convGrid_copies, Finset.mem_singleton] at hr
      rw [hr]
      exact hx
    have h2 := (𝔊).coord_eq_zero_of_Ja h1 (r := ⟨0, Nat.succ_pos m⟩) (s := 1) rfl
      (i := ⟨i, show i < c by omega⟩) hi
    rw [hcx]
    show ⟪(𝔊).φ 0 i, x⟫_ℂ = 0
    rw [(𝔊).inner_φ_left (Nat.succ_pos m) (show i < c by omega)]
    exact h2
  -- the action on the coordinates
  have hB : ∀ r ∈ Finset.range (m + 1), ∀ i ∈ Finset.range c,
      cx r i • ((𝔊).S ^ c - 𝔄) ((𝔊).φ r i) =
        if 1 ≤ r ∧ r < m then
          (if i < d then cx r i • (((-(1 / (((m : ℝ) - 1) * convG Γ ϑ r)) : ℝ) : ℂ) •
            (𝔊).Υ hh r (aeval (truncShift hh) q (stdv hh i))) else 0)
        else 0 := by
    intro r hr i hi
    rw [Finset.mem_range] at hr hi
    rw [_root_.sub_apply]
    by_cases hid : i < d
    · by_cases hr0 : r = 0
      · rw [hr0, hx0 i hid, zero_smul, ite_eq_right (by omega)]
      · by_cases hrm : r < m
        · rw [ite_eq_left ⟨by omega, hrm⟩, ite_eq_left hid, convGrid_Sc_head P (by omega) hrm hid]
        · have hrm' : r = m := by omega
          rw [ite_eq_right (by omega), hrm', convGrid_Sc_last P hid, sub_self, smul_zero]
    · rw [convGrid_Sc_gap P (by omega) (not_lt.1 hid) hi, sub_self, smul_zero]
      split_ifs <;> rfl
  have hBx : ((𝔊).S ^ c - 𝔄) x = ∑ r ∈ Finset.range (m + 1),
      if 1 ≤ r ∧ r < m then (((-(1 / (((m : ℝ) - 1) * convG Γ ϑ r)) : ℝ) : ℂ) •
        (𝔊).Υ hh r (aeval (truncShift hh) q (y r))) else 0 := by
    have h1 : x = ∑ r ∈ Finset.range (m + 1), ∑ i ∈ Finset.range c, cx r i • (𝔊).φ r i :=
      ((𝔊).sum_range_inner_smul_φ x).symm
    conv_lhs => rw [h1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [map_sum]
    simp only [map_smul]
    rw [Finset.sum_congr rfl (hB r hr)]
    by_cases hr1 : 1 ≤ r ∧ r < m
    · rw [ite_eq_left hr1, hy]
      simp only [ite_eq_left hr1, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [map_smul, map_smul, smul_comm]
      · rw [map_zero, map_zero, smul_zero]
    · rw [ite_eq_right hr1]
      simp only [ite_eq_right hr1, Finset.sum_const_zero]
  -- the size of the pieces
  have hynorm : ∀ r, ‖y r‖ ^ 2 ≤ ∑ i ∈ Finset.range c, ‖cx r i‖ ^ 2 := by
    intro r
    rw [hy]
    show ‖∑ i ∈ Finset.range c, (if i < d then cx r i • stdv hh i else 0)‖ ^ 2 ≤ _
    rw [Hyp.norm_sq_sum_of_orth]
    · refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · rw [norm_smul]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_of_le_one_right (norm_nonneg _) (norm_stdv_le _ _)) 2
      · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    · intro i _ j _ hij
      split_ifs
      · rw [inner_smul_left, inner_smul_right, inner_stdv, ite_eq_right (fun h => hij h.1), mul_zero,
          mul_zero]
      · exact inner_zero_right _
      · exact inner_zero_left _
      · exact inner_zero_left _
  set F : Finset ℕ := (Finset.range (m + 1)).filter fun r => 1 ≤ r ∧ r < m with hF
  have hFcard : (F.card : ℝ) ≤ (m : ℝ) - 1 := by
    have h1 : F ⊆ Finset.Ico 1 m := fun r hr => by
      rw [hF, Finset.mem_filter] at hr
      exact Finset.mem_Ico.2 hr.2
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Ico] at h2
    have h3 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← h3]
    exact_mod_cast h2
  have hsum : ∑ r ∈ F, ‖y r‖ ≤ Real.sqrt ((m : ℝ) - 1) * ‖x‖ := by
    refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hm1.le]
    refine (sq_sum_le_card_mul_sum_sq (s := F) (f := fun r => ‖y r‖)).trans ?_
    have h1 : ∑ r ∈ F, ‖y r‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← (𝔊).sum_range_norm_inner_sq x]
      refine (Finset.sum_le_sum fun r _ => hynorm r).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact mul_le_mul hFcard h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm1.le
  rw [hBx]
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∀ r ∈ Finset.range (m + 1),
      ‖(if 1 ≤ r ∧ r < m then (((-(1 / (((m : ℝ) - 1) * convG Γ ϑ r)) : ℝ) : ℂ) •
        (𝔊).Υ hh r (aeval (truncShift hh) q (y r))) else 0 : (𝔊).E)‖ ≤
      if 1 ≤ r ∧ r < m then C₀ * ‖y r‖ else 0 := by
    intro r _
    split_ifs with hr1
    · exact norm_head_error_le P h43 hΓ1 hM hr1.1 hr1.2 _
    · rw [norm_zero]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum hC₀0).trans (le_of_eq ?_)
  have hs : Real.sqrt ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1) = (m : ℝ) - 1 :=
    Real.mul_self_sqrt hm1.le
  have hs0 : Real.sqrt ((m : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.2 hm1).ne'
  rw [hC₀, ← mul_assoc]
  congr 1
  rw [div_mul_eq_mul_div, div_eq_div_iff hm1.ne' hs0, mul_assoc, hs]

/-- **Eq. (4.6)** (`eq:taper-error`): under (4.3),
`‖S^c - A‖ ≤ κ (Γ + γ ρ^h |q|₁) + M K₁/√(m - 1)`. -/
theorem norm_Sc_sub_convA_le (P : ConvPar t e q ϑ τ Γ m γ c) (h43 : γ * rho τ d ^ hh ≤ Γ)
    (hΓ1 : Γ ≤ 1) (hM : dnorm q < ϑ) :
    ‖(𝔊).S ^ c - 𝔄‖ ≤ κ t e * (Γ + γ * rho τ d ^ hh * l1 q)
      + dnorm q * convK₁ t e q ϑ Γ / Real.sqrt ((m : ℝ) - 1) := by
  have hc := P.lt_c
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast P.two_le_m
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hK := convK₁_pos t e P.ϑ_pos hM P.Γ_pos
  have hM0 := dnorm_nonneg q
  have ha : 0 ≤ κ t e * (Γ + γ * rho τ d ^ hh * l1 q) :=
    (norm_nonneg _).trans (norm_Sc_sub_convA_comp_J_le P)
  have hb : 0 ≤ dnorm q * convK₁ t e q ϑ Γ / Real.sqrt ((m : ℝ) - 1) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg ha hb) fun x => ?_
  set x' := x - (𝔊).J 0 ((𝔊).Ja 0 x) with hx'
  have hJa : (𝔊).Ja 0 x' = 0 := by
    rw [hx', map_sub, (𝔊).Ja_J (Nat.succ_pos m) (show d ≤ c by omega), sub_self]
  have horth : ⟪(𝔊).J 0 ((𝔊).Ja 0 x), x'⟫_ℂ = 0 := by
    rw [(𝔊).inner_J_left, hJa, inner_zero_right]
  have hxx : x = (𝔊).J 0 ((𝔊).Ja 0 x) + x' := by rw [hx', add_sub_cancel]
  have hx'le : ‖x'‖ ≤ ‖x‖ := by
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [← hxx] at h1
    rw [mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _), h1]
    exact le_add_of_nonneg_left (mul_self_nonneg _)
  have h1 : ‖((𝔊).S ^ c - 𝔄) ((𝔊).J 0 ((𝔊).Ja 0 x))‖ ≤
      κ t e * (Γ + γ * rho τ d ^ hh * l1 q) * ‖x‖ :=
    ((((𝔊).S ^ c - 𝔄) ∘L (𝔊).J 0).le_opNorm _).trans
      (mul_le_mul (norm_Sc_sub_convA_comp_J_le P) ((𝔊).norm_Ja_le 0 x) (norm_nonneg _) ha)
  have h2 : ‖((𝔊).S ^ c - 𝔄) x'‖ ≤
      dnorm q * convK₁ t e q ϑ Γ / Real.sqrt ((m : ℝ) - 1) * ‖x‖ :=
    (norm_Sc_sub_convA_apply_le P h43 hΓ1 hM hJa).trans (mul_le_mul_of_nonneg_left hx'le hb)
  conv_lhs => rw [hxx, map_add]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add h1 h2

end Subset
