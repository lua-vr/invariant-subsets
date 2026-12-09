/-
`convex-ISP-05.tex`, §5.4: Proposition 5.5 (`prop:tower-SA`): the limit operator of a tower with (T6) is
super-fast approximable by nilpotents, with `N_n = \widehat t_n`, `M = 1`, `ℓ_n = n d_n²`.
-/
import Convex.SA
import Convex.TowerConstruction
import Convex.TowerThm

open Polynomial Module Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ConvexISP

open IspMinimal

namespace Tower

variable (P : Tower) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (J : ∀ n, P.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed P.ι J)

/-- The numbers $`\ell_n = n\,d_n^2` of Proposition 5.5. -/
@[blueprint]
def ell (n : ℕ) : ℝ := n * (P.d n : ℝ) ^ 2

theorem ell_pos {n : ℕ} (hn : 1 ≤ n) : 0 < P.ell n := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < P.d n := by exact_mod_cast P.d_pos n
  unfold ell; positivity

/-- The displayed estimate in the proof of Proposition 5.5: by (5.1) and (T6),
$$`\ell_n e^{\ell_n}\|T - \widehat t_n\| \le 2n\,d_n^2 e^{n d_n^2} e^{-2n d_n^2} = 2n\,d_n^2 e^{-n d_n^2} \le \frac{2}{e} \qquad (n \ge 1).` -/
@[blueprint]
theorem ell_mul_exp_mul_norm_le (h6 : P.T6) {n : ℕ} (hn : 1 ≤ n) :
    P.ell n * Real.exp (1 * P.ell n) * ‖P.limitOp J hJ - P.hat J hJ n (P.t n)‖ ≤ 2 / Real.exp 1 := by
  have hx := P.ell_pos hn
  set x := P.ell n with hxdef
  have h1 : ‖P.limitOp J hJ - P.hat J hJ n (P.t n)‖ ≤ 2 * Real.exp (-(2 * x)) := by
    refine (P.norm_limitOp_sub_hat_le J hJ n).trans ?_
    have := h6 n hn
    rw [show -(2 * (n : ℝ) * (P.d n : ℝ) ^ 2) = -(2 * x) by rw [hxdef, ell]; ring] at this
    linarith
  have h2 : x * Real.exp (1 * x) * (2 * Real.exp (-(2 * x))) = 2 * (x * Real.exp (-x)) := by
    have : Real.exp (1 * x) * Real.exp (-(2 * x)) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc x * Real.exp (1 * x) * (2 * Real.exp (-(2 * x)))
        = 2 * (x * (Real.exp (1 * x) * Real.exp (-(2 * x)))) := by ring
      _ = _ := by rw [this]
  -- `x e^{-x} ≤ 1/e`
  have h3 : x * Real.exp (-x) ≤ 1 / Real.exp 1 := by
    have h := Real.add_one_le_exp (x - 1)
    rw [sub_add_cancel, sub_eq_add_neg, Real.exp_add, Real.exp_neg 1] at h
    rw [Real.exp_neg, le_div_iff₀ (Real.exp_pos 1)]
    have hpos := Real.exp_pos x
    have : x * (Real.exp x)⁻¹ ≤ (Real.exp 1)⁻¹ := by
      rw [mul_inv_le_iff₀ hpos]; linarith
    calc x * (Real.exp x)⁻¹ * Real.exp 1 ≤ (Real.exp 1)⁻¹ * Real.exp 1 :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos 1).le
      _ = 1 := inv_mul_cancel₀ (Real.exp_pos 1).ne'
  calc x * Real.exp (1 * x) * ‖P.limitOp J hJ - P.hat J hJ n (P.t n)‖
      ≤ x * Real.exp (1 * x) * (2 * Real.exp (-(2 * x))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * (x * Real.exp (-x)) := h2
    _ ≤ 2 * (1 / Real.exp 1) := by linarith
    _ = 2 / Real.exp 1 := by ring

theorem two_div_exp_one_lt : 2 / Real.exp 1 < 1 := by
  rw [div_lt_one (Real.exp_pos 1)]
  have := Real.exp_one_gt_d9
  linarith

/-- Proposition 5.5, first assertion, with the data: for the limit operator $`T` of a tower
satisfying (T6), $`N_n = \widehat t_n`, $`d_n = \dim K_n`, $`M = 1` and $`\ell_n = n\,d_n^2`
($`n \ge 1`, index $`j = n - 1`) are data as in Definition 4.4. -/
@[blueprint]
theorem isSAData (h6 : P.T6) :
    IsSAData (P.limitOp J hJ) (fun j => P.hat J hJ (j + 1) (P.t (j + 1))) (fun j => P.d (j + 1)) 1
      (fun j => P.ell (j + 1)) where
  one_le_d j := P.d_pos _
  nilp j := P.hat_t_pow J hJ _
  le_M j := max_le (P.norm_limitOp_le J hJ) (P.norm_hat_t_le J hJ _)
  ℓ_pos j := P.ell_pos (by omega)
  approx j := (P.ell_mul_exp_mul_norm_le J hJ h6 (by omega)).trans two_div_exp_one_lt.le
  tendsto := by
    -- `ℓ_n / d_n² = n → ∞`
    have h : ∀ j : ℕ, P.ell (j + 1) / (P.d (j + 1) : ℝ) ^ 2 = (j : ℝ) + 1 := by
      intro j
      have h2 : (0 : ℝ) < P.d (j + 1) := by exact_mod_cast P.d_pos (j + 1)
      rw [ell]; field_simp; push_cast; ring
    simp only [h]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- Proposition 5.5, first assertion: $`T \in \mathrm{SA}(H)`. -/
@[blueprint]
theorem prop_tower_SA (h6 : P.T6) : SA (P.limitOp J hJ) := ⟨_, _, _, _, P.isSAData J hJ h6⟩

/-- Proposition 5.5: $`T` is quasinilpotent, by Lemma 4.5(b). -/
@[blueprint]
theorem prop_tower_quasinilpotent (h6 : P.T6) : Quasinilpotent (P.limitOp J hJ) :=
  (P.prop_tower_SA J hJ h6).quasinilpotent

/-- Proposition 5.5: $`\operatorname{Lat}(T) = \{\{0\}, H\}`, by Theorem 5.2; (T6) is not used. -/
@[blueprint]
theorem prop_tower_Ltriv : Ltriv (P.limitOp J hJ) := P.thm_tower J hJ

/-- Remark after Proposition 5.5: (T6) implies (T5) for $`n \ge 1`, since
$`2d_n\exp(-2n\,d_n^2) < 2^{-nd_n}`. -/
@[blueprint]
theorem T6_imp_T5 (h6 : P.T6) {n : ℕ} (hn : 1 ≤ n) :
    2 * (P.d n : ℝ) * P.τ (n + 1) ≤ (2 : ℝ)⁻¹ ^ (n * P.d n) := by
  have hd : (1 : ℝ) ≤ P.d n := by exact_mod_cast P.d_pos n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set d : ℝ := ((P.d n : ℕ) : ℝ) with hddef
  have h := h6 n hn
  -- `2d ≤ e^d`
  have e1 : 2 * d ≤ Real.exp d := by
    have h1 := Real.add_one_le_exp (d / 2)
    have h2 : Real.exp d = Real.exp (d / 2) * Real.exp (d / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    nlinarith [sq_nonneg (d / 2 - 1), Real.exp_pos (d / 2)]
  -- `e^{-nd} ≤ 2^{-nd}`
  have e2 : Real.exp (-((n : ℝ) * d)) ≤ (2 : ℝ)⁻¹ ^ (n * P.d n) := by
    have h1 : Real.exp (-1) ≤ (2 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
    have h2 : Real.exp (-((n : ℝ) * d)) = Real.exp (-1) ^ (n * P.d n) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [h2]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1 _
  have e3 : Real.exp d * Real.exp (-(2 * (n : ℝ) * d ^ 2)) ≤ Real.exp (-((n : ℝ) * d)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul hn' hd zero_le_one (by linarith : (0 : ℝ) ≤ n)]
  have hτ := P.τ_pos n
  calc 2 * d * P.τ (n + 1) ≤ Real.exp d * Real.exp (-(2 * (n : ℝ) * d ^ 2)) :=
        mul_le_mul e1 h hτ.le (Real.exp_pos _).le
    _ ≤ _ := e3.trans e2

end Tower

end ConvexISP
