/-
§4 of `subset.tex`, proof of Proposition 4.1 (`prop:conversion`), "The size of the rows":
the maps `Υ_s, Δ_s : ℂ^h → E` (`h = d + l`), the recursion `Υ_s = w_s Υ_{s-1} q(F) Π_d + Δ_s`,
the bounds `‖Δ_s‖ ≤ G_s`, `‖Υ_0‖ ≤ κ' + 1` under (4.3) `eq:eps-small`, and (4.4) `eq:K1`.
-/

import Subset.ConvGrid
import Subset.ConvQF

open Polynomial Module
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)
open Hyp (tab tab_apply tab_single eq_tab ext_single)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

theorem inner_stdv (h i j : ℕ) :
    ⟪stdv h i, stdv h j⟫_ℂ = if i = j ∧ i < h then 1 else 0 := by
  by_cases hi : i < h
  · rw [stdv_of_lt hi, EuclideanSpace.inner_single_left, map_one, one_mul,
      stdv_apply]
    by_cases hij : j = i
    · rw [ite_eq_left hij, ite_eq_left ⟨hij.symm, hi⟩]
    · rw [ite_eq_right hij, ite_eq_right (fun h' => hij h'.1.symm)]
  · rw [stdv, dite_eq_right hi, inner_zero_left, ite_eq_right (fun h' => hi h'.2)]

theorem norm_stdv_le (h i : ℕ) : ‖stdv h i‖ ≤ 1 := by
  by_cases hi : i < h
  · rw [stdv_of_lt hi, PiLp.norm_single, norm_one]
  · rw [stdv, dite_eq_right hi, norm_zero]
    exact zero_le_one

theorem norm_stdv {h i : ℕ} (hi : i < h) : ‖stdv h i‖ = 1 := by
  rw [stdv_of_lt hi, PiLp.norm_single, norm_one]

/-- The projection `Π_n` of `ℂ^h` onto the span of `e'_0, …, e'_{n-1}`. -/
def headProj (h n : ℕ) : EuclideanSpace ℂ (Fin h) →L[ℂ] EuclideanSpace ℂ (Fin h) :=
  tab fun i : Fin h => if (i : ℕ) < n then stdv h i else 0

theorem headProj_stdv (h n : ℕ) {i : ℕ} (hi : i < h) :
    headProj h n (stdv h i) = if i < n then stdv h i else 0 := by
  rw [stdv_of_lt hi, headProj, tab_single, ← stdv_of_lt hi]

theorem norm_headProj_le (h n : ℕ) : ‖headProj h n‖ ≤ 1 := by
  refine Hyp.norm_tab_le_of_orth _ 1 zero_le_one (fun p => ?_) (fun p p' hp => ?_)
  · split_ifs
    · exact norm_stdv_le _ _
    · rw [norm_zero]; exact zero_le_one
  · split_ifs
    · rw [inner_stdv, ite_eq_right (fun h' => hp (Fin.ext h'.1))]
    · exact inner_zero_right _
    · exact inner_zero_left _
    · exact inner_zero_left _

section

variable {t : K →L[ℂ] K} {e : K}

namespace Grid

variable (G : Grid t e)

/-- A diagonal map `e'_i ↦ c_i φ_{s,i}` from `ℂ^h` into row `s` has norm at most `max |c_i|`. -/
theorem norm_tab_smul_φ_le {h : ℕ} (s : ℕ) (cf : Fin h → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hcf : ∀ i, |cf i| ≤ C) :
    ‖tab (fun i : Fin h => ((cf i : ℝ) : ℂ) • G.φ s i)‖ ≤ C := by
  refine Hyp.norm_tab_le_of_orth _ C hC (fun p => ?_) (fun p p' hp => ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (hcf p) (G.norm_φ_le _ _) (norm_nonneg _) hC).trans (by rw [mul_one])
  · rw [inner_smul_left, inner_smul_right, G.inner_φ_φ,
      ite_eq_right (fun h' => hp (Fin.ext h'.2.1)), mul_zero, mul_zero]

/-- The map `Υ_s : ℂ^h → E`, `Υ_s e'_i = h_{s,i}`. -/
def Υ (h s : ℕ) : EuclideanSpace ℂ (Fin h) →L[ℂ] G.E := tab fun i : Fin h => G.h s i

theorem Υ_stdv {h : ℕ} (s : ℕ) {i : ℕ} (hi : i < h) : G.Υ h s (stdv h i) = G.h s i := by
  rw [stdv_of_lt hi, Υ, tab_single]

/-- `‖h_{s,i}‖ ≤ ‖Υ_s‖` for `i < h`. -/
theorem norm_h_le_norm_Υ {h : ℕ} (s : ℕ) {i : ℕ} (hi : i < h) : ‖G.h s i‖ ≤ ‖G.Υ h s‖ := by
  rw [← G.Υ_stdv s hi]
  exact ((G.Υ h s).le_opNorm _).trans (by rw [norm_stdv hi, mul_one])

end Grid

variable {q : ℂ[X]} {ϑ τ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊" => convGrid t e q ϑ τ Γ m γ c
local notation "hh" => d + convL q

variable (t e q ϑ τ Γ m γ c) in
/-- The map `Δ_s : ℂ^h → E`: `Δ_s e'_i = G_s φ_{s,i}` for `i < d` and `γ ρ^i φ_{s,i}` for `d ≤ i < h`. -/
def convΔ (s : ℕ) : EuclideanSpace ℂ (Fin hh) →L[ℂ] (𝔊).E :=
  tab fun i : Fin hh =>
    ((if (i : ℕ) < d then convG Γ ϑ s else γ * rho τ d ^ (i : ℕ) : ℝ) : ℂ) • (𝔊).φ s i

/-- The recursion of the rows: `Υ_s = w_s Υ_{s-1} q(F) Π_d + Δ_s` for `1 ≤ s ≤ m`. -/
theorem convΥ_succ {s : ℕ} (hs : s + 1 ≤ m) :
    (𝔊).Υ hh (s + 1) = (convW m (s + 1) : ℂ) •
        ((𝔊).Υ hh s ∘L aeval (truncShift hh) q ∘L headProj hh d)
      + convΔ t e q ϑ τ Γ m γ c (s + 1) := by
  refine ext_single _ _ fun i => ?_
  rw [← stdv_of_lt i.2, (𝔊).Υ_stdv _ i.2, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, headProj_stdv _ _ i.2]
  have hΔ : convΔ t e q ϑ τ Γ m γ c (s + 1) (stdv hh i) =
      ((if (i : ℕ) < d then convG Γ ϑ (s + 1) else γ * rho τ d ^ (i : ℕ) : ℝ) : ℂ)
        • (𝔊).φ (s + 1) i := by
    rw [stdv_of_lt i.2, convΔ, tab_single]
  rw [hΔ]
  by_cases hi : (i : ℕ) < d
  · rw [ite_eq_left hi, ite_eq_left hi, convGrid_h_succ hs hi,
      aeval_truncShift_stdv _ q (natDegree_le_convL q), map_psum]
    congr 2
    refine psum_congr _ _ fun j hj => ?_
    rw [(𝔊).Υ_stdv _ (by omega)]
  · rw [ite_eq_right hi, ite_eq_right hi, map_zero, map_zero, smul_zero, zero_add,
      convGrid_h_gap hs (not_lt.1 hi)]

/-- Under (4.3) `eq:eps-small` (`γ ρ^h ≤ Γ`): `‖Δ_s‖ ≤ G_s`. -/
theorem norm_convΔ_le (P : ConvPar t e q ϑ τ Γ m γ c) (h43 : γ * rho τ d ^ hh ≤ Γ) (s : ℕ) :
    ‖convΔ t e q ϑ τ Γ m γ c s‖ ≤ convG Γ ϑ s := by
  have hG := convG_pos P.Γ_pos P.ϑ_pos s
  refine (𝔊).norm_tab_smul_φ_le s _ _ hG.le fun i => ?_
  split_ifs with hi
  · rw [abs_of_pos hG]
  · rw [abs_of_pos (mul_pos P.γ_pos (pow_pos P.ρ_pos _))]
    refine le_trans ?_ (h43.trans (le_convG P.Γ_pos.le P.one_lt_ϑ.le s))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one_le_ρ i.2.le) P.γ_pos.le

/-- Under (4.3) `eq:eps-small` (`γ ρ^h ≤ Γ ≤ 1`): `‖Υ_0‖ ≤ κ' + 1`. -/
theorem norm_convΥ_zero_le (P : ConvPar t e q ϑ τ Γ m γ c) (h43 : γ * rho τ d ^ hh ≤ Γ)
    (hΓ1 : Γ ≤ 1) : ‖(𝔊).Υ hh 0‖ ≤ κ' t e + 1 := by
  have hsplit : (𝔊).Υ hh 0 =
      tab (fun i : Fin hh => if (i : ℕ) < d then (𝔊).J 0 ((t ^ (i : ℕ)) e) else 0) +
      tab (fun i : Fin hh =>
        ((if (i : ℕ) < d then 0 else γ * rho τ d ^ (i : ℕ) : ℝ) : ℂ) • (𝔊).φ 0 i) := by
    refine ext_single _ _ fun i => ?_
    rw [Grid.Υ, _root_.add_apply, tab_single, tab_single, tab_single]
    by_cases hi : (i : ℕ) < d
    · rw [ite_eq_left hi, ite_eq_left hi, convGrid_h_zero hi, Complex.ofReal_zero, zero_smul,
        add_zero]
    · rw [ite_eq_right hi, ite_eq_right hi, zero_add, convGrid_h_gap (Nat.zero_le m) (not_lt.1 hi)]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Hyp.norm_tab_le_sum _).trans ?_
    have h1 : ∑ p : Fin hh, ‖(if (p : ℕ) < d then (𝔊).J 0 ((t ^ (p : ℕ)) e) else 0 : (𝔊).E)‖ ≤
        ∑ p ∈ Finset.range hh, if p < d then ‖(t ^ p) e‖ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun p => if p < d then ‖(t ^ p) e‖ else 0) hh]
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs
      · exact (𝔊).norm_J_le 0 _
      · rw [norm_zero]
    refine h1.trans ?_
    rw [← Finset.sum_filter, κ', Fin.sum_univ_eq_sum_range (fun p => ‖(t ^ p) e‖) d]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => norm_nonneg _
    exact Finset.mem_range.2 (Finset.mem_filter.1 hp).2
  · refine (𝔊).norm_tab_smul_φ_le 0 _ 1 zero_le_one fun i => ?_
    split_ifs with hi
    · rw [abs_zero]; exact zero_le_one
    · rw [abs_of_pos (mul_pos P.γ_pos (pow_pos P.ρ_pos _))]
      refine le_trans ?_ (h43.trans hΓ1)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one_le_ρ i.2.le) P.γ_pos.le

/-- The step of the induction for (4.4): `‖Υ_s‖ ≤ M ‖Υ_{s-1}‖ + G_s`, `M = ‖q‖_𝔻`, `1 ≤ s ≤ m`. -/
theorem norm_convΥ_succ_le (P : ConvPar t e q ϑ τ Γ m γ c) (h43 : γ * rho τ d ^ hh ≤ Γ) {s : ℕ}
    (hs : s + 1 ≤ m) :
    ‖(𝔊).Υ hh (s + 1)‖ ≤ dnorm q * ‖(𝔊).Υ hh s‖ + convG Γ ϑ (s + 1) := by
  rw [convΥ_succ hs]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_convΔ_le P h43 _))
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (convW_nonneg P.two_le_m hs)]
  have h1 : ‖(𝔊).Υ hh s ∘L aeval (truncShift hh) q ∘L headProj hh d‖ ≤
      ‖(𝔊).Υ hh s‖ * (dnorm q * 1) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_aeval_truncShift_le _ q)
        (norm_headProj_le _ _) (norm_nonneg _) (dnorm_nonneg q))) (norm_nonneg _))
  calc convW m (s + 1) * ‖(𝔊).Υ hh s ∘L aeval (truncShift hh) q ∘L headProj hh d‖
      ≤ 1 * (‖(𝔊).Υ hh s‖ * (dnorm q * 1)) :=
        mul_le_mul (convW_le_one P.two_le_m (Nat.succ_pos s)) h1 (norm_nonneg _) zero_le_one
    _ = dnorm q * ‖(𝔊).Υ hh s‖ := by ring

/-- The constant `K₁ = ϑ (κ' + 1)/Γ + 1/(1 - M/ϑ)` of (4.4) `eq:K1`, `M = ‖q‖_𝔻`. -/
def convK₁ (t : K →L[ℂ] K) (e : K) (q : ℂ[X]) (ϑ Γ : ℝ) : ℝ :=
  ϑ * (κ' t e + 1) / Γ + 1 / (1 - dnorm q / ϑ)

theorem convK₁_pos (t : K →L[ℂ] K) (e : K) {q : ℂ[X]} {ϑ Γ : ℝ} (hϑ : 0 < ϑ) (hM : dnorm q < ϑ)
    (hΓ : 0 < Γ) : 0 < convK₁ t e q ϑ Γ := by
  have h1 : dnorm q / ϑ < 1 := (div_lt_one hϑ).2 hM
  have h2 := κ'_nonneg (t := t) (e := e)
  have h3 : 0 < 1 - dnorm q / ϑ := by linarith
  rw [convK₁]
  positivity

/-- **Eq. (4.4)** (`eq:K1`): under (4.3), `‖Υ_s‖ / G_s ≤ K₁` for `1 ≤ s ≤ m`
(stated as `‖Υ_s‖ ≤ K₁ G_s`). -/
theorem norm_convΥ_le (P : ConvPar t e q ϑ τ Γ m γ c) (h43 : γ * rho τ d ^ hh ≤ Γ) (hΓ1 : Γ ≤ 1)
    (hM : dnorm q < ϑ) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ m) :
    ‖(𝔊).Υ hh s‖ ≤ convK₁ t e q ϑ Γ * convG Γ ϑ s := by
  have hϑ := P.ϑ_pos
  have hΓ := P.Γ_pos
  have hM0 := dnorm_nonneg q
  have hκ := κ'_nonneg (t := t) (e := e)
  have h1 : dnorm q / ϑ < 1 := (div_lt_one hϑ).2 hM
  have h3 : 0 < 1 - dnorm q / ϑ := by linarith
  have hb : 1 ≤ 1 / (1 - dnorm q / ϑ) := by
    rw [le_div_iff₀ h3]
    have : 0 ≤ dnorm q / ϑ := div_nonneg hM0 hϑ.le
    linarith
  induction s, hs1 using Nat.le_induction with
  | base =>
    have h0 := norm_convΥ_succ_le P h43 (s := 0) (by have := P.two_le_m; omega)
    have h00 := norm_convΥ_zero_le P h43 hΓ1
    rw [convG_one] at h0 ⊢
    have e1 : convK₁ t e q ϑ Γ * Γ = ϑ * (κ' t e + 1) + 1 / (1 - dnorm q / ϑ) * Γ := by
      rw [convK₁]
      field_simp
    rw [e1]
    have h4 : dnorm q * ‖(𝔊).Υ hh 0‖ ≤ ϑ * (κ' t e + 1) :=
      mul_le_mul hM.le h00 (norm_nonneg _) hϑ.le
    have h5 : Γ ≤ 1 / (1 - dnorm q / ϑ) * Γ := le_mul_of_one_le_left hΓ.le hb
    linarith
  | succ s hs1 ih =>
    have h0 := norm_convΥ_succ_le P h43 hs
    have ih' := ih (by omega)
    rw [convG_succ Γ ϑ hs1]
    have hG := convG_pos hΓ hϑ s
    set K₁ := convK₁ t e q ϑ Γ with hK
    have hK1 : dnorm q / ϑ * K₁ + 1 ≤ K₁ := by
      have e2 : K₁ = ϑ * (κ' t e + 1) / Γ + 1 / (1 - dnorm q / ϑ) := rfl
      have e3 : dnorm q / ϑ * (1 / (1 - dnorm q / ϑ)) + 1 = 1 / (1 - dnorm q / ϑ) := by
        field_simp
        ring
      have e4 : dnorm q / ϑ * (ϑ * (κ' t e + 1) / Γ) ≤ ϑ * (κ' t e + 1) / Γ :=
        mul_le_of_le_one_left (by positivity) h1.le
      rw [e2, mul_add]
      linarith
    calc ‖(𝔊).Υ hh (s + 1)‖ ≤ dnorm q * ‖(𝔊).Υ hh s‖ + convG Γ ϑ (s + 1) := h0
      _ ≤ dnorm q * (K₁ * convG Γ ϑ s) + ϑ * convG Γ ϑ s := by
          rw [convG_succ Γ ϑ hs1]
          exact add_le_add_left (mul_le_mul_of_nonneg_left ih' hM0) _
      _ = (dnorm q / ϑ * K₁ + 1) * (ϑ * convG Γ ϑ s) := by
          field_simp
      _ ≤ K₁ * (ϑ * convG Γ ϑ s) := mul_le_mul_of_nonneg_right hK1 (by positivity)

end

end Subset
