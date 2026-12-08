/-
Appendix A of `subset.tex`, Proposition A.5 (`prop:single-fan`): the proof.

`Subset.single_fan`, with the output structure `FanOut` of `Subset/AppALimit.lean`. The proof is the paper's: the grid `fanGrid` of
`Subset/AppAFanGrid.lean` with `ρ = (1 + τ)^{1/(2d)}`, the estimates of `Subset/AppAFanPow.lean`,
and Lemma 2.2 (`Grid.Low`); first `u` is chosen small, then `c` large.
-/

import Subset.AppALimit
import Subset.AppAFanPow

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

/-- The choice of `u` in the proof of Proposition A.5: all the terms which are `O(u)` are small. -/
theorem exists_fan_u {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ a * u ≤ ε := by
  have ha1 : 0 < a + 1 := by linarith
  refine ⟨min 1 (ε / (a + 1)), lt_min one_pos (div_pos hε ha1), min_le_left _ _, ?_⟩
  have h1 : min 1 (ε / (a + 1)) ≤ ε / (a + 1) := min_le_right _ _
  have h2 : 0 < min 1 (ε / (a + 1)) := lt_min one_pos (div_pos hε ha1)
  rw [le_div_iff₀ ha1] at h1
  nlinarith

/-- **Proposition A.5** (`prop:single-fan`). Let `(K, t, e)` be a block of dimension `d ≥ 2`, `f` a
polynomial of degree at most `d` with `f(0) = 0`, `0 < τ, η ≤ 1` and `ξ > 0`. For all sufficiently large
`c` there are a space `E` of dimension `d c`, an isometry `J : K → E`, a block `(E, S, J e)` and an
operator `D` on `E` such that `J K` reduces `D` with `D J = J t`, `‖S − D‖₁ ≤ ξ`, the estimates
(2.8)–(2.11) hold, `‖S^c J − J f(t)‖ ≤ η`, `(S^*)^c J = J f(t)^*`, and
`max{1, ‖f(t)‖} ≤ ‖S^c‖ ≤ max{1, ‖f(t)‖} + η`. -/
theorem single_fan (t : K →L[ℂ] K) (e : K) (hb : IsBlock t e) (hd : 2 ≤ finrank ℂ K) (f : ℂ[X])
    (hf : f.natDegree ≤ finrank ℂ K) (hf0 : f.eval 0 = 0) {τ η ξ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (hξ : 0 < ξ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → Nonempty (FanOut t e f τ η ξ c) := by
  have hd0 : 0 < 2 * d := by omega
  -- `ρ = (1 + τ)^{1/(2d)}`
  obtain ⟨ρ, hρ1, hρpow⟩ : ∃ ρ : ℝ, 1 < ρ ∧ ρ ^ (2 * d) = 1 + τ :=
    ⟨(1 + τ) ^ (((2 * d : ℕ) : ℝ)⁻¹), Real.one_lt_rpow (by linarith) (by positivity),
      Real.rpow_inv_natCast_pow (by linarith) hd0.ne'⟩
  have hρd : ρ ^ d ≤ 1 + τ := (pow_le_pow_right₀ hρ1.le (by omega)).trans hρpow.le
  have hl := l1_nonneg f
  have hκ := κ_nonneg (t := t) (e := e)
  have hκ' := κ'_nonneg (t := t) (e := e)
  have hB : 1 ≤ lowB t τ := by
    have := le_lowB (t := t) τ
    linarith
  have hdR : (0 : ℝ) ≤ ((d : ℕ) : ℝ) := Nat.cast_nonneg _
  -- `δ` for Lemma 2.2 and the trace norm
  obtain ⟨δ, hδ0, hδξ, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ξ ∧
      2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2 * δ ≤ η := by
    have hpos : 0 < 2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2 := by positivity
    refine ⟨min ξ (η / (2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2)), lt_min hξ (div_pos hη hpos),
      min_le_left _ _, ?_⟩
    have h1 : min ξ (η / (2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2)) ≤
        η / (2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2) := min_le_right _ _
    rw [le_div_iff₀ hpos] at h1
    linarith
  -- `u` small
  obtain ⟨u, hu0, hu1, hu⟩ := exists_fan_u
    (a := κ t e * (1 + 2 * (1 + l1 f)) + 2 * d * (2 * (1 + l1 f)) + d * (2 * κ t e))
    (ε := min η (δ / 2)) (by positivity) (lt_min hη (by linarith))
  have huη := hu.trans (min_le_left _ _)
  have huδ := hu.trans (min_le_right _ _)
  have hu2 : u ^ 2 ≤ u := by nlinarith
  have hq1 : 0 ≤ κ t e * (2 * (1 + l1 f)) := by positivity
  have hq2 : 0 ≤ (d : ℝ) * (2 * κ t e) := by positivity
  have hq3 : 0 ≤ (d : ℝ) * (2 * (1 + l1 f)) := by positivity
  have hq4 : 0 ≤ κ t e := hκ
  have hua : κ t e * (u + 2 * (1 + l1 f) * u ^ 2) + d * (2 * (1 + l1 f) * u) ≤ η := by
    nlinarith [mul_le_mul_of_nonneg_left hu2 hq1, mul_nonneg hq2 hu0.le, mul_nonneg hq3 hu0.le,
      mul_nonneg hq4 hu0.le]
  have hub : d * (κ t e * (2 * u ^ 2) + 2 * (1 + l1 f) * u) ≤ δ / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hu2 hq2, mul_nonneg hq1 hu0.le, mul_nonneg hq3 hu0.le,
      mul_nonneg hq4 hu0.le]
  -- `c` large
  have hH : 0 ≤ (1 + l1 f) ^ d * (κ' t e + 2) := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * (d * ((1 + l1 f) ^ d * (κ' t e + 2))) / (u ^ 2 * δ) < ρ ^ N :=
    pow_unbounded_of_one_lt _ hρ1
  refine ⟨max (2 * d + 1) (N + 1), fun c hc => ?_⟩
  have hc1 : 2 * d + 1 ≤ c := le_trans (le_max_left _ _) hc
  have hc2 : N ≤ c - 1 := by
    have := le_trans (le_max_right _ _) hc
    omega
  have P : FanPar t e f ρ u c :=
    ⟨hb, hd, hf, by rwa [coeff_zero_eq_eval_zero], hρ1, by rw [hρpow]; linarith, hu0, hu1, hc1⟩
  have hρc : 2 * (d * ((1 + l1 f) ^ d * (κ' t e + 2))) / (u ^ 2 * δ) ≤ ρ ^ (c - 1) :=
    hN.le.trans (pow_le_pow_right₀ hρ1.le hc2)
  have hρc0 : 0 < ρ ^ (c - 1) := pow_pos (by linarith) _
  have hrow : d * ((1 + l1 f) ^ d * (κ' t e + 2) / (u ^ 2 * ρ ^ (c - 1))) ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity)] at hρc
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hβ : (fanGrid t e f ρ u c).β ≤ δ := by
    have := P.β_le
    linarith
  have hLow : (fanGrid t e f ρ u c).Low τ δ η := ⟨P.valid, hτ, hτ1, hρd, hβ, hδη, hη1⟩
  have h0 : (0 : ℕ) ∈ (fanGrid t e f ρ u c).copies := by
    rw [fan_copies P.d_pos]
    exact Finset.mem_singleton_self 0
  exact ⟨{
    E := (fanGrid t e f ρ u c).E
    J := (fanGrid t e f ρ u c).Jₗᵢ (r := 0) P.d_pos P.d_lt_c.le
    S := (fanGrid t e f ρ u c).S
    D := (fanGrid t e f ρ u c).D
    finrank_E := (fanGrid t e f ρ u c).finrank_E
    block := by
      have h := (fanGrid t e f ρ u c).isBlock_S P.valid
      rwa [P.h_zero P.d_pos, pow_zero] at h
    D_J := (fanGrid t e f ρ u c).D_comp_J P.valid h0
    Dadj_J := (fanGrid t e f ρ u c).adjoint_D_comp_J P.valid h0
    traceNorm_le := (((fanGrid t e f ρ u c).traceNorm_S_sub_D_le P.valid).trans hβ).trans hδξ
    low_diff := fun p hp => hLow.low_diff p hp
    low_norm := fun p hp => hLow.low_norm p hp
    low_inter := fun p hp => hLow.low_inter p hp h0
    low_inter_adj := fun p hp => hLow.low_inter_adjoint p hp h0
    low_comp := fun p hp => by
      have h := hLow.low_comp p hp
      rwa [fan_copies P.d_pos, Finset.sum_singleton] at h
    pow_inter := P.norm_Sc_J_sub_le.trans (by nlinarith [mul_nonneg hq3 hu0.le])
    pow_adj := P.adjoint_pow_comp_J
    le_norm_pow := max_le P.one_le_norm_Sc P.norm_aeval_le_norm_Sc
    norm_pow_le := P.norm_Sc_le.trans (by linarith) }⟩

end Subset
