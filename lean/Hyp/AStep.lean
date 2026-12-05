/-
The two-ended step (A-step): existence of `AOut`.

The row system has `2 d` rows: two *fans* (see `Hyp.AStepRows`), each consisting of a copy row followed
by `d - 1` shade rows with head lengths `d - 1, …, 1`:
* fan `0` (rows `0 … d-1`): copy scale `1`, shade polynomial `-lam X`, shade scale `Γ`, gap weight `ε0`;
* fan `F` (rows `d … 2d-1`): copy scale `sF`, shade polynomial `lam X`, shade scale `ΓF`, gap weight `εF`,
with `εF ≪ ΓF ≪ sF ≪ ε0 ≪ Γ ≪ 1` and a huge period `per`.
-/

import Hyp.StepSpec
import Hyp.AStepRows

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg IsBlock Alg2)

/-! ### The parameters -/

/-- The parameters of the A-step, with the inequalities between them (`κ`, `N`: the constants of the
block; `θ`: the smallness to be achieved). -/
structure AParams (d : ℕ) (lam κ N θ : ℝ) where
  ρ : ℝ
  Γ : ℝ
  ε0 : ℝ
  sF : ℝ
  ΓF : ℝ
  εF : ℝ
  per : ℕ
  ρ_gt : 1 < ρ
  ρ_pow : ρ ^ (2 * d) ≤ 2
  Γ_pos : 0 < Γ
  ε0_pos : 0 < ε0
  sF_pos : 0 < sF
  ΓF_pos : 0 < ΓF
  εF_pos : 0 < εF
  per_ge : 2 * d + 2 ≤ per
  Γ_le : Γ ≤ 1
  ε0_le : 2 * ε0 ≤ 1
  sF_le : sF ≤ 1
  ΓF_le : ΓF ≤ 1
  εF_le : εF ≤ ε0
  /-- copy head of fan `0` -/
  h1 : κ * (Γ + 2 * (1 + lam) * ε0 + sF * N) ≤ θ
  /-- shade ends of fan `0` -/
  h2 : 2 * (1 + lam) * ε0 + sF * N ≤ θ * Γ
  /-- the coupling of the copy row `0` -/
  h3 : d * κ * (2 * ε0) ≤ θ
  /-- the junction of the two fans -/
  h4 : sF * N ≤ θ * ε0
  /-- copy head of fan `F` -/
  h5 : κ * (ΓF + 2 * (1 + lam) * εF) ≤ θ * sF
  /-- shade ends of fan `F` -/
  h6 : 2 * (1 + lam) * εF ≤ θ * ΓF
  /-- the coupling of the copy row `d` -/
  h7 : d * κ * (2 * εF) ≤ θ * sF
  /-- the row ends -/
  h8 : (lam + 1) ^ d * (N + 1) ≤ θ * (εF * ρ ^ (per - 1))

theorem exists_small {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) : ∃ x : ℝ, 0 < x ∧ x ≤ a ∧ C * x ≤ a := by
  refine ⟨a / (C + 1), by positivity, div_le_self ha.le (by linarith), ?_⟩
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

theorem mul_le_of_small {C' C x a a' : ℝ} (hx : 0 ≤ x) (hC : C' ≤ C) (h : C * x ≤ a) (ha : a ≤ a') :
    C' * x ≤ a' :=
  (mul_le_mul_of_nonneg_right hC hx).trans (h.trans ha)

theorem exists_rho (d : ℕ) (hd : 0 < d) : ∃ ρ : ℝ, 1 < ρ ∧ ρ ^ d ≤ 2 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨(2 : ℝ) ^ ((d : ℝ)⁻¹), Real.one_lt_rpow one_lt_two (by positivity), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hd'.ne', Real.rpow_one]

/-- The parameters of the two-ended step exist: for $`d \ge 1`, $`\lambda \ge 1`, the constants
$`\kappa, N \ge 0` of the block and $`0 < \theta \le 1`, there are $`\rho > 1` with
$`\rho^{2d} \le 2`, scales $`1 \ge \Gamma \gg \varepsilon_0 \gg \sigma_F \gg \Gamma_F \gg
\varepsilon_F > 0` and a period $`\pi \ge 2d + 2` satisfying the finitely many inequalities, each
with error $`\theta`, needed below. -/
@[blueprint]
theorem exists_AParams (d : ℕ) (hd : 0 < d) (lam κ N θ : ℝ) (hlam : 1 ≤ lam) (hκ : 0 ≤ κ)
    (hN : 0 ≤ N) (hθ : 0 < θ) (hθ1 : θ ≤ 1) : Nonempty (AParams d lam κ N θ) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlam0 : (0 : ℝ) ≤ 1 + lam := by linarith
  have hdκ : 0 ≤ (d : ℝ) * κ := mul_nonneg hd'.le hκ
  have hκN : 0 ≤ κ * N := mul_nonneg hκ hN
  obtain ⟨ρ, hρ1, hρd⟩ := exists_rho (2 * d) (by omega)
  -- `Γ`
  obtain ⟨Γ, hΓ0, hΓa, hΓC⟩ := exists_small (a := θ / 3) (C := κ) (by positivity) hκ
  have hΓ1 : Γ ≤ 1 := by linarith
  have hθΓ0 : 0 < θ * Γ := mul_pos hθ hΓ0
  have hθΓ : θ * Γ ≤ θ := by
    have := mul_le_mul_of_nonneg_left hΓ1 hθ.le
    linarith
  -- `ε0`
  obtain ⟨ε0, hε0, hε0a, hε0C⟩ := exists_small (a := θ * Γ / 3)
    (C := 2 + 2 * κ * (1 + lam) + 2 * (1 + lam) + 2 * d * κ) (by positivity) (by positivity)
  have hb1 : 2 * ε0 ≤ θ * Γ / 3 := mul_le_of_small hε0.le (by nlinarith) hε0C le_rfl
  have hb2 : 2 * κ * (1 + lam) * ε0 ≤ θ * Γ / 3 :=
    mul_le_of_small hε0.le (by nlinarith) hε0C le_rfl
  have hb3 : 2 * (1 + lam) * ε0 ≤ θ * Γ / 3 := mul_le_of_small hε0.le (by nlinarith) hε0C le_rfl
  have hb4 : 2 * d * κ * ε0 ≤ θ * Γ / 3 := mul_le_of_small hε0.le (by nlinarith) hε0C le_rfl
  have hε01 : 2 * ε0 ≤ 1 := by linarith
  have hθε0 : 0 < θ * ε0 := mul_pos hθ hε0
  have hθΓε : θ * Γ * ε0 ≤ θ * Γ := by
    have := mul_le_mul_of_nonneg_left (by linarith : ε0 ≤ 1) hθΓ0.le
    linarith
  have hθΓε' : θ * Γ * ε0 ≤ θ * ε0 := by
    have := mul_le_mul_of_nonneg_right hθΓ hε0.le
    linarith
  -- `sF`
  obtain ⟨sF, hsF0, hsFa, hsFC⟩ := exists_small (a := θ * Γ * ε0 / 3) (C := κ * N + N)
    (by positivity) (by positivity)
  have hc2 : κ * N * sF ≤ θ * Γ * ε0 / 3 := mul_le_of_small hsF0.le (by linarith) hsFC le_rfl
  have hc3 : N * sF ≤ θ * Γ * ε0 / 3 := mul_le_of_small hsF0.le (by linarith) hsFC le_rfl
  have hsF1 : sF ≤ 1 := by linarith
  have hθs0 : 0 < θ * sF := mul_pos hθ hsF0
  have hθs : θ * sF ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hsF1 hθ.le
    linarith
  -- `ΓF`
  obtain ⟨ΓF, hΓF0, hΓFa, hΓFC⟩ := exists_small (a := θ * sF / 2) (C := κ) (by positivity) hκ
  have hΓF1 : ΓF ≤ 1 := by linarith
  have hθΓF0 : 0 < θ * ΓF := mul_pos hθ hΓF0
  have hθsΓ : θ * sF * ΓF ≤ θ * sF := by
    have := mul_le_mul_of_nonneg_left hΓF1 hθs0.le
    linarith
  have hθsΓ' : θ * sF * ΓF ≤ θ * ΓF := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsF1 hθ.le) hΓF0.le
    linarith
  -- `εF`
  obtain ⟨εF, hεF0, hεFa, hεFC⟩ := exists_small (a := min ε0 (θ * sF * ΓF / 2))
    (C := 2 * κ * (1 + lam) + 2 * (1 + lam) + 2 * d * κ) (lt_min hε0 (by positivity))
    (by positivity)
  have hm : min ε0 (θ * sF * ΓF / 2) ≤ θ * sF * ΓF / 2 := min_le_right _ _
  have he2 : 2 * κ * (1 + lam) * εF ≤ θ * sF * ΓF / 2 :=
    mul_le_of_small hεF0.le (by nlinarith) hεFC hm
  have he3 : 2 * (1 + lam) * εF ≤ θ * sF * ΓF / 2 :=
    mul_le_of_small hεF0.le (by nlinarith) hεFC hm
  have he4 : 2 * d * κ * εF ≤ θ * sF * ΓF / 2 := mul_le_of_small hεF0.le (by nlinarith) hεFC hm
  -- `per`
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((lam + 1) ^ d * (N + 1) / (θ * εF)) hρ1
  have hρn : ρ ^ n ≤ ρ ^ (n + 2 * d + 2 - 1) := pow_le_pow_right₀ hρ1.le (by omega)
  have h1 : κ * (Γ + 2 * (1 + lam) * ε0 + sF * N) ≤ θ := by linarith
  have h2 : 2 * (1 + lam) * ε0 + sF * N ≤ θ * Γ := by linarith
  have h3 : d * κ * (2 * ε0) ≤ θ := by linarith
  have h4 : sF * N ≤ θ * ε0 := by linarith
  have h5 : κ * (ΓF + 2 * (1 + lam) * εF) ≤ θ * sF := by linarith
  have h6 : 2 * (1 + lam) * εF ≤ θ * ΓF := by linarith
  have h7 : d * κ * (2 * εF) ≤ θ * sF := by linarith
  have h8 : (lam + 1) ^ d * (N + 1) ≤ θ * (εF * ρ ^ (n + 2 * d + 2 - 1)) := by
    rw [div_lt_iff₀ (mul_pos hθ hεF0)] at hn
    have := mul_le_mul_of_nonneg_right hρn (mul_pos hθ hεF0).le
    linarith
  exact ⟨{ ρ := ρ, Γ := Γ, ε0 := ε0, sF := sF, ΓF := ΓF, εF := εF, per := n + 2 * d + 2
           ρ_gt := hρ1, ρ_pow := hρd, Γ_pos := hΓ0, ε0_pos := hε0, sF_pos := hsF0, ΓF_pos := hΓF0
           εF_pos := hεF0, per_ge := by omega, Γ_le := hΓ1, ε0_le := hε01, sF_le := hsF1
           ΓF_le := hΓF1, εF_le := hεFa.trans (min_le_left _ _)
           h1 := h1, h2 := h2, h3 := h3, h4 := h4, h5 := h5, h6 := h6, h7 := h7, h8 := h8 }⟩

/-! ### The row system -/

section Rows

variable {d : ℕ} {lam κ N θ : ℝ}

/-- The row system of the two-ended step, with $`R = 2d` rows forming two fans:
* row $`0`: a copy row with scale $`1` (the copy $`\iota_0`);
* rows $`r = 1, \dots, d-1`: shade rows with head length $`d - r`, polynomial $`-\lambda X` and
  scale $`\Gamma`;
* row $`d`: a copy row with scale $`\sigma_F` (the copy $`\iota_F`);
* rows $`d + r`, $`r = 1, \dots, d-1`: shade rows with head length $`d - r`, polynomial
  $`\lambda X` and scale $`\Gamma_F`;

with gap scales $`\varepsilon_0` on the first fan and $`\varepsilon_F` on the second. -/
@[blueprint]
def AParams.rows (q : AParams d lam κ N θ) : Rows where
  R := 2 * d
  per := q.per
  kind r :=
    if r = 0 then .copy 1
    else if r < d then .shade (d - r) (C (-(lam : ℂ)) * X) q.Γ
    else if r = d then .copy q.sF
    else .shade (2 * d - r) (C (lam : ℂ) * X) q.ΓF
  ε r := if r < d then q.ε0 else q.εF
  ρ := q.ρ

@[simp] theorem AParams.rows_R (q : AParams d lam κ N θ) : q.rows.R = 2 * d := rfl

@[simp] theorem AParams.rows_per (q : AParams d lam κ N θ) : q.rows.per = q.per := rfl

@[simp] theorem AParams.rows_ρ (q : AParams d lam κ N θ) : q.rows.ρ = q.ρ := rfl

theorem AParams.valid (q : AParams d lam κ N θ) (hd : 0 < d) : q.rows.Valid d where
  d_pos := hd
  R_pos := by rw [q.rows_R]; omega
  per_ge := by have : 2 * d + 2 ≤ q.rows.per := q.per_ge; omega
  row0 := ⟨1, by simp [AParams.rows]⟩
  copy_pos := by
    intro r sc h
    simp only [AParams.rows] at h
    split_ifs at h <;> cases h
    · exact one_pos
    · exact q.sF_pos
  shade_ok := by
    intro r n M Γ h
    have hper : 2 * d + 2 ≤ q.rows.per := q.per_ge
    simp only [AParams.rows] at h
    split_ifs at h <;> cases h
    · exact ⟨by omega, by have := natDegree_C_mul_X_le (-(lam : ℂ)); omega, q.Γ_pos⟩
    · exact ⟨by omega, by have := natDegree_C_mul_X_le (lam : ℂ); omega, q.ΓF_pos⟩
  ε_pos := by
    intro r
    simp only [AParams.rows]
    split_ifs
    exacts [q.ε0_pos, q.εF_pos]
  ρ_ge := q.ρ_gt.le

theorem AParams.fan0 (q : AParams d lam κ N θ) (hd : 0 < d) :
    Fan q.rows d 0 1 (C (-(lam : ℂ)) * X) q.Γ q.ε0 where
  le := by rw [q.rows_R]; omega
  base := by simp [AParams.rows]
  shade := by
    intro j hj0 hj
    simp only [AParams.rows, Nat.zero_add]
    rw [ite_eq_right (by omega), ite_eq_left hj]
  eps := by
    intro j hj
    simp only [AParams.rows, Nat.zero_add]
    rw [ite_eq_left hj]
  coeff0 := coeff_C_mul_X_zero _
  deg := (natDegree_C_mul_X_le _).trans hd

theorem AParams.fanF (q : AParams d lam κ N θ) (hd : 0 < d) :
    Fan q.rows d d q.sF (C (lam : ℂ) * X) q.ΓF q.εF where
  le := by rw [q.rows_R]; omega
  base := by
    simp only [AParams.rows]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left trivial]
  shade := by
    intro j hj0 hj
    have e : 2 * d - (d + j) = d - j := by omega
    simp only [AParams.rows]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), e]
  eps := by
    intro j hj
    simp only [AParams.rows]
    rw [ite_eq_right (by omega)]
  coeff0 := coeff_C_mul_X_zero _
  deg := (natDegree_C_mul_X_le _).trans hd

theorem AParams.ρ_pow_d (q : AParams d lam κ N θ) : q.ρ ^ d ≤ 2 :=
  (pow_le_pow_right₀ q.ρ_gt.le (by omega)).trans q.ρ_pow

end Rows

/-! ### The construction -/

section Main

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {d : ℕ}
variable (b : Blk t d) {lam θ : ℝ} (q : AParams d lam b.κ b.N θ)

theorem AParams.norm_hh_d_le (hd : 0 < d) : ‖hh b q.rows d 0‖ ≤ q.sF * b.N := by
  have e : hh b q.rows d 0 = _ := (q.fanF hd).hh_base b (l := 0) hd
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg q.sF_pos.le]
  exact mul_le_mul_of_nonneg_left ((norm_ι_le b _ d _).trans (b.norm_pow_e_le 0)) q.sF_pos.le

theorem AParams.hh_2d (i : ℕ) : hh b q.rows (d + d) i = 0 :=
  hh_of_le b _ (by rw [q.rows_R]; omega) i

theorem AParams.rerr_sum_le (hd : 0 < d) (hlam : 1 ≤ lam) (hθ : 0 < θ) :
    ∑ r ∈ Finset.range q.rows.R, rerr b q.rows r ≤ 4 * d * θ := by
  have hP := q.valid hd
  have hN := b.N_nonneg
  have hpowpos : 0 < q.ρ ^ (q.per - 1) := pow_pos (zero_lt_one.trans q.ρ_gt) _
  have hM1 : b.N + 1 ≤ (lam + 1) ^ d * (b.N + 1) := by
    have : (1 : ℝ) ≤ (lam + 1) ^ d := one_le_pow₀ (by linarith)
    nlinarith
  have hsN : q.sF * b.N ≤ b.N := by
    have := mul_le_mul_of_nonneg_right q.sF_le hN
    linarith
  have hsN0 : 0 ≤ q.sF * b.N := mul_nonneg q.sF_pos.le hN
  have key : ∀ r ∈ Finset.range q.rows.R, rerr b q.rows r ≤ 2 * θ := by
    intro r hr
    rw [Finset.mem_range, q.rows_R] at hr
    rcases Nat.lt_or_ge r d with h | h
    · have hJ : ‖hh b q.rows (0 + d) 0‖ ≤ (lam + 1) ^ d * (b.N + 1) := by
        rw [Nat.zero_add]
        have := q.norm_hh_d_le b hd
        linarith
      have hM : (lam + 1) ^ d * (b.N + 1) ≤ θ * (q.ε0 * q.rows.ρ ^ (q.rows.per - 1)) := by
        refine q.h8.trans (mul_le_mul_of_nonneg_left ?_ hθ.le)
        exact mul_le_mul_of_nonneg_right q.εF_le hpowpos.le
      have h3 : d * b.κ * (2 * q.ε0) ≤ θ * 1 := by rw [mul_one]; exact q.h3
      have h6 : 2 * (1 + lam) * q.ε0 ≤ θ * q.Γ := by have := q.h2; linarith
      have hc : l1 (C (-(lam : ℂ)) * X) ≤ lam := by
        rw [l1_C_mul_X, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have := (q.fan0 hd).rerr_le b hP q.ρ_pow le_rfl q.Γ_le q.ε0_le hc hJ hM h3 h6 h
      rwa [Nat.zero_add] at this
    · have hJ : ‖hh b q.rows (d + d) 0‖ ≤ (lam + 1) ^ d * (b.N + 1) := by
        rw [q.hh_2d b, norm_zero]
        linarith
      have hc : l1 (C (lam : ℂ) * X) ≤ lam := by
        rw [l1_C_mul_X, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hε : 2 * q.εF ≤ 1 := by have := q.εF_le; have := q.ε0_le; linarith
      have := (q.fanF hd).rerr_le b hP q.ρ_pow q.sF_le q.ΓF_le hε hc hJ q.h8 q.h7 q.h6
        (j := r - d) (by omega)
      rwa [show d + (r - d) = r by omega] at this
  calc ∑ r ∈ Finset.range q.rows.R, rerr b q.rows r
      ≤ ∑ _r ∈ Finset.range q.rows.R, 2 * θ := Finset.sum_le_sum key
    _ = 4 * d * θ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, q.rows_R]
      push_cast
      ring

/-- For the parameters of {name}`exists_AParams` with $`4d\theta \le \eta/(2(d+1)B^2)`, the row system of
the two-ended step satisfies the hypotheses {name}`Small`: the total size of its couplings is at most
$`4d\theta`. -/
@[blueprint]
theorem AParams.small (hd : 0 < d) (hlam : 1 ≤ lam) (hθ : 0 < θ) {B η : ℝ} (hB : 2 ≤ B)
    (hBk : ∀ k, ‖t ^ k‖ ≤ B) (hη : 0 < η) (hη1 : η ≤ 1)
    (hθη : 4 * d * θ ≤ η / (2 * (d + 1) * B ^ 2)) : Small b q.rows B η where
  valid := q.valid hd
  ρ_pow := q.ρ_pow_d
  B_ge := hB
  B_pow := hBk
  η_pos := hη
  η_le := hη1
  rerr_le := (q.rerr_sum_le b hd hlam hθ).trans hθη

/-! #### `S ^ per` -/

/-- The coefficients of the main part of $`S^\pi`. -/
def AParams.G {κ N : ℝ} (q : AParams d lam κ N θ) (r i : ℕ) : ℝ :=
  if r < d then gfan d (q.εF / q.ε0) r i else gfan d 0 (r - d) i

theorem AParams.abs_G_le {κ N : ℝ} (q : AParams d lam κ N θ) (r i : ℕ) : |q.G r i| ≤ 1 := by
  unfold AParams.G
  split_ifs
  · exact abs_gfan_le d (div_nonneg q.εF_pos.le q.ε0_pos.le)
      ((div_le_one q.ε0_pos).2 q.εF_le) _ _
  · exact abs_gfan_le d le_rfl zero_le_one _ _

/-- The deviation $`S^\pi - \lambda(\iota_F\,t\,\iota_F^* - \iota_0\,t\,\iota_0^*)` of $`S^\pi` from
its main part. -/
@[blueprint]
def AParams.Aop : q.rows.E →L[ℂ] q.rows.E :=
  S b q.rows ^ q.rows.per -
    (lam : ℂ) • (ι b q.rows d ∘L t ∘L ιa b q.rows d - ι b q.rows 0 ∘L t ∘L ιa b q.rows 0)

theorem AParams.Aop_apply (x : q.rows.E) :
    q.Aop b x = (S b q.rows ^ q.rows.per) x -
      (lam : ℂ) • (ι b q.rows d (t (ιa b q.rows d x)) - ι b q.rows 0 (t (ιa b q.rows 0 x))) :=
  rfl

/-- On the standard basis, the deviation $`S^\pi - \lambda(\iota_F\,t\,\iota_F^* - \iota_0\,t\,\iota_0^*)`
is the partial shift $`\varphi_{r,i} \mapsto g_{r,i}\varphi_{r+1,i}` with $`|g_{r,i}| \le 1`, up to
an error at most $`\theta` at the positions $`i < d` and exactly at the other positions. -/
@[blueprint]
theorem AParams.dev_le (hd : 0 < d) (hlam : 1 ≤ lam) (hθ : 0 < θ) {r i : ℕ} (hr : r < 2 * d)
    (hi : i < q.rows.per) :
    ‖q.Aop b (q.rows.φ r i) - ((q.G r i : ℝ) : ℂ) • q.rows.φ (r + 1) i‖ ≤
      if i < d then θ else 0 := by
  have hP := q.valid hd
  have hN := b.N_nonneg
  have hρ1 : 1 ≤ q.ρ := q.ρ_gt.le
  rcases Nat.lt_or_ge r d with h | h
  · have hc : l1 (C (-(lam : ℂ)) * X) ≤ lam := by
      rw [l1_C_mul_X, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hν : ‖hh b q.rows (0 + d) 0‖ ≤ q.sF * b.N := by
      rw [Nat.zero_add]
      exact q.norm_hh_d_le b hd
    have h1 : b.κ * (q.Γ + 2 * (1 + lam) * q.ε0 + q.sF * b.N) ≤ θ * 1 := by
      rw [mul_one]; exact q.h1
    have hJ : ∀ i, 1 ≤ i → i < q.rows.per →
        ‖(S b q.rows ^ q.rows.per) (q.rows.φ (0 + (d - 1)) i) -
          (((if d ≤ i then q.εF / q.ε0 else 0 : ℝ) : ℂ)) • q.rows.φ (0 + d) i‖ ≤
            if i < d then θ else 0 := by
      intro i hi1 hi
      have hpow : 0 < q.ρ ^ i := pow_pos (zero_lt_one.trans q.ρ_gt) _
      have hpos : 0 < q.ε0 * q.ρ ^ i := mul_pos q.ε0_pos hpow
      rw [(q.fan0 hd).Sper_last b hP hi1 hi, Nat.zero_add]
      rcases Nat.lt_or_ge i d with hid | hid
      · have e : hh b q.rows d i = _ := (q.fanF hd).hh_base b hid
        rw [ite_eq_left hid, ite_eq_right (by omega), Complex.ofReal_zero, zero_smul, sub_zero, e,
          norm_smul, norm_smul, norm_inv, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (show (0 : ℝ) ≤ q.ε0 * q.rows.ρ ^ i from hpos.le),
          Real.norm_of_nonneg q.sF_pos.le]
        show (q.ε0 * q.ρ ^ i)⁻¹ * _ ≤ θ
        rw [inv_mul_le_iff₀ hpos]
        have h2 : ‖ι b q.rows d ((t ^ i) b.e)‖ ≤ b.N :=
          (norm_ι_le b _ d _).trans (b.norm_pow_e_le i)
        have h3 : q.sF * ‖ι b q.rows d ((t ^ i) b.e)‖ ≤ q.sF * b.N :=
          mul_le_mul_of_nonneg_left h2 q.sF_pos.le
        have h4 : q.ε0 * 1 * θ ≤ q.ε0 * q.ρ ^ i * θ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (one_le_pow₀ hρ1) q.ε0_pos.le) hθ.le
        have := q.h4
        linarith
      · have e : hh b q.rows d i = _ := (q.fanF hd).hh_gap b (j := 0) hd (by omega)
        have hc' : (q.ε0 * q.ρ ^ i)⁻¹ * (q.εF * q.ρ ^ i) = q.εF / q.ε0 := by
          have := q.ε0_pos.ne'
          have := hpow.ne'
          field_simp
        rw [ite_eq_left hid, ite_eq_right (by omega), e, smul_smul, Nat.add_zero]
        show ‖(((q.ε0 * q.ρ ^ i : ℝ) : ℂ)⁻¹ * ((q.εF * q.ρ ^ i : ℝ) : ℂ)) • _ - _‖ ≤ 0
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hc', sub_self, norm_zero]
    have key := (q.fan0 hd).dev_le b hP q.ρ_pow q.Γ_pos.le hθ.le hc hν h1 q.h2 hJ h hi
    simp only [Nat.zero_add] at key
    rw [aeval_C_mul_X_apply, map_smul] at key
    have hιa : ιa b q.rows d (q.rows.φ r i) = 0 := ιa_φ_eq_zero b _ (Or.inl (by omega))
    have e : q.Aop b (q.rows.φ r i) = (S b q.rows ^ q.rows.per) (q.rows.φ r i) -
        (-(lam : ℂ)) • ι b q.rows 0 (t (ιa b q.rows 0 (q.rows.φ r i))) := by
      rw [q.Aop_apply, hιa, map_zero, map_zero, zero_sub, smul_neg, neg_smul]
    rw [e, AParams.G, ite_eq_left h]
    exact key
  · have hc : l1 (C (lam : ℂ) * X) ≤ lam := by
      rw [l1_C_mul_X, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hν : ‖hh b q.rows (d + d) 0‖ ≤ 0 := by rw [q.hh_2d b, norm_zero]
    have h1 : b.κ * (q.ΓF + 2 * (1 + lam) * q.εF + 0) ≤ θ * q.sF := by
      rw [add_zero]; exact q.h5
    have h2 : 2 * (1 + lam) * q.εF + 0 ≤ θ * q.ΓF := by rw [add_zero]; exact q.h6
    have hJ : ∀ i, 1 ≤ i → i < q.rows.per →
        ‖(S b q.rows ^ q.rows.per) (q.rows.φ (d + (d - 1)) i) -
          (((if d ≤ i then 0 else 0 : ℝ) : ℂ)) • q.rows.φ (d + d) i‖ ≤
            if i < d then θ else 0 := by
      intro i hi1 hi
      rw [(q.fanF hd).Sper_last b hP hi1 hi, q.hh_2d b, smul_zero, ite_self, Complex.ofReal_zero,
        zero_smul, sub_self, norm_zero]
      split_ifs
      · exact hθ.le
      · exact le_rfl
    have key := (q.fanF hd).dev_le b hP q.ρ_pow q.ΓF_pos.le hθ.le hc hν h1 h2 hJ
      (j := r - d) (by omega) hi
    have er : d + (r - d) = r := by omega
    rw [er, aeval_C_mul_X_apply, map_smul] at key
    have hιa : ιa b q.rows 0 (q.rows.φ r i) = 0 := ιa_φ_eq_zero b _ (Or.inl (by omega))
    have e : q.Aop b (q.rows.φ r i) = (S b q.rows ^ q.rows.per) (q.rows.φ r i) -
        (lam : ℂ) • ι b q.rows d (t (ιa b q.rows d (q.rows.φ r i))) := by
      rw [q.Aop_apply, hιa, map_zero, map_zero, sub_zero]
    rw [e, AParams.G, ite_eq_right (by omega)]
    exact key

/-- If $`2d^2\theta \le 1`, then
$`\|S^\pi - \lambda(\iota_F\,t\,\iota_F^* - \iota_0\,t\,\iota_0^*)\| \le 2`: the partial shift has
pairwise orthogonal values of norm at most $`1`, and the errors at the $`2d \cdot d` head positions
add up to at most $`1`. -/
@[blueprint]
theorem AParams.norm_Aop_le (hd : 0 < d) (hlam : 1 ≤ lam) (hθ : 0 < θ)
    (hθd : 2 * d * d * θ ≤ 1) : ‖q.Aop b‖ ≤ 2 := by
  have hP := q.valid hd
  have hper : d ≤ q.rows.per := hP.d_lt_per.le
  have h := norm_le_main_add_small (q.Aop b)
    (fun p : Fin q.rows.R × Fin q.rows.per =>
      ((q.G p.1 p.2 : ℝ) : ℂ) • q.rows.φ ((p.1 : ℕ) + 1) p.2) 1 zero_le_one
    (fun p => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (q.abs_G_le _ _) (q.rows.norm_φ_le _ _) (norm_nonneg _) zero_le_one).trans
        (by norm_num))
    (fun p p' hpp => by
      rw [inner_smul_left, inner_smul_right, q.rows.inner_φ_φ, ite_eq_right, mul_zero, mul_zero]
      rintro ⟨h1, h2, -⟩
      exact hpp (Prod.ext (Fin.ext (by omega)) (Fin.ext h2)))
  refine h.trans ?_
  have hsum : ∑ p : Fin q.rows.R × Fin q.rows.per,
      ‖q.Aop b (EuclideanSpace.single p (1 : ℂ)) -
        ((q.G p.1 p.2 : ℝ) : ℂ) • q.rows.φ ((p.1 : ℕ) + 1) p.2‖ ≤ 2 * d * d * θ := by
    calc _ ≤ ∑ p : Fin q.rows.R × Fin q.rows.per, (if (p.2 : ℕ) < d then θ else 0) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [← q.rows.φ_of_lt p.1.2 p.2.2]
          exact q.dev_le b hd hlam hθ p.1.2 p.2.2
      _ = 2 * d * d * θ := by
          have h1 := sum_fin_dite_lt_eq q.rows.per d hper (fun _ => θ)
          simp only [dite_eq_ite, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul] at h1
          rw [Fintype.sum_prod_type]
          simp only [h1]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, q.rows_R]
          push_cast
          ring
  linarith

/-! #### Reach -/

theorem AParams.ιa_ch_eq_zero (hd : 0 < d) {j : ℕ} (hj : (d - 1) * q.rows.per + 1 ≤ j) :
    ιa b q.rows 0 (ch b q.rows j) = 0 := by
  have hP := q.valid hd
  have hper : 0 < q.rows.per := hP.per_pos
  have h1 : d - 1 ≤ j / q.rows.per := (Nat.le_div_iff_mul_le hper).2 (by omega)
  have hm := Nat.mod_lt j hper
  have hdm := Nat.div_add_mod' j q.rows.per
  unfold ch
  rcases Nat.lt_or_ge (j / q.rows.per) d with h | h
  · have e : j / q.rows.per = d - 1 := by omega
    rw [e] at hdm ⊢
    have hgap := (q.fan0 hd).hh_gap b (j := d - 1) (l := j % q.rows.per) (by omega) (by omega)
    rw [Nat.zero_add] at hgap
    rw [hgap, map_smul, ιa_φ_eq_zero b _ (by omega : 0 ≠ d - 1 ∨ d ≤ j % q.rows.per), smul_zero]
  · rcases Nat.lt_or_ge (j / q.rows.per) (2 * d) with h2 | h2
    · have := (q.fanF hd).ιa_hh_eq_zero b (r' := 0) (fun j _ => by omega) (j / q.rows.per - d)
        (by omega) (j % q.rows.per)
      rwa [show d + (j / q.rows.per - d) = j / q.rows.per by omega] at this
    · rw [hh_of_le b _ (by rw [q.rows_R]; exact h2), map_zero]

/-- With $`k = (d-1)\pi + 1`, the range of $`S^k` is orthogonal to the copy $`\iota_0K`: the chain
vectors meeting $`\iota_0K` are those of row $`0` and of the heads of the rows $`1, \dots, d-1`, the
last of them being $`h_{d-1,0}`, of index $`(d-1)\pi`. -/
@[blueprint]
theorem AParams.ιa_S_pow (hd : 0 < d) (x : q.rows.E) :
    ιa b q.rows 0 ((S b q.rows ^ ((d - 1) * q.rows.per + 1)) x) = 0 := by
  have h := S_pow_mem_span b q.rows (q.valid hd) ((d - 1) * q.rows.per + 1) x
  refine Submodule.span_induction (p := fun y _ => ιa b q.rows 0 y = 0) ?_ ?_ ?_ ?_ h
  · rintro y ⟨j, rfl⟩
    exact q.ιa_ch_eq_zero b hd (by omega)
  · exact map_zero _
  · intro y z _ _ hy hz
    rw [map_add, hy, hz, add_zero]
  · intro a y _ hy
    rw [map_smul, hy, smul_zero]

/-- With $`k = (d-1)\pi + 1`, the copy $`\iota_FK` lies in the range of $`S^{k+1}`: it is spanned by the
chain vectors of indices $`d\pi, \dots, d\pi + d - 1`. -/
@[blueprint]
theorem AParams.ι_mem_range (hd : 0 < d) (u : K) :
    ∃ y, (S b q.rows ^ ((d - 1) * q.rows.per + 1 + 1)) y = ι b q.rows d u := by
  have hP := q.valid hd
  have hper := hP.per_ge
  refine ⟨∑ l : Fin d, (b.cK l u / (q.sF : ℂ)) • ch b q.rows (q.rows.per - 2 + l), ?_⟩
  rw [ι_eq_sum_hh b q.rows hP (r := d) (by rw [q.rows_R]; omega) (q.fanF hd).base, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, S_pow_ch b _ hP, ← ch_mul_add b q.rows d (lt_trans l.2 hP.d_lt_per)]
  congr 2
  have h3 : (d - 1 + 1) * q.rows.per = (d - 1) * q.rows.per + q.rows.per := Nat.succ_mul _ _
  rw [Nat.sub_add_cancel hd] at h3
  omega

end Main

theorem exists_theta (d : ℕ) (hd : 0 < d) {B η : ℝ} (hB : 2 ≤ B) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 4 * d * θ ≤ η / (2 * (d + 1) * B ^ 2) ∧ 2 * d * d * θ ≤ 1 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB2 : (4 : ℝ) ≤ B ^ 2 := by nlinarith
  have hD : (0 : ℝ) < 8 * d * (d + 1) * B ^ 2 := by positivity
  have hD1 : 2 * (d : ℝ) * d ≤ 8 * d * (d + 1) * B ^ 2 := by
    have h1 : (d : ℝ) * (d + 1) * 4 ≤ d * (d + 1) * B ^ 2 :=
      mul_le_mul_of_nonneg_left hB2 (by positivity)
    nlinarith
  refine ⟨η / (8 * d * (d + 1) * B ^ 2), by positivity, ?_, ?_, ?_⟩
  · rw [div_le_one hD]
    nlinarith
  · refine le_of_eq ?_
    field_simp
    ring
  · rw [mul_div_assoc', div_le_one hD]
    nlinarith

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- *The two-ended step.* For every block $`(K, t)` of size $`d \ge 1`, every $`\lambda \ge 1` and
$`0 < \eta \le 1`, the output {name}`AOut` of the two-ended step exists.

The step is the row system {name}`AParams.rows`. Its operator $`S` satisfies the polynomial bounds
by {name}`AParams.small`, and $`S^\pi = \lambda(\iota_F\,t\,P_F - \iota_0\,t\,P_0)` up to norm $`2`
by {name}`AParams.norm_Aop_le`. Qualitative Reach follows from {name}`AParams.ιa_S_pow`,
{name}`AParams.ι_mem_range` and {name}`IsBlock.reach'`: if $`P_0v \ne 0` then
$`v \notin \operatorname{ran} S^k`, and $`\iota_FP_Fw \in \operatorname{ran} S^{k+1}`, so
$`\iota_FP_Fw = Av` for some $`A \in S^2\mathbb C[S]`, and
$`\langle w, Av\rangle = \|P_Fw\|^2 \ne 0`. -/
@[blueprint]
theorem exists_AOut {t : K →L[ℂ] K} {d : ℕ} (hblk : IsBlock t d) (hd : 0 < d)
    (lam η : ℝ) (hlam : 1 ≤ lam) (hη : 0 < η) (hη1 : η ≤ 1) : Nonempty (AOut K t d lam η) := by
  obtain ⟨b⟩ := hblk.nonempty_blk
  obtain ⟨B, hB, hBk⟩ := exists_pow_bound t d b.pow_zero
  obtain ⟨θ, hθ, hθ1, hθη, hθd⟩ := exists_theta d hd hB hη hη1
  obtain ⟨q⟩ := exists_AParams d hd lam b.κ b.N θ hlam b.κ_nonneg b.N_nonneg hθ hθ1
  have hP := q.valid hd
  have hsm := q.small b hd hlam hθ hB hBk hη hη1 hθη
  have hper : d ≤ q.rows.per := hP.d_lt_per.le
  have h0 : 0 < q.rows.R := hP.R_pos
  have hdR : d < q.rows.R := by rw [q.rows_R]; omega
  have hc0 : 0 ∈ q.rows.copies := q.rows.mem_copies.2 ⟨h0, _, (q.fan0 hd).base⟩
  have hcd : d ∈ q.rows.copies := q.rows.mem_copies.2 ⟨hdR, _, (q.fanF hd).base⟩
  have hA := q.norm_Aop_le b hd hlam hθ hθd
  exact ⟨{
    E := q.rows.E
    S := S b q.rows
    Q := q.rows.R * q.rows.per
    P := q.rows.per
    ι0 := ιₗᵢ b q.rows h0 hper
    ιF := ιₗᵢ b q.rows hdR hper
    P0 := ιa b q.rows 0
    PF := ιa b q.rows d
    block := isBlock_S b q.rows hP
    lt := by
      have h1 : 1 ≤ q.rows.per := hP.per_pos
      have h2 : d < q.rows.R := hdR
      calc d < q.rows.R := h2
        _ = q.rows.R * 1 := (Nat.mul_one _).symm
        _ ≤ q.rows.R * q.rows.per := Nat.mul_le_mul_left _ h1
    P_pos := hP.per_pos
    adj0 := fun x v => inner_ι_left b q.rows 0 v x
    adjF := fun x v => inner_ι_left b q.rows d v x
    orth := fun v w => inner_ι_ι_of_ne b q.rows (by omega) v w
    norm_S := hsm.norm_S
    poly_le := fun p hp => hsm.poly_le p hp.le
    spill0 := fun p hp v => hsm.spill p hp.le hc0 v
    spillF := fun p hp v => hsm.spill p hp.le hcd v
    inter0 := fun v => hsm.inter hc0 v
    interF := fun v => hsm.inter hcd v
    pow_P := fun x => by
      have h := (q.Aop b).le_opNorm x
      rw [q.Aop_apply] at h
      exact h.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    reach := by
      intro v w hv hw
      obtain ⟨A, hA', hAv⟩ := Hyp.IsBlock.reach' (isBlock_S b q.rows hP)
        ((d - 1) * q.rows.per + 1) v (ι b q.rows d (ιa b q.rows d w))
        (fun w' h => hv (by rw [← h]; exact q.ιa_S_pow b hd w')) (q.ι_mem_range b hd _)
      refine ⟨A, hA', ?_⟩
      rw [hAv, ← inner_conj_symm, inner_ι_left]
      intro h
      rw [map_eq_zero, inner_self_eq_zero] at h
      exact hw h }⟩

end Hyp
