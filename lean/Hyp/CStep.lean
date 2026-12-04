/-
The conversion step (C-step): existence of `COut`.
-/

import Hyp.CStepPow

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg IsBlock Alg2)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

theorem cstep_aux {A x e : ℝ} (hA : 0 ≤ A) (_hx : 0 < x) (he0 : 0 ≤ e) (he : e ≤ x / (A + 1)) :
    A * e ≤ x := by
  have hA1 : 0 < A + 1 := by linarith
  rw [le_div_iff₀ hA1] at he
  nlinarith

omit [FiniteDimensional ℂ K] in
/-- The parameters of the conversion step exist: $`\rho = 2^{1/d}`, then $`\Gamma_1` small, then
$`\varepsilon_0 \ll \Gamma_1`, then the number $`m` of shade rows large, then the period $`\pi`
large, so that all requirements on the conversion row system hold. -/
@[blueprint]
theorem exists_CSys {t : K →L[ℂ] K} {d : ℕ} (b : Blk t d) (hd : 0 < d)
    (α β : ℂ) (hαβ : ‖α‖ + ‖β‖ ≤ 2) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (ρ Γ1 ε0 : ℝ) (m per : ℕ), CSys b α β η δ (cRows d α β ρ Γ1 ε0 m per) Γ1 ε0 m := by
  have hκ := b.κ_nonneg
  have hN := b.N_nonneg
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  -- ρ
  set ρ : ℝ := (2 : ℝ) ^ ((d : ℝ)⁻¹) with hρdef
  have hρ1 : 1 < ρ := Real.one_lt_rpow (by norm_num) (inv_pos.mpr hdR)
  have hρd : ρ ^ d = 2 := Real.rpow_inv_natCast_pow (by norm_num) hd.ne'
  -- Γ1
  set Γ1 : ℝ := min 1 (η / 2 / (b.κ + 1)) with hΓdef
  have hΓpos : 0 < Γ1 := lt_min one_pos (by positivity)
  have hΓle : Γ1 ≤ 1 := min_le_left _ _
  have hΓκ : b.κ * Γ1 ≤ η / 2 := cstep_aux hκ (by positivity) hΓpos.le (min_le_right _ _)
  -- ε0
  set ε0 : ℝ := min (min (1 / 4) (η / 8 / (b.κ + 1)))
    (min (Γ1 / 2) (min (δ / 6 / (d * b.κ + 1)) (Γ1 * δ / 48))) with hεdef
  have hεpos : 0 < ε0 := by
    refine lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have e1 : ε0 ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε0 ≤ η / 8 / (b.κ + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε0 ≤ Γ1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : ε0 ≤ δ / 6 / (d * b.κ + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e5 : ε0 ≤ Γ1 * δ / 48 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e2' : b.κ * ε0 ≤ η / 8 := cstep_aux hκ (by positivity) hεpos.le e2
  have e4' : d * b.κ * ε0 ≤ δ / 6 := cstep_aux (by positivity) (by positivity) hεpos.le e4
  -- m
  obtain ⟨m0, hm0⟩ := pow_unbounded_of_one_lt (4 * (d + 1) * (b.N + 1) / Γ1) (one_lt_two (α := ℝ))
  have hm : 4 * (d + 1) * (b.N + 1) ≤ Γ1 * 2 ^ (m0 + 1) := by
    rw [div_lt_iff₀ hΓpos] at hm0
    have h2 : (0 : ℝ) < 2 ^ m0 := by positivity
    rw [pow_succ]
    nlinarith
  -- per
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (3 * ((m0 + 1 : ℕ) + 1) * (4 ^ (m0 + 1 + 1) * (b.N + 1)) / (δ * ε0)) hρ1
  have hper : 3 * ((m0 + 1 : ℕ) + 1) * (4 ^ (m0 + 1 + 1) * (b.N + 1)) ≤
      δ * (ε0 * ρ ^ (n + d + 2 - 1)) := by
    have hδε : 0 < δ * ε0 := mul_pos hδ hεpos
    rw [div_lt_iff₀ hδε] at hn
    have hle : ρ ^ n ≤ ρ ^ (n + d + 2 - 1) := pow_le_pow_right₀ hρ1.le (by omega)
    have := mul_le_mul_of_nonneg_right hle hδε.le
    linarith
  refine ⟨ρ, Γ1, ε0, m0 + 1, n + d + 2, ?_⟩
  exact
    { R_eq := rfl
      kind_zero := rfl
      kind_succ := fun s => by simp [cRows]
      ε_eq := fun _ => rfl
      d_pos := hd
      hαβ := hαβ
      η_pos := hη
      η_le := hη1
      ρ_gt := hρ1
      ρ_pow := hρd.le
      Γ_pos := hΓpos
      Γ_le := hΓle
      Γ_κ := hΓκ
      ε_pos := hεpos
      ε_le := by linarith
      ε_κ := by linarith
      ε_Γ := by linarith
      ε_δ := by linarith
      ε_Γδ := by linarith
      m_pos := Nat.succ_pos m0
      m_big := hm
      per_ge := by show d + 2 ≤ n + d + 2; omega
      per_big := hper }

/-- *The conversion step.* For every block $`(K, t)` of size $`d \ge 1`, all $`\alpha, \beta \in \mathbb C`
with $`|\alpha| + |\beta| \le 2` and $`0 < \eta \le 1`, the output {name}`COut` of the conversion step
exists, with the conversion exponent $`c = \pi`. -/
@[blueprint]
theorem exists_COut {t : K →L[ℂ] K} {d : ℕ} (hblk : IsBlock t d) (hd : 0 < d)
    (α β : ℂ) (hαβ : ‖α‖ + ‖β‖ ≤ 2) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    Nonempty (COut K t d α β η) := by
  obtain ⟨b⟩ := hblk.nonempty_blk
  obtain ⟨B, hB, hBpow⟩ := exists_pow_bound t d b.pow_zero
  have hδ : 0 < η / (2 * (d + 1) * B ^ 2) := by
    have : (0 : ℝ) < B := by linarith
    positivity
  obtain ⟨ρ, Γ1, ε0, m, per, h⟩ := exists_CSys b hd α β hαβ η hη hη1 _ hδ
  set P := cRows d α β ρ Γ1 ε0 m per with hP
  have hs := h.small hB hBpow
  have hm := h.m_pos
  have hper : d + 2 ≤ per := h.per_ge
  have hQ : per + per ≤ (m + 1) * per := by
    calc per + per = (1 + 1) * per := by ring
      _ ≤ (m + 1) * per := Nat.mul_le_mul_right _ (by omega)
  exact ⟨{
    E := P.E
    S := S b P
    Q := (m + 1) * per
    c := per
    ι := ιₗᵢ b P h.zero_lt_R h.d_le_per
    Pr := ιa b P 0
    block := isBlock_S b P h.valid
    lt := by omega
    c_lt := by omega
    adj := fun x v => inner_ι_left b P 0 v x
    norm_S := hs.norm_S
    poly_le := fun p hp => hs.poly_le p hp.le
    spill := fun p hp v => hs.spill p hp.le h.zero_mem_copies v
    inter := fun v => hs.inter h.zero_mem_copies v
    off_head := fun p hp x => by
      have := hs.off_copies p hp.le x
      rwa [h.copies_eq, Finset.sum_singleton] at this
    norm_pow := h.norm_Sper_le
    conv := fun v => h.conv v }⟩

end Hyp
