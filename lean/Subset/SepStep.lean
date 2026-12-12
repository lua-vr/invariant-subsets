/-
Proposition 3.1 (`prop:sep-step`, two-ended separation) of `subset.tex`, in abstract form: for every block
and all admissible parameters there is an output `Subset.SepOut` (see `Subset/StepSpec.lean`).

The proof follows the five steps of the paper:
* Step 1 (the grid) and Step 2 (the boundary sum): `Subset/SepGrid.lean`;
* Step 3 (one whole row, part (c)): `Subset/SepPow.lean`;
* Step 4 (splitting, part (d)): `Subset/SepSplit.lean`;
* Step 5 (reach, part (e)): `Subset/SepReach.lean`.
Here the parts are assembled (`SepParams.sepOut`) and the numbers `u` and `P` are chosen
(`exists_sepParams`, `exists_sepOut`).
-/

import Subset.SepSplit
import Subset.SepReach
import Subset.GridShifts

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

theorem Grid.Jₗᵢ_toCLM {t : K →L[ℂ] K} {e : K} (G : Grid t e) {r : ℕ} (hr : r < G.rstar)
    (hd : d ≤ G.c) : (G.Jₗᵢ hr hd).toContinuousLinearMap = G.J r := by
  ext v
  rfl

theorem Grid.conjIso_Jₗᵢ {t : K →L[ℂ] K} {e : K} (G : Grid t e) {r : ℕ} (hr : r < G.rstar)
    (hd : d ≤ G.c) (A : K →L[ℂ] K) : conjIso (G.Jₗᵢ hr hd) A = G.J r ∘L A ∘L G.Ja r := by
  rw [conjIso, G.Jₗᵢ_toCLM, G.adjoint_J]

variable {t : K →L[ℂ] K} {e : K} {τ lam u : ℝ} {P : ℕ}

namespace SepParams

theorem zero_mem_copies (h : SepParams t e τ lam u P) : 0 ∈ (sepGrid t e τ lam u P).copies := by
  rw [h.copies_eq]; simp

theorem d_mem_copies (h : SepParams t e τ lam u P) : d ∈ (sepGrid t e τ lam u P).copies := by
  rw [h.copies_eq]; simp

/-- Step 2: the hypotheses of Lemma 2.2 hold with `δ = (4d - 1) C₁ u`, if `M₀ ≤ u⁶ ρ^{P-1}` and
`2 (d + 1) B² δ ≤ η ≤ 1`. -/
theorem low (h : SepParams t e τ lam u P) {η : ℝ}
    (hP : sepM₀ t e lam ≤ u ^ 6 * rho τ d ^ (P - 1))
    (hη : 2 * ((d : ℝ) + 1) * lowB t τ ^ 2 * ((4 * (d : ℝ) - 1) * sepC₁ t e τ lam * u) ≤ η)
    (hη1 : η ≤ 1) :
    (sepGrid t e τ lam u P).Low τ ((4 * (d : ℝ) - 1) * sepC₁ t e τ lam * u) η where
  valid := h.valid
  τ_pos := h.τ_pos
  τ_le := h.τ_le
  ρ_pow := h.ρ_pow.le
  β_le := h.β_le hP
  δ_le := hη
  η_le := hη1

/-- The copy heads span `J₋K ⊕ J₊K`. -/
theorem copySpace_eq (h : SepParams t e τ lam u P) :
    (sepGrid t e τ lam u P).copySpace =
      LinearMap.range ((sepGrid t e τ lam u P).Jₗᵢ h.zero_lt_rstar h.d_le_c).toLinearMap ⊔
        LinearMap.range ((sepGrid t e τ lam u P).Jₗᵢ h.d_lt_rstar h.d_le_c).toLinearMap := by
  rw [Grid.copySpace, h.copies_eq, Finset.iSup_insert, Finset.iSup_singleton]
  rfl

/-- The hypotheses of Step 4 (`Sep.SplitHyp`) for the separation grid, with any constant `B ≥ 1 + τ`
such that `‖t^k‖ ≤ B` for all `k`. -/
theorem splitHyp (h : SepParams t e τ lam u P) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hP : sepM₀ t e lam ≤ u ^ 6 * rho τ d ^ (P - 1))
    (hη : 2 * ((d : ℝ) + 1) * lowB t τ ^ 2 * ((4 * (d : ℝ) - 1) * sepC₁ t e τ lam * u) ≤ η)
    (hC₂ : sepC₂ t e lam * u ≤ 1) {B : ℝ} (hB : ∀ k : ℕ, ‖t ^ k‖ ≤ B) (hB1 : 1 + τ ≤ B) :
    Sep.SplitHyp t ((sepGrid t e τ lam u P).Jₗᵢ h.zero_lt_rstar h.d_le_c)
      ((sepGrid t e τ lam u P).Jₗᵢ h.d_lt_rstar h.d_le_c) (sepGrid t e τ lam u P).S
      (sepGrid t e τ lam u P).D P τ η lam B :=
  have hG := h.valid
  have hL := h.low hP hη hη1
  have hinter : ∀ {r : ℕ} (hr : r < (sepGrid t e τ lam u P).rstar),
      r ∈ (sepGrid t e τ lam u P).copies → ∀ p : ℂ[X], p.natDegree ≤ d →
      ‖aeval (sepGrid t e τ lam u P).S p ∘L
          ((sepGrid t e τ lam u P).Jₗᵢ hr h.d_le_c).toContinuousLinearMap -
        ((sepGrid t e τ lam u P).Jₗᵢ hr h.d_le_c).toContinuousLinearMap ∘L aeval t p‖ ≤
          η * l1 p := by
    intro r hr hc p hp
    rw [Grid.Jₗᵢ_toCLM]
    exact hL.low_inter p hp hc
  { pow_d := h.block.pow_finrank
    pow_le_B := hB
    one_add_le_B := hB1
    one_le_B := by linarith [h.τ_pos]
    τ_le := h.τ_le
    η_pos := hη0
    η_le := hη1
    lam_ge := h.lam_ge
    P_pos := by have := h.P_ge; omega
    E_pos := (Grid.isBlock_S _ hG).finrank_pos
    nil := (Grid.isBlock_S _ hG).pow_finrank
    orth := fun v w => Grid.inner_J_J_of_ne _ (by have := h.d_pos; omega) v w
    D_Jm := by rw [Grid.Jₗᵢ_toCLM]; exact Grid.D_comp_J _ hG h.zero_mem_copies
    D_Jp := by rw [Grid.Jₗᵢ_toCLM]; exact Grid.D_comp_J _ hG h.d_mem_copies
    S_sub_D := by
      have h1 := hL.low_diff X (natDegree_X_le.trans h.d_pos)
      have h2 : l1 (X : ℂ[X]) = 1 := by
        have := Hyp.l1_X_pow 1
        rwa [pow_one] at this
      rwa [aeval_X, aeval_X, h2, mul_one] at h1
    low_norm := fun p hp => hL.low_norm p hp
    low_inter_m := hinter _ h.zero_mem_copies
    low_inter_p := hinter _ h.d_mem_copies
    long_power := by
      rw [Grid.conjIso_Jₗᵢ, Grid.conjIso_Jₗᵢ]
      exact h.long_power hC₂ }

/-- Proposition 3.1: the output of the separation step, for `u` and `P` such that
`M₀ ≤ u⁶ ρ^{P-1}`, `(4d - 1) C₁ u ≤ min{ξ, η / (2 (d + 1) B²)}` and `C₂ u ≤ 1`. -/
def sepOut (h : SepParams t e τ lam u P) {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hP : sepM₀ t e lam ≤ u ^ 6 * rho τ d ^ (P - 1))
    (hξ : (4 * (d : ℝ) - 1) * sepC₁ t e τ lam * u ≤ ξ)
    (hη : 2 * ((d : ℝ) + 1) * lowB t τ ^ 2 * ((4 * (d : ℝ) - 1) * sepC₁ t e τ lam * u) ≤ η)
    (hC₂ : sepC₂ t e lam * u ≤ 1) : SepOut t e τ η lam ξ :=
  have hG := h.valid
  have hL := h.low hP hη hη1
  have hlong : ‖(sepGrid t e τ lam u P).S ^ P - (lam : ℂ) •
      (conjIso ((sepGrid t e τ lam u P).Jₗᵢ h.d_lt_rstar h.d_le_c) t -
        conjIso ((sepGrid t e τ lam u P).Jₗᵢ h.zero_lt_rstar h.d_le_c) t)‖ ≤ 2 := by
    rw [Grid.conjIso_Jₗᵢ, Grid.conjIso_Jₗᵢ]
    exact h.long_power hC₂
  have hsplit := h.splitHyp hη0 hη1 hP hη hC₂ (B := Sep.B₀ t) (Sep.norm_pow_le_B₀ h.block.pow_finrank)
    (by linarith [h.τ_le, Sep.two_le_B₀ t])
  { P := P
    E := (sepGrid t e τ lam u P).E
    Jm := (sepGrid t e τ lam u P).Jₗᵢ h.zero_lt_rstar h.d_le_c
    Jp := (sepGrid t e τ lam u P).Jₗᵢ h.d_lt_rstar h.d_le_c
    S := (sepGrid t e τ lam u P).S
    D := (sepGrid t e τ lam u P).D
    P_ge := h.P_ge
    finrank_E := (sepGrid t e τ lam u P).finrank_E
    orth := fun v w => Grid.inner_J_J_of_ne _ (by have := h.d_pos; omega) v w
    block := by
      have h1 := Grid.isBlock_S _ hG
      have h2 : (sepGrid t e τ lam u P).h 0 0 = (sepGrid t e τ lam u P).J 0 e := by
        rw [h.groupM.h_base hG h.d_pos, pow_zero, Complex.ofReal_one, one_smul]
        rfl
      rw [h2] at h1
      exact h1
    D_Jm := hsplit.D_Jm
    D_Jp := hsplit.D_Jp
    Dadj_Jm := by rw [Grid.Jₗᵢ_toCLM]; exact Grid.adjoint_D_comp_J _ hG h.zero_mem_copies
    Dadj_Jp := by rw [Grid.Jₗᵢ_toCLM]; exact Grid.adjoint_D_comp_J _ hG h.d_mem_copies
    ι := Fin (sepGrid t e τ lam u P).rstar ⊕ Fin (sepGrid t e τ lam u P).rstar
    len := (sepGrid t e τ lam u P).shiftLen
    w := (sepGrid t e τ lam u P).shiftW
    w_eq := by
      rintro (i | i)
      · exact Or.inl rfl
      · exact Or.inr rfl
    shifts := by
      rw [← h.copySpace_eq]
      exact Grid.isTruncShifts_D _ hG
    exists_F := by
      intro k hk1 hkd
      have hr : d - k < (sepGrid t e τ lam u P).rstar := by show d - k < 2 * d; omega
      refine ⟨Sum.inl ⟨d - k, hr⟩, rfl, ?_⟩
      have h1 := h.groupM.recr (d - k) (by omega) (by omega)
      rw [Nat.zero_add] at h1
      rw [Grid.shiftLen_inl_recur _ h1]
      omega
    rank_le := by
      have h1 := (Grid.eq_rank _ hG).1
      have h2 : 2 * (sepGrid t e τ lam u P).rstar - 1 = 4 * d - 1 := by
        show 2 * (2 * d) - 1 = 4 * d - 1
        omega
      rwa [h2] at h1
    traceNorm_le := ((Grid.eq_rank _ hG).2.2.trans (h.β_le hP)).trans hξ
    low_diff := fun p hp => hL.low_diff p hp
    low_norm := fun p hp => hL.low_norm p hp
    low_inter_m := hsplit.low_inter_m
    low_inter_p := hsplit.low_inter_p
    low_inter_adj_m := by
      intro p hp
      rw [Grid.Jₗᵢ_toCLM]
      exact hL.low_inter_adjoint p hp h.zero_mem_copies
    low_inter_adj_p := by
      intro p hp
      rw [Grid.Jₗᵢ_toCLM]
      exact hL.low_inter_adjoint p hp h.d_mem_copies
    low_comp := by
      intro p hp
      have h1 := hL.low_comp p hp
      rw [h.copies_eq, Finset.sum_pair (by have := h.d_pos; omega)] at h1
      rw [conjIso, conjIso, Grid.Jₗᵢ_toCLM, Grid.Jₗᵢ_toCLM]
      exact h1
    long_power := hlong
    split := fun θ _ pp hpp pm hpm => hsplit.split h.d_pos θ pp hpp pm hpm
    reach := by
      refine Sep.reach (Grid.isBlock_S _ hG) _ _ ((d - 1) * P + 1) ?_ ?_
      · intro x
        rw [Grid.Jₗᵢ_toCLM, Grid.adjoint_J]
        exact h.Ja_S_pow x
      · intro v
        exact h.J_mem_range v }

end SepParams

/-- The choice of `u` and `P` in Steps 2 and 3: first `u ∈ (0, 1)` with
`(4d - 1) C₁ u ≤ min{ξ, η / (2 (d + 1) B²)}` and `C₂ u ≤ 1`, then `P ≥ d + 2` with
`M₀ ≤ u⁶ ρ^{P-1}`. -/
theorem exists_sepParams (t : K →L[ℂ] K) (e : K) (hb : IsBlock t e) (τ η lam ξ : ℝ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hlam : 2 ≤ lam) (hξ : 0 < ξ) :
    ∃ (u : ℝ) (P : ℕ), SepParams t e τ lam u P ∧
      sepM₀ t e lam ≤ u ^ 6 * rho τ d ^ (P - 1) ∧
      (4 * (d : ℝ) - 1) * sepC₁ t e τ lam * u ≤ ξ ∧
      2 * ((d : ℝ) + 1) * lowB t τ ^ 2 * ((4 * (d : ℝ) - 1) * sepC₁ t e τ lam * u) ≤ η ∧
      sepC₂ t e lam * u ≤ 1 := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hb.finrank_pos
  have hκ : 0 ≤ κ t e := κ_nonneg
  have hκ' : 0 ≤ κ' t e := κ'_nonneg
  have hC₁ : 0 ≤ sepC₁ t e τ lam := le_trans (by positivity) (le_max_right _ _)
  have hC₂ : 0 ≤ sepC₂ t e lam := by unfold sepC₂; positivity
  have hA : 0 ≤ (4 * (d : ℝ) - 1) * sepC₁ t e τ lam := mul_nonneg (by linarith) hC₁
  have hBB : 0 ≤ 2 * ((d : ℝ) + 1) * lowB t τ ^ 2 := by positivity
  set Cbig : ℝ := (4 * (d : ℝ) - 1) * sepC₁ t e τ lam * (1 + 2 * ((d : ℝ) + 1) * lowB t τ ^ 2)
    + sepC₂ t e lam + 1 with hCbig
  have hCbig1 : 1 ≤ Cbig := by
    have : 0 ≤ (4 * (d : ℝ) - 1) * sepC₁ t e τ lam * (1 + 2 * ((d : ℝ) + 1) * lowB t τ ^ 2) :=
      mul_nonneg hA (by linarith)
    linarith
  have hCbig0 : 0 < Cbig := by linarith
  set m : ℝ := min ξ (min η 1) with hm
  have hm0 : 0 < m := lt_min hξ (lt_min hη one_pos)
  have hmξ : m ≤ ξ := min_le_left _ _
  have hmη : m ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set u : ℝ := m / (2 * Cbig) with hu
  have hu0 : 0 < u := by positivity
  have hCu : Cbig * u = m / 2 := by rw [hu]; field_simp
  have hu1 : u < 1 := by
    have : u ≤ Cbig * u := le_mul_of_one_le_left hu0.le hCbig1
    linarith
  have h1 : (4 * (d : ℝ) - 1) * sepC₁ t e τ lam * u ≤ Cbig * u := by
    refine mul_le_mul_of_nonneg_right ?_ hu0.le
    have : 0 ≤ (4 * (d : ℝ) - 1) * sepC₁ t e τ lam * (2 * ((d : ℝ) + 1) * lowB t τ ^ 2) :=
      mul_nonneg hA hBB
    rw [hCbig]
    linarith
  have h2 : 2 * ((d : ℝ) + 1) * lowB t τ ^ 2 * ((4 * (d : ℝ) - 1) * sepC₁ t e τ lam * u) ≤
      Cbig * u := by
    have e1 : 2 * ((d : ℝ) + 1) * lowB t τ ^ 2 * ((4 * (d : ℝ) - 1) * sepC₁ t e τ lam * u) =
        (4 * (d : ℝ) - 1) * sepC₁ t e τ lam * (2 * ((d : ℝ) + 1) * lowB t τ ^ 2) * u := by ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ hu0.le
    rw [hCbig]
    linarith
  have h3 : sepC₂ t e lam * u ≤ Cbig * u := by
    refine mul_le_mul_of_nonneg_right ?_ hu0.le
    have : 0 ≤ (4 * (d : ℝ) - 1) * sepC₁ t e τ lam * (1 + 2 * ((d : ℝ) + 1) * lowB t τ ^ 2) :=
      mul_nonneg hA (by linarith)
    rw [hCbig]
    linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (sepM₀ t e lam / u ^ 6)
    (one_lt_rho hτ hb.finrank_pos)
  refine ⟨u, n + d + 2, ⟨hb, hτ, hτ1, hlam, hu0, hu1, by omega⟩, ?_, by linarith, by linarith,
    by linarith⟩
  have hρ1 : 1 ≤ rho τ d := (one_lt_rho hτ hb.finrank_pos).le
  have h4 : rho τ d ^ n ≤ rho τ d ^ (n + d + 2 - 1) := pow_le_pow_right₀ hρ1 (by omega)
  have h5 : sepM₀ t e lam / u ^ 6 ≤ rho τ d ^ (n + d + 2 - 1) := hn.le.trans h4
  rw [div_le_iff₀ (by positivity)] at h5
  linarith

/-- Proposition 3.1 (`prop:sep-step`): for a block `(K, t, e)`, `0 < τ, η ≤ 1`, `λ ≥ 2` and `ξ > 0` there
are `P`, `E`, `J₋`, `J₊`, `S`, `D` with the properties (a)–(e), bundled as `SepOut t e τ η lam ξ`. -/
theorem exists_sepOut (t : K →L[ℂ] K) (e : K) (hb : IsBlock t e) (τ η lam ξ : ℝ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) (hlam : 2 ≤ lam) (hξ : 0 < ξ) :
    Nonempty (SepOut t e τ η lam ξ) := by
  obtain ⟨u, P, h, hP, h1, h2, h3⟩ := exists_sepParams t e hb τ η lam ξ hτ hτ1 hη hlam hξ
  exact ⟨h.sepOut hη hη1 hP h1 h2 h3⟩

end Subset
