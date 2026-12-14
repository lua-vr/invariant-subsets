import Subset.ConvTaper

/-!
# The conversion step: the boundary sum

§4 of `overleaf/subset.tex`, proof of Proposition 4.1 (`prop:conversion`): "The boundary sum", (4.7)
`eq:taper-boundary`, and part (a) (the description of $`D` on the tapered grid).
-/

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

variable {t : K →L[ℂ] K} {e : K} {q : ℂ[X]} {ϑ τ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊" => convGrid t e q ϑ τ Γ m γ c
local notation "hh" => d + convL q

/-- The copy head contributes at most $`\kappa \gamma \rho^d` to the boundary sum. -/
theorem convGrid_βhead_zero_le (P : ConvPar t e q ϑ τ Γ m γ c) :
    (𝔊).βhead 0 ≤ κ t e * (γ * rho τ d ^ d) := by
  have h : (𝔊).βhead 0 = ‖coord t e (d - 1)‖ * (γ * rho τ d ^ d) / 1 :=
    (𝔊).βhead_copy convGrid_head_zero
  rw [h, div_one]
  exact mul_le_mul_of_nonneg_right (norm_coord_le_κ _)
    (mul_nonneg P.γ_pos.le (pow_nonneg P.ρ_pos.le _))

/-- The head of row $`s \ge 1` contributes at most $`\gamma \rho^h (1 + |q|_1)/G_s` to the boundary
sum. -/
theorem convGrid_βhead_succ_le (P : ConvPar t e q ϑ τ Γ m γ c) {s : ℕ} (hs : s + 1 ≤ m) :
    (𝔊).βhead (s + 1) ≤ γ * rho τ d ^ hh * (1 + l1 q) / convG Γ ϑ (s + 1) := by
  have h : (𝔊).βhead (s + 1) = 1 / convG Γ ϑ (s + 1) * ‖(𝔊).g (s + 1) d -
      psum (convL q) (C (convW m (s + 1) : ℂ) * q) (fun j => (𝔊).h (s + 1 - 1) (d + j))‖ :=
    (𝔊).βhead_recur (convGrid_head_succ s)
  have hG := convG_pos P.Γ_pos P.ϑ_pos (s + 1)
  have hB : 0 ≤ γ * rho τ d ^ hh := mul_nonneg P.γ_pos.le (pow_nonneg P.ρ_pos.le _)
  have hmono : ∀ k, k ≤ hh → γ * rho τ d ^ k ≤ γ * rho τ d ^ hh := fun k hk =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one_le_ρ hk) P.γ_pos.le
  have h1 : ‖(𝔊).g (s + 1) d‖ ≤ γ * rho τ d ^ hh :=
    ((𝔊).norm_g_le P.valid (s + 1) d).trans (hmono d (Nat.le_add_right _ _))
  have h2 : ‖psum (convL q) (C (convW m (s + 1) : ℂ) * q) (fun j => (𝔊).h (s + 1 - 1) (d + j))‖ ≤
      l1 q * (γ * rho τ d ^ hh) := by
    rw [psum_C_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (convW_nonneg P.two_le_m hs)]
    have h3 : ‖psum (convL q) q (fun j => (𝔊).h (s + 1 - 1) (d + j))‖ ≤
        l1 q * (γ * rho τ d ^ hh) := by
      refine norm_psum_le _ _ _ fun j hj => ?_
      rw [Nat.add_sub_cancel, (𝔊).h_gap (show s < m + 1 by omega)
        (by rw [convGrid_n]; exact Nat.le_add_right _ _)]
      exact ((𝔊).norm_g_le P.valid s (d + j)).trans (hmono _ (by omega))
    exact (mul_le_mul (convW_le_one P.two_le_m (Nat.succ_pos s)) h3 (norm_nonneg _)
      zero_le_one).trans (by rw [one_mul])
  rw [h, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hG.le
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- The geometric sum in the proof of (4.7):
$`\sum_{s=1}^m 1/G_s \le 1/(\Gamma (1 - \vartheta^{-1}))`. (The formalized bound for the recursion
heads does not use it; see `REVIEW.md`.) -/
theorem sum_inv_convG_le {Γ ϑ : ℝ} (hΓ : 0 < Γ) (hϑ : 1 < ϑ) (m : ℕ) :
    ∑ s ∈ Finset.range m, 1 / convG Γ ϑ (s + 1) ≤ 1 / (Γ * (1 - ϑ⁻¹)) := by
  have hϑ0 : 0 < ϑ := lt_trans zero_lt_one hϑ
  have h1 : ϑ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hϑ
  have h2 : 0 < 1 - ϑ⁻¹ := by linarith
  have h3 : ∑ s ∈ Finset.range m, 1 / convG Γ ϑ (s + 1) =
      1 / Γ * ∑ s ∈ Finset.range m, ϑ⁻¹ ^ s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [convG, Nat.add_sub_cancel, inv_pow]
    field_simp
  rw [h3, geom_sum_eq h1.ne, one_div_mul_eq_div, div_le_div_iff₀ hΓ (by positivity)]
  have h4 : (ϑ⁻¹ ^ m - 1) / (ϑ⁻¹ - 1) = (1 - ϑ⁻¹ ^ m) / (1 - ϑ⁻¹) := by
    rw [← neg_sub, ← neg_sub (1 : ℝ) ϑ⁻¹, neg_div_neg_eq]
  have h5 : (1 - ϑ⁻¹ ^ m) / (1 - ϑ⁻¹) ≤ 1 / (1 - ϑ⁻¹) :=
    div_le_div_of_nonneg_right (by have := pow_nonneg (inv_nonneg.2 hϑ0.le) m; linarith) h2.le
  rw [h4]
  calc (1 - ϑ⁻¹ ^ m) / (1 - ϑ⁻¹) * (Γ * (1 - ϑ⁻¹)) ≤ 1 / (1 - ϑ⁻¹) * (Γ * (1 - ϑ⁻¹)) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = 1 * Γ := by field_simp

/-- $`\sum_{s=1}^m 1/G_s \le m/\Gamma`, as $`G_s \ge \Gamma` for $`\vartheta \ge 1`. -/
theorem sum_inv_convG_le_div {Γ ϑ : ℝ} (hΓ : 0 < Γ) (hϑ : 1 ≤ ϑ) (m : ℕ) :
    ∑ s ∈ Finset.range m, 1 / convG Γ ϑ (s + 1) ≤ m / Γ := by
  calc ∑ s ∈ Finset.range m, 1 / convG Γ ϑ (s + 1) ≤ ∑ s ∈ Finset.range m, 1 / Γ :=
        Finset.sum_le_sum fun s _ => one_div_le_one_div_of_le hΓ (le_convG hΓ.le hϑ _)
    _ = m / Γ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]

/-- The row ends: $`\|h_{s+1,0}\| \le \|\Upsilon_{s+1}\| \le K_1 G_m` for $`s < m`. -/
theorem norm_convGrid_h_zero_le (P : ConvPar t e q ϑ τ Γ m γ c) {K₁ : ℝ}
    (hK : RowBound t e q ϑ τ Γ m γ c K₁) {s : ℕ} (hs : s + 1 ≤ m) :
    ‖(𝔊).h (s + 1) 0‖ ≤ K₁ * convG Γ ϑ m :=
  ((𝔊).norm_h_le_norm_Υ (s + 1) (show 0 < hh from Nat.add_pos_left P.d_pos _)).trans
    ((hK.2 (s + 1) (Nat.succ_pos s) hs).trans
      (mul_le_mul_of_nonneg_left (convG_mono P.Γ_pos.le P.one_le_ϑ hs) hK.1))

/-- *Eq. (4.7)* (`eq:taper-boundary`), in the form of Remark 4.3 (`rem:theta-one`), valid for
$`\vartheta \ge 1`: if the rows satisfy (4.4) with the constant $`K_1`, then
$`\beta \le \kappa \gamma \rho^d + m \gamma \rho^h (1 + |q|_1)/\Gamma + m K_1 \Gamma \vartheta^{m-1}/(\gamma \rho^{c-1})`.
(For $`\vartheta > 1` the paper bounds the middle term by
$`\gamma \rho^h (1 + |q|_1)/(\Gamma (1 - \vartheta^{-1}))`; either bound is small once $`m` is fixed
and $`\gamma` is small.) -/
theorem convGrid_β_le (P : ConvPar t e q ϑ τ Γ m γ c) {K₁ : ℝ}
    (hK : RowBound t e q ϑ τ Γ m γ c K₁) :
    (𝔊).β ≤ κ t e * (γ * rho τ d ^ d)
      + m * (γ * rho τ d ^ hh * (1 + l1 q)) / Γ
      + m * K₁ * (Γ * ϑ ^ (m - 1)) / (γ * rho τ d ^ (c - 1)) := by
  have hβ : (𝔊).β = ∑ r ∈ Finset.range (m + 1), (𝔊).βhead r +
      ∑ r ∈ Finset.range m, ‖(𝔊).h (r + 1) 0‖ / (γ * rho τ d ^ (c - 1)) := rfl
  have hgap : 0 < γ * rho τ d ^ (c - 1) := mul_pos P.γ_pos (pow_pos P.ρ_pos _)
  have hB : 0 ≤ γ * rho τ d ^ hh * (1 + l1 q) :=
    mul_nonneg (mul_nonneg P.γ_pos.le (pow_nonneg P.ρ_pos.le _)) (by have := l1_nonneg q; linarith)
  rw [hβ, Finset.sum_range_succ', add_comm (κ t e * (γ * rho τ d ^ d))]
  refine add_le_add (add_le_add ?_ (convGrid_βhead_zero_le P)) ?_
  · calc ∑ s ∈ Finset.range m, (𝔊).βhead (s + 1)
        ≤ ∑ s ∈ Finset.range m, γ * rho τ d ^ hh * (1 + l1 q) * (1 / convG Γ ϑ (s + 1)) :=
          Finset.sum_le_sum fun s hs => by
            rw [mul_one_div]
            exact convGrid_βhead_succ_le P (Finset.mem_range.1 hs)
      _ = γ * rho τ d ^ hh * (1 + l1 q) * ∑ s ∈ Finset.range m, 1 / convG Γ ϑ (s + 1) := by
          rw [Finset.mul_sum]
      _ ≤ γ * rho τ d ^ hh * (1 + l1 q) * (m / Γ) :=
          mul_le_mul_of_nonneg_left (sum_inv_convG_le_div P.Γ_pos P.one_le_ϑ m) hB
      _ = m * (γ * rho τ d ^ hh * (1 + l1 q)) / Γ := by ring
  · calc ∑ r ∈ Finset.range m, ‖(𝔊).h (r + 1) 0‖ / (γ * rho τ d ^ (c - 1))
        ≤ ∑ r ∈ Finset.range m, K₁ * convG Γ ϑ m / (γ * rho τ d ^ (c - 1)) :=
          Finset.sum_le_sum fun r hr => div_le_div_of_nonneg_right
            (norm_convGrid_h_zero_le P hK (Finset.mem_range.1 hr)) hgap.le
      _ = m * K₁ * (Γ * ϑ ^ (m - 1)) / (γ * rho τ d ^ (c - 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, convG]
          ring

/-! ## Part (a): the comparison operator on the tapered grid -/

/-- The position of the coordinate with index $`z` in part (a): the head of row $`s + 1` for
`Sum.inl s`, the gap of row $`s` for `Sum.inr s`. -/
def convPos (m c : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    (Σ x : Fin m ⊕ Fin (m + 1), Fin (Sum.elim (fun _ => finrank ℂ K) (fun _ => c - finrank ℂ K) x)) →
      ℕ × ℕ
  | ⟨.inl s, j⟩ => ((s : ℕ) + 1, (j : ℕ))
  | ⟨.inr s, j⟩ => ((s : ℕ), finrank ℂ K + (j : ℕ))

theorem convPos_injective : Function.Injective (convPos m c K) := by
  rintro ⟨s | s, j⟩ ⟨s' | s', j'⟩ h
  · have h1 : (s : ℕ) + 1 = (s' : ℕ) + 1 := congrArg Prod.fst h
    have h2 : (j : ℕ) = j' := congrArg Prod.snd h
    obtain rfl : s = s' := Fin.ext (by omega)
    obtain rfl : j = j' := Fin.ext h2
    rfl
  · have h2 : (j : ℕ) = d + (j' : ℕ) := congrArg Prod.snd h
    have := j.2
    simp only [Sum.elim_inl] at this
    omega
  · have h2 : d + (j : ℕ) = (j' : ℕ) := congrArg Prod.snd h
    have := j'.2
    simp only [Sum.elim_inl] at this
    omega
  · have h1 : (s : ℕ) = (s' : ℕ) := congrArg Prod.fst h
    have h2 : d + (j : ℕ) = d + (j' : ℕ) := congrArg Prod.snd h
    obtain rfl : s = s' := Fin.ext h1
    obtain rfl : j = j' := Fin.ext (by omega)
    rfl

theorem convPos_lt (hdc : d ≤ c)
    (z : Σ x : Fin m ⊕ Fin (m + 1), Fin (Sum.elim (fun _ => d) (fun _ => c - d) x)) :
    (convPos m c K z).1 < m + 1 ∧ (convPos m c K z).2 < c ∧
      ((convPos m c K z).1 ≠ 0 ∨ d ≤ (convPos m c K z).2) := by
  rcases z with ⟨s | s, j⟩
  · have h1 := s.2
    have h2 := j.2
    simp only [Sum.elim_inl] at h2
    exact ⟨by show (s : ℕ) + 1 < m + 1; omega, by show (j : ℕ) < c; omega,
      Or.inl (Nat.succ_ne_zero _)⟩
  · have h1 := s.2
    have h2 := j.2
    simp only [Sum.elim_inr] at h2
    exact ⟨h1, by show d + (j : ℕ) < c; omega, Or.inr (Nat.le_add_right _ _)⟩

/-- Proposition 4.1(a), second assertion: on $`(JK)^\perp`, $`D` is an orthogonal sum of $`m`
truncated shifts of weight $`1` and length $`d` (the heads of the rows $`1, \dots, m`) and of
$`m + 1` truncated shifts of weight $`\rho` and length $`c - d` (the gaps). -/
theorem convGrid_shifts (P : ConvPar t e q ϑ τ Γ m γ c) :
    IsTruncShifts (𝔊).D (LinearMap.range ((𝔊).J 0 : K →ₗ[ℂ] (𝔊).E)) (ι := Fin m ⊕ Fin (m + 1))
      (Sum.elim (fun _ => d) (fun _ => c - d)) (Sum.elim (fun _ => 1) (fun _ => rho τ d)) := by
  have hc := P.lt_c
  have hdc : d ≤ c := by omega
  have hG := P.valid
  refine ⟨fun z => (𝔊).φ (convPos m c K z).1 (convPos m c K z).2, ?_, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro z z'
    obtain ⟨h1, h2, -⟩ := convPos_lt hdc z
    rw [(𝔊).inner_φ_φ]
    by_cases h : z = z'
    · subst h
      rw [ite_eq_left ⟨rfl, rfl, h1, h2⟩, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right]
      rintro ⟨e1, e2, -⟩
      exact h (convPos_injective (Prod.ext e1 e2))
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      obtain ⟨-, -, h3⟩ := convPos_lt hdc z
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      rintro _ ⟨v, rfl⟩
      rw [ContinuousLinearMap.coe_coe, (𝔊).inner_J_left,
        (𝔊).Ja_φ_eq_zero (h3.imp (fun h' => Ne.symm h') id), inner_zero_right]
    · intro x hx
      rw [Submodule.mem_orthogonal] at hx
      have hJa : ∀ r ∈ (𝔊).copies, (𝔊).Ja r x = 0 := by
        intro r hr
        rw [convGrid_copies, Finset.mem_singleton] at hr
        rw [hr]
        refine ext_inner_left ℂ fun v => ?_
        rw [inner_zero_right, ← (𝔊).inner_J_left]
        exact hx _ ⟨v, rfl⟩
      rw [← (𝔊).sum_smul_φ x]
      refine Submodule.sum_mem _ fun p _ => ?_
      obtain ⟨r, i⟩ := p
      by_cases hi : d ≤ (i : ℕ)
      · refine Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨⟨.inr r, ⟨(i : ℕ) - d, ?_⟩⟩, ?_⟩)
        · show (i : ℕ) - d < c - d
          have : (i : ℕ) < c := i.2
          omega
        · show (𝔊).φ (r : ℕ) (d + ((i : ℕ) - d)) = (𝔊).φ (r : ℕ) (i : ℕ)
          rw [Nat.add_sub_cancel' hi]
      · by_cases hr : (r : ℕ) = 0
        · have hk : (𝔊).head r = .copy 1 := by rw [hr]; rfl
          rw [(𝔊).coord_eq_zero_of_Ja hJa hk (not_le.1 hi), zero_smul]
          exact Submodule.zero_mem _
        · refine Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨⟨.inl ⟨(r : ℕ) - 1, ?_⟩, ⟨(i : ℕ), ?_⟩⟩, ?_⟩)
          · have : (r : ℕ) < m + 1 := r.2
            omega
          · show (i : ℕ) < d
            omega
          · show (𝔊).φ ((r : ℕ) - 1 + 1) (i : ℕ) = (𝔊).φ (r : ℕ) (i : ℕ)
            rw [Nat.sub_add_cancel (by omega)]
  · rintro (s | s) j
    · have hj : (j : ℕ) < d := j.2
      have e1 : (𝔊).D ((𝔊).φ ((s : ℕ) + 1) (j : ℕ)) =
          if (j : ℕ) + 1 < d then (𝔊).φ ((s : ℕ) + 1) ((j : ℕ) + 1) else 0 :=
        (𝔊).D_φ_recur hG (show (s : ℕ) + 1 < m + 1 by have := s.2; omega) (convGrid_head_succ s) hj
      show (𝔊).D ((𝔊).φ ((s : ℕ) + 1) (j : ℕ)) = _
      rw [e1]
      by_cases h : (j : ℕ) + 1 < d
      · have h' : (j : ℕ) + 1 < Sum.elim (fun _ : Fin m => d) (fun _ : Fin (m + 1) => c - d)
          (Sum.inl s) := h
        rw [ite_eq_left h, dite_eq_left h']
        show _ = ((1 : ℝ) : ℂ) • (𝔊).φ ((s : ℕ) + 1) ((j : ℕ) + 1)
        rw [Complex.ofReal_one, one_smul]
      · have h' : ¬((j : ℕ) + 1 < Sum.elim (fun _ : Fin m => d) (fun _ : Fin (m + 1) => c - d)
          (Sum.inl s)) := h
        rw [ite_eq_right h, dite_eq_right h']
    · have hj : (j : ℕ) < c - d := j.2
      have e1 : (𝔊).D ((𝔊).φ (s : ℕ) (d + (j : ℕ))) = (𝔊).gapD s (d + (j : ℕ)) :=
        (𝔊).D_φ_gap s.2 (by rw [convGrid_n]; exact Nat.le_add_right _ _) (show d + (j : ℕ) < c by omega)
      show (𝔊).D ((𝔊).φ (s : ℕ) (d + (j : ℕ))) = _
      rw [e1, Grid.gapD]
      by_cases h : (j : ℕ) + 1 < c - d
      · have h' : (j : ℕ) + 1 < Sum.elim (fun _ : Fin m => d) (fun _ : Fin (m + 1) => c - d)
          (Sum.inr s) := h
        rw [dite_eq_left h', ite_eq_left (show d + (j : ℕ) + 1 < (𝔊).c from by
          show d + (j : ℕ) + 1 < c; omega)]
        rfl
      · have h' : ¬((j : ℕ) + 1 < Sum.elim (fun _ : Fin m => d) (fun _ : Fin (m + 1) => c - d)
          (Sum.inr s)) := h
        rw [dite_eq_right h', ite_eq_right (show ¬(d + (j : ℕ) + 1 < (𝔊).c) from by
          show ¬(d + (j : ℕ) + 1 < c); omega)]

end Subset
