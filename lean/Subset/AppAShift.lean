/-
Appendix A of `subset.tex`, proof of Proposition A.2 (`prop:reis-cstep`): part (a) for the affine grid,
the maps `Υ_s`, `Q`, `Δ_s` with (A.7) `eq:Us-rec` and (A.8) `eq:Um-bound`.
-/

import Subset.AppAGrid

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

variable {t : K →L[ℂ] K} {e : K} {α β : ℂ} {ϱ ρ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊" => affGrid t e α β ϱ ρ Γ m γ c
local notation "hh" => d + 1

/-- Proposition A.2, property (a) of Proposition 4.1 for the affine grid: on `(JK)ᗮ`, `D` is an
orthogonal sum of `m` truncated shifts of weight `1` and length `d` and of `m + 1` truncated shifts of
weight `ρ` and length `c - d`. -/
theorem affGrid_shifts (P : AffPar t e α β ϱ ρ Γ m γ c) :
    IsTruncShifts (𝔊).D (LinearMap.range ((𝔊).J 0 : K →ₗ[ℂ] (𝔊).E)) (ι := Fin m ⊕ Fin (m + 1))
      (Sum.elim (fun _ => d) (fun _ => c - d)) (Sum.elim (fun _ => 1) (fun _ => ρ)) := by
  have hc := P.c_ge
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
        rw [affGrid_copies, Finset.mem_singleton] at hr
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
        (𝔊).D_φ_recur hG (show (s : ℕ) + 1 < m + 1 by have := s.2; omega) (affGrid_head_succ s) hj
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
        (𝔊).D_φ_gap s.2 (by rw [affGrid_n]; exact Nat.le_add_right _ _) (show d + (j : ℕ) < c by omega)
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


/-! ### The maps `Q`, `Δ_s`, `Υ_s` -/

theorem natDegree_affine_le (α β : ℂ) : (C α + C β * X : ℂ[X]).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [natDegree_C]; exact Nat.zero_le _
  · exact (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem dnorm_affine_le (α β : ℂ) : dnorm (C α + C β * X) ≤ ‖α‖ + ‖β‖ := by
  refine Real.sSup_le ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rintro _ ⟨z, hz, rfl⟩
  have hz1 : ‖z‖ ≤ 1 := by simpa using hz
  simp only [eval_add, eval_mul, eval_C, eval_X]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hz1

variable (K α β) in
/-- The operator `Q` on `ℂ^{d+1}`: `Q e'_i = α e'_i + β e'_{i+1}` for `i < d`, `Q e'_d = 0`. -/
def affQ : EuclideanSpace ℂ (Fin hh) →L[ℂ] EuclideanSpace ℂ (Fin hh) :=
  aeval (truncShift hh) (C α + C β * X) ∘L headProj hh d

/-- `‖Q‖ ≤ ϱ`. -/
theorem norm_affQ_le (hαβ : ‖α‖ + ‖β‖ ≤ ϱ) : ‖affQ K α β‖ ≤ ϱ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 := (norm_aeval_truncShift_le hh (C α + C β * X)).trans (dnorm_affine_le α β)
  have h2 := norm_headProj_le hh d
  calc _ ≤ (‖α‖ + ‖β‖) * 1 := mul_le_mul h1 h2 (norm_nonneg _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ϱ := by rw [mul_one]; exact hαβ

theorem affQ_stdv {i : ℕ} (hi : i < d) :
    affQ K α β (stdv hh i) = α • stdv hh i + β • stdv hh (i + 1) := by
  rw [affQ, ContinuousLinearMap.comp_apply, headProj_stdv _ _ (by omega), ite_eq_left hi,
    aeval_truncShift_stdv _ _ (natDegree_affine_le α β), psum_one_affine]
  rfl

theorem affQ_stdv_last : affQ K α β (stdv hh d) = 0 := by
  rw [affQ, ContinuousLinearMap.comp_apply, headProj_stdv _ _ (by omega),
    ite_eq_right (lt_irrefl _), map_zero]

variable (t e α β ϱ ρ Γ m γ c) in
/-- The map `Δ_s : ℂ^{d+1} → E`: `Δ_s e'_i = G_s φ_{s,i}` for `i < d` and `Δ_s e'_d = γ ρ^d φ_{s,d}`. -/
def affΔ (s : ℕ) : EuclideanSpace ℂ (Fin hh) →L[ℂ] (𝔊).E :=
  tab fun i : Fin hh =>
    ((if (i : ℕ) < d then convG Γ (2 * ϱ) s else γ * ρ ^ (i : ℕ) : ℝ) : ℂ) • (𝔊).φ s i

/-- (A.7) `eq:Us-rec`, first part: `Υ_s = Υ_{s-1} Q + Δ_s` for `1 ≤ s ≤ m`. -/
theorem affΥ_succ {s : ℕ} (hs : s + 1 ≤ m) :
    (𝔊).Υ hh (s + 1) = (𝔊).Υ hh s ∘L affQ K α β + affΔ t e α β ϱ ρ Γ m γ c (s + 1) := by
  refine ext_single _ _ fun i => ?_
  rw [← stdv_of_lt i.2, (𝔊).Υ_stdv _ i.2, _root_.add_apply, ContinuousLinearMap.comp_apply]
  have hΔ : affΔ t e α β ϱ ρ Γ m γ c (s + 1) (stdv hh i) =
      ((if (i : ℕ) < d then convG Γ (2 * ϱ) (s + 1) else γ * ρ ^ (i : ℕ) : ℝ) : ℂ)
        • (𝔊).φ (s + 1) i := by
    rw [stdv_of_lt i.2, affΔ, tab_single]
  rw [hΔ]
  by_cases hi : (i : ℕ) < d
  · rw [ite_eq_left hi, affQ_stdv hi, affGrid_h_succ hs hi, map_add, map_smul, map_smul,
      (𝔊).Υ_stdv _ (by omega), (𝔊).Υ_stdv _ (by omega)]
  · have hid : (i : ℕ) = d := by have := i.2; omega
    rw [ite_eq_right hi, hid, affQ_stdv_last, map_zero, zero_add, affGrid_h_gap hs le_rfl]

/-- `‖Δ_s‖ ≤ G_s`, if `γ ρ^d ≤ Γ`. -/
theorem norm_affΔ_le (P : AffPar t e α β ϱ ρ Γ m γ c) (hγ : γ * ρ ^ d ≤ Γ) (s : ℕ) :
    ‖affΔ t e α β ϱ ρ Γ m γ c s‖ ≤ convG Γ (2 * ϱ) s := by
  have hG := P.G_pos s
  refine (𝔊).norm_tab_smul_φ_le s _ _ hG.le fun i => ?_
  split_ifs with hi
  · rw [abs_of_pos hG]
  · rw [abs_of_pos (mul_pos P.γ_pos (pow_pos P.ρ_pos _))]
    refine le_trans ?_ (hγ.trans (le_convG P.Γ_pos.le P.one_lt_ϑ.le s))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one_lt_ρ.le (by have := i.2; omega))
      P.γ_pos.le

/-- `J^* Δ_s = 0` for `s ≥ 1`. -/
theorem Ja_affΔ (s : ℕ) : (𝔊).Ja 0 ∘L affΔ t e α β ϱ ρ Γ m γ c (s + 1) = 0 := by
  refine ext_single _ _ fun i => ?_
  rw [ContinuousLinearMap.comp_apply, affΔ, tab_single, map_smul,
    (𝔊).Ja_φ_eq_zero (Or.inl (Nat.succ_ne_zero s).symm), smul_zero, _root_.zero_apply]

theorem affΥ_zero_split :
    (𝔊).Υ hh 0 =
      tab (fun i : Fin hh => if (i : ℕ) < d then (𝔊).J 0 ((t ^ (i : ℕ)) e) else 0) +
      tab (fun i : Fin hh =>
        ((if (i : ℕ) < d then 0 else γ * ρ ^ (i : ℕ) : ℝ) : ℂ) • (𝔊).φ 0 i) := by
  refine ext_single _ _ fun i => ?_
  rw [Grid.Υ, _root_.add_apply, tab_single, tab_single, tab_single]
  by_cases hi : (i : ℕ) < d
  · rw [ite_eq_left hi, ite_eq_left hi, affGrid_h_zero hi, Complex.ofReal_zero, zero_smul,
      add_zero]
  · rw [ite_eq_right hi, ite_eq_right hi, zero_add, affGrid_h_gap (Nat.zero_le m) (not_lt.1 hi)]

theorem norm_tab_pow_le :
    ‖tab (fun i : Fin hh => if (i : ℕ) < d then (𝔊).J 0 ((t ^ (i : ℕ)) e) else 0)‖ ≤ κ' t e := by
  refine (Hyp.norm_tab_le_sum _).trans ?_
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

/-- `‖Υ_0‖ ≤ κ' + 1`, if `γ ρ^d ≤ Γ ≤ 1`. -/
theorem norm_affΥ_zero_le (P : AffPar t e α β ϱ ρ Γ m γ c) (hγ : γ * ρ ^ d ≤ Γ)
    (hΓ1 : Γ ≤ 1) : ‖(𝔊).Υ hh 0‖ ≤ κ' t e + 1 := by
  rw [affΥ_zero_split]
  refine (norm_add_le _ _).trans (add_le_add norm_tab_pow_le ?_)
  refine (𝔊).norm_tab_smul_φ_le 0 _ 1 zero_le_one fun i => ?_
  split_ifs with hi
  · rw [abs_zero]; exact zero_le_one
  · rw [abs_of_pos (mul_pos P.γ_pos (pow_pos P.ρ_pos _))]
    refine le_trans ?_ (hγ.trans hΓ1)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one_lt_ρ.le (by have := i.2; omega))
      P.γ_pos.le

/-- `‖J^* Υ_0‖ ≤ κ'`. -/
theorem norm_Ja_affΥ_zero_le (P : AffPar t e α β ϱ ρ Γ m γ c) :
    ‖(𝔊).Ja 0 ∘L (𝔊).Υ hh 0‖ ≤ κ' t e := by
  have h : (𝔊).Ja 0 ∘L (𝔊).Υ hh 0 = (𝔊).Ja 0 ∘L
      tab (fun i : Fin hh => if (i : ℕ) < d then (𝔊).J 0 ((t ^ (i : ℕ)) e) else 0) := by
    rw [affΥ_zero_split, ContinuousLinearMap.comp_add, add_eq_left]
    refine ext_single _ _ fun i => ?_
    rw [ContinuousLinearMap.comp_apply, tab_single, map_smul, _root_.zero_apply]
    by_cases hi : (i : ℕ) < d
    · rw [ite_eq_left hi, Complex.ofReal_zero, zero_smul]
    · rw [(𝔊).Ja_φ_eq_zero (Or.inr (not_lt.1 hi)), smul_zero]
  rw [h]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖(𝔊).Ja 0‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact (𝔊).norm_Ja_le 0 x
  calc _ ≤ 1 * κ' t e := mul_le_mul h1 norm_tab_pow_le (norm_nonneg _) zero_le_one
    _ = κ' t e := one_mul _

/-- (A.8) `eq:Um-bound`, second part: `‖J^* Υ_s‖ ≤ ϱ^s κ'` for `s ≤ m`. -/
theorem norm_Ja_affΥ_le (P : AffPar t e α β ϱ ρ Γ m γ c) {s : ℕ} (hs : s ≤ m) :
    ‖(𝔊).Ja 0 ∘L (𝔊).Υ hh s‖ ≤ ϱ ^ s * κ' t e := by
  induction s with
  | zero => rw [pow_zero, one_mul]; exact norm_Ja_affΥ_zero_le P
  | succ s ih =>
    rw [affΥ_succ hs, ContinuousLinearMap.comp_add, Ja_affΔ, add_zero,
      ← ContinuousLinearMap.comp_assoc]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := ih (by omega)
    have h2 := norm_affQ_le (K := K) P.αβ_le
    have hκ := κ'_nonneg (t := t) (e := e)
    calc _ ≤ ϱ ^ s * κ' t e * ϱ :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (pow_nonneg P.ϱ_pos.le _) hκ)
      _ = ϱ ^ (s + 1) * κ' t e := by ring

/-- (A.8) `eq:Um-bound`, first part: `‖Υ_s‖ ≤ ϱ^s (κ' + 1) + Γ Σ_{j=1}^s ϑ^{j-1} ϱ^{s-j}`, where the sum is
`ϱ^{s-1} (2^s - 1)`, for `s ≤ m`. -/
theorem norm_affΥ_le (P : AffPar t e α β ϱ ρ Γ m γ c) (hγ : γ * ρ ^ d ≤ Γ) (hΓ1 : Γ ≤ 1) {s : ℕ}
    (hs : s ≤ m) : ‖(𝔊).Υ hh s‖ ≤ ϱ ^ s * (κ' t e + 1) + Γ * ϱ ^ s * (2 ^ s - 1) / ϱ := by
  have hϱ := P.ϱ_pos
  induction s with
  | zero => simpa using norm_affΥ_zero_le P hγ hΓ1
  | succ s ih =>
    rw [affΥ_succ hs]
    refine (norm_add_le _ _).trans ?_
    have h1 := ih (by omega)
    have h2 := norm_affQ_le (K := K) P.αβ_le
    have h3 := norm_affΔ_le P hγ (s + 1)
    have h4 : ‖(𝔊).Υ hh s ∘L affQ K α β‖ ≤
        (ϱ ^ s * (κ' t e + 1) + Γ * ϱ ^ s * (2 ^ s - 1) / ϱ) * ϱ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
    have h5 : convG Γ (2 * ϱ) (s + 1) = Γ * (2 ^ s * ϱ ^ s) := by
      rw [convG, Nat.add_sub_cancel, mul_pow]
    have h6 : (ϱ ^ s * (κ' t e + 1) + Γ * ϱ ^ s * (2 ^ s - 1) / ϱ) * ϱ + Γ * (2 ^ s * ϱ ^ s) =
        ϱ ^ (s + 1) * (κ' t e + 1) + Γ * ϱ ^ (s + 1) * (2 ^ (s + 1) - 1) / ϱ := by
      field_simp
      ring
    linarith

end Subset
