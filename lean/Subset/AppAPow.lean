/-
Appendix A of `subset.tex`, proof of Proposition A.2 (`prop:reis-cstep`), "The row shift":
`S^c` on the old head ((A.6) `eq:conv-fwd`), the decomposition of `S^c` into its restrictions to `JK`, to
the gaps and the heads of the rows `1 ≤ s < m`, and to the head of row `m`, and (A.9) `eq:rev-corner`.
-/

import Subset.AppAShift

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
local notation "𝔮" => (C α + C β * X : ℂ[X])

/-! ### The old head -/

/-- `‖S^c J t^i e - J q(t) t^i e‖ ≤ Γ + |β| γ ρ^d`. -/
theorem norm_affGrid_Sc_old_le (P : AffPar t e α β ϱ ρ Γ m γ c) {i : ℕ} (hi : i < d) :
    ‖((𝔊).S ^ c) ((𝔊).J 0 ((t ^ i) e)) - (𝔊).J 0 (aeval t 𝔮 ((t ^ i) e))‖ ≤
      Γ + ‖β‖ * (γ * ρ ^ d) := by
  rw [affGrid_Sc_old P hi]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.Γ_pos]
    exact (mul_le_mul_of_nonneg_left ((𝔊).norm_φ_le _ _) P.Γ_pos.le).trans (by rw [mul_one])
  · have h0 : 0 ≤ γ * ρ ^ d := mul_nonneg P.γ_pos.le (pow_nonneg P.ρ_pos.le _)
    split_ifs
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) h0
    · rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left ((𝔊).norm_φ_le _ _) h0).trans (by rw [mul_one]))
        (norm_nonneg _)

/-- **(A.6)** `eq:conv-fwd`: `‖S^c J - J q(t)‖ ≤ κ (Γ + |β| γ ρ^d)`
(the paper bounds `|β| ρ^d` by `ϱ (1 + τ)`). -/
theorem norm_affGrid_Sc_J_sub_le (P : AffPar t e α β ϱ ρ Γ m γ c) :
    ‖((𝔊).S ^ c) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L aeval t 𝔮‖ ≤ κ t e * (Γ + ‖β‖ * (γ * ρ ^ d)) := by
  refine P.block.norm_le_κ_mul _ _ fun i hi => ?_
  rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact norm_affGrid_Sc_old_le P hi

/-- Proposition A.2, (A.1), first relation: `J^* S^c J = q(t)` (with `J^* = Ja 0`). -/
theorem affGrid_compress (P : AffPar t e α β ϱ ρ Γ m γ c) :
    (𝔊).Ja 0 ∘L ((𝔊).S ^ c) ∘L (𝔊).J 0 = aeval t 𝔮 := by
  have hc := P.c_ge
  have hJaJ : ∀ v : K, (𝔊).Ja 0 ((𝔊).J 0 v) = v :=
    fun v => (𝔊).Ja_J (Nat.succ_pos m) (show d ≤ c by omega) v
  have h0 : ‖(𝔊).Ja 0 ∘L ((𝔊).S ^ c) ∘L (𝔊).J 0 - aeval t 𝔮‖ ≤ κ t e * 0 := by
    refine P.block.norm_le_κ_mul _ _ fun i hi => ?_
    have h1 := affGrid_Sc_old P hi
    rw [sub_eq_iff_eq_add] at h1
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1,
      map_add, map_add, hJaJ, map_smul, (𝔊).Ja_φ_eq_zero (Or.inl zero_ne_one), smul_zero]
    split_ifs
    · simp
    · rw [map_smul, map_smul, (𝔊).Ja_φ_eq_zero (Or.inr le_rfl)]
      simp
  rw [mul_zero] at h0
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-! ### The three parts of `S^c` -/

variable (t e α β ϱ ρ Γ m γ c) in
/-- The restriction of `S^c` to the gaps and to the heads of the rows `1 ≤ s < m`, extended by `0`:
`φ_{s,i} ↦ φ_{s+1,i}` on the gaps, `φ_{s,i} ↦ ϑ φ_{s+1,i}` on the heads of the rows `1 ≤ s < m`. -/
def affA' : (𝔊).E →L[ℂ] (𝔊).E :=
  tab fun p : Fin (𝔊).rstar × Fin (𝔊).c =>
    ((if (p.2 : ℕ) < d then (if (p.1 : ℕ) = 0 ∨ (p.1 : ℕ) = m then 0 else 2 * ϱ) else 1 : ℝ) : ℂ)
      • (𝔊).φ ((p.1 : ℕ) + 1) p.2

variable (t e α β ϱ ρ Γ m γ c) in
/-- The coordinates of the head of row `m`, as a map `E → ℂ^{d+1}`: `φ_{m,i} ↦ e'_i` for `i < d`. -/
def affR : (𝔊).E →L[ℂ] EuclideanSpace ℂ (Fin hh) :=
  tab fun p : Fin (𝔊).rstar × Fin (𝔊).c =>
    if (p.1 : ℕ) = m ∧ (p.2 : ℕ) < d then stdv hh p.2 else 0

variable (t e α β ϱ ρ Γ m γ c) in
/-- The restriction of `S^c` to the head of row `m`, extended by `0`: `-G_m⁻¹ Υ_m Q` in the head
coordinates, by (A.7) `eq:Us-rec`. -/
def affL : (𝔊).E →L[ℂ] (𝔊).E :=
  (-(convG Γ (2 * ϱ) m : ℂ)⁻¹) • ((𝔊).Υ hh m ∘L affQ K α β ∘L affR t e α β ϱ ρ Γ m γ c)

local notation "𝔄'" => affA' t e α β ϱ ρ Γ m γ c
local notation "ℜ" => affR t e α β ϱ ρ Γ m γ c
local notation "𝔏" => affL t e α β ϱ ρ Γ m γ c

theorem affA'_φ {r i : ℕ} (hr : r ≤ m) (hi : i < c) :
    𝔄' ((𝔊).φ r i) =
      ((if i < d then (if r = 0 ∨ r = m then 0 else 2 * ϱ) else 1 : ℝ) : ℂ) • (𝔊).φ (r + 1) i := by
  rw [(𝔊).φ_of_lt (show r < (𝔊).rstar from Nat.lt_succ_of_le hr) (show i < (𝔊).c from hi), affA',
    tab_single]

theorem affR_φ {r i : ℕ} (hr : r ≤ m) (hi : i < c) :
    ℜ ((𝔊).φ r i) = if r = m ∧ i < d then stdv hh i else 0 := by
  rw [(𝔊).φ_of_lt (show r < (𝔊).rstar from Nat.lt_succ_of_le hr) (show i < (𝔊).c from hi), affR,
    tab_single]

theorem Ja_affA' : (𝔊).Ja 0 ∘L 𝔄' = 0 := by
  refine ext_single _ _ fun p => ?_
  rw [ContinuousLinearMap.comp_apply, affA', tab_single, map_smul,
    (𝔊).Ja_φ_eq_zero (Or.inl (Nat.succ_ne_zero _).symm), smul_zero, _root_.zero_apply]

/-- The restriction of `S^c` to the gaps and the heads of the rows `1 ≤ s < m` has norm at most `ϑ`. -/
theorem norm_affA'_le (hϱ : 1 ≤ 2 * ϱ) : ‖𝔄'‖ ≤ 2 * ϱ := by
  have hϑ0 : 0 ≤ 2 * ϱ := zero_le_one.trans hϱ
  refine Hyp.norm_tab_le_of_orth _ (2 * ϱ) hϑ0 (fun p => ?_) (fun p p' hp => ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |(if (p.2 : ℕ) < d then (if (p.1 : ℕ) = 0 ∨ (p.1 : ℕ) = m then 0 else 2 * ϱ)
        else 1 : ℝ)| ≤ 2 * ϱ := by
      split_ifs
      · rw [abs_zero]; exact hϑ0
      · rw [abs_of_nonneg hϑ0]
      · rw [abs_one]; exact hϱ
    exact (mul_le_mul h1 ((𝔊).norm_φ_le _ _) (norm_nonneg _) hϑ0).trans (by rw [mul_one])
  · have h0 : ⟪(𝔊).φ ((p.1 : ℕ) + 1) p.2, (𝔊).φ ((p'.1 : ℕ) + 1) p'.2⟫_ℂ = 0 := by
      rw [(𝔊).inner_φ_φ]
      refine ite_eq_right ?_
      rintro ⟨h1, h2, -⟩
      exact hp (Prod.ext (Fin.ext (Nat.succ_injective h1)) (Fin.ext h2))
    rw [inner_smul_left, inner_smul_right, h0, mul_zero, mul_zero]

theorem norm_affR_le : ‖ℜ‖ ≤ 1 := by
  refine Hyp.norm_tab_le_of_orth _ 1 zero_le_one (fun p => ?_) (fun p p' hp => ?_)
  · split_ifs
    · exact norm_stdv_le _ _
    · rw [norm_zero]; exact zero_le_one
  · by_cases h1 : (p.1 : ℕ) = m ∧ (p.2 : ℕ) < d
    · by_cases h2 : (p'.1 : ℕ) = m ∧ (p'.2 : ℕ) < d
      · rw [ite_eq_left h1, ite_eq_left h2, inner_stdv]
        refine ite_eq_right ?_
        rintro ⟨h3, -⟩
        exact hp (Prod.ext (Fin.ext (h1.1.trans h2.1.symm)) (Fin.ext h3))
      · rw [ite_eq_right h2, inner_zero_right]
    · rw [ite_eq_right h1, inner_zero_left]

/-- **The decomposition of `S^c`** (proof of Proposition A.2): `S^c = S^c J J^* + A' + L`, the three
terms being the restrictions of `S^c` to `JK`, to the gaps and the heads of the rows `1 ≤ s < m`, and to
the head of row `m` (by Lemma 2.1(b) and (A.7)). -/
theorem affGrid_Sc_eq (P : AffPar t e α β ϱ ρ Γ m γ c) :
    (𝔊).S ^ c = ((𝔊).S ^ c) ∘L (𝔊).J 0 ∘L (𝔊).Ja 0 + 𝔄' + 𝔏 := by
  have hc := P.c_ge
  have hm := P.one_le_m
  refine ext_single _ _ fun p => ?_
  obtain ⟨r, i⟩ := p
  have hr : (r : ℕ) ≤ m := Nat.lt_succ_iff.1 r.2
  have hi : (i : ℕ) < c := i.2
  rw [← (𝔊).φ_of_lt r.2 i.2, _root_.add_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, affL, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, affA'_φ hr hi, affR_φ hr hi]
  by_cases h0 : (r : ℕ) = 0 ∧ (i : ℕ) < d
  · -- the old head
    obtain ⟨hr0, hid⟩ := h0
    have h1 : (𝔊).J 0 ((𝔊).Ja 0 ((𝔊).φ r i)) = (𝔊).φ r i := by
      have h2 := (𝔊).J_u 0 ⟨i, hid⟩
      rw [hr0]
      change (𝔊).J 0 ((𝔊).u 0 ⟨i, hid⟩) = (𝔊).φ 0 (i : ℕ) at h2
      rw [← h2, (𝔊).Ja_J (Nat.succ_pos m) (show d ≤ c by omega)]
    rw [h1, ite_eq_left hid, ite_eq_left (Or.inl hr0), ite_eq_right (by omega),
      Complex.ofReal_zero, zero_smul, map_zero, map_zero, smul_zero, add_zero, add_zero]
  · have hJa : (𝔊).Ja 0 ((𝔊).φ r i) = 0 := by
      refine (𝔊).Ja_φ_eq_zero ?_
      by_contra hcon
      push Not at hcon
      exact h0 ⟨hcon.1.symm, hcon.2⟩
    rw [hJa, map_zero, map_zero, zero_add]
    by_cases hid : (i : ℕ) < d
    · have hr0 : (r : ℕ) ≠ 0 := fun h => h0 ⟨h, hid⟩
      rw [ite_eq_left hid]
      by_cases hrm : (r : ℕ) = m
      · rw [ite_eq_left (Or.inr hrm), ite_eq_left ⟨hrm, hid⟩, Complex.ofReal_zero, zero_smul,
          zero_add, affQ_stdv hid, map_add, map_smul, map_smul, (𝔊).Υ_stdv _ (by omega),
          (𝔊).Υ_stdv _ (by omega), hrm, affGrid_Sc_last P hid, neg_smul]
      · rw [ite_eq_right (by omega), ite_eq_right (fun h => hrm h.1), map_zero, map_zero,
          smul_zero, add_zero]
        exact affGrid_Sc_head P (by omega) (by omega) hid
    · rw [ite_eq_right hid, ite_eq_right (fun h => hid h.2), map_zero, map_zero, smul_zero,
        add_zero, Complex.ofReal_one, one_smul]
      exact affGrid_Sc_gap P hr (not_lt.1 hid) hi

/-- The restriction of `S^c` to the head of row `m` has norm at most `ϱ ‖Υ_m‖ / G_m`. -/
theorem norm_affL_le (P : AffPar t e α β ϱ ρ Γ m γ c) :
    ‖𝔏‖ ≤ ϱ * ‖(𝔊).Υ hh m‖ / convG Γ (2 * ϱ) m := by
  have hG := P.G_pos m
  rw [affL, norm_smul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hG.le
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_comm]
  refine mul_le_mul ?_ le_rfl (norm_nonneg _) P.ϱ_pos.le
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc _ ≤ ϱ * 1 := mul_le_mul (norm_affQ_le P.αβ_le) norm_affR_le (norm_nonneg _) P.ϱ_pos.le
    _ = ϱ := mul_one _

/-- `‖J^* L‖ ≤ ϱ^{m+1} κ' / G_m`. -/
theorem norm_Ja_affL_le (P : AffPar t e α β ϱ ρ Γ m γ c) :
    ‖(𝔊).Ja 0 ∘L 𝔏‖ ≤ ϱ ^ (m + 1) * κ' t e / convG Γ (2 * ϱ) m := by
  have hG := P.G_pos m
  have hκ := κ'_nonneg (t := t) (e := e)
  have h : (𝔊).Ja 0 ∘L 𝔏 = (-(convG Γ (2 * ϱ) m : ℂ)⁻¹) •
      (((𝔊).Ja 0 ∘L (𝔊).Υ hh m) ∘L affQ K α β ∘L ℜ) := by
    rw [affL, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_assoc]
  rw [h, norm_smul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hG.le
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 := norm_Ja_affΥ_le P (le_refl m)
  have h2 : ‖affQ K α β ∘L ℜ‖ ≤ ϱ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (norm_affQ_le P.αβ_le) norm_affR_le (norm_nonneg _) P.ϱ_pos.le).trans
        (by rw [mul_one]))
  calc _ ≤ ϱ ^ m * κ' t e * ϱ :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (pow_nonneg P.ϱ_pos.le _) hκ)
    _ = ϱ ^ (m + 1) * κ' t e := by ring

/-- **(A.9)** `eq:rev-corner`: `‖(S^*)^c J - J q(t)^*‖ = ‖J^* S^c (I - J J^*)‖ ≤ ϱ^{m+1} κ' / G_m`: the
last head is the only part of `(JK)ᗮ` which `S^c` does not map into `(JK)ᗮ`. -/
theorem norm_affGrid_adj_le (P : AffPar t e α β ϱ ρ Γ m γ c) :
    ‖(adjoint (𝔊).S ^ c) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L adjoint (aeval t 𝔮)‖ ≤
      ϱ ^ (m + 1) * κ' t e / convG Γ (2 * ϱ) m := by
  have hadj : adjoint ((𝔊).J 0) = (𝔊).Ja 0 := (𝔊).adjoint_J 0
  have h1 : adjoint ((𝔊).S ^ c) = adjoint (𝔊).S ^ c := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
  have h2 : (𝔊).Ja 0 ∘L ((𝔊).S ^ c) - aeval t 𝔮 ∘L (𝔊).Ja 0 = (𝔊).Ja 0 ∘L 𝔏 := by
    have h3 := affGrid_compress P
    conv_lhs => rw [affGrid_Sc_eq P]
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add, Ja_affA', add_zero,
      ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc ((𝔊).Ja 0), h3, add_sub_cancel_left]
  have h4 : (adjoint (𝔊).S ^ c) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L adjoint (aeval t 𝔮) =
      adjoint ((𝔊).Ja 0 ∘L ((𝔊).S ^ c) - aeval t 𝔮 ∘L (𝔊).Ja 0) := by
    rw [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, h1, ← hadj,
      ContinuousLinearMap.adjoint_adjoint]
  rw [h4, LinearIsometryEquiv.norm_map, h2]
  exact norm_Ja_affL_le P

/-- The norm of `S^c`, by the triangle inequality for the three parts. -/
theorem norm_affGrid_Sc_le (P : AffPar t e α β ϱ ρ Γ m γ c) :
    ‖(𝔊).S ^ c‖ ≤ ‖((𝔊).S ^ c) ∘L (𝔊).J 0‖ + 2 * ϱ + ϱ * ‖(𝔊).Υ hh m‖ / convG Γ (2 * ϱ) m := by
  conv_lhs => rw [affGrid_Sc_eq P]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_
    (norm_affA'_le P.one_lt_ϑ.le))) (norm_affL_le P))
  rw [← ContinuousLinearMap.comp_assoc]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖(𝔊).Ja 0‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact (𝔊).norm_Ja_le 0 x
  exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (by rw [mul_one])

end Subset
