/-
Appendix A of `subset.tex`, proof of Theorem A.3(c), "The upper bound": the sharp bound for `Υ_m`.

By (A.7), `Υ_s = Υ_{s-1} Q + Δ_s`, and the two terms have orthogonal ranges (the second lies in row `s`,
the first in the rows `< s`). Hence `‖Υ_s x‖² = ‖Υ_{s-1} Q x‖² + ‖Δ_s x‖²`, and by induction
`‖Υ_s‖² ≤ r^{2s} (κ' + 1)² + G_s² / (1 − (r/ϑ)²)`, `r = |α| + |β| < ϑ = 2ϱ`.
-/

import Subset.AppANorm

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
local notation "hh" => d + 1

variable {t : K →L[ℂ] K} {e : K} {α β : ℂ} {ϱ ρ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊" => affGrid t e α β ϱ ρ Γ m γ c

/-- The range of `Υ_s` is orthogonal to the rows `r > s`. -/
theorem inner_affΥ_φ {s : ℕ} (hs : s ≤ m) {r : ℕ} (hr : s < r) (i : ℕ)
    (y : EuclideanSpace ℂ (Fin hh)) : ⟪(𝔊).Υ hh s y, (𝔊).φ r i⟫_ℂ = 0 := by
  induction s generalizing y r with
  | zero =>
    rw [affΥ_zero_split, _root_.add_apply, tab_apply, tab_apply, inner_add_left, sum_inner,
      sum_inner, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro p _
      have h0 : ⟪(𝔊).φ 0 p, (𝔊).φ r i⟫_ℂ = 0 := by
        rw [(𝔊).inner_φ_φ]; exact ite_eq_right (fun h => absurd h.1 (by omega))
      rw [inner_smul_left, inner_smul_left, h0, mul_zero, mul_zero]
    · intro p _
      rw [inner_smul_left]
      split_ifs
      · rw [(𝔊).inner_J_left, (𝔊).Ja_φ_eq_zero (Or.inl (by omega)), inner_zero_right, mul_zero]
      · rw [inner_zero_left, mul_zero]
  | succ s ih =>
    rw [affΥ_succ hs, _root_.add_apply, ContinuousLinearMap.comp_apply, inner_add_left,
      ih (by omega) (by omega), zero_add, affΔ, tab_apply, sum_inner]
    refine Finset.sum_eq_zero fun p _ => ?_
    have h0 : ⟪(𝔊).φ (s + 1) p, (𝔊).φ r i⟫_ℂ = 0 := by
      rw [(𝔊).inner_φ_φ]; exact ite_eq_right (fun h => absurd h.1 (by omega))
    rw [inner_smul_left, inner_smul_left, h0, mul_zero, mul_zero]

/-- `‖Υ_{s+1} x‖² = ‖Υ_s Q x‖² + ‖Δ_{s+1} x‖²`. -/
theorem norm_sq_affΥ_succ {s : ℕ} (hs : s + 1 ≤ m) (x : EuclideanSpace ℂ (Fin hh)) :
    ‖(𝔊).Υ hh (s + 1) x‖ ^ 2 = ‖(𝔊).Υ hh s (affQ K α β x)‖ ^ 2 +
      ‖affΔ t e α β ϱ ρ Γ m γ c (s + 1) x‖ ^ 2 := by
  rw [affΥ_succ hs, _root_.add_apply, ContinuousLinearMap.comp_apply]
  have h0 : ⟪(𝔊).Υ hh s (affQ K α β x), affΔ t e α β ϱ ρ Γ m γ c (s + 1) x⟫_ℂ = 0 := by
    rw [affΔ, tab_apply, inner_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [inner_smul_right, inner_smul_right, inner_affΥ_φ (by omega) (Nat.lt_succ_self s), mul_zero,
      mul_zero]
  rw [@norm_add_sq ℂ, h0]
  simp

/-- The sharp form of (A.8): for `1 ≤ s ≤ m` and `r = |α| + |β| < ϑ = 2ϱ`,
`‖Υ_s x‖² ≤ (r^{2s} (κ' + 1)² + G_s² / (1 − (r/ϑ)²)) ‖x‖²`. -/
theorem norm_sq_affΥ_le (P : AffPar t e α β ϱ ρ Γ m γ c) (hγ : γ * ρ ^ d ≤ Γ) (hΓ1 : Γ ≤ 1)
    (hr : ‖α‖ + ‖β‖ < 2 * ϱ) {s : ℕ} (h1 : 1 ≤ s) (hs : s ≤ m)
    (x : EuclideanSpace ℂ (Fin hh)) :
    ‖(𝔊).Υ hh s x‖ ^ 2 ≤ ((‖α‖ + ‖β‖) ^ (2 * s) * (κ' t e + 1) ^ 2 +
      convG Γ (2 * ϱ) s ^ 2 * (1 / (1 - ((‖α‖ + ‖β‖) / (2 * ϱ)) ^ 2))) * ‖x‖ ^ 2 := by
  set R : ℝ := ‖α‖ + ‖β‖ with hR
  have hR0 : 0 ≤ R := by positivity
  have hϑ : 0 < 2 * ϱ := P.ϑ_pos
  have hκ := κ'_nonneg (t := t) (e := e)
  have hden : 0 < 1 - (R / (2 * ϱ)) ^ 2 := by
    have h1 : R / (2 * ϱ) < 1 := (div_lt_one hϑ).2 hr
    have h0 : 0 ≤ R / (2 * ϱ) := by positivity
    nlinarith
  set u : ℝ := 1 / (1 - (R / (2 * ϱ)) ^ 2) with hu
  have hu1 : 1 ≤ u := by
    rw [hu, le_div_iff₀ hden]
    nlinarith [sq_nonneg (R / (2 * ϱ))]
  have hufix : u * R ^ 2 + (2 * ϱ) ^ 2 = (2 * ϱ) ^ 2 * u := by
    have hw : R = R / (2 * ϱ) * (2 * ϱ) := (div_mul_cancel₀ R hϑ.ne').symm
    have hu' : u * (1 - (R / (2 * ϱ)) ^ 2) = 1 := by rw [hu]; exact one_div_mul_cancel hden.ne'
    have h3 : u * R ^ 2 = u * (R / (2 * ϱ)) ^ 2 * (2 * ϱ) ^ 2 := by
      rw [mul_assoc, ← mul_pow, ← hw]
    linear_combination h3 - (2 * ϱ) ^ 2 * hu'
  have hQ : ∀ x : EuclideanSpace ℂ (Fin hh), ‖affQ K α β x‖ ≤ R * ‖x‖ := fun x =>
    ContinuousLinearMap.le_of_opNorm_le _ (norm_affQ_le (K := K) le_rfl) x
  have hΔ : ∀ (s : ℕ) (x : EuclideanSpace ℂ (Fin hh)),
      ‖affΔ t e α β ϱ ρ Γ m γ c s x‖ ≤ convG Γ (2 * ϱ) s * ‖x‖ := fun s x =>
    ContinuousLinearMap.le_of_opNorm_le _ (norm_affΔ_le P hγ s) x
  induction s, h1 using Nat.le_induction generalizing x with
  | base =>
    rw [norm_sq_affΥ_succ hs x]
    have a1 : ‖(𝔊).Υ hh 0 (affQ K α β x)‖ ≤ (κ' t e + 1) * (R * ‖x‖) :=
      (ContinuousLinearMap.le_of_opNorm_le _ (norm_affΥ_zero_le P hγ hΓ1) _).trans
        (mul_le_mul_of_nonneg_left (hQ x) (by linarith))
    have a2 := hΔ (0 + 1) x
    have b1 := pow_le_pow_left₀ (norm_nonneg _) a1 2
    have b2 := pow_le_pow_left₀ (norm_nonneg _) a2 2
    have b3 : (convG Γ (2 * ϱ) (0 + 1) * ‖x‖) ^ 2 ≤
        convG Γ (2 * ϱ) (0 + 1) ^ 2 * u * ‖x‖ ^ 2 := by
      have : 0 ≤ (convG Γ (2 * ϱ) (0 + 1) * ‖x‖) ^ 2 := by positivity
      nlinarith
    have e : ((κ' t e + 1) * (R * ‖x‖)) ^ 2 = R ^ (2 * (0 + 1)) * (κ' t e + 1) ^ 2 * ‖x‖ ^ 2 := by
      ring
    rw [add_mul]
    linarith
  | succ s h1 ih =>
    rw [norm_sq_affΥ_succ hs x]
    have a1 := ih (by omega) (affQ K α β x)
    have a2 := hΔ (s + 1) x
    have b2 := pow_le_pow_left₀ (norm_nonneg _) a2 2
    have b3 := pow_le_pow_left₀ (norm_nonneg _) (hQ x) 2
    have hG : convG Γ (2 * ϱ) (s + 1) = 2 * ϱ * convG Γ (2 * ϱ) s := convG_succ Γ (2 * ϱ) h1
    have hC : 0 ≤ R ^ (2 * s) * (κ' t e + 1) ^ 2 + convG Γ (2 * ϱ) s ^ 2 * u := by positivity
    have a3 := a1.trans (mul_le_mul_of_nonneg_left b3 hC)
    have e : (R ^ (2 * s) * (κ' t e + 1) ^ 2 + convG Γ (2 * ϱ) s ^ 2 * u) * (R * ‖x‖) ^ 2 +
        (convG Γ (2 * ϱ) (s + 1) * ‖x‖) ^ 2 =
        (R ^ (2 * (s + 1)) * (κ' t e + 1) ^ 2 + convG Γ (2 * ϱ) (s + 1) ^ 2 * u) * ‖x‖ ^ 2 := by
      rw [hG]
      have : (2 * ϱ * convG Γ (2 * ϱ) s) ^ 2 * u =
          convG Γ (2 * ϱ) s ^ 2 * ((2 * ϱ) ^ 2 * u) := by ring
      rw [this, ← hufix]
      ring
    linarith

/-- `‖L‖ ≤ r ‖Υ_m‖ / G_m` with `r = |α| + |β|`. -/
theorem norm_affL_le' (P : AffPar t e α β ϱ ρ Γ m γ c) :
    ‖affL t e α β ϱ ρ Γ m γ c‖ ≤ (‖α‖ + ‖β‖) * ‖(𝔊).Υ hh m‖ / convG Γ (2 * ϱ) m := by
  have hG := P.G_pos m
  have hR0 : 0 ≤ ‖α‖ + ‖β‖ := by positivity
  rw [affL, norm_smul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hG.le
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_comm]
  refine mul_le_mul ?_ le_rfl (norm_nonneg _) hR0
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc _ ≤ (‖α‖ + ‖β‖) * 1 :=
        mul_le_mul (norm_affQ_le (K := K) le_rfl) norm_affR_le (norm_nonneg _) hR0
    _ = ‖α‖ + ‖β‖ := mul_one _

/-- The restriction of `S^c` to `(JK)ᗮ` (extended by `0`), `A' + L`, has norm at most
`(ϑ² + (r ‖Υ_m‖/G_m)²)^{1/2}`: the two parts live on orthogonal subspaces. -/
theorem norm_affRest_le (P : AffPar t e α β ϱ ρ Γ m γ c) :
    ‖affA' t e α β ϱ ρ Γ m γ c + affL t e α β ϱ ρ Γ m γ c‖ ≤
      Real.sqrt ((2 * ϱ) ^ 2 + ((‖α‖ + ‖β‖) * ‖(𝔊).Υ hh m‖ / convG Γ (2 * ϱ) m) ^ 2) := by
  classical
  have hc := P.c_ge
  have hdc : d ≤ c := by omega
  have hm := P.one_le_m
  let k : Fin (𝔊).rstar × Fin (𝔊).c → Fin 3 := fun p =>
    if (p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < d then 0 else if (p.1 : ℕ) = m ∧ (p.2 : ℕ) < d then 2 else 1
  have hk0 : ∀ p, (p.1 : ℕ) = 0 → (p.2 : ℕ) < d → k p = 0 := fun p h1 h2 => ite_eq_left ⟨h1, h2⟩
  have hk2 : ∀ p, (p.1 : ℕ) = m → (p.2 : ℕ) < d → k p = 2 := fun p h1 h2 => by
    show (if _ then _ else _) = _
    rw [ite_eq_right (fun h => by omega), ite_eq_left ⟨h1, h2⟩]
  have hk1 : ∀ p, ¬((p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < d) → ¬((p.1 : ℕ) = m ∧ (p.2 : ℕ) < d) → k p = 1 :=
    fun p h1 h2 => by
      show (if _ then _ else _) = _
      rw [ite_eq_right h1, ite_eq_right h2]
  have key := norm_le_sqrt_of_three
    (affA' t e α β ϱ ρ Γ m γ c + affL t e α β ϱ ρ Γ m γ c) k
    ![0, 2 * ϱ, (‖α‖ + ‖β‖) * ‖(𝔊).Υ hh m‖ / convG Γ (2 * ϱ) m] ?_
  · have e : ∑ i, (![0, 2 * ϱ,
        (‖α‖ + ‖β‖) * ‖(𝔊).Υ hh m‖ / convG Γ (2 * ϱ) m] : Fin 3 → ℝ) i ^ 2 =
        (2 * ϱ) ^ 2 + ((‖α‖ + ‖β‖) * ‖(𝔊).Υ hh m‖ / convG Γ (2 * ϱ) m) ^ 2 := by
      rw [Fin.sum_univ_three]
      show (0 : ℝ) ^ 2 + (2 * ϱ) ^ 2 +
        ((‖α‖ + ‖β‖) * ‖(𝔊).Υ hh m‖ / convG Γ (2 * ϱ) m) ^ 2 = _
      rw [zero_pow two_ne_zero, zero_add]
    rw [e] at key
    exact key
  have hL : ∀ x : (𝔊).E, affR t e α β ϱ ρ Γ m γ c x = 0 → affL t e α β ϱ ρ Γ m γ c x = 0 :=
    fun x hx => by
      rw [affL, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hx, map_zero, map_zero, smul_zero]
  intro i x hx
  fin_cases i
  · -- `JK`
    have hA : affA' t e α β ϱ ρ Γ m γ c x = 0 := by
      refine tab_eq_zero_of _ x fun p => ?_
      by_cases hp : (p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < d
      · right
        rw [ite_eq_left hp.2, ite_eq_left (Or.inl hp.1), Complex.ofReal_zero, zero_smul]
      · left
        refine hx p ?_
        by_cases hp2 : (p.1 : ℕ) = m ∧ (p.2 : ℕ) < d
        · rw [hk2 p hp2.1 hp2.2]; decide
        · rw [hk1 p hp hp2]; decide
    have hR : affR t e α β ϱ ρ Γ m γ c x = 0 := by
      refine tab_eq_zero_of _ x fun p => ?_
      by_cases hp2 : (p.1 : ℕ) = m ∧ (p.2 : ℕ) < d
      · left
        refine hx p ?_
        rw [hk2 p hp2.1 hp2.2]; decide
      · right
        rw [ite_eq_right hp2]
    rw [_root_.add_apply, hA, hL x hR, add_zero, norm_zero]
    exact (zero_mul ‖x‖).ge
  · -- the gaps and the heads of the rows `1 ≤ s < m`
    have hR : affR t e α β ϱ ρ Γ m γ c x = 0 := by
      refine tab_eq_zero_of _ x fun p => ?_
      by_cases hp2 : (p.1 : ℕ) = m ∧ (p.2 : ℕ) < d
      · left
        refine hx p ?_
        rw [hk2 p hp2.1 hp2.2]; decide
      · right
        rw [ite_eq_right hp2]
    rw [_root_.add_apply, hL x hR, add_zero]
    exact ContinuousLinearMap.le_of_opNorm_le _ (norm_affA'_le P.one_lt_ϑ.le) x
  · -- the head of row `m`
    have hA : affA' t e α β ϱ ρ Γ m γ c x = 0 := by
      refine tab_eq_zero_of _ x fun p => ?_
      by_cases hp : (p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < d
      · left
        refine hx p ?_
        rw [hk0 p hp.1 hp.2]; decide
      · by_cases hp2 : (p.1 : ℕ) = m ∧ (p.2 : ℕ) < d
        · right
          rw [ite_eq_left hp2.2, ite_eq_left (Or.inr hp2.1), Complex.ofReal_zero, zero_smul]
        · left
          refine hx p ?_
          rw [hk1 p hp hp2]; decide
    rw [_root_.add_apply, hA, zero_add]
    exact ContinuousLinearMap.le_of_opNorm_le _ (norm_affL_le' P) x

end Subset
