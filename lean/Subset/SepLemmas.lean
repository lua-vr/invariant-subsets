import Subset.StepSpec

/-!
# Consequences of the separation step

Consequences of the output of the separation step ({name}`Subset.SepOut`) in the form in which they
enter a tower (`overleaf/subset.tex`, §5.b, separation steps): $`V = (J_- + J_+)/\sqrt 2`,
$`W^\pm = \sqrt 2 J_\pm^\dagger`.

* `SepOut.range_V_sup_range_Vt` : $`V K \oplus \tilde V K = J_- K \oplus J_+ K`;
* `SepOut.Wp_V`, `SepOut.Wm_V`, `SepOut.pyth` : (T3) ($`J_\pm^\dagger J_\mp = 0` and Bessel's
  inequality);
* `SepOut.half_sum_eq` : $`\tfrac12 \sum_s (W^s)^\dagger A_s W^s = \sum_s J_s A_s J_s^\dagger`.
-/

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

namespace SepOut

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {t : K →L[ℂ] K} {e : K} {τ η lam ξ : ℝ} (X : SepOut t e τ η lam ξ)

private theorem sqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

private theorem inv_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2 = 1 := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp [sqrt2_ne]
  rw [← h]; ring

theorem Jp_eq (v : K) : X.Jp v = ((Real.sqrt 2 : ℂ)⁻¹) • (X.V v + X.Vt v) := by
  have h : ((Real.sqrt 2 : ℂ)⁻¹) • (X.V v + X.Vt v) =
      (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2) • X.Jp v := by
    rw [V_apply, Vt_apply]; module
  rw [h, inv_sq, one_smul]

theorem Jm_eq (v : K) : X.Jm v = ((Real.sqrt 2 : ℂ)⁻¹) • (X.V v + (-1 : ℂ) • X.Vt v) := by
  have h : ((Real.sqrt 2 : ℂ)⁻¹) • (X.V v + (-1 : ℂ) • X.Vt v) =
      (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2) • X.Jm v := by
    rw [V_apply, Vt_apply]; module
  rw [h, inv_sq, one_smul]

/-- $`V K \oplus \tilde V K = J_- K \oplus J_+ K`. -/
theorem range_V_sup_range_Vt :
    LinearMap.range X.V.toLinearMap ⊔ LinearMap.range X.Vt.toLinearMap =
      LinearMap.range X.Jm.toLinearMap ⊔ LinearMap.range X.Jp.toLinearMap := by
  have hp : ∀ v, X.Jp v ∈ LinearMap.range X.Jm.toLinearMap ⊔ LinearMap.range X.Jp.toLinearMap :=
    fun v => Submodule.mem_sup_right ⟨v, rfl⟩
  have hm : ∀ v, X.Jm v ∈ LinearMap.range X.Jm.toLinearMap ⊔ LinearMap.range X.Jp.toLinearMap :=
    fun v => Submodule.mem_sup_left ⟨v, rfl⟩
  have hV : ∀ v, X.V v ∈ LinearMap.range X.V.toLinearMap ⊔ LinearMap.range X.Vt.toLinearMap :=
    fun v => Submodule.mem_sup_left ⟨v, rfl⟩
  have hVt : ∀ v, X.Vt v ∈ LinearMap.range X.V.toLinearMap ⊔ LinearMap.range X.Vt.toLinearMap :=
    fun v => Submodule.mem_sup_right ⟨v, rfl⟩
  refine le_antisymm (sup_le ?_ ?_) (sup_le ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    change X.V v ∈ _
    rw [V_apply]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hp v) (hm v))
  · rintro _ ⟨v, rfl⟩
    change X.Vt v ∈ _
    rw [Vt_apply]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hp v) (Submodule.smul_mem _ _ (hm v)))
  · rintro _ ⟨v, rfl⟩
    change X.Jm v ∈ _
    rw [Jm_eq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hV v) (Submodule.smul_mem _ _ (hVt v)))
  · rintro _ ⟨v, rfl⟩
    change X.Jp v ∈ _
    rw [Jp_eq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hV v) (hVt v))

theorem adj_Jp_Jp (v : K) : adjoint X.Jp.toContinuousLinearMap (X.Jp v) = v :=
  IspMinimal.adj_J _ _

theorem adj_Jm_Jm (v : K) : adjoint X.Jm.toContinuousLinearMap (X.Jm v) = v :=
  IspMinimal.adj_J _ _

theorem adj_Jp_Jm (v : K) : adjoint X.Jp.toContinuousLinearMap (X.Jm v) = 0 := by
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  exact X.orth v w

theorem adj_Jm_Jp (v : K) : adjoint X.Jm.toContinuousLinearMap (X.Jp v) = 0 := by
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, ← inner_conj_symm]
  exact (congrArg (starRingEnd ℂ) (X.orth w v)).trans (map_zero _)

/-- $`W^+ = \sqrt 2 J_+^\dagger`. -/
def Wp : X.E →L[ℂ] K := (Real.sqrt 2 : ℂ) • adjoint X.Jp.toContinuousLinearMap

/-- $`W^- = \sqrt 2 J_-^\dagger`. -/
def Wm : X.E →L[ℂ] K := (Real.sqrt 2 : ℂ) • adjoint X.Jm.toContinuousLinearMap

/-- (T3) at a separation step: $`W^+ V = I`. -/
theorem Wp_V : X.Wp ∘L X.V.toContinuousLinearMap = ContinuousLinearMap.id ℂ K := by
  ext v
  change (Real.sqrt 2 : ℂ) • adjoint X.Jp.toContinuousLinearMap (X.V v) = v
  rw [V_apply, map_smul, map_add, adj_Jp_Jp, adj_Jp_Jm, add_zero, smul_smul,
    mul_inv_cancel₀ sqrt2_ne, one_smul]

/-- (T3) at a separation step: $`W^- V = I`. -/
theorem Wm_V : X.Wm ∘L X.V.toContinuousLinearMap = ContinuousLinearMap.id ℂ K := by
  ext v
  change (Real.sqrt 2 : ℂ) • adjoint X.Jm.toContinuousLinearMap (X.V v) = v
  rw [V_apply, map_smul, map_add, adj_Jm_Jp, adj_Jm_Jm, zero_add, smul_smul,
    mul_inv_cancel₀ sqrt2_ne, one_smul]

/-- (T3) at a separation step: Bessel's inequality for the two orthogonal copies. -/
theorem pyth (v : X.E) : 1 / 2 * (‖X.Wp v‖ ^ 2 + ‖X.Wm v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  set a := adjoint X.Jp.toContinuousLinearMap v with ha
  set b := adjoint X.Jm.toContinuousLinearMap v with hb
  have h2 : ‖(Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]
  have e1 : ‖X.Wp v‖ ^ 2 = 2 * ‖a‖ ^ 2 := by
    change ‖(Real.sqrt 2 : ℂ) • a‖ ^ 2 = _
    rw [norm_smul, mul_pow, h2]
  have e2 : ‖X.Wm v‖ ^ 2 = 2 * ‖b‖ ^ 2 := by
    change ‖(Real.sqrt 2 : ℂ) • b‖ ^ 2 = _
    rw [norm_smul, mul_pow, h2]
  have h0 : ⟪X.Jp a, X.Jm b⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    exact (congrArg (starRingEnd ℂ) (X.orth b a)).trans (map_zero _)
  have n1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map] at n1
  have r1 : (⟪v, X.Jp a + X.Jm b⟫_ℂ).re = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    have i1 : ⟪v, X.Jp a⟫_ℂ = ⟪a, a⟫_ℂ := by
      rw [ha, ContinuousLinearMap.adjoint_inner_left]; rfl
    have i2 : ⟪v, X.Jm b⟫_ℂ = ⟪b, b⟫_ℂ := by
      rw [hb, ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [inner_add_right, Complex.add_re, i1, i2]
    have := inner_self_eq_norm_sq (𝕜 := ℂ) a
    have := inner_self_eq_norm_sq (𝕜 := ℂ) b
    simp only [RCLike.re_to_complex] at *
    linarith
  have r2 : (⟪v, X.Jp a + X.Jm b⟫_ℂ).re ≤ ‖v‖ * ‖X.Jp a + X.Jm b‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hu := norm_nonneg (X.Jp a + X.Jm b)
  have hv := norm_nonneg v
  have r3 : ‖X.Jp a + X.Jm b‖ ≤ ‖v‖ := by
    by_contra hlt
    push Not at hlt
    nlinarith
  rw [e1, e2]
  nlinarith

/-- $`\tfrac12 \sum_s (W^s)^\dagger A_s W^s = \sum_s J_s A_s J_s^\dagger` at a separation step. -/
theorem half_sum_eq (A B : K →L[ℂ] K) :
    (1 / 2 : ℂ) • (adjoint X.Wp ∘L A ∘L X.Wp + adjoint X.Wm ∘L B ∘L X.Wm) =
      conjIso X.Jp A + conjIso X.Jm B := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hc : (starRingEnd ℂ) (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  ext v
  simp only [Wp, Wm, conjIso, map_smulₛₗ, ContinuousLinearMap.adjoint_adjoint, hc,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    LinearIsometry.coe_toContinuousLinearMap, smul_add, smul_smul, RingHom.id_apply]
  have e : (1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) = 1 := by rw [h]; norm_num
  rw [e, one_smul, one_smul]

end SepOut

end Subset
