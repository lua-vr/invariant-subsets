import Subset.Separation

/-!
# Consequences of the separation step

Consequences of Proposition 3.1 ({name}`Subset.IsSeparation`) in the form in which they enter a
tower (`overleaf/subset.tex`, §5.b, separation steps): $`V = (J_- + J_+)/\sqrt 2`,
$`\tilde V = (J_+ - J_-)/\sqrt 2`, $`W^\pm = \sqrt 2 J_\pm^\dagger`.

* `IsSeparation.range_V_sup_range_Vt` : $`V K \oplus \tilde V K = J_- K \oplus J_+ K`;
* `IsSeparation.Wp_V`, `IsSeparation.Wm_V`, `IsSeparation.pyth` : (T3) ($`J_\pm^\dagger J_\mp = 0`
  and Bessel's inequality);
* `IsSeparation.half_sum_eq` :
  $`\tfrac12 \sum_s (W^s)^\dagger A_s W^s = \sum_s J_s A_s J_s^\dagger`.
-/

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

namespace IsSeparation

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {t : K →L[ℂ] K} {e : K} {τ η lam : ℝ} {P : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {Jm Jp : K →ₗᵢ[ℂ] E} {S D : E →L[ℂ] E} (hS : IsSeparation t e τ η lam P Jm Jp S D)

private theorem inv_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2 = 1 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
  simp

local notation "W₊" => (Real.sqrt 2 : ℂ) • adjoint (LinearIsometry.toContinuousLinearMap Jp)

local notation "W₋" => (Real.sqrt 2 : ℂ) • adjoint (LinearIsometry.toContinuousLinearMap Jm)

/-- $`\tfrac12 \sum_s (W^s)^\dagger A_s W^s = \sum_s J_s A_s J_s^\dagger` at a separation step. -/
theorem half_sum_eq (A B : K →L[ℂ] K) :
    (1 / 2 : ℂ) • (adjoint (W₊) ∘L A ∘L (W₊) + adjoint (W₋) ∘L B ∘L (W₋)) =
      conjIso Jp A + conjIso Jm B := by
  have h : (1 / 2 : ℂ) * (Real.sqrt 2 * Real.sqrt 2) = 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    simp
  simp only [conjIso, map_smulₛₗ, ContinuousLinearMap.adjoint_adjoint, Complex.conj_ofReal,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_add, smul_smul, h, one_smul]

include hS

private theorem norm_comb (s : ℂ) (hs : ‖s‖ = 1) (v : K) :
    ‖((Real.sqrt 2 : ℂ)⁻¹) • (Jp v + s • Jm v)‖ = ‖v‖ := by
  have h0 : ⟪Jp v, s • Jm v⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_eq_zero_symm.1 (hS.orth v v), mul_zero]
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [← sq_eq_sq₀ (by positivity) (by positivity), norm_smul, mul_pow,
    sq ‖Jp v + s • Jm v‖, h1]
  simp [norm_smul, hs]
  ring

/-- $`V = (J_- + J_+)/\sqrt 2`. -/
def V : K →ₗᵢ[ℂ] E where
  toLinearMap := ((Real.sqrt 2 : ℂ)⁻¹) • (Jp.toLinearMap + Jm.toLinearMap)
  norm_map' v := by
    simpa using hS.norm_comb 1 (by simp) v

/-- $`\tilde V = (J_+ - J_-)/\sqrt 2`. -/
def Vt : K →ₗᵢ[ℂ] E where
  toLinearMap := ((Real.sqrt 2 : ℂ)⁻¹) • (Jp.toLinearMap + (-1 : ℂ) • Jm.toLinearMap)
  norm_map' v := by
    simpa using hS.norm_comb (-1) (by simp) v

theorem V_apply (v : K) : hS.V v = ((Real.sqrt 2 : ℂ)⁻¹) • (Jp v + Jm v) := rfl

theorem Vt_apply (v : K) : hS.Vt v = ((Real.sqrt 2 : ℂ)⁻¹) • (Jp v + (-1 : ℂ) • Jm v) := rfl

/-- $`V = (J_- + J_+)/\sqrt 2`, as an equality of operators. -/
theorem toContinuousLinearMap_V : hS.V.toContinuousLinearMap =
    (Real.sqrt 2 : ℂ)⁻¹ • (Jm.toContinuousLinearMap + Jp.toContinuousLinearMap) := by
  rw [add_comm]; rfl

/-- Proposition 3.1(a): $`D^\dagger V = V t^\dagger`. -/
theorem Dadj_V :
    adjoint D ∘L hS.V.toContinuousLinearMap = hS.V.toContinuousLinearMap ∘L adjoint t := by
  ext v
  have h1 := DFunLike.congr_fun hS.Dadj_Jm v
  have h2 := DFunLike.congr_fun hS.Dadj_Jp v
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h1 h2 ⊢
  simp only [V_apply, map_smul, map_add, h1, h2]

/-- Proposition 3.1(a): $`D \tilde V = \tilde V t`. -/
theorem D_Vt : D ∘L hS.Vt.toContinuousLinearMap = hS.Vt.toContinuousLinearMap ∘L t := by
  ext v
  have h1 := DFunLike.congr_fun hS.D_Jm v
  have h2 := DFunLike.congr_fun hS.D_Jp v
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h1 h2 ⊢
  simp only [Vt_apply, map_smul, map_add, h1, h2]

/-- Proposition 3.1(a): $`D^\dagger \tilde V = \tilde V t^\dagger`. -/
theorem Dadj_Vt :
    adjoint D ∘L hS.Vt.toContinuousLinearMap = hS.Vt.toContinuousLinearMap ∘L adjoint t := by
  ext v
  have h1 := DFunLike.congr_fun hS.Dadj_Jm v
  have h2 := DFunLike.congr_fun hS.Dadj_Jp v
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h1 h2 ⊢
  simp only [Vt_apply, map_smul, map_add, h1, h2]

/-- The ranges of $`V` and $`\tilde V` are orthogonal. -/
theorem inner_V_Vt (v w : K) : ⟪hS.V v, hS.Vt w⟫_ℂ = 0 := by
  have h1 : ⟪Jp v, Jm w⟫_ℂ = 0 := inner_eq_zero_symm.1 (hS.orth w v)
  simp only [hS.V_apply, hS.Vt_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, hS.orth, h1, LinearIsometry.inner_map_map]
  ring

theorem Jp_eq (v : K) : Jp v = ((Real.sqrt 2 : ℂ)⁻¹) • (hS.V v + hS.Vt v) := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) • (hS.V v + hS.Vt v) =
      (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2) • Jp v := by
    rw [hS.V_apply, hS.Vt_apply]; module
  rw [h2, inv_sq, one_smul]

theorem Jm_eq (v : K) : Jm v = ((Real.sqrt 2 : ℂ)⁻¹) • (hS.V v + (-1 : ℂ) • hS.Vt v) := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) • (hS.V v + (-1 : ℂ) • hS.Vt v) =
      (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2) • Jm v := by
    rw [hS.V_apply, hS.Vt_apply]; module
  rw [h2, inv_sq, one_smul]

/-- $`V K \oplus \tilde V K = J_- K \oplus J_+ K`. -/
theorem range_V_sup_range_Vt :
    LinearMap.range hS.V.toLinearMap ⊔ LinearMap.range hS.Vt.toLinearMap =
      LinearMap.range Jm.toLinearMap ⊔ LinearMap.range Jp.toLinearMap := by
  have hp : ∀ v, Jp v ∈ LinearMap.range Jm.toLinearMap ⊔ LinearMap.range Jp.toLinearMap :=
    fun v => Submodule.mem_sup_right ⟨v, rfl⟩
  have hm : ∀ v, Jm v ∈ LinearMap.range Jm.toLinearMap ⊔ LinearMap.range Jp.toLinearMap :=
    fun v => Submodule.mem_sup_left ⟨v, rfl⟩
  have hV : ∀ v, hS.V v ∈ LinearMap.range hS.V.toLinearMap ⊔ LinearMap.range hS.Vt.toLinearMap :=
    fun v => Submodule.mem_sup_left ⟨v, rfl⟩
  have hVt : ∀ v, hS.Vt v ∈ LinearMap.range hS.V.toLinearMap ⊔ LinearMap.range hS.Vt.toLinearMap :=
    fun v => Submodule.mem_sup_right ⟨v, rfl⟩
  refine le_antisymm (sup_le ?_ ?_) (sup_le ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    change hS.V v ∈ _
    rw [hS.V_apply]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hp v) (hm v))
  · rintro _ ⟨v, rfl⟩
    change hS.Vt v ∈ _
    rw [hS.Vt_apply]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hp v) (Submodule.smul_mem _ _ (hm v)))
  · rintro _ ⟨v, rfl⟩
    change Jm v ∈ _
    rw [hS.Jm_eq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hV v) (Submodule.smul_mem _ _ (hVt v)))
  · rintro _ ⟨v, rfl⟩
    change Jp v ∈ _
    rw [hS.Jp_eq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hV v) (hVt v))

theorem adj_Jp_Jm (v : K) : adjoint Jp.toContinuousLinearMap (Jm v) = 0 := by
  refine ext_inner_right ℂ fun w => ?_
  simpa [ContinuousLinearMap.adjoint_inner_left] using hS.orth v w

theorem adj_Jm_Jp (v : K) : adjoint Jm.toContinuousLinearMap (Jp v) = 0 := by
  refine ext_inner_left ℂ fun w => ?_
  simpa [ContinuousLinearMap.adjoint_inner_right] using hS.orth w v

/-- (T3) at a separation step: $`W^+ V = I`. -/
theorem Wp_V : (W₊) ∘L hS.V.toContinuousLinearMap = ContinuousLinearMap.id ℂ K := by
  ext v
  change (Real.sqrt 2 : ℂ) • adjoint Jp.toContinuousLinearMap (hS.V v) = v
  rw [hS.V_apply, map_smul, map_add, adjoint_isometry_apply, hS.adj_Jp_Jm, add_zero,
    smul_inv_smul₀ (by simp)]

/-- (T3) at a separation step: $`W^- V = I`. -/
theorem Wm_V : (W₋) ∘L hS.V.toContinuousLinearMap = ContinuousLinearMap.id ℂ K := by
  ext v
  change (Real.sqrt 2 : ℂ) • adjoint Jm.toContinuousLinearMap (hS.V v) = v
  rw [hS.V_apply, map_smul, map_add, hS.adj_Jm_Jp, adjoint_isometry_apply, zero_add,
    smul_inv_smul₀ (by simp)]

/-- (T3) at a separation step: Bessel's inequality for the two orthogonal copies. -/
theorem pyth (v : E) : 1 / 2 * (‖(W₊) v‖ ^ 2 + ‖(W₋) v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  set a := adjoint Jp.toContinuousLinearMap v with ha
  set b := adjoint Jm.toContinuousLinearMap v with hb
  have h1 : 1 / 2 * (‖(W₊) v‖ ^ 2 + ‖(W₋) v‖ ^ 2) = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    simp only [smul_apply, ← ha, ← hb, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt zero_le_two]
    ring
  have h2 : ‖Jp a + Jm b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Jp a) (Jm b)
      (inner_eq_zero_symm.1 (hS.orth b a))
  have h3 : RCLike.re ⟪v, Jp a + Jm b⟫_ℂ = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    have i1 : ⟪v, Jp a⟫_ℂ = ⟪a, a⟫_ℂ := (Jp.toContinuousLinearMap.adjoint_inner_left a v).symm
    have i2 : ⟪v, Jm b⟫_ℂ = ⟪b, b⟫_ℂ := (Jm.toContinuousLinearMap.adjoint_inner_left b v).symm
    rw [inner_add_right, map_add, i1, i2, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  have h4 := norm_sub_sq (𝕜 := ℂ) v (Jp a + Jm b)
  rw [h2, h3] at h4
  rw [h1]
  linarith [sq_nonneg ‖v - (Jp a + Jm b)‖]

end IsSeparation

end Subset
