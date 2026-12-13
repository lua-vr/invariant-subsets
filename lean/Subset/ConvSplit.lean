/-
Existence of towers (`subset.tex`, §4.a–§4.b):

* `Subset.conv_split_of_low_comp` : the proof of `lem:conv-split`, tests across a conversion step;
* `Subset.exists_tower`       : the towers constructed in §4.b (`sec:schedule`) exist, for every
  non-increasing sequence `τ_n ∈ (0, 1]` and every rule for the targets.

The recursion (`Construction.Level`, `Construction.Link`, `Construction.exists_next`) follows
`Hyp/Construction.lean`. A level records the block `(K_n, T_n, e_n)`, `θ_n` and the running minimum
`μ̄_n`; a link records the data of the step and the properties (T1)–(T6) for it. The budget (4.1)
`eq:budget` is met by choosing `λ_n` and then `η_{n+1}`:
`ν_{n+1} ≤ 2^{-n-3} μ̄_n`, and `6 θ_{n+1} ≤ 2^{-n-4} μ̄_n` if `n ≡ 1 mod 3`.
-/

import Subset.Tower
import Subset.SepStep
import Subset.ConvProp
import Subset.SepLemmas
import Hyp.Poly

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

theorem adjoint_isometry_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (J : K →ₗᵢ[ℂ] E) (v : K) : adjoint J.toContinuousLinearMap (J v) = v := by
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact J.inner_map_map v w

theorem norm_adjoint_isometry_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (J : K →ₗᵢ[ℂ] E) (x : E) : ‖adjoint J.toContinuousLinearMap x‖ ≤ ‖x‖ := by
  have h1 : ‖adjoint J.toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact J.norm_toContinuousLinearMap_le
  simpa using (adjoint J.toContinuousLinearMap).le_of_opNorm_le h1 x

theorem norm_conjIso_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (J : K →ₗᵢ[ℂ] E) (A : K →L[ℂ] K) : ‖conjIso J A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    rw [conjIso_apply, LinearIsometry.norm_map]
    exact (A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (IspMinimal.norm_adj_le J x) (norm_nonneg _))

theorem conjIso_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (J : K →ₗᵢ[ℂ] E) (c : ℂ) (A : K →L[ℂ] K) :
    conjIso J (c • A) = c • conjIso J A := by
  ext x
  simp [conjIso_apply]

theorem conjIso_add {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (J : K →ₗᵢ[ℂ] E) (A B : K →L[ℂ] K) :
    conjIso J (A + B) = conjIso J A + conjIso J B := by
  ext x
  simp [conjIso_apply]

/-- The proof of Lemma 5.1 (`lem:conv-split`, tests across a conversion step), which uses only the
estimate (2.12) `eq:low-comp` with the single copy head `JK`. -/
theorem conv_split_of_low_comp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {t : K →L[ℂ] K} (J : K →ₗᵢ[ℂ] E) (S : E →L[ℂ] E) {τ η : ℝ}
    (hlow : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
      ‖aeval S p - conjIso J (aeval t p)‖ ≤ (1 + τ + η) * l1 p)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (pp pm : ℂ[X]) (hpp : pp ∈ Tests t θ) (hpm : pm ∈ Tests t θ) :
    ∃ g ∈ Tests S θ,
      ‖aeval S g - (1 / 2 : ℂ) • conjIso J (aeval t pp + aeval t pm)‖ ≤ 2 * (1 + τ + η) * θ ∧
      2 * (1 + τ + η) * θ ≤ 6 * θ := by
  have hκ : 2 * (1 + τ + η) * θ ≤ 6 * θ := by nlinarith
  obtain ⟨hpp2, hppd, hppl, hppn⟩ := hpp
  obtain ⟨hpm2, hpmd, hpml, hpmn⟩ := hpm
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  -- p = (p₊ + p₋)/2
  set p : ℂ[X] := C (1 / 2 : ℂ) * (pp + pm) with hp
  have hpd : p.natDegree < finrank ℂ K :=
    (natDegree_C_mul_le _ _).trans_lt ((natDegree_add_le _ _).trans_lt (max_lt hppd hpmd))
  have hpl : l1 p ≤ θ := by
    rw [hp, Hyp.l1_C_mul, hhalf]
    have := Hyp.l1_add_le pp pm
    linarith
  have hpt : aeval t p = (1 / 2 : ℂ) • (aeval t pp + aeval t pm) := by
    rw [hp, map_mul, aeval_C, map_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hptn : ‖aeval t p‖ ≤ 1 := by
    rw [hpt, norm_smul, hhalf]
    have := norm_add_le (aeval t pp) (aeval t pm)
    linarith
  have hp2 : X ^ 2 ∣ p := Dvd.dvd.mul_left (dvd_add hpp2 hpm2) _
  have hκ0 : 0 ≤ 1 + τ + η := by linarith
  have hcomp : ‖aeval S p - conjIso J (aeval t p)‖ ≤ (1 + τ + η) * θ :=
    (hlow p hpd.le).trans (mul_le_mul_of_nonneg_left hpl hκ0)
  have hpS : ‖aeval S p‖ ≤ 1 + (1 + τ + η) * θ := by
    have h1 := norm_le_norm_add_norm_sub' (aeval S p) (conjIso J (aeval t p))
    have h2 := (norm_conjIso_le J (aeval t p)).trans hptn
    linarith
  -- g = p / max{1, ‖p(S)‖}
  set M := max 1 ‖aeval S p‖ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hMinv : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hMinv0 : 0 < M⁻¹ := inv_pos.2 hM0
  have hnc : ‖((M⁻¹ : ℝ) : ℂ)‖ = M⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hMinv0.le]
  set g : ℂ[X] := C ((M⁻¹ : ℝ) : ℂ) * p with hg
  have hgS : aeval S g = ((M⁻¹ : ℝ) : ℂ) • aeval S p := by
    rw [hg, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hfin : finrank ℂ K ≤ finrank ℂ E :=
    LinearMap.finrank_le_finrank_of_injective (f := J.toLinearMap) J.injective
  have hpSM : ‖aeval S p‖ ≤ M := le_max_right _ _
  have hgmem : g ∈ Tests S θ := by
    refine ⟨Dvd.dvd.mul_left hp2 _, ?_, ?_, ?_⟩
    · exact ((natDegree_C_mul_le _ _).trans_lt hpd).trans_le hfin
    · rw [hg, Hyp.l1_C_mul, hnc]
      have := l1_nonneg p
      nlinarith
    · rw [hgS, norm_smul, hnc]
      calc M⁻¹ * ‖aeval S p‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hpSM hMinv0.le
        _ = 1 := inv_mul_cancel₀ hM0.ne'
  have hdiff : ‖aeval S g - aeval S p‖ ≤ (1 + τ + η) * θ := by
    have e : aeval S g - aeval S p = (((M⁻¹ : ℝ) : ℂ) - 1) • aeval S p := by
      rw [hgS, sub_smul, one_smul]
    have hn : ‖((M⁻¹ : ℝ) : ℂ) - 1‖ = 1 - M⁻¹ := by
      have : ((M⁻¹ : ℝ) : ℂ) - 1 = ((M⁻¹ - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    rw [e, norm_smul, hn]
    have h1 : (1 - M⁻¹) * ‖aeval S p‖ ≤ (1 - M⁻¹) * M :=
      mul_le_mul_of_nonneg_left hpSM (by linarith)
    have h2 : (1 - M⁻¹) * M = M - 1 := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hM0.ne']
    have h3 : M ≤ 1 + (1 + τ + η) * θ := max_le (by nlinarith) hpS
    linarith
  refine ⟨g, hgmem, ?_, hκ⟩
  rw [← conjIso_smul, ← hpt]
  have := norm_sub_le_norm_sub_add_norm_sub (aeval S g) (aeval S p)
    (conjIso J (aeval t p))
  linarith

end Subset
