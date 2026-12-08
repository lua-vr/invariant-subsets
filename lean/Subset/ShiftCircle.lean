/-
`subset.tex`, §7.b, proof of Proposition 7.4(b) (`prop:shiftquot`): the points of the circle.

The paper uses the unit vectors `k^{-1/2}(1, z̄, …, z̄^{k-1})`, approximate eigenvectors of `F_k` and
`F_k†`. Here the same vectors are used for the unilateral shift `U` (for which
`‖f(U, U†)‖ ≤ sup_k ‖f(F_k, F_k†)‖` is already known): `‖(U − z)v‖ ≤ 2`, `‖(U† − z̄)v‖ = 1`, `‖v‖ = √k`.

* `ncEval_approx_eigen`            : `‖f(A, A†)v − f(z, z̄)v‖ ≤ L_f (‖(A − z)v‖ + ‖(A† − z̄)v‖)`;
* `IsUnilateralShift.norm_ev_le`   : `|f(z, z̄)| ≤ ‖f(U, U†)‖` for `|z| = 1`;
* `exists_unilateralShift`         : the unilateral shift on `ℓ²(ℕ)`.
-/

import Subset.ShiftBlocks
import Subset.CstarGen

open Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

variable {HF : Type} [NormedAddCommGroup HF] [InnerProductSpace ℂ HF] [CompleteSpace HF]

/-- The adjoint of the unilateral shift on the basis. -/
theorem adjoint_shift_basis {U : HF →L[ℂ] HF} (b : HilbertBasis ℕ ℂ HF)
    (hb : ∀ n, U (b n) = b (n + 1)) (l : ℕ) :
    adjoint U (b l) = if 0 < l then b (l - 1) else 0 := by
  have hon : ∀ i j : ℕ, ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.1 b.orthonormal
  apply b.repr.injective
  ext l'
  rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, hb]
  by_cases h2 : 0 < l <;> simp [h2, hon] <;> first | omega | exact if_congr (by omega) rfl rfl

/-- Approximate joint eigenvectors of `A`, `A†` are approximate eigenvectors of `f(A, A†)`. -/
theorem ncEval_approx_eigen (f : FreeAlgebra ℂ (Fin 2)) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [CompleteSpace E] (A : E →L[ℂ] E) (z : ℂ) (v : E), ‖A‖ ≤ 3 → ‖z‖ ≤ 3 →
      ‖ev z f‖ ≤ M ∧
        ‖ncEval A f v - ev z f • v‖ ≤ L * (‖A v - z • v‖ + ‖adjoint A v - conj z • v‖) := by
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨0, ‖r‖, le_rfl, norm_nonneg _, fun E _ _ _ A z v _ _ => ⟨?_, ?_⟩⟩
    · rw [AlgHom.commutes]; simp
    · rw [AlgHom.commutes, AlgHom.commutes]
      simp [Algebra.algebraMap_eq_smul_one]
  | grade1 i =>
    refine ⟨1, 3, by norm_num, by norm_num, fun E _ _ _ A z v _ hz => ?_⟩
    have hd1 := norm_nonneg (A v - z • v)
    have hd2 := norm_nonneg (adjoint A v - conj z • v)
    fin_cases i
    · have e : ev z (FreeAlgebra.ι ℂ 0) = z := by simp [ev]
      simp only [Fin.zero_eta, ncEval_ι0, e]
      exact ⟨hz, by linarith⟩
    · have e : ev z (FreeAlgebra.ι ℂ 1) = conj z := by simp [ev]
      simp only [Fin.mk_one, ncEval_ι1, e]
      exact ⟨by rw [RCLike.norm_conj]; exact hz, by linarith⟩
  | mul a b ha hb =>
    obtain ⟨La, Ma, hLa, hMa, ha⟩ := ha
    obtain ⟨Lb, Mb, hLb, hMb, hb⟩ := hb
    obtain ⟨Na, _, hNa, _, hN⟩ := ncEval_lipschitz a
    refine ⟨Na * Lb + Mb * La, Ma * Mb, by positivity, by positivity,
      fun E _ _ _ A z v hA hz => ?_⟩
    obtain ⟨a1, a2⟩ := ha E A z v hA hz
    obtain ⟨b1, b2⟩ := hb E A z v hA hz
    have hNa' := (hN E A A hA hA).1
    rw [map_mul, map_mul]
    refine ⟨(norm_mul_le _ _).trans (mul_le_mul a1 b1 (norm_nonneg _) hMa), ?_⟩
    have e : (ncEval A a * ncEval A b) v - (ev z a * ev z b) • v =
        ncEval A a (ncEval A b v - ev z b • v) + ev z b • (ncEval A a v - ev z a • v) := by
      rw [map_sub, map_smul, smul_sub, smul_smul, mul_comm (ev z b)]
      change ncEval A a (ncEval A b v) - _ = _
      abel
    rw [e]
    set δ := ‖A v - z • v‖ + ‖adjoint A v - conj z • v‖
    have hδ : 0 ≤ δ := by positivity
    have h1 : ‖ncEval A a (ncEval A b v - ev z b • v)‖ ≤ Na * (Lb * δ) :=
      ((ncEval A a).le_opNorm _).trans (mul_le_mul hNa' b2 (norm_nonneg _) hNa)
    have h2 : ‖ev z b • (ncEval A a v - ev z a • v)‖ ≤ Mb * (La * δ) := by
      rw [norm_smul]
      exact mul_le_mul b1 a2 (norm_nonneg _) hMb
    refine (norm_add_le _ _).trans ?_
    linarith
  | add a b ha hb =>
    obtain ⟨La, Ma, hLa, hMa, ha⟩ := ha
    obtain ⟨Lb, Mb, hLb, hMb, hb⟩ := hb
    refine ⟨La + Lb, Ma + Mb, by positivity, by positivity, fun E _ _ _ A z v hA hz => ?_⟩
    obtain ⟨a1, a2⟩ := ha E A z v hA hz
    obtain ⟨b1, b2⟩ := hb E A z v hA hz
    rw [map_add, map_add]
    refine ⟨(norm_add_le _ _).trans (add_le_add a1 b1), ?_⟩
    have e : (ncEval A a + ncEval A b) v - (ev z a + ev z b) • v =
        (ncEval A a v - ev z a • v) + (ncEval A b v - ev z b • v) := by
      rw [add_smul]
      change ncEval A a v + ncEval A b v - _ = _
      abel
    rw [e, add_mul]
    exact (norm_add_le _ _).trans (add_le_add a2 b2)

/-- Proof of `prop:shiftquot`(b): `|f(z, z̄)| ≤ ‖f(U, U†)‖` for `|z| = 1`. -/
theorem IsUnilateralShift.norm_ev_le {U : HF →L[ℂ] HF} (hU : IsUnilateralShift U) (hU3 : ‖U‖ ≤ 3)
    (z : ℂ) (hz : ‖z‖ = 1) (f : FreeAlgebra ℂ (Fin 2)) : ‖ev z f‖ ≤ ‖ncEval U f‖ := by
  obtain ⟨b, hb⟩ := hU
  have he := adjoint_shift_basis b hb
  set c : ℂ := conj z with hc
  have hcn : ‖c‖ = 1 := by rw [hc, RCLike.norm_conj, hz]
  have hzc : z * c = 1 := by
    rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have hbn : ∀ (k i : ℕ), ‖c ^ k • b i‖ = 1 := fun k i => by
    rw [norm_smul, norm_pow, hcn, one_pow, one_mul, b.orthonormal.1]
  set v : ℕ → HF := fun k => ∑ i ∈ Finset.range (k + 1), c ^ i • b i with hv
  have hvs : ∀ k, v (k + 1) = v k + c ^ (k + 1) • b (k + 1) := fun k => by
    simp only [hv]; rw [Finset.sum_range_succ]
  have S1 : ∀ k, U (v k) - z • v k = c ^ k • b (k + 1) - z • b 0 := by
    intro k
    induction k with
    | zero => simp [hv, hb]
    | succ k ih =>
      have e : U (v (k + 1)) - z • v (k + 1) = (U (v k) - z • v k) +
          (c ^ (k + 1) • b (k + 1 + 1) - (z * c ^ (k + 1)) • b (k + 1)) := by
        rw [hvs, map_add, map_smul, hb, smul_add, smul_smul]; abel
      have e2 : z * c ^ (k + 1) = c ^ k := by rw [pow_succ, mul_comm (c ^ k), ← mul_assoc, hzc, one_mul]
      rw [e, ih, e2]; abel
  have S2 : ∀ k, adjoint U (v k) - c • v k = -(c ^ (k + 1) • b k) := by
    intro k
    induction k with
    | zero => simp [hv, he]
    | succ k ih =>
      have e : adjoint U (v (k + 1)) - c • v (k + 1) = (adjoint U (v k) - c • v k) +
          (c ^ (k + 1) • b k - (c * c ^ (k + 1)) • b (k + 1)) := by
        rw [hvs, map_add, map_smul, he, if_pos (Nat.succ_pos k), Nat.add_sub_cancel, smul_add,
          smul_smul]
        abel
      have e2 : c * c ^ (k + 1) = c ^ (k + 1 + 1) := by rw [pow_succ _ (k + 1), mul_comm]
      rw [e, ih, e2]; abel
  have hvn : ∀ k, ‖v k‖ = Real.sqrt (k + 1) := by
    intro k
    have h1 : ‖v k‖ ^ 2 = ∑ i ∈ Finset.range (k + 1), ‖c ^ i • b i‖ ^ 2 :=
      norm_sq_sum_of_orthogonal _ _ fun i _ j _ hij => by
        rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
    simp only [hbn, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    push_cast at h1
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨L, M, hL, -, hE⟩ := ncEval_approx_eigen f
  have key : ∀ k : ℕ, (‖ev z f‖ - ‖ncEval U f‖) * Real.sqrt (k + 1) ≤ 3 * L := by
    intro k
    obtain ⟨-, h1⟩ := hE HF U z (v k) hU3 (by rw [hz]; norm_num)
    have d1 : ‖U (v k) - z • v k‖ ≤ 2 := by
      rw [S1]
      refine (norm_sub_le _ _).trans ?_
      rw [hbn, norm_smul, hz, one_mul, b.orthonormal.1]; norm_num
    have d2 : ‖adjoint U (v k) - c • v k‖ ≤ 1 := by rw [S2, norm_neg, hbn]
    have h2 : ‖ncEval U f (v k) - ev z f • v k‖ ≤ 3 * L := by
      refine h1.trans ?_
      have := mul_le_mul_of_nonneg_left (add_le_add d1 d2) hL
      linarith
    have h3 := norm_sub_norm_le (ev z f • v k) (ncEval U f (v k))
    rw [norm_sub_rev, norm_smul, hvn] at h3
    have h4 := (ncEval U f).le_opNorm (v k)
    rw [hvn] at h4
    linarith
  by_contra hlt
  rw [not_le] at hlt
  set d := ‖ev z f‖ - ‖ncEval U f‖ with hd
  have hd0 : 0 < d := sub_pos.2 hlt
  obtain ⟨k, hk⟩ := exists_nat_gt ((3 * L / d) ^ 2)
  have h1 : 3 * L / d < Real.sqrt (k + 1) :=
    (Real.lt_sqrt (by positivity)).2 (by linarith)
  have h2 := key k
  rw [div_lt_iff₀ hd0] at h1
  linarith

/-- The unilateral shift on `ℓ²(ℕ)`. -/
theorem exists_unilateralShift :
    ∃ U : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2, IsUnilateralShift U := by
  classical
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hbs : ∀ i, b i = lp.single 2 i (1 : ℂ) := fun i => by
    rw [← b.repr_symm_single]; rfl
  let V : ∀ i : ℕ, ℂ →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2 := fun i =>
    LinearIsometry.toSpanSingleton ℂ _ (b.orthonormal.1 (i + 1))
  have hV : OrthogonalFamily ℂ (fun _ : ℕ => ℂ) V := by
    intro i j hij v w
    simp only [V, LinearIsometry.toSpanSingleton_apply, inner_smul_left, inner_smul_right]
    rw [b.orthonormal.2 (by simpa using hij), mul_zero, mul_zero]
  refine ⟨hV.linearIsometry.toContinuousLinearMap, b, fun n => ?_⟩
  rw [hbs n]
  change hV.linearIsometry (lp.single 2 n 1) = _
  rw [hV.linearIsometry_apply_single]
  simp [V, LinearIsometry.toSpanSingleton_apply]

end Subset
