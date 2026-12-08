/-
`subset.tex`, §7.b, tools for the proof of Proposition 7.4 (`prop:shiftquot`).

* `norm_le_of_reducing`      : an operator which is an orthogonal sum of operators `B_k` (on the ranges of
  isometries `Y_k` with mutually orthogonal ranges and dense span) has norm `≤ sup_k ‖B_k‖`;
* `adjoint_comp_of_reducing` : in this situation `A† Y_k = Y_k B_k†`;
* `norm_ncEval_le_of_blocks` : `‖f(A, A†)‖ ≤ sup_k ‖f(F_{n_k}, F_{n_k}†)‖` if `A = ⨁_k F_{n_k}`;
* `ncEval_tendsto_of_strong`, `norm_ncEval_le_of_strong` : `f(A_m, A_m†) → f(A, A†)` strongly if
  `A_m → A`, `A_m† → A†` strongly and `‖A_m‖ ≤ 3`.
-/

import Subset.CalkinB
import Subset.ConvQF

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

/-- `F_k` is `Subset.truncShift k` (`Subset/ConvQF.lean`): `e_i ↦ e_{i+1}` for `i < k − 1`,
`e_{k−1} ↦ 0`. -/
theorem truncShift_single (k : ℕ) (i : Fin k) :
    truncShift k (EuclideanSpace.single i (1 : ℂ)) =
      if h : (i : ℕ) + 1 < k then EuclideanSpace.single ⟨(i : ℕ) + 1, h⟩ (1 : ℂ) else 0 := by
  rw [← stdv_of_lt i.2, truncShift_stdv]
  rfl

section Defs

variable {HF : Type} [NormedAddCommGroup HF] [InnerProductSpace ℂ HF] [CompleteSpace HF]

/-- `F = ⨁_{k ≥ 1} F_k`, up to unitary equivalence. -/
def IsSumTruncShifts (F : HF →L[ℂ] HF) : Prop :=
  ∃ b : HilbertBasis (Σ k : ℕ, Fin (k + 1)) ℂ HF, ∀ (k : ℕ) (j : Fin (k + 1)),
    F (b ⟨k, j⟩) = if h : (j : ℕ) + 1 < k + 1 then b ⟨k, ⟨(j : ℕ) + 1, h⟩⟩ else 0

/-- `U` is the unilateral shift. -/
def IsUnilateralShift (U : HF →L[ℂ] HF) : Prop :=
  ∃ b : HilbertBasis ℕ ℂ HF, ∀ n : ℕ, U (b n) = b (n + 1)

end Defs

/-- Two operators on `ℂ^k` which agree on the standard basis are equal. -/
theorem clm_ext_single {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : EuclideanSpace ℂ (Fin k) →L[ℂ] E}
    (h : ∀ i, A (EuclideanSpace.single i (1 : ℂ)) = B (EuclideanSpace.single i (1 : ℂ))) : A = B := by
  have : (A : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] E) = B :=
    (EuclideanSpace.basisFun (Fin k) ℂ).toBasis.ext fun i => by simpa using h i
  exact ContinuousLinearMap.coe_injective this

/-- An orthonormal family `f_0, …, f_{k-1}` gives an isometry `ℂ^k → E`, `e_i ↦ f_i`. -/
theorem exists_isometry_single {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {k : ℕ} (f : Fin k → E) (hf : Orthonormal ℂ f) :
    ∃ Y : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] E, ∀ i, Y (EuclideanSpace.single i (1 : ℂ)) = f i := by
  let L : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] E :=
    { toFun := fun x => ∑ i, x i • f i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [mul_smul, Finset.smul_sum] }
  have hL : ∀ x, L x = ∑ i, x i • f i := fun _ => rfl
  refine ⟨⟨L, fun x => ?_⟩, fun i => ?_⟩
  · have h1 : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h := hf.inner_sum (fun i => x i) (fun i => x i) Finset.univ
      have h2 : (‖L x‖ ^ 2 : ℝ) = (⟪L x, L x⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [h2, hL, h, EuclideanSpace.norm_sq_eq, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.conj_mul']; norm_cast
    exact (sq_eq_sq₀ (norm_nonneg (L x)) (norm_nonneg x)).1 h1
  · change L _ = _
    rw [hL]
    simp [ite_smul]

variable {HF : Type} [NormedAddCommGroup HF] [InnerProductSpace ℂ HF] [CompleteSpace HF]

section Reducing

variable {κ : Type} {E : κ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
  [∀ k, CompleteSpace (E k)]

/-- If `A Y_k = Y_k B_k` for isometries `Y_k` with mutually orthogonal ranges whose span is dense, then
also `A† Y_k = Y_k B_k†` (the ranges reduce `A`). -/
theorem adjoint_comp_of_reducing (A : HF →L[ℂ] HF) (Y : ∀ k, E k →ₗᵢ[ℂ] HF)
    (B : ∀ k, E k →L[ℂ] E k)
    (hA : ∀ k, A ∘L (Y k).toContinuousLinearMap = (Y k).toContinuousLinearMap ∘L B k)
    (horth : ∀ k l, k ≠ l → ∀ u v, ⟪Y k u, Y l v⟫_ℂ = 0)
    (hd : Dense ((⨆ k, LinearMap.range (Y k).toLinearMap : Submodule ℂ HF) : Set HF)) (k : κ) :
    adjoint A ∘L (Y k).toContinuousLinearMap = (Y k).toContinuousLinearMap ∘L adjoint (B k) := by
  ext1 u
  refine Dense.eq_of_inner_left (𝕜 := ℂ) hd fun x hx => ?_
  refine Submodule.iSup_induction _
    (motive := fun x => ⟪(adjoint A ∘L (Y k).toContinuousLinearMap) u, x⟫_ℂ =
      ⟪((Y k).toContinuousLinearMap ∘L adjoint (B k)) u, x⟫_ℂ) hx ?_ ?_ ?_
  · rintro l _ ⟨v, rfl⟩
    have hA' : A (Y l v) = Y l (B l v) := DFunLike.congr_fun (hA l) v
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.coe_toLinearMap]
    rw [ContinuousLinearMap.adjoint_inner_left, hA']
    by_cases h : k = l
    · subst h
      rw [LinearIsometry.inner_map_map, LinearIsometry.inner_map_map,
        ContinuousLinearMap.adjoint_inner_left]
    · rw [horth k l h, horth k l h]
  · simp
  · intro x y hx hy
    rw [inner_add_right, inner_add_right, hx, hy]

omit [CompleteSpace HF] [∀ k, CompleteSpace (E k)] in
/-- The norm of an orthogonal sum is at most the supremum of the norms of the summands. -/
theorem norm_le_of_reducing (A : HF →L[ℂ] HF) (Y : ∀ k, E k →ₗᵢ[ℂ] HF)
    (B : ∀ k, E k →L[ℂ] E k) (C : ℝ) (hC0 : 0 ≤ C)
    (hA : ∀ k, A ∘L (Y k).toContinuousLinearMap = (Y k).toContinuousLinearMap ∘L B k)
    (horth : ∀ k l, k ≠ l → ∀ u v, ⟪Y k u, Y l v⟫_ℂ = 0)
    (hB : ∀ k, ‖B k‖ ≤ C)
    (hd : Dense ((⨆ k, LinearMap.range (Y k).toLinearMap : Submodule ℂ HF) : Set HF)) :
    ‖A‖ ≤ C := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun x => ?_
  have hcl : IsClosed {x | ‖A x‖ ≤ C * ‖x‖} :=
    isClosed_le (continuous_norm.comp A.continuous) (continuous_const.mul continuous_norm)
  refine hcl.closure_subset_iff.2 ?_ (hd x)
  intro x hx
  obtain ⟨f, rfl⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' _ x).1 hx
  have hex : ∀ k, ∃ u : E k, Y k u = (f k : HF) := fun k => (f k).2
  choose u hu using hex
  have hx' : (f.sum fun _ xi => (xi : HF)) = ∑ k ∈ f.support, Y k (u k) := by
    rw [DFinsupp.sum]
    exact Finset.sum_congr rfl fun k _ => (hu k).symm
  rw [hx']
  have hAx : A (∑ k ∈ f.support, Y k (u k)) = ∑ k ∈ f.support, Y k (B k (u k)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => DFunLike.congr_fun (hA k) (u k)
  have h1 : ‖∑ k ∈ f.support, Y k (B k (u k))‖ ^ 2 = ∑ k ∈ f.support, ‖Y k (B k (u k))‖ ^ 2 :=
    norm_sq_sum_of_orthogonal _ _ fun a _ b _ hab => horth a b hab _ _
  have h2 : ‖∑ k ∈ f.support, Y k (u k)‖ ^ 2 = ∑ k ∈ f.support, ‖Y k (u k)‖ ^ 2 :=
    norm_sq_sum_of_orthogonal _ _ fun a _ b _ hab => horth a b hab _ _
  have h3 : ‖A (∑ k ∈ f.support, Y k (u k))‖ ^ 2 ≤ (C * ‖∑ k ∈ f.support, Y k (u k)‖) ^ 2 := by
    rw [hAx, h1, mul_pow, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((B k).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _))) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _)) (by norm_num)).1 h3

/-- `‖f(A, A†)‖ ≤ ‖f(T, T†)‖` if `A` is an orthogonal sum of truncated shifts `F_{n_k}`, `n_k ≥ 1`, and
`‖f(F_k, F_k†)‖ ≤ ‖f(T, T†)‖` for all `k ≥ 1`. -/
theorem norm_ncEval_le_of_blocks {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {κ : Type} (n : κ → ℕ) (hn : ∀ k, 1 ≤ n k) (A : HF →L[ℂ] HF)
    (Y : ∀ k, EuclideanSpace ℂ (Fin (n k)) →ₗᵢ[ℂ] HF)
    (hA : ∀ k, A ∘L (Y k).toContinuousLinearMap = (Y k).toContinuousLinearMap ∘L truncShift (n k))
    (horth : ∀ k l, k ≠ l → ∀ u v, ⟪Y k u, Y l v⟫_ℂ = 0)
    (hd : Dense ((⨆ k, LinearMap.range (Y k).toLinearMap : Submodule ℂ HF) : Set HF))
    (T : H →L[ℂ] H)
    (hT : ∀ k, 1 ≤ k → ∀ f, ‖ncEval (truncShift k) f‖ ≤ ‖ncEval T f‖)
    (f : FreeAlgebra ℂ (Fin 2)) : ‖ncEval A f‖ ≤ ‖ncEval T f‖ :=
  norm_le_of_reducing (ncEval A f) Y (fun k => ncEval (truncShift (n k)) f) _ (norm_nonneg _)
    (fun k => ncEval_comp_of_comp _ _ _ (hA k)
      (adjoint_comp_of_reducing A Y (fun k => truncShift (n k)) hA horth hd k) f)
    horth (fun k => hT _ (hn k) f) hd

end Reducing

/-- Polynomials in `A_m, A_m†` converge strongly if `A_m → A` and `A_m† → A†` strongly and
`‖A_m‖ ≤ 3`. -/
theorem ncEval_tendsto_of_strong {A : ℕ → HF →L[ℂ] HF} {A' : HF →L[ℂ] HF} (hb : ∀ m, ‖A m‖ ≤ 3)
    (h1 : ∀ x, Tendsto (fun m => A m x) atTop (𝓝 (A' x)))
    (h2 : ∀ x, Tendsto (fun m => adjoint (A m) x) atTop (𝓝 (adjoint A' x)))
    (f : FreeAlgebra ℂ (Fin 2)) :
    ∀ x, Tendsto (fun m => ncEval (A m) f x) atTop (𝓝 (ncEval A' f x)) := by
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    intro x
    simp only [AlgHom.commutes]
    exact tendsto_const_nhds
  | grade1 i =>
    intro x
    fin_cases i
    · simpa only [Fin.zero_eta, ncEval_ι0] using h1 x
    · simpa only [Fin.mk_one, ncEval_ι1] using h2 x
  | mul a b ha hb' =>
    intro x
    obtain ⟨M, L, hM0, hL0, hM⟩ := ncEval_lipschitz a
    simp only [map_mul, mul_apply_eq_comp]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun m => M * ‖ncEval (A m) b x - ncEval A' b x‖ +
        ‖ncEval (A m) a (ncEval A' b x) - ncEval A' a (ncEval A' b x)‖) atTop (𝓝 0) := by
      have t1 := (tendsto_iff_norm_sub_tendsto_zero.1 (hb' x)).const_mul M
      have t2 := tendsto_iff_norm_sub_tendsto_zero.1 (ha (ncEval A' b x))
      simpa using t1.add t2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hlim
    have e : ncEval (A m) a (ncEval (A m) b x) - ncEval A' a (ncEval A' b x) =
        ncEval (A m) a (ncEval (A m) b x - ncEval A' b x) +
          (ncEval (A m) a (ncEval A' b x) - ncEval A' a (ncEval A' b x)) := by
      rw [map_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact ((ncEval (A m) a).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hM HF (A m) (A m) (hb m) (hb m)).1 (norm_nonneg _))
  | add a b ha hb' =>
    intro x
    simp only [map_add, add_apply]
    exact (ha x).add (hb' x)

/-- A uniform bound for `f(A_m, A_m†)` passes to the strong-* limit. -/
theorem norm_ncEval_le_of_strong {A : ℕ → HF →L[ℂ] HF} {A' : HF →L[ℂ] HF} (hb : ∀ m, ‖A m‖ ≤ 3)
    (h1 : ∀ x, Tendsto (fun m => A m x) atTop (𝓝 (A' x)))
    (h2 : ∀ x, Tendsto (fun m => adjoint (A m) x) atTop (𝓝 (adjoint A' x)))
    (f : FreeAlgebra ℂ (Fin 2)) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ m, ‖ncEval (A m) f‖ ≤ C) :
    ‖ncEval A' f‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun x => ?_
  refine le_of_tendsto (ncEval_tendsto_of_strong hb h1 h2 f x).norm (Eventually.of_forall fun m => ?_)
  exact ((ncEval (A m) f).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hC m) (norm_nonneg _))

end Subset
