/-
Proposition `prop:limit`, part (c) (`subset.tex`, §4.c): polynomials in two non-commuting variables.

A polynomial `f` in two non-commuting variables is an element of `FreeAlgebra ℂ (Fin 2)`, and
`f(A, A†)` is `ncEval A f = FreeAlgebra.lift ℂ ![A, A†] f`.
-/

import Subset.LimitOp

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj adj_J norm_adj_le proj)

/-- `f(A, A†)` for a polynomial `f` in two non-commuting variables. -/
def ncEval {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) : FreeAlgebra ℂ (Fin 2) →ₐ[ℂ] (E →L[ℂ] E) :=
  FreeAlgebra.lift ℂ ![A, adjoint A]

namespace Tower

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- The error `‖f(T, T†) ι_n − ι_n f(T_n, T_n†)‖`. -/
def ncErr (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (T : H →L[ℂ] H) (f : FreeAlgebra ℂ (Fin 2)) (n : ℕ) : ℝ :=
  ‖ncEval T f ∘L (ι n).toContinuousLinearMap - (ι n).toContinuousLinearMap ∘L ncEval (𝔗.T n) f‖

theorem ncErr_apply (f : FreeAlgebra ℂ (Fin 2)) (n : ℕ) (u : 𝔗.K n) :
    ‖ncEval T f (ι n u) - ι n (ncEval (𝔗.T n) f u)‖ ≤ ncErr ι T f n * ‖u‖ :=
  (ncEval T f ∘L (ι n).toContinuousLinearMap
    - (ι n).toContinuousLinearMap ∘L ncEval (𝔗.T n) f).le_opNorm u

/-- `‖f(T_n, T_n†)‖ ≤ ‖f(T, T†)‖ + ‖f(T, T†) ι_n − ι_n f(T_n, T_n†)‖`. -/
theorem norm_ncEval_level_le (f : FreeAlgebra ℂ (Fin 2)) (n : ℕ) :
    ‖ncEval (𝔗.T n) f‖ ≤ ‖ncEval T f‖ + ncErr ι T f n := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun u => ?_
  have h1 := ncErr_apply (ι := ι) (T := T) f n u
  have h2 := (ncEval T f).le_opNorm (ι n u)
  have h3 := norm_sub_norm_le (ι n (ncEval (𝔗.T n) f u)) (ncEval T f (ι n u))
  rw [norm_sub_rev] at h3
  rw [LinearIsometry.norm_map] at h2 h3
  rw [add_mul]
  linarith

/-- **Proposition** `prop:limit`**(c)**, first assertion:
`‖f(T, T†) ι_n − ι_n f(T_n, T_n†)‖ → 0` for every polynomial `f` in two non-commuting variables. -/
theorem IsLimitOp.ncErr_tendsto (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T)
    (f : FreeAlgebra ℂ (Fin 2)) : Tendsto (ncErr ι T f) atTop (𝓝 0) := by
  have hl : l1 (X : ℂ[X]) = 1 := by simpa using Hyp.l1_X_pow 1
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    have : ∀ n, ncErr ι T (algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) r) n = 0 := by
      intro n
      have e : ncEval T (algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) r) ∘L (ι n).toContinuousLinearMap
          - (ι n).toContinuousLinearMap ∘L ncEval (𝔗.T n) (algebraMap ℂ _ r) = 0 := by
        rw [AlgHom.commutes, AlgHom.commutes]
        ext u
        simp [Algebra.algebraMap_eq_smul_one]
      rw [ncErr, e, norm_zero]
    rw [show ncErr ι T (algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) r) = fun _ => 0 from funext this]
    exact tendsto_const_nhds
  | grade1 x =>
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) 𝔗.ηTail_tendsto
    fin_cases x
    · have h := hT.transfer hι n X (by rw [natDegree_X]; exact 𝔗.d_pos n)
      rw [aeval_X, aeval_X, hl, mul_one] at h
      simpa [ncErr, ncEval] using h
    · have h := hT.transfer_adj hι n X (by rw [natDegree_X]; exact 𝔗.d_pos n)
      rw [aeval_X, aeval_X, hl, mul_one] at h
      simpa [ncErr, ncEval] using h
  | add a b ha hb =>
    have h0 := ha.add hb
    rw [add_zero] at h0
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      fun u => ?_
    have h1 := ncErr_apply (ι := ι) (T := T) a n u
    have h2 := ncErr_apply (ι := ι) (T := T) b n u
    change ‖ncEval T (a + b) (ι n u) - ι n (ncEval (𝔗.T n) (a + b) u)‖ ≤ _
    rw [map_add, map_add, add_apply, add_apply, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  | mul a b ha hb =>
    have h0 := ((hb.const_mul ‖ncEval T a‖).add
      (ha.mul ((tendsto_const_nhds (x := ‖ncEval T b‖)).add hb)))
    rw [mul_zero, add_zero, zero_mul, add_zero] at h0
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    have hbn := norm_ncEval_level_le (ι := ι) (T := T) b n
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))) fun u => ?_
    change ‖ncEval T (a * b) (ι n u) - ι n (ncEval (𝔗.T n) (a * b) u)‖ ≤ _
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    have h1 := ncErr_apply (ι := ι) (T := T) a n (ncEval (𝔗.T n) b u)
    have h2 := ncErr_apply (ι := ι) (T := T) b n u
    have h3 : ‖ncEval T a (ncEval T b (ι n u) - ι n (ncEval (𝔗.T n) b u))‖ ≤
        ‖ncEval T a‖ * (ncErr ι T b n * ‖u‖) :=
      ((ncEval T a).le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    have h4 : ncErr ι T a n * ‖ncEval (𝔗.T n) b u‖ ≤
        ncErr ι T a n * ((‖ncEval T b‖ + ncErr ι T b n) * ‖u‖) :=
      mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_of_opNorm_le _ hbn u)) (norm_nonneg _)
    have h5 := norm_sub_le_norm_sub_add_norm_sub (ncEval T a (ncEval T b (ι n u)))
      (ncEval T a (ι n (ncEval (𝔗.T n) b u))) (ι n (ncEval (𝔗.T n) a (ncEval (𝔗.T n) b u)))
    rw [← map_sub] at h5
    nlinarith

/-- **Proposition** `prop:limit`**(c)**, second assertion: `‖f(T_n, T_n†)‖ → ‖f(T, T†)‖`. -/
theorem IsLimitOp.norm_ncEval_tendsto (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T)
    (f : FreeAlgebra ℂ (Fin 2)) :
    Tendsto (fun n => ‖ncEval (𝔗.T n) f‖) atTop (𝓝 ‖ncEval T f‖) := by
  have herr := hT.ncErr_tendsto hι f
  rw [tendsto_order]
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · -- lower bound, from `P_n → I` strongly
    obtain ⟨x, hx1, hx⟩ := (ncEval T f).exists_lt_apply_of_lt_opNorm hr
    have hlim : Tendsto (fun n => ‖ncEval T f‖ * ‖x - proj (ι n) x‖ + ncErr ι T f n) atTop
        (𝓝 0) := by
      simpa using ((Hyp.proj_tendsto hι x).const_mul ‖ncEval T f‖).add herr
    filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.2 hx))] with n hn
    have e : ncEval T f x = ncEval T f (x - proj (ι n) x) + ncEval T f (ι n (adj (ι n) x)) := by
      rw [← map_add, proj, sub_add_cancel]
    have h1 := (ncEval T f).le_opNorm (x - proj (ι n) x)
    have h2 := ncErr_apply (ι := ι) (T := T) f n (adj (ι n) x)
    have h3 := (ncEval (𝔗.T n) f).le_opNorm (adj (ι n) x)
    have h4 : ‖adj (ι n) x‖ ≤ 1 := (norm_adj_le _ x).trans hx1.le
    have h5 := norm_sub_norm_le (ncEval T f (ι n (adj (ι n) x)))
      (ι n (ncEval (𝔗.T n) f (adj (ι n) x)))
    rw [LinearIsometry.norm_map] at h5
    have h6 := norm_add_le (ncEval T f (x - proj (ι n) x)) (ncEval T f (ι n (adj (ι n) x)))
    rw [← e] at h6
    have h7 : ncErr ι T f n * ‖adj (ι n) x‖ ≤ ncErr ι T f n :=
      mul_le_of_le_one_right (norm_nonneg _) h4
    have h8 : ‖ncEval (𝔗.T n) f‖ * ‖adj (ι n) x‖ ≤ ‖ncEval (𝔗.T n) f‖ :=
      mul_le_of_le_one_right (norm_nonneg _) h4
    linarith
  · filter_upwards [herr.eventually (gt_mem_nhds (sub_pos.2 hr))] with n hn
    have := norm_ncEval_level_le (ι := ι) (T := T) f n
    linarith

/-- **Proposition** `prop:limit`**(c)**. For every polynomial `f` in two non-commuting variables,
`‖f(T, T†) ι_n − ι_n f(T_n, T_n†)‖ → 0` and `‖f(T_n, T_n†)‖ → ‖f(T, T†)‖` as `n → ∞`. -/
theorem IsLimitOp.limit_c (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T)
    (f : FreeAlgebra ℂ (Fin 2)) :
    Tendsto (fun n => ‖ncEval T f ∘L (ι n).toContinuousLinearMap
      - (ι n).toContinuousLinearMap ∘L ncEval (𝔗.T n) f‖) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖ncEval (𝔗.T n) f‖) atTop (𝓝 ‖ncEval T f‖) :=
  ⟨hT.ncErr_tendsto hι f, hT.norm_ncEval_tendsto hι f⟩

end Tower

end Subset
