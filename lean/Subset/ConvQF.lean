import Subset.GridAux

/-!
# Polynomials in a truncated shift

§4 of `overleaf/subset.tex`, eq. (4.2) `eq:qF`: for the truncated shift $`F` of weight $`1` on
$`\mathbb C^h` and every polynomial $`q`, $`\|q(F)\| \le \|q\|_{\mathbb D}`.

The paper identifies $`\mathbb C^h` with the span of $`1, z, \dots, z^{h-1}` in $`L^2(\mathbb T)`,
so that $`q(F)` is a compression of the multiplication by $`q`. Here $`L^2(\mathbb T)` is replaced
by the $`N`-th roots of unity, $`N > h + \deg q` (the discrete Parseval identity
`sum_norm_eval_rootsOfUnity`), which is the same argument.
-/

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)
open Hyp (tab tab_apply tab_single eq_tab ext_single)

/-! ## $`\|q\|_{\mathbb D}` -/

theorem dnorm_bddAbove (q : ℂ[X]) :
    BddAbove ((fun z : ℂ => ‖q.eval z‖) '' Metric.closedBall (0 : ℂ) 1) :=
  ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    (q.continuous.norm.continuousOn)).bddAbove

theorem norm_eval_le_dnorm (q : ℂ[X]) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖q.eval z‖ ≤ dnorm q :=
  le_csSup (dnorm_bddAbove q) ⟨z, by simpa using hz, rfl⟩

theorem dnorm_nonneg (q : ℂ[X]) : 0 ≤ dnorm q :=
  (norm_nonneg _).trans (norm_eval_le_dnorm q (z := 0) (by simp))

/-! ## The discrete Parseval identity -/

theorem sum_rootsOfUnity_pow {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) {i j : ℕ}
    (hi : i < N) (hj : j < N) :
    ∑ k ∈ Finset.range N, (ζ ^ k) ^ i * conj ((ζ ^ k) ^ j) = if i = j then (N : ℂ) else 0 := by
  have h1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hN.ne'
  have h2 : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj', h1]
    norm_num
  have h3 : ∀ k : ℕ, (ζ ^ k) ^ i * conj ((ζ ^ k) ^ j) = (ζ ^ i * conj ζ ^ j) ^ k := by
    intro k
    rw [map_pow, map_pow]
    ring
  simp only [h3]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ← mul_pow, h2]
    simp
  · rw [ite_eq_right hij]
    have h4 : ζ ^ i * conj ζ ^ j ≠ 1 := by
      intro h
      apply hij
      refine hζ.pow_inj hi hj ?_
      calc ζ ^ i = ζ ^ i * (ζ * conj ζ) ^ j := by rw [h2, one_pow, mul_one]
        _ = (ζ ^ i * conj ζ ^ j) * ζ ^ j := by ring
        _ = ζ ^ j := by rw [h, one_mul]
    have h5 : (ζ ^ i * conj ζ ^ j) ^ N = 1 := by
      have h6 : conj ζ ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
      rw [mul_pow, ← pow_mul, mul_comm i N, pow_mul, hζ.pow_eq_one, one_pow, ← pow_mul,
        mul_comm j N, pow_mul, h6, one_pow, one_mul]
    rw [geom_sum_eq h4, h5, sub_self, zero_div]

/-- The discrete Parseval identity: for a polynomial $`P` of degree $`< N` and a primitive $`N`-th
root of unity $`\zeta`, $`\sum_{k<N} |P(\zeta^k)|^2 = N \sum_{j<N} |P_j|^2`. -/
theorem sum_norm_eval_rootsOfUnity {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N)
    (P : ℂ[X]) (hP : P.natDegree < N) :
    ∑ k ∈ Finset.range N, ‖P.eval (ζ ^ k)‖ ^ 2 = N * ∑ j ∈ Finset.range N, ‖P.coeff j‖ ^ 2 := by
  have hc : ((∑ k ∈ Finset.range N, ‖P.eval (ζ ^ k)‖ ^ 2 : ℝ) : ℂ) =
      ((N * ∑ j ∈ Finset.range N, ‖P.coeff j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have e1 : ∀ k : ℕ, ((‖P.eval (ζ ^ k)‖ : ℂ)) ^ 2 =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (P.coeff i * conj (P.coeff j)) * ((ζ ^ k) ^ i * conj ((ζ ^ k) ^ j)) := by
      intro k
      rw [← Complex.mul_conj', eval_eq_sum_range' hP, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      ring
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := Finset.range N) (t := Finset.range N)
      (f := fun k j => _ * ((ζ ^ k) ^ _ * conj ((ζ ^ k) ^ j)))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e2 : ∀ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (P.coeff i * conj (P.coeff j)) * ((ζ ^ k) ^ i * conj ((ζ ^ k) ^ j)) =
        if i = j then (P.coeff i * conj (P.coeff j)) * N else 0 := by
      intro j hj
      rw [← Finset.mul_sum, sum_rootsOfUnity_pow hζ hN (Finset.mem_range.1 hi)
        (Finset.mem_range.1 hj)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq, ite_eq_left hi, Complex.mul_conj']
    ring
  exact_mod_cast hc

/-! ## The truncated shift on $`\mathbb C^h` -/

/-- The basis vector $`e'_i` of $`\mathbb C^h` (zero if $`i \ge h`). -/
def stdv (h i : ℕ) : EuclideanSpace ℂ (Fin h) :=
  if hi : i < h then EuclideanSpace.single ⟨i, hi⟩ (1 : ℂ) else 0

theorem stdv_of_lt {h i : ℕ} (hi : i < h) : stdv h i = EuclideanSpace.single ⟨i, hi⟩ (1 : ℂ) :=
  dite_eq_left hi

theorem stdv_apply (h i : ℕ) (k : Fin h) : stdv h i k = if i = k then 1 else 0 := by
  by_cases hi : i < h
  · rw [stdv_of_lt hi, PiLp.single_apply]
    by_cases hk : i = k
    · rw [ite_eq_left hk, ite_eq_left (Fin.ext hk.symm)]
    · rw [ite_eq_right hk, ite_eq_right (fun h' => hk (by rw [h']))]
  · rw [stdv, dite_eq_right hi, ite_eq_right (fun h' => hi (by have := k.2; omega))]
    rfl

/-- The truncated shift $`F` of weight $`1` on $`\mathbb C^h`: $`F e'_i = e'_{i+1}`,
$`F e'_{h-1} = 0`. -/
def truncShift (h : ℕ) : EuclideanSpace ℂ (Fin h) →L[ℂ] EuclideanSpace ℂ (Fin h) :=
  tab fun i : Fin h => stdv h (i + 1)

theorem truncShift_stdv (h i : ℕ) : truncShift h (stdv h i) = stdv h (i + 1) := by
  by_cases hi : i < h
  · rw [stdv_of_lt hi, truncShift, tab_single]
  · rw [stdv, dite_eq_right hi, map_zero, stdv, dite_eq_right (by omega)]

theorem truncShift_pow_stdv (h i j : ℕ) : (truncShift h ^ j) (stdv h i) = stdv h (i + j) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp, truncShift_stdv, ih]
    congr 1
    omega

/-- $`q(F) e'_i = \sum_{j \le l} q_j e'_{i+j}` if $`\deg q \le l`. -/
theorem aeval_truncShift_stdv (h : ℕ) (q : ℂ[X]) {l : ℕ} (hq : q.natDegree ≤ l) (i : ℕ) :
    aeval (truncShift h) q (stdv h i) = psum l q (fun j => stdv h (i + j)) := by
  rw [psum_eq_of_natDegree_le le_rfl hq, aeval_eq_sum_range, _root_.sum_apply, psum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.smul_apply, truncShift_pow_stdv]

/-- The polynomial $`\sum_{i<h} x_i z^i` of a vector $`x \in \mathbb C^h`. -/
def toPoly {h : ℕ} (x : EuclideanSpace ℂ (Fin h)) : ℂ[X] := ∑ i : Fin h, C (x i) * X ^ (i : ℕ)

theorem toPoly_coeff {h : ℕ} (x : EuclideanSpace ℂ (Fin h)) (j : ℕ) :
    (toPoly x).coeff j = if hj : j < h then x ⟨j, hj⟩ else 0 := by
  rw [toPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hj : j < h
  · rw [dite_eq_left hj, Finset.sum_eq_single (⟨j, hj⟩ : Fin h)]
    · rw [ite_eq_left rfl]
    · intro b _ hb
      rw [ite_eq_right (fun h' => hb (Fin.ext h'.symm))]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [dite_eq_right hj]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right (fun h' => hj (by have := b.2; omega))

theorem toPoly_natDegree_lt {h : ℕ} (hh : 0 < h) (x : EuclideanSpace ℂ (Fin h)) :
    (toPoly x).natDegree < h := by
  have h1 : (toPoly x).natDegree ≤ h - 1 := natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    rw [toPoly_coeff, dite_eq_right (by omega)]
  omega

/-- The coordinates of $`q(F) x` are the first $`h` coefficients of the product $`q \cdot x`. -/
theorem aeval_truncShift_apply {h : ℕ} (q : ℂ[X]) (x : EuclideanSpace ℂ (Fin h)) (k : Fin h) :
    aeval (truncShift h) q x k = (q * toPoly x).coeff k := by
  have hx : x = ∑ i : Fin h, x i • stdv h i := by
    conv_lhs => rw [← Hyp.sum_coord_smul_single x]
    exact Finset.sum_congr rfl fun i _ => by rw [stdv_of_lt i.2]
  conv_lhs => rw [hx]
  rw [map_sum, toPoly, Finset.mul_sum, finsetSum_coeff, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, aeval_truncShift_stdv h q le_rfl, psum, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, ← mul_assoc, mul_comm q, mul_assoc, coeff_C_mul, coeff_mul_X_pow', smul_eq_mul]
  congr 1
  simp only [PiLp.smul_apply, stdv_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hik : (i : ℕ) ≤ k
  · rw [ite_eq_left hik]
    by_cases hd : (k : ℕ) - i < q.natDegree + 1
    · rw [Finset.sum_eq_single ((k : ℕ) - i)]
      · rw [ite_eq_left (by omega)]
      · intro b _ hb
        rw [ite_eq_right (by omega)]
      · intro h'
        exact absurd (Finset.mem_range.2 hd) h'
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Finset.sum_eq_zero fun b hb => ite_eq_right (by have := Finset.mem_range.1 hb; omega)
  · rw [ite_eq_right hik]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right (by omega)

/-- *Eq. (4.2)* (`eq:qF`): $`\|q(F)\| \le \|q\|_{\mathbb D}` for the truncated shift $`F` of weight
$`1` on $`\mathbb C^h`. -/
theorem norm_aeval_truncShift_le (h : ℕ) (q : ℂ[X]) : ‖aeval (truncShift h) q‖ ≤ dnorm q := by
  refine ContinuousLinearMap.opNorm_le_bound _ (dnorm_nonneg q) fun x => ?_
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have : x = 0 := Subsingleton.elim _ _
    rw [this, map_zero, norm_zero, mul_zero]
  set N : ℕ := h + q.natDegree + 1 with hNdef
  have hN : 0 < N := Nat.succ_pos _
  have hζ := Complex.isPrimitiveRoot_exp N hN.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hPdeg := toPoly_natDegree_lt hh x
  have hP : (toPoly x).natDegree < N := by omega
  have hqP : (q * toPoly x).natDegree < N :=
    lt_of_le_of_lt natDegree_mul_le (by omega)
  have hsub : ∀ (R : ℂ[X]), ∑ k : Fin h, ‖R.coeff k‖ ^ 2 ≤ ∑ j ∈ Finset.range N, ‖R.coeff j‖ ^ 2 := by
    intro R
    rw [Fin.sum_univ_eq_sum_range (fun j => ‖R.coeff j‖ ^ 2) h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      fun _ _ _ => sq_nonneg _
  have hx : ∑ j ∈ Finset.range N, ‖(toPoly x).coeff j‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun j => ‖(toPoly x).coeff j‖ ^ 2) N]
    have : ∑ j ∈ Finset.range N, ‖(toPoly x).coeff j‖ ^ 2 =
        ∑ j ∈ Finset.range h, ‖(toPoly x).coeff j‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj => ?_
      rw [toPoly_coeff, dite_eq_right (by simpa using hj), norm_zero]
      norm_num
    rw [Fin.sum_univ_eq_sum_range (fun j => ‖(toPoly x).coeff j‖ ^ 2) N, this,
      ← Fin.sum_univ_eq_sum_range (fun j => ‖(toPoly x).coeff j‖ ^ 2) h]
    exact Finset.sum_congr rfl fun j _ => by rw [toPoly_coeff, dite_eq_left j.2]
  have hroot : ∀ k : ℕ, ‖ζ ^ k‖ ≤ 1 := fun k => by
    rw [norm_pow, hζ.norm'_eq_one hN.ne', one_pow]
  have hmain : ‖aeval (truncShift h) q x‖ ^ 2 ≤ (dnorm q * ‖x‖) ^ 2 := by
    calc ‖aeval (truncShift h) q x‖ ^ 2
        = ∑ k : Fin h, ‖(q * toPoly x).coeff k‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun k _ => by rw [aeval_truncShift_apply]
      _ ≤ ∑ j ∈ Finset.range N, ‖(q * toPoly x).coeff j‖ ^ 2 := hsub _
      _ = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖(q * toPoly x).eval (ζ ^ k)‖ ^ 2 := by
          rw [sum_norm_eval_rootsOfUnity hζ hN _ hqP, ← mul_assoc, inv_mul_cancel₀ hNR.ne', one_mul]
      _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, dnorm q ^ 2 * ‖(toPoly x).eval (ζ ^ k)‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (inv_nonneg.2 hNR.le)
          rw [eval_mul, norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
            (norm_eval_le_dnorm q (hroot k)) 2) (sq_nonneg _)
      _ = (dnorm q * ‖x‖) ^ 2 := by
          rw [← Finset.mul_sum, sum_norm_eval_rootsOfUnity hζ hN _ hP, hx]
          field_simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (dnorm_nonneg q) (norm_nonneg _))
    two_ne_zero).1 hmain

end Subset
