import Subset.ConvRows

/-!
# The conversion step: the spectral radius bound

§4 of `overleaf/subset.tex`, proof of Proposition 4.1 (`prop:conversion`), "The size of the rows":
the bound $`\|L^k\| \le C_b b^k` for $`L = q(F) \Pi_d` and every $`b > |q(0)|`, from the spectral
radius formula.

* `exists_norm_pow_le_of_spectralRadius_lt`: in a complex Banach algebra, $`r(a) < b` gives
  $`\|a^k\| \le C b^k` for all $`k` with a constant $`C \ge 1`;
* `spectrum_convL_subset`: the spectrum of $`L` is contained in $`\{0, q(0)\}` ($`L` is lower
  triangular with $`q(0)` on the first $`d` diagonal entries and $`0` on the others);
* `exists_norm_convL_pow_le`: the bound for $`L`.
-/

open Polynomial Module Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Subset

/-- In a complex Banach algebra, if the spectral radius of $`a` is less than $`b`, then
$`\|a^k\| \le C b^k` for all $`k`, with a constant $`C \ge 1`. -/
theorem exists_norm_pow_le_of_spectralRadius_lt {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (a : A) {b : ℝ} (hb : spectralRadius ℂ a < ENNReal.ofReal b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, ‖a ^ k‖ ≤ C * b ^ k := by
  have hb0 : 0 < b := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h)] at hb
    exact ENNReal.not_lt_zero hb
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (‖a ^ n‖ ^ (1 / n : ℝ)) < ENNReal.ofReal b :=
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually (gt_mem_nhds hb)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
  have hlarge : ∀ k, N ≤ k → ‖a ^ k‖ ≤ b ^ k := by
    intro k hk
    obtain ⟨h1, hk1⟩ := hN k hk
    have h2 : ‖a ^ k‖ ^ (1 / k : ℝ) < b :=
      (ENNReal.ofReal_lt_ofReal_iff hb0).1 h1
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have h3 : ‖a ^ k‖ = (‖a ^ k‖ ^ (1 / k : ℝ)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hk0,
        Real.rpow_one]
    rw [h3]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h2.le k
  refine ⟨1 + ∑ k ∈ Finset.range N, ‖a ^ k‖ / b ^ k, ?_, fun k => ?_⟩
  · have : 0 ≤ ∑ k ∈ Finset.range N, ‖a ^ k‖ / b ^ k :=
      Finset.sum_nonneg fun k _ => by positivity
    linarith
  · have hbk : 0 < b ^ k := pow_pos hb0 k
    have hS : 0 ≤ ∑ k ∈ Finset.range N, ‖a ^ k‖ / b ^ k :=
      Finset.sum_nonneg fun k _ => by positivity
    rcases lt_or_ge k N with hk | hk
    · have h1 : ‖a ^ k‖ / b ^ k ≤ ∑ k ∈ Finset.range N, ‖a ^ k‖ / b ^ k :=
        Finset.single_le_sum (f := fun k => ‖a ^ k‖ / b ^ k) (fun k _ => by positivity)
          (Finset.mem_range.2 hk)
      calc ‖a ^ k‖ = ‖a ^ k‖ / b ^ k * b ^ k := by field_simp
        _ ≤ (1 + ∑ k ∈ Finset.range N, ‖a ^ k‖ / b ^ k) * b ^ k :=
          mul_le_mul_of_nonneg_right (by linarith) hbk.le
    · calc ‖a ^ k‖ ≤ b ^ k := hlarge k hk
        _ ≤ (1 + ∑ k ∈ Finset.range N, ‖a ^ k‖ / b ^ k) * b ^ k :=
          le_mul_of_one_le_left hbk.le (by linarith)

open Hyp (tab tab_single ext_single)

/-- The coordinates of $`\Pi_n x`: $`(\Pi_n x)_k = x_k` for $`k < n` and $`0` otherwise. -/
theorem headProj_apply (h n : ℕ) (x : EuclideanSpace ℂ (Fin h)) (k : Fin h) :
    headProj h n x k = if (k : ℕ) < n then x k else 0 := by
  have hx : x = ∑ i : Fin h, x i • stdv h i := by
    conv_lhs => rw [← Hyp.sum_coord_smul_single x]
    exact Finset.sum_congr rfl fun i _ => by rw [stdv_of_lt i.2]
  conv_lhs => rw [hx]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [map_smul, headProj_stdv _ _ (Fin.is_lt _), PiLp.smul_apply]
  rw [Finset.sum_eq_single k]
  · split_ifs with hk
    · rw [stdv_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
    · rw [PiLp.zero_apply, smul_zero]
  · intro i _ hik
    split_ifs
    · rw [stdv_apply, ite_eq_right (fun h' => hik (Fin.ext h')), smul_eq_mul, mul_zero]
    · rw [PiLp.zero_apply, smul_zero]
  · intro h'
    exact absurd (Finset.mem_univ k) h'

/-- The coordinates of $`L x`: $`(L x)_k = \sum_{i \le k, i < n} q_{k-i} x_i`, the coefficient of
$`z^k` in $`q(z) \sum_{i<n} x_i z^i`. -/
theorem convLop_apply (h n : ℕ) (q : ℂ[X]) (x : EuclideanSpace ℂ (Fin h)) (k : Fin h) :
    convLop h n q x k = (q * toPoly (headProj h n x)).coeff k :=
  aeval_truncShift_apply q _ k

/-- $`L` has no eigenvalue other than $`0` and $`q(0)`: $`L` is lower triangular with $`q(0)` on the
first $`n` diagonal entries and $`0` on the others. -/
theorem eq_zero_of_convLop_apply_eq (h n : ℕ) (q : ℂ[X]) {z : ℂ} (hz0 : z ≠ 0) (hzq : z ≠ q.coeff 0)
    {x : EuclideanSpace ℂ (Fin h)} (hx : convLop h n q x = z • x) : x = 0 := by
  have key : ∀ k : ℕ, ∀ hk : k < h, x ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have h1 := congrArg (fun y : EuclideanSpace ℂ (Fin h) => y ⟨k, hk⟩) hx
      simp only [convLop_apply, PiLp.smul_apply, smul_eq_mul] at h1
      rw [coeff_mul, Finset.sum_eq_single (0, k)] at h1
      · rw [toPoly_coeff, dite_eq_left hk, headProj_apply] at h1
        split_ifs at h1 with hkn
        · have : (q.coeff 0 - z) * x ⟨k, hk⟩ = 0 := by rw [sub_mul, h1, sub_self]
          rcases mul_eq_zero.1 this with h2 | h2
          · exact absurd (sub_eq_zero.1 h2).symm hzq
          · exact h2
        · rw [mul_zero] at h1
          exact (mul_eq_zero.1 h1.symm).resolve_left hz0
      · rintro ⟨i, j⟩ hij hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        have hj : j < k := by
          rcases Nat.eq_zero_or_pos i with rfl | hi
          · exact absurd (by simp only at hij; rw [zero_add] at hij; rw [hij]) hne
          · omega
        rw [toPoly_coeff, dite_eq_left (by omega), headProj_apply]
        split_ifs
        · rw [ih j hj (by omega), mul_zero]
        · rw [mul_zero]
      · intro h'
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add k)) h'
  ext k
  rw [key k k.2, PiLp.zero_apply]

/-- The spectrum of $`L = q(F) \Pi_n` is contained in $`\{0, q(0)\}`. -/
theorem spectrum_convLop_subset (h n : ℕ) (q : ℂ[X]) :
    spectrum ℂ (convLop h n q) ⊆ {0, q.coeff 0} := by
  intro z hz
  rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  by_contra hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  exact hx.2 (eq_zero_of_convLop_apply_eq h n q hne.1 hne.2 (Module.End.mem_eigenspace_iff.1 hx.1))

/-- The spectral radius of $`L = q(F) \Pi_n` is at most $`|q(0)|`. -/
theorem spectralRadius_convLop_le (h n : ℕ) (q : ℂ[X]) :
    spectralRadius ℂ (convLop h n q) ≤ ‖q.coeff 0‖₊ := by
  refine iSup₂_le fun z hz => ?_
  rw [quasispectrum_eq_spectrum_union_zero] at hz
  rcases hz with hz | hz
  swap
  · rw [Set.mem_singleton_iff.1 hz]; simp
  rcases spectrum_convLop_subset h n q hz with rfl | rfl
  · simp
  · exact le_rfl

/-- For every $`b > |q(0)|` there is $`C_b \ge 1` with $`\|L^k\| \le C_b b^k` for all $`k`, where
$`L = q(F) \Pi_n` on $`\mathbb C^h`. -/
theorem exists_norm_convLop_pow_le (h n : ℕ) (q : ℂ[X]) {b : ℝ} (hb : ‖q.eval 0‖ < b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, ‖convLop h n q ^ k‖ ≤ C * b ^ k := by
  have : CompleteSpace (EuclideanSpace ℂ (Fin h) →L[ℂ] EuclideanSpace ℂ (Fin h)) :=
    FiniteDimensional.completeSpace ℂ _
  refine exists_norm_pow_le_of_spectralRadius_lt _ ((spectralRadius_convLop_le h n q).trans_lt ?_)
  rw [← coeff_zero_eq_eval_zero] at hb
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (norm_nonneg _) hb)).2 hb

end Subset
