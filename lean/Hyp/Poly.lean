/-
Polynomial-norm toolkit for the hypercyclic construction.
`l1 p = Σ |c_i|` (from `Minimal.Blocks`), truncation of polynomials, and the perturbation
lemma ("Lemma P"): if `‖D^i‖ ≤ B` for `i < n` and `R` is small, then `p(D + R)` is close to `p(D)`
for polynomials of degree `< n`.
-/

import Minimal.Blocks
import VersoBlueprint

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg)

/-! ### The `ℓ¹` norm of the coefficients -/

/-- `l1 p` may be computed as a sum over any finite set containing the support of `p`. -/
theorem l1_eq_sum_of_support_subset (p : ℂ[X]) {s : Finset ℕ} (hs : p.support ⊆ s) :
    l1 p = ∑ k ∈ s, ‖p.coeff k‖ := by
  refine Finset.sum_subset hs fun j _ hj => ?_
  rw [Polynomial.notMem_support_iff.1 hj, norm_zero]

theorem l1_eq_sum_range (p : ℂ[X]) (n : ℕ) (h : p.natDegree < n) :
    l1 p = ∑ k ∈ Finset.range n, ‖p.coeff k‖ := by
  refine l1_eq_sum_of_support_subset p fun k hk => ?_
  rw [Finset.mem_range]
  exact (Polynomial.le_natDegree_of_mem_supp k hk).trans_lt h

theorem l1_zero : l1 (0 : ℂ[X]) = 0 := by
  simp [l1]

theorem l1_add_le (p q : ℂ[X]) : l1 (p + q) ≤ l1 p + l1 q := by
  rw [l1_eq_sum_of_support_subset (p + q) (s := p.support ∪ q.support) Polynomial.support_add,
    l1_eq_sum_of_support_subset p (s := p.support ∪ q.support) Finset.subset_union_left,
    l1_eq_sum_of_support_subset q (s := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Polynomial.coeff_add]
  exact norm_add_le _ _

theorem l1_smul (a : ℂ) (p : ℂ[X]) : l1 (a • p) = ‖a‖ * l1 p := by
  rw [l1_eq_sum_of_support_subset (a • p) (Polynomial.support_smul a p), l1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, norm_smul]

/-- The triangle inequality for `l1`, for finite sums. -/
theorem l1_finset_sum_le {ι : Type*} (s : Finset ι) (y : ι → ℂ[X]) :
    l1 (∑ i ∈ s, y i) ≤ ∑ i ∈ s, l1 (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (l1_add_le _ _).trans (by linarith)

theorem l1_C_mul (a : ℂ) (p : ℂ[X]) : l1 (C a * p) = ‖a‖ * l1 p := by
  rw [← Polynomial.smul_eq_C_mul, l1_smul]

theorem l1_X_pow (k : ℕ) : l1 (X ^ k : ℂ[X]) = 1 := by
  rw [l1_eq_sum_range _ (k + 1) (by rw [natDegree_X_pow]; exact Nat.lt_succ_self k),
    Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Polynomial.coeff_X_pow, hj]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self k)) h

theorem l1_X_pow_mul (k : ℕ) (p : ℂ[X]) : l1 (X ^ k * p) = l1 p := by
  have hdeg : (X ^ k * p).natDegree < k + (p.natDegree + 1) := by
    have := (natDegree_mul_le (p := (X : ℂ[X]) ^ k) (q := p))
    rw [natDegree_X_pow] at this
    omega
  rw [l1_eq_sum_range _ _ hdeg, Finset.sum_range_add, l1_eq_sum_range p _ (Nat.lt_succ_self _)]
  have h1 : ∑ j ∈ Finset.range k, ‖(X ^ k * p).coeff j‖ = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by simpa using Finset.mem_range.1 hj), norm_zero]
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem l1_mul_le (p q : ℂ[X]) : l1 (p * q) ≤ l1 p * l1 q := by
  have e : p * q = ∑ i ∈ p.support, p.coeff i • (X ^ i * q) := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← Polynomial.smul_eq_C_mul]
  rw [e]
  refine (l1_finset_sum_le _ _).trans ?_
  rw [l1, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [l1_smul, l1_X_pow_mul]

theorem l1_C (a : ℂ) : l1 (C a) = ‖a‖ := by
  rw [l1_eq_sum_range _ 1 (by rw [natDegree_C]; exact Nat.one_pos)]
  simp

/-! ### Truncation -/

/-- The truncation $`\sum_{i<n} p_iX^i` of $`p` below degree $`n`. -/
@[blueprint]
def ptrunc (n : ℕ) (p : ℂ[X]) : ℂ[X] := ∑ i ∈ Finset.range n, monomial i (p.coeff i)

theorem coeff_ptrunc (n : ℕ) (p : ℂ[X]) (i : ℕ) :
    (ptrunc n p).coeff i = if i < n then p.coeff i else 0 := by
  rw [ptrunc, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq' (Finset.range n) i fun j => p.coeff j]
  simp only [Finset.mem_range]

theorem natDegree_ptrunc_lt (n : ℕ) (hn : 0 < n) (p : ℂ[X]) : (ptrunc n p).natDegree < n := by
  have h : (ptrunc n p).natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_ptrunc, ite_eq_right (by omega)]
  omega

theorem support_ptrunc_subset (n : ℕ) (p : ℂ[X]) : (ptrunc n p).support ⊆ p.support := by
  intro i hi
  rw [Polynomial.mem_support_iff, coeff_ptrunc] at hi
  rw [Polynomial.mem_support_iff]
  intro h
  rw [h, ite_self] at hi
  exact hi rfl

theorem l1_ptrunc_le (n : ℕ) (p : ℂ[X]) : l1 (ptrunc n p) ≤ l1 p := by
  rw [l1_eq_sum_of_support_subset _ (support_ptrunc_subset n p), l1]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coeff_ptrunc]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

theorem X_pow_dvd_ptrunc (n k : ℕ) (p : ℂ[X]) (h : X ^ k ∣ p) : X ^ k ∣ ptrunc n p := by
  rw [Polynomial.X_pow_dvd_iff] at h ⊢
  intro d hd
  rw [coeff_ptrunc, h d hd, ite_self]

theorem ptrunc_of_natDegree_lt (n : ℕ) (p : ℂ[X]) (h : p.natDegree < n) : ptrunc n p = p := by
  ext i
  rw [coeff_ptrunc]
  split_ifs with hi
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

section Op

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem aeval_eq_sum_range (A : E →L[ℂ] E) (p : ℂ[X]) (n : ℕ) (h : p.natDegree < n) :
    aeval A p = ∑ k ∈ Finset.range n, p.coeff k • A ^ k :=
  Polynomial.aeval_eq_sum_range' h A

/-- If `A ^ n = 0` then truncating below degree `n` does not change `p(A)`. -/
theorem aeval_ptrunc (A : E →L[ℂ] E) (n : ℕ) (hA : A ^ n = 0) (p : ℂ[X]) :
    aeval A (ptrunc n p) = aeval A p := by
  have h1 : aeval A (ptrunc n p) = ∑ k ∈ Finset.range n, p.coeff k • A ^ k := by
    rw [ptrunc, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.aeval_monomial, Algebra.smul_def]
  have h2 : aeval A p = ∑ k ∈ Finset.range (n + (p.natDegree + 1)), p.coeff k • A ^ k :=
    aeval_eq_sum_range A p _ (by omega)
  rw [h1, h2, Finset.sum_range_add, left_eq_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [pow_eq_zero_of_le (Nat.le_add_right n j) hA, smul_zero]

/-- If $`\|A^k\| \le B` for all $`k < n`, then $`\|p(A)\| \le \|p\|_1 B` for every polynomial $`p` of
degree less than $`n`. -/
@[blueprint]
theorem norm_aeval_le_of_pow_le (A : E →L[ℂ] E) (B : ℝ) (n : ℕ) (hB : ∀ k, k < n → ‖A ^ k‖ ≤ B)
    (p : ℂ[X]) (hp : p.natDegree < n) : ‖aeval A p‖ ≤ l1 p * B := by
  rw [aeval_eq_sum_range A p n hp, l1_eq_sum_range p n hp, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hB k (Finset.mem_range.1 hk)) (norm_nonneg _)

/-- If $`\|A\| \le 3` and $`\deg p \le D`, then $`\|p(A)\| \le 3^D\|p\|_1`. -/
@[blueprint]
theorem norm_aeval_le_three_pow (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 3) (p : ℂ[X]) {D : ℕ}
    (hp : p.natDegree ≤ D) : ‖aeval A p‖ ≤ l1 p * 3 ^ D := by
  refine norm_aeval_le_of_pow_le A (3 ^ D) (D + 1) (fun k hk => ?_) p (by omega)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [pow_zero]
    exact (show ‖(1 : E →L[ℂ] E)‖ ≤ 1 from ContinuousLinearMap.norm_id_le).trans
      (one_le_pow₀ (by norm_num))
  · exact (norm_pow_le' A hk0).trans ((pow_le_pow_left₀ (norm_nonneg A) hA k).trans
      (pow_le_pow_right₀ (by norm_num) (by omega)))

/-- The telescoping identity `(D + R)^k − D^k = Σ_{j<k} D^(k-1-j) R (D + R)^j` in an arbitrary
ring (no commutation assumed). -/
theorem add_pow_sub_pow_eq_sum {S : Type*} [Ring S] (D R : S) (k : ℕ) :
    (D + R) ^ k - D ^ k = ∑ j ∈ Finset.range k, D ^ (k - 1 - j) * R * (D + R) ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (D + R) ^ (k + 1) - D ^ (k + 1) = D * ((D + R) ^ k - D ^ k) + R * (D + R) ^ k := by
      rw [pow_succ' (D + R), pow_succ' D, add_mul, mul_sub]
      abel
    rw [e, ih, Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have h1 : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [h1, pow_succ' D, mul_assoc, mul_assoc, mul_assoc]
    · have h1 : k + 1 - 1 - k = 0 := by omega
      rw [h1, pow_zero, one_mul]

/-- First half of Lemma P: if the powers `(D + R)^j`, `j < k`, are bounded by `2B`, then
`‖(D + R)^k − D^k‖ ≤ 2 k B² ‖R‖ ≤ 2 n B² ‖R‖` (for `k ≤ n`). -/
private theorem norm_pow_add_sub_pow_le_aux (D R : E →L[ℂ] E) (n : ℕ) (B : ℝ) (hB0 : 0 ≤ B)
    (hD : ∀ i, i < n → ‖D ^ i‖ ≤ B) (k : ℕ) (hk : k ≤ n)
    (hDR : ∀ j, j < k → ‖(D + R) ^ j‖ ≤ 2 * B) :
    ‖(D + R) ^ k - D ^ k‖ ≤ 2 * n * B ^ 2 * ‖R‖ := by
  rw [add_pow_sub_pow_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range k, ‖D ^ (k - 1 - j) * R * (D + R) ^ j‖ ≤ 2 * B ^ 2 * ‖R‖ := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have h1 : ‖D ^ (k - 1 - j)‖ ≤ B := hD _ (by omega)
    have h2 : ‖(D + R) ^ j‖ ≤ 2 * B := hDR j hj'
    calc ‖D ^ (k - 1 - j) * R * (D + R) ^ j‖
        ≤ ‖D ^ (k - 1 - j) * R‖ * ‖(D + R) ^ j‖ := norm_mul_le _ _
      _ ≤ (‖D ^ (k - 1 - j)‖ * ‖R‖) * ‖(D + R) ^ j‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (B * ‖R‖) * (2 * B) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg hB0 (norm_nonneg _))
      _ = 2 * B ^ 2 * ‖R‖ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hc : 0 ≤ 2 * B ^ 2 * ‖R‖ := by positivity
  calc (k : ℝ) * (2 * B ^ 2 * ‖R‖) ≤ n * (2 * B ^ 2 * ‖R‖) := mul_le_mul_of_nonneg_right hkn hc
    _ = 2 * n * B ^ 2 * ‖R‖ := by ring

/-- Let $`B \ge 1`, $`\|D^i\| \le B` for $`i < n` and $`2nB\|R\| \le 1`. Then
$`\|(D+R)^k\| \le 2B` for all $`k < n`. The proof is by induction on $`k`, using the expansion
$`(D+R)^k - D^k = \sum_{j<k} D^{k-1-j} R (D+R)^j`. -/
@[blueprint]
theorem norm_add_pow_le_two_mul (D R : E →L[ℂ] E) (n : ℕ) (B : ℝ) (hB1 : 1 ≤ B)
    (hD : ∀ i, i < n → ‖D ^ i‖ ≤ B) (hR : 2 * n * B * ‖R‖ ≤ 1) (k : ℕ) (hk : k < n) :
    ‖(D + R) ^ k‖ ≤ 2 * B := by
  have hB0 : 0 ≤ B := by linarith
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h1 : ‖(D + R) ^ k - D ^ k‖ ≤ 2 * n * B ^ 2 * ‖R‖ :=
      norm_pow_add_sub_pow_le_aux D R n B hB0 hD k hk.le fun j hj => ih j hj (hj.trans hk)
    have h3 : 2 * n * B ^ 2 * ‖R‖ ≤ B :=
      calc 2 * n * B ^ 2 * ‖R‖ = B * (2 * n * B * ‖R‖) := by ring
        _ ≤ B * 1 := mul_le_mul_of_nonneg_left hR hB0
        _ = B := mul_one B
    have h4 : ‖(D + R) ^ k‖ ≤ ‖D ^ k‖ + ‖(D + R) ^ k - D ^ k‖ := by
      have := norm_add_le (D ^ k) ((D + R) ^ k - D ^ k)
      rwa [add_sub_cancel] at this
    linarith [hD k hk]

/-- Under the hypotheses of {name}`norm_add_pow_le_two_mul`,
$`\|(D+R)^k - D^k\| \le 2nB^2\|R\|` for all $`k < n`. -/
@[blueprint]
theorem norm_pow_add_sub_pow_le (D R : E →L[ℂ] E) (n : ℕ) (B : ℝ) (hB1 : 1 ≤ B)
    (hD : ∀ i, i < n → ‖D ^ i‖ ≤ B) (hR : 2 * n * B * ‖R‖ ≤ 1) (k : ℕ) (hk : k < n) :
    ‖(D + R) ^ k - D ^ k‖ ≤ 2 * n * B ^ 2 * ‖R‖ :=
  norm_pow_add_sub_pow_le_aux D R n B (by linarith) hD k hk.le
    fun j hj => norm_add_pow_le_two_mul D R n B hB1 hD hR j (hj.trans hk)

/-- *Perturbation lemma.* Let $`D, R` be bounded operators on a normed space, $`n \ge 1` and $`B \ge 1`,
with $`\|D^i\| \le B` for $`i < n` and $`2nB\|R\| \le 1`. Then for every polynomial $`p` of degree
less than $`n`,
$$`\|p(D+R) - p(D)\| \le 2nB^2\|R\|\,\|p\|_1.` -/
@[blueprint]
theorem norm_aeval_add_sub_le (D R : E →L[ℂ] E) (n : ℕ) (B : ℝ) (hB1 : 1 ≤ B)
    (hD : ∀ i, i < n → ‖D ^ i‖ ≤ B) (hR : 2 * n * B * ‖R‖ ≤ 1) (p : ℂ[X]) (hp : p.natDegree < n) :
    ‖aeval (D + R) p - aeval D p‖ ≤ 2 * n * B ^ 2 * ‖R‖ * l1 p := by
  rw [aeval_eq_sum_range (D + R) p n hp, aeval_eq_sum_range D p n hp, ← Finset.sum_sub_distrib,
    l1_eq_sum_range p n hp, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [← smul_sub, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_pow_add_sub_pow_le D R n B hB1 hD hR k (Finset.mem_range.1 hk)) (norm_nonneg _)

/-- A nilpotent operator $`A` has bounded powers: there is $`B \ge 2` with $`\|A^k\| \le B` for all
$`k`. -/
@[blueprint]
theorem exists_pow_bound (A : E →L[ℂ] E) (n : ℕ) (hA : A ^ n = 0) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ k, ‖A ^ k‖ ≤ B := by
  have hnn : 0 ≤ ∑ k ∈ Finset.range n, ‖A ^ k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨2 + ∑ k ∈ Finset.range n, ‖A ^ k‖, by linarith, fun k => ?_⟩
  rcases lt_or_ge k n with hk | hk
  · have := Finset.single_le_sum (f := fun k => ‖A ^ k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 hk)
    linarith
  · rw [pow_eq_zero_of_le hk hA, norm_zero]
    linarith

end Op

/-! ### Polynomial combinations of a sequence of vectors -/

section Psum

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The combination $`\sum_k N_k\,f(k)` of the values of $`f` with the coefficients of $`N`. -/
def psum (N : ℂ[X]) (f : ℕ → E) : E := ∑ k ∈ Finset.range (N.natDegree + 1), N.coeff k • f k

/-- `psum` may be computed over any range beyond the degree. -/
theorem psum_eq_sum_range (N : ℂ[X]) (f : ℕ → E) {m : ℕ} (hm : N.natDegree < m) :
    psum N f = ∑ k ∈ Finset.range m, N.coeff k • f k := by
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]

theorem psum_congr (N : ℂ[X]) {f g : ℕ → E} (h : ∀ k, k ≤ N.natDegree → f k = g k) :
    psum N f = psum N g :=
  Finset.sum_congr rfl fun k hk => by rw [h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

/-- Only the values at the non-zero coefficients matter. -/
theorem psum_congr' (N : ℂ[X]) {f g : ℕ → E}
    (h : ∀ k, k ≤ N.natDegree → N.coeff k ≠ 0 → f k = g k) : psum N f = psum N g := by
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases h0 : N.coeff k = 0
  · rw [h0, zero_smul, zero_smul]
  · rw [h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) h0]

theorem psum_zero (N : ℂ[X]) : psum N (fun _ => (0 : E)) = 0 := by
  simp [psum]

theorem psum_sub (N : ℂ[X]) (f g : ℕ → E) :
    psum N (fun k => f k - g k) = psum N f - psum N g := by
  simp only [psum, smul_sub, Finset.sum_sub_distrib]

theorem psum_smul (N : ℂ[X]) (a : ℂ) (f : ℕ → E) : psum N (fun k => a • f k) = a • psum N f := by
  simp only [psum, Finset.smul_sum, smul_comm a]

theorem map_psum {F : Type*} [AddCommGroup F] [Module ℂ F] {G : Type*} [FunLike G E F]
    [LinearMapClass G ℂ E F] (L : G) (N : ℂ[X]) (f : ℕ → E) :
    L (psum N f) = psum N (fun k => L (f k)) := by
  simp only [psum, map_sum, map_smul]

/-- `psum (c X) f = c • f 1`. -/
theorem psum_C_mul_X (c : ℂ) (f : ℕ → E) : psum (C c * X) f = c • f 1 := by
  have h : (C c * X).natDegree < 2 :=
    lt_of_le_of_lt (natDegree_C_mul_le c X) (by rw [natDegree_X]; omega)
  rw [psum_eq_sum_range _ f h, Finset.sum_range_succ, Finset.sum_range_one, coeff_C_mul_X,
    coeff_C_mul_X, ite_eq_right (by omega), ite_eq_left rfl, zero_smul, zero_add]

end Psum

section PsumNorm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem norm_psum_le (N : ℂ[X]) (f : ℕ → E) {B : ℝ}
    (hB : ∀ k, k ≤ N.natDegree → N.coeff k ≠ 0 → ‖f k‖ ≤ B) : ‖psum N f‖ ≤ l1 N * B := by
  rw [l1_eq_sum_range N (N.natDegree + 1) (Nat.lt_succ_self _), Finset.sum_mul, psum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_smul]
  by_cases h0 : N.coeff k = 0
  · rw [h0, norm_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hB k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) h0)
      (norm_nonneg _)

/-- `Σ_k N_k A^k x = N(A) x`. -/
theorem psum_pow_apply (A : E →L[ℂ] E) (N : ℂ[X]) (x : E) :
    psum N (fun k => (A ^ k) x) = aeval A N x := by
  rw [aeval_eq_sum_range A N _ (Nat.lt_succ_self _), _root_.sum_apply, psum]
  rfl

end PsumNorm

end Hyp
