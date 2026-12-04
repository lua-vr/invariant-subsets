/-
General tools for the concrete step constructions:
* operators on `EuclideanSpace ℂ ι` given by a table of values on the standard basis (`tab`) and
  norm bounds for them;
* a block-diagonal norm lemma;
* intertwining for polynomials;
* a variant of `IsBlock.reach`.
-/

import Hyp.Poly

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg IsBlock Alg2)

/-! ### Table operators -/

section Tab

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The operator $`\mathbb C^\iota \to F` with prescribed values $`f(p)` on the standard basis vectors:
$`x \mapsto \sum_p x_p f(p)`. The operators of the row systems are defined in this way. -/
@[blueprint]
def tab (f : ι → F) : EuclideanSpace ℂ ι →L[ℂ] F :=
  ∑ p : ι, (EuclideanSpace.proj p : EuclideanSpace ℂ ι →L[ℂ] ℂ).smulRight (f p)

set_option linter.unusedSectionVars false in
theorem tab_apply (f : ι → F) (x : EuclideanSpace ℂ ι) : tab f x = ∑ p, x p • f p := by
  simp [tab, _root_.sum_apply]

theorem tab_single (f : ι → F) (p : ι) : tab f (EuclideanSpace.single p (1 : ℂ)) = f p := by
  rw [tab_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

/-- Every vector is the combination of the standard basis vectors given by its coordinates:
`x = Σ_p x_p • e_p`. -/
theorem sum_coord_smul_single (x : EuclideanSpace ℂ ι) :
    ∑ p, x p • EuclideanSpace.single p (1 : ℂ) = x := by
  simpa using (EuclideanSpace.basisFun ι ℂ).sum_repr x

/-- Every operator is the table operator of its values on the standard basis. -/
theorem eq_tab (A : EuclideanSpace ℂ ι →L[ℂ] F) :
    A = tab fun p => A (EuclideanSpace.single p (1 : ℂ)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [tab_apply]
  conv_lhs => rw [← sum_coord_smul_single x]
  simp only [map_sum, map_smul]

/-- Two operators agreeing on the standard basis are equal. -/
theorem ext_single (A B : EuclideanSpace ℂ ι →L[ℂ] F)
    (h : ∀ p, A (EuclideanSpace.single p (1 : ℂ)) = B (EuclideanSpace.single p (1 : ℂ))) : A = B := by
  rw [eq_tab A, eq_tab B]
  congr 1
  funext p
  exact h p

/-- Crude bound: `‖tab f‖ ≤ Σ_p ‖f p‖`. -/
theorem norm_tab_le_sum (f : ι → F) : ‖tab f‖ ≤ ∑ p, ‖f p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun x => ?_
  rw [tab_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x p) (norm_nonneg _)

/-- Crude bound for an arbitrary operator: `‖A‖ ≤ Σ_p ‖A e_p‖`. -/
theorem norm_le_sum_single (A : EuclideanSpace ℂ ι →L[ℂ] F) :
    ‖A‖ ≤ ∑ p, ‖A (EuclideanSpace.single p (1 : ℂ))‖ := by
  have h := norm_tab_le_sum fun p => A (EuclideanSpace.single p (1 : ℂ))
  rwa [← eq_tab A] at h

end Tab

/-- Pythagoras for a finite pairwise orthogonal family: `‖Σ_p g p‖² = Σ_p ‖g p‖²`. -/
theorem norm_sq_sum_of_orth {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {ι : Type}
    (s : Finset ι) (g : ι → F) (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ⟪g p, g q⟫_ℂ = 0) :
    ‖∑ p ∈ s, g p‖ ^ 2 = ∑ p ∈ s, ‖g p‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h0 : ⟪g a, ∑ p ∈ s, g p⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun p hp =>
        h a (Finset.mem_insert_self a s) p (Finset.mem_insert_of_mem hp)
          (by rintro rfl; exact ha hp)
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (g a) (∑ p ∈ s, g p) h0
    rw [← ih fun p hp q hq => h p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq),
      sq, sq, sq]
    exact h1

section TabInner

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

/-- If the values $`f(p)` are pairwise orthogonal and of norm at most $`c`, then the operator with
these values on the standard basis has norm at most $`c`. -/
@[blueprint]
theorem norm_tab_le_of_orth (f : ι → F) (c : ℝ) (hc : 0 ≤ c) (h1 : ∀ p, ‖f p‖ ≤ c)
    (h2 : ∀ p q, p ≠ q → ⟪f p, f q⟫_ℂ = 0) : ‖tab f‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  rw [tab_apply]
  have hsq : ‖∑ p, x p • f p‖ ^ 2 = ∑ p, ‖x p • f p‖ ^ 2 :=
    norm_sq_sum_of_orth _ _ fun p _ q _ hpq => by
      rw [inner_smul_left, inner_smul_right, h2 p q hpq, mul_zero, mul_zero]
  have hle : ‖∑ p, x p • f p‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [hsq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [norm_smul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h1 p) 2) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).1 hle

/-- If $`g` has pairwise orthogonal values of norm at most $`c`, then
$`\|A\| \le c + \sum_p \|Ae_p - g(p)\|`: an operator is bounded by the norm of a "main part" with
orthogonal values plus the sizes of its deviations from it on the standard basis. -/
@[blueprint]
theorem norm_le_main_add_small (A : EuclideanSpace ℂ ι →L[ℂ] F) (g : ι → F) (c : ℝ) (hc : 0 ≤ c)
    (h1 : ∀ p, ‖g p‖ ≤ c) (h2 : ∀ p q, p ≠ q → ⟪g p, g q⟫_ℂ = 0) :
    ‖A‖ ≤ c + ∑ p, ‖A (EuclideanSpace.single p (1 : ℂ)) - g p‖ := by
  have hA : A = tab g + tab (fun p => A (EuclideanSpace.single p (1 : ℂ)) - g p) := by
    refine ext_single _ _ fun p => ?_
    rw [_root_.add_apply, tab_single, tab_single]
    abel
  calc ‖A‖ = ‖tab g + tab (fun p => A (EuclideanSpace.single p (1 : ℂ)) - g p)‖ :=
        congrArg norm hA
    _ ≤ ‖tab g‖ + ‖tab (fun p => A (EuclideanSpace.single p (1 : ℂ)) - g p)‖ := norm_add_le _ _
    _ ≤ c + ∑ p, ‖A (EuclideanSpace.single p (1 : ℂ)) - g p‖ :=
        add_le_add (norm_tab_le_of_orth g c hc h1 h2) (norm_tab_le_sum _)

end TabInner

/-! ### Block-diagonal operators -/

section Blocks

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Pythagoras for orthogonal isometric copies: if `ι j : K → E` (`j ∈ s`) are isometries with
pairwise orthogonal ranges and adjoints `π j`, and `z` is orthogonal to all the copies, then
`‖Σ_j ι j (a j) + z‖² = Σ_j ‖a j‖² + ‖z‖²`. -/
theorem norm_sq_blocks {J : Type} (s : Finset J) (ι : J → K →L[ℂ] E) (π : J → E →L[ℂ] K)
    (hadj : ∀ j ∈ s, ∀ (x : E) (v : K), ⟪ι j v, x⟫_ℂ = ⟪v, π j x⟫_ℂ)
    (hπι : ∀ j ∈ s, ∀ v : K, π j (ι j v) = v)
    (horth : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ v : K, π j (ι k v) = 0)
    (a : J → K) (z : E) (hz : ∀ j ∈ s, π j z = 0) :
    ‖∑ j ∈ s, ι j (a j) + z‖ ^ 2 = ∑ j ∈ s, ‖a j‖ ^ 2 + ‖z‖ ^ 2 := by
  have h0 : ⟪∑ j ∈ s, ι j (a j), z⟫_ℂ = 0 := by
    rw [sum_inner]
    exact Finset.sum_eq_zero fun j hj => by rw [hadj j hj, hz j hj, inner_zero_right]
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  have h2 : ‖∑ j ∈ s, ι j (a j)‖ ^ 2 = ∑ j ∈ s, ‖ι j (a j)‖ ^ 2 :=
    norm_sq_sum_of_orth s _ fun j hj k hk hjk => by
      rw [hadj j hj, horth j hj k hk hjk, inner_zero_right]
  have h3 : ∀ j ∈ s, ‖ι j (a j)‖ ^ 2 = ‖a j‖ ^ 2 := fun j hj => by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hadj j hj, hπι j hj, ← norm_sq_eq_re_inner]
  rw [sq, h1, ← sq, ← sq, h2, Finset.sum_congr rfl h3]

/-- In the situation of `norm_le_of_blocks`: the part `x_f = x − Σ_j ι j (π j x)` of `x` off the
copies is killed by every `π k`, so is `Af x_f`, and `A x = Σ_j ι j (Ac (π j x)) + Af x_f`. -/
theorem blocks_decomp {J : Type} (s : Finset J) (ι : J → K →L[ℂ] E) (π : J → E →L[ℂ] K)
    (hπι : ∀ j ∈ s, ∀ v : K, π j (ι j v) = v)
    (horth : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ v : K, π j (ι k v) = 0)
    (A : E →L[ℂ] E) (Ac : K →L[ℂ] K) (Af : E →L[ℂ] E)
    (h1 : ∀ j ∈ s, ∀ v : K, A (ι j v) = ι j (Ac v))
    (h2 : ∀ x : E, (∀ j ∈ s, π j x = 0) → A x = Af x ∧ ∀ j ∈ s, π j (Af x) = 0) (x : E) :
    (∀ k ∈ s, π k (x - ∑ j ∈ s, ι j (π j x)) = 0) ∧
      (∀ k ∈ s, π k (Af (x - ∑ j ∈ s, ι j (π j x))) = 0) ∧
      A x = ∑ j ∈ s, ι j (Ac (π j x)) + Af (x - ∑ j ∈ s, ι j (π j x)) := by
  have hxf : ∀ k ∈ s, π k (x - ∑ j ∈ s, ι j (π j x)) = 0 := by
    intro k hk
    rw [map_sub, map_sum, Finset.sum_eq_single k, hπι k hk, sub_self]
    · intro j hj hjk
      exact horth k hk j hj (Ne.symm hjk) _
    · intro hk'
      exact absurd hk hk'
  refine ⟨hxf, (h2 _ hxf).2, ?_⟩
  have hx : A x = A (∑ j ∈ s, ι j (π j x)) + A (x - ∑ j ∈ s, ι j (π j x)) := by
    rw [← map_add, add_sub_cancel]
  rw [hx, (h2 _ hxf).1, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun j hj => h1 j hj _

/-- Let $`\iota_j \colon K \to E` ($`j \in s`) be isometries with pairwise orthogonal ranges. If $`A`
acts on each copy $`\iota_j K` as $`A_c`, and on the orthogonal complement of the copies as an
operator $`A_f` leaving that complement invariant, then $`\|A\| \le \max(\|A_c\|, \|A_f\|)`. -/
@[blueprint]
theorem norm_le_of_blocks {J : Type} (s : Finset J) (ι : J → K →L[ℂ] E) (π : J → E →L[ℂ] K)
    (hadj : ∀ j ∈ s, ∀ (x : E) (v : K), ⟪ι j v, x⟫_ℂ = ⟪v, π j x⟫_ℂ)
    (hπι : ∀ j ∈ s, ∀ v : K, π j (ι j v) = v)
    (horth : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ v : K, π j (ι k v) = 0)
    (A : E →L[ℂ] E) (Ac : K →L[ℂ] K) (Af : E →L[ℂ] E) (c : ℝ)
    (h1 : ∀ j ∈ s, ∀ v : K, A (ι j v) = ι j (Ac v))
    (h2 : ∀ x : E, (∀ j ∈ s, π j x = 0) → A x = Af x ∧ ∀ j ∈ s, π j (Af x) = 0)
    (hc1 : ‖Ac‖ ≤ c) (hc2 : ‖Af‖ ≤ c) : ‖A‖ ≤ c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans hc2
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  obtain ⟨hxf, hAf, hAx⟩ := blocks_decomp s ι π hπι horth A Ac Af h1 h2 x
  have hx : x = ∑ j ∈ s, ι j (π j x) + (x - ∑ j ∈ s, ι j (π j x)) := by
    rw [add_sub_cancel]
  have e1 := norm_sq_blocks s ι π hadj hπι horth (fun j => π j x) _ hxf
  rw [← hx] at e1
  have e2 := norm_sq_blocks s ι π hadj hπι horth (fun j => Ac (π j x)) _ hAf
  rw [← hAx] at e2
  have hle : ‖A x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [e2, mul_pow, e1, mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((Ac.le_opNorm _).trans (mul_le_mul_of_nonneg_right hc1 (norm_nonneg _))) 2
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((Af.le_opNorm _).trans (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).1 hle

/-- In the situation of `norm_le_of_blocks`: off the copies, `A` is bounded by `‖Af‖`. -/
theorem norm_sub_blocks_le {J : Type} (s : Finset J) (ι : J → K →L[ℂ] E) (π : J → E →L[ℂ] K)
    (hadj : ∀ j ∈ s, ∀ (x : E) (v : K), ⟪ι j v, x⟫_ℂ = ⟪v, π j x⟫_ℂ)
    (hπι : ∀ j ∈ s, ∀ v : K, π j (ι j v) = v)
    (horth : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ v : K, π j (ι k v) = 0)
    (A : E →L[ℂ] E) (Ac : K →L[ℂ] K) (Af : E →L[ℂ] E)
    (h1 : ∀ j ∈ s, ∀ v : K, A (ι j v) = ι j (Ac v))
    (h2 : ∀ x : E, (∀ j ∈ s, π j x = 0) → A x = Af x ∧ ∀ j ∈ s, π j (Af x) = 0) (x : E) :
    ‖A x - ∑ j ∈ s, ι j (Ac (π j x))‖ ≤ ‖Af‖ * ‖x‖ := by
  obtain ⟨hxf, -, hAx⟩ := blocks_decomp s ι π hπι horth A Ac Af h1 h2 x
  have hx : x = ∑ j ∈ s, ι j (π j x) + (x - ∑ j ∈ s, ι j (π j x)) := by
    rw [add_sub_cancel]
  have e1 := norm_sq_blocks s ι π hadj hπι horth (fun j => π j x) _ hxf
  rw [← hx] at e1
  have hxf_le : ‖x - ∑ j ∈ s, ι j (π j x)‖ ≤ ‖x‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [e1]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [hAx, add_sub_cancel_left]
  exact (Af.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxf_le (norm_nonneg _))

end Blocks

/-! ### Polynomials and intertwining -/

section Intertwine

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem pow_intertwine (A : E →L[ℂ] E) (B : F →L[ℂ] F) (W : F →L[ℂ] E)
    (h : ∀ v, A (W v) = W (B v)) (k : ℕ) (v : F) : (A ^ k) (W v) = W ((B ^ k) v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

theorem aeval_intertwine (A : E →L[ℂ] E) (B : F →L[ℂ] F) (W : F →L[ℂ] E)
    (h : ∀ v, A (W v) = W (B v)) (p : ℂ[X]) (v : F) : aeval A p (W v) = W (aeval B p v) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp only [_root_.sum_apply, _root_.smul_apply, map_sum, map_smul, pow_intertwine A B W h]

/-- If `A` and `A'` agree on a submodule `M` invariant under `A'`, then so do their polynomials. -/
theorem aeval_eq_on (A A' : E →L[ℂ] E) (M : Submodule ℂ E)
    (h : ∀ x ∈ M, A x = A' x ∧ A' x ∈ M) (p : ℂ[X]) :
    ∀ x ∈ M, aeval A p x = aeval A' p x ∧ aeval A' p x ∈ M := by
  have hpow : ∀ k : ℕ, ∀ x ∈ M, (A ^ k) x = (A' ^ k) x ∧ (A' ^ k) x ∈ M := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simpa using hx
    | succ k ih =>
      intro x hx
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, (h x hx).1]
      exact ih _ (h x hx).2
  intro x hx
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp only [_root_.sum_apply, _root_.smul_apply]
  exact ⟨Finset.sum_congr rfl fun k _ => by rw [(hpow k x hx).1],
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hpow k x hx).2⟩

end Intertwine

/-! ### A variant of `IsBlock.reach` -/

private theorem aeval_mul_apply {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (T : K →L[ℂ] K) (f g : ℂ[X]) (x : K) : aeval T (f * g) x = aeval T f (aeval T g x) := by
  rw [map_mul]; rfl

private theorem aeval_X_pow_mul_apply {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (T : K →L[ℂ] K) (k : ℕ) (g : ℂ[X]) (x : K) :
    aeval T (X ^ k * g) x = (T ^ k) (aeval T g x) := by
  rw [aeval_mul_apply, map_pow, aeval_X]

/-- Let $`(K, T)` be a block. If $`\xi \notin \operatorname{ran} T^k` and
$`v \in \operatorname{ran} T^{k+1}`, then $`v = A\xi` for some $`A \in T^2\mathbb C[T]`. Writing
$`\xi = T^j f(T) x_0` with $`j < k` and $`f(0) \ne 0`, and $`v = T^{k+1} g(T) x_0`, where $`x_0` is
the cyclic vector, one can take $`A = T^{k+1-j} g(T) f(T)^{-1}`; the inverse $`f(T)^{-1}` is a
polynomial in the nilpotent operator $`T`. -/
@[blueprint (uses := ["IspMinimal.IsBlock", "IspMinimal.Alg2"])]
theorem IsBlock.reach' {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] {T : K →L[ℂ] K} {Q : ℕ}
    (h : IsBlock T Q) (k : ℕ) (ξ v : K) (hξ : ∀ w : K, (T ^ k) w ≠ ξ)
    (hv : ∃ y : K, (T ^ (k + 1)) y = v) : ∃ A ∈ Alg2 T, A ξ = v := by
  obtain ⟨x0, hc, ha⟩ := h
  obtain ⟨f, rfl⟩ := hc ξ
  obtain ⟨y, rfl⟩ := hv
  obtain ⟨p, rfl⟩ := hc y
  have hf : f ≠ 0 := by
    rintro rfl
    exact hξ 0 (by simp)
  obtain ⟨l, g, hg, rfl⟩ := WfDvdMonoid.max_power_factor hf (irreducible_X (R := ℂ))
  have hl : l < k := by
    by_contra hlk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlk)
    apply hξ (aeval T (X ^ m * g) x0)
    rw [← aeval_X_pow_mul_apply, pow_add, mul_assoc]
  obtain ⟨m, rfl⟩ : ∃ m, k = l + 1 + m := ⟨k - (l + 1), by omega⟩
  have hcop : IsCoprime ((X : ℂ[X]) ^ Q) g :=
    ((irreducible_X (R := ℂ)).coprime_iff_not_dvd.2 hg).pow_left
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨aeval T (X ^ 2 * (X ^ m * p * b)), ⟨_, rfl⟩, ?_⟩
  rw [← aeval_X_pow_mul_apply, ← aeval_mul_apply, ← sub_eq_zero, ← _root_.sub_apply, ← map_sub, ha]
  refine ⟨-(a * (X ^ (l + 1 + m + 1) * p)), ?_⟩
  linear_combination (X ^ (l + 1 + m + 1) * p) * hab

end Hyp
