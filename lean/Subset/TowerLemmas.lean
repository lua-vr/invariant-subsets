/-
Consequences of (T1) and (T2) in a tower (`subset.tex`, Lemma "Properties of the steps"):

* `Tower.rl_spill`, `Tower.rl_spill_adj` : (4.2) `eq:rl-spill`;
* `Tower.rl_norm`                        : (4.3) `eq:rl-norm`;
* `Tower.norm_T_le`                      : `‖T_n‖ ≤ 1 + τ₀ + Σ_{j ≤ n} η_j`.

They are derived from the fields of `Subset.Tower` as in the paper's proof: `p(D_n) V_n = V_n p(T_n)`,
`p(D_n)† V_n = V_n p(T_n)†`, and `‖p(D_n)‖` is the maximum of `‖p(T_n)‖` and of the norms of `p` at the
truncated shifts, which are at most `Σ_k |p_k| ρ_n^k ≤ (1 + τ_n) |p|₁`.

Generic tools: `aeval_comp_of_comp` (intertwining passes to polynomials), `aeval_adjoint`
(`p(A)† = p̄(A†)`), `IsTruncShifts.norm_aeval_le` (polynomials of an orthogonal sum of truncated shifts),
`bound_peel` (splitting off a reducing copy).
-/

import Subset.Tower
import Hyp.Poly

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

/-! ### Generic tools -/

section Algebra

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

theorem pow_comp_of_comp (A : F →L[ℂ] F) (B : E →L[ℂ] E) (Y : E →L[ℂ] F)
    (h : A ∘L Y = Y ∘L B) (k : ℕ) : (A ^ k) ∘L Y = Y ∘L (B ^ k) := by
  induction k with
  | zero => ext; simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc, h, ← ContinuousLinearMap.comp_assoc, ih,
      ContinuousLinearMap.comp_assoc]

/-- If `A Y = Y B`, then `p(A) Y = Y p(B)` for every polynomial `p`. -/
theorem aeval_comp_of_comp (A : F →L[ℂ] F) (B : E →L[ℂ] E) (Y : E →L[ℂ] F)
    (h : A ∘L Y = Y ∘L B) (p : ℂ[X]) : aeval A p ∘L Y = Y ∘L aeval B p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, pow_comp_of_comp A B Y h]

theorem l1_map_conj (p : ℂ[X]) : l1 (p.map (starRingEnd ℂ)) = l1 p := by
  have hs : (p.map (starRingEnd ℂ)).support = p.support := by
    ext k
    simp [Polynomial.mem_support_iff, Polynomial.coeff_map]
  rw [l1, l1, hs]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_map, RCLike.norm_conj]

theorem natDegree_map_conj (p : ℂ[X]) : (p.map (starRingEnd ℂ)).natDegree = p.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective p

end Algebra

section Hilbert

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `p(A)† = p̄(A†)`, where `p̄` has the conjugate coefficients. -/
theorem aeval_adjoint (A : E →L[ℂ] E) (p : ℂ[X]) :
    aeval (adjoint A) (p.map (starRingEnd ℂ)) = adjoint (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_smul,
      star_pow]
    rfl

/-- If `A† Y = Y B†`, then `p(A)† Y = Y p(B)†`. -/
theorem adjoint_aeval_comp_of_comp (A : E →L[ℂ] E) (B : K →L[ℂ] K) (Y : K →L[ℂ] E)
    (h : adjoint A ∘L Y = Y ∘L adjoint B) (p : ℂ[X]) :
    adjoint (aeval A p) ∘L Y = Y ∘L adjoint (aeval B p) := by
  rw [← aeval_adjoint, ← aeval_adjoint]
  exact aeval_comp_of_comp _ _ _ h _

omit [CompleteSpace E] in
/-- Pythagoras for finitely many pairwise orthogonal vectors. -/
theorem norm_sq_sum_of_orthogonal {α : Type*} (s : Finset α) (u : α → E)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ⟪u a, u b⟫_ℂ = 0) :
    ‖∑ a ∈ s, u a‖ ^ 2 = ∑ a ∈ s, ‖u a‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h0 : ⟪u a, ∑ b ∈ s, u b⟫_ℂ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      exact h a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun hab => ha (hab ▸ hb))
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
    rw [pow_two, h1, ← pow_two, ← pow_two,
      ih fun b hb c hc => h b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc)]

end Hilbert

/-! ### `ρ = (1 + τ)^{1/d}` -/

theorem one_le_rho {τ : ℝ} (hτ : 0 ≤ τ) (d : ℕ) : 1 ≤ rho τ d :=
  Real.one_le_rpow (by linarith) (by positivity)

theorem rho_pow_le {τ : ℝ} (hτ : 0 ≤ τ) {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) :
    rho τ d ^ k ≤ 1 + τ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [rho, ← Real.rpow_mul_natCast (by linarith)]
  have h1 : (1 : ℝ) / d * k ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hd']
    exact_mod_cast hk
  calc (1 + τ) ^ ((1 : ℝ) / d * k) ≤ (1 + τ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) h1
    _ = 1 + τ := Real.rpow_one _

/-! ### Orthogonal sums of truncated shifts -/

section Shifts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- One application of an orthogonal sum of truncated shifts of weights at most `ρ` multiplies norms
by at most `ρ`, and preserves the subspace on which the shifts act. -/
theorem IsTruncShifts.apply_mem_and_norm_le {A : E →L[ℂ] E} {M : Submodule ℂ E} {ι : Type}
    {len : ι → ℕ} {w : ι → ℝ} (h : IsTruncShifts A M len w) {ρ : ℝ} (hρ : ∀ i, |w i| ≤ ρ)
    (z : E) (hz : z ∈ Mᗮ) : A z ∈ Mᗮ ∧ ‖A z‖ ≤ ρ * ‖z‖ := by
  classical
  obtain ⟨f, hf, hspan, hA⟩ := h
  have : Finite (Σ i : ι, Fin (len i)) := hf.linearIndependent.finite
  cases nonempty_fintype (Σ i : ι, Fin (len i))
  rw [← hspan] at hz ⊢
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hz
  have hmem : ∀ a, A (f a) ∈ Submodule.span ℂ (Set.range f) := by
    rintro ⟨i, j⟩
    rw [hA]
    split_ifs with hj
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · exact Submodule.zero_mem _
  have hnorm : ∀ a, ‖A (f a)‖ ≤ ρ := by
    rintro ⟨i, j⟩
    rw [hA]
    split_ifs with hj
    · rw [norm_smul, hf.1, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hρ i
    · rw [norm_zero]; exact (abs_nonneg _).trans (hρ i)
  have horth : ∀ a b, a ≠ b → ⟪A (f a), A (f b)⟫_ℂ = 0 := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hab
    rw [hA, hA]
    split_ifs with hj hj'
    · rw [inner_smul_left, inner_smul_right, hf.2, mul_zero, mul_zero]
      intro heq
      apply hab
      have h1 : i = i' := congrArg Sigma.fst heq
      subst h1
      have h2 := eq_of_heq (Sigma.mk.inj heq).2
      have h3 : (j : ℕ) + 1 = (j' : ℕ) + 1 := congrArg Fin.val h2
      have h4 : j = j' := Fin.ext (by omega)
      rw [h4]
    · rw [inner_zero_right]
    · rw [inner_zero_left]
    · rw [inner_zero_left]
  have hρ0 : ∀ a : (Σ i : ι, Fin (len i)), 0 ≤ ρ := fun a => (abs_nonneg _).trans (hρ a.1)
  refine ⟨?_, ?_⟩
  · rw [map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hmem a)
  · have h1 : ‖A (∑ a, c a • f a)‖ ^ 2 = ∑ a, ‖c a • A (f a)‖ ^ 2 := by
      rw [map_sum]
      simp only [map_smul]
      refine norm_sq_sum_of_orthogonal _ _ fun a _ b _ hab => ?_
      rw [inner_smul_left, inner_smul_right, horth a b hab, mul_zero, mul_zero]
    have h2 : ‖∑ a, c a • f a‖ ^ 2 = ∑ a, ‖c a • f a‖ ^ 2 := by
      refine norm_sq_sum_of_orthogonal _ _ fun a _ b _ hab => ?_
      rw [inner_smul_left, inner_smul_right, hf.2 hab, mul_zero, mul_zero]
    have h3 : ‖A (∑ a, c a • f a)‖ ^ 2 ≤ (ρ * ‖∑ a, c a • f a‖) ^ 2 := by
      rw [mul_pow, h1, h2, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_smul, norm_smul, hf.1, mul_one, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hnorm a) 2) (sq_nonneg _)
    by_cases hne : Nonempty (Σ i : ι, Fin (len i))
    · obtain ⟨a⟩ := hne
      exact (abs_le_of_sq_le_sq' h3 (mul_nonneg (hρ0 a) (norm_nonneg _))).2
    · have := not_nonempty_iff.1 hne
      simp

theorem IsTruncShifts.pow_apply_mem_and_norm_le {A : E →L[ℂ] E} {M : Submodule ℂ E} {ι : Type}
    {len : ι → ℕ} {w : ι → ℝ} (h : IsTruncShifts A M len w) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i, |w i| ≤ ρ) (z : E) (hz : z ∈ Mᗮ) (k : ℕ) :
    (A ^ k) z ∈ Mᗮ ∧ ‖(A ^ k) z‖ ≤ ρ ^ k * ‖z‖ := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    obtain ⟨h1, h2⟩ := h.apply_mem_and_norm_le hρ _ ih.1
    refine ⟨h1, h2.trans ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 hρ0

/-- On the orthogonal sum of truncated shifts of weights `1` or `ρ = (1 + τ)^{1/d}`, a polynomial `p`
of degree at most `d` has norm at most `Σ_k |p_k| ρ^k ≤ (1 + τ) |p|₁`. -/
theorem IsTruncShifts.norm_aeval_apply_le {A : E →L[ℂ] E} {M : Submodule ℂ E} {ι : Type}
    {len : ι → ℕ} {w : ι → ℝ} (h : IsTruncShifts A M len w) {τ : ℝ} (hτ : 0 ≤ τ) {d : ℕ}
    (hd : 0 < d) (hw : ∀ i, w i = 1 ∨ w i = rho τ d) (p : ℂ[X]) (hp : p.natDegree ≤ d)
    (z : E) (hz : z ∈ Mᗮ) : ‖aeval A p z‖ ≤ (1 + τ) * l1 p * ‖z‖ := by
  have h1 := one_le_rho hτ d
  have hρ : ∀ i, |w i| ≤ rho τ d := by
    intro i
    rcases hw i with hi | hi <;> rw [hi]
    · rw [abs_one]; exact h1
    · rw [abs_of_nonneg (by linarith)]
  rw [Hyp.aeval_eq_sum_range A p (d + 1) (by omega), Hyp.l1_eq_sum_range p (d + 1) (by omega),
    sum_apply, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [smul_apply, norm_smul]
  have h2 := (h.pow_apply_mem_and_norm_le (by linarith) hρ z hz k).2
  have h3 := rho_pow_le hτ hd (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  calc ‖p.coeff k‖ * ‖(A ^ k) z‖ ≤ ‖p.coeff k‖ * ((1 + τ) * ‖z‖) :=
        mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) (norm_nonneg _)
    _ = (1 + τ) * ‖p.coeff k‖ * ‖z‖ := by ring

end Shifts

/-! ### Splitting off a reducing copy -/

section Peel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Let `V : K → E` be an isometry whose range reduces `D`, with `D V = V T`, and orthogonal to the
subspace `M'`. If `‖p(D) z‖ ≤ C ‖z‖` on `(M' ⊕ V K)ᗮ`, then `‖p(D) z‖ ≤ max{C, ‖p(T)‖} ‖z‖` on `M'ᗮ`. -/
theorem bound_peel (D : E →L[ℂ] E) (T : K →L[ℂ] K) (V : K →ₗᵢ[ℂ] E)
    (hDV : D ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L T)
    (hDadjV : adjoint D ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L adjoint T)
    (p : ℂ[X]) (M' : Submodule ℂ E) (horth : ∀ v : K, ∀ m ∈ M', ⟪V v, m⟫_ℂ = 0) (C : ℝ)
    (hB : ∀ z ∈ (M' ⊔ LinearMap.range V.toLinearMap)ᗮ, ‖aeval D p z‖ ≤ C * ‖z‖) :
    ∀ z ∈ M'ᗮ, ‖aeval D p z‖ ≤ max C ‖aeval T p‖ * ‖z‖ := by
  intro z hz
  have hI := aeval_comp_of_comp _ _ _ hDV p
  have hIadj := adjoint_aeval_comp_of_comp _ _ _ hDadjV p
  set u := adjoint V.toContinuousLinearMap z with hu
  set z' := z - V u with hz'
  have hVz' : ∀ v : K, ⟪V v, z'⟫_ℂ = 0 := by
    intro v
    rw [hz', inner_sub_right, V.inner_map_map, hu, ContinuousLinearMap.adjoint_inner_right]
    exact sub_self _
  have hz'mem : z' ∈ (M' ⊔ LinearMap.range V.toLinearMap)ᗮ := by
    rw [← Submodule.inf_orthogonal]
    refine Submodule.mem_inf.2 ⟨Submodule.sub_mem _ hz ?_, ?_⟩
    · refine (Submodule.mem_orthogonal _ _).2 fun m hm => ?_
      rw [← inner_conj_symm, horth u m hm, map_zero]
    · refine (Submodule.mem_orthogonal _ _).2 ?_
      rintro _ ⟨v, rfl⟩
      exact hVz' v
  have e1 : aeval D p z = V (aeval T p u) + aeval D p z' := by
    have := DFunLike.congr_fun hI u
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at this
    rw [← this, ← map_add, hz', add_sub_cancel]
  have o1 : ⟪V (aeval T p u), aeval D p z'⟫_ℂ = 0 := by
    have := DFunLike.congr_fun hIadj (aeval T p u)
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at this
    rw [← ContinuousLinearMap.adjoint_inner_left, this]
    exact hVz' _
  have n1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ o1
  rw [← e1, LinearIsometry.norm_map] at n1
  have e2 : z = V u + z' := by rw [hz', add_sub_cancel]
  have n2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hVz' u)
  rw [← e2, LinearIsometry.norm_map] at n2
  have b1 : ‖aeval T p u‖ ≤ max C ‖aeval T p‖ * ‖u‖ :=
    ((aeval T p).le_opNorm u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hm0 : 0 ≤ max C ‖aeval T p‖ := (norm_nonneg _).trans (le_max_right _ _)
  have b2 : ‖aeval D p z'‖ ≤ max C ‖aeval T p‖ * ‖z'‖ :=
    (hB z' hz'mem).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have b3 : ‖aeval D p z‖ ^ 2 ≤ (max C ‖aeval T p‖ * ‖z‖) ^ 2 := by
    have s1 := mul_self_le_mul_self (norm_nonneg _) b1
    have s2 := mul_self_le_mul_self (norm_nonneg _) b2
    have : (max C ‖aeval T p‖ * ‖z‖) ^ 2 =
        max C ‖aeval T p‖ * ‖u‖ * (max C ‖aeval T p‖ * ‖u‖) +
          max C ‖aeval T p‖ * ‖z'‖ * (max C ‖aeval T p‖ * ‖z'‖) := by
      rw [mul_pow, pow_two ‖z‖, n2]; ring
    rw [pow_two, n1, this]
    exact add_le_add s1 s2
  exact (abs_le_of_sq_le_sq' b3 (mul_nonneg hm0 (norm_nonneg _))).2

end Peel

/-! ### The consequences of (T1) and (T2) -/

namespace Tower

variable (𝔗 : Tower)

/-- `p(D_n) V_n = V_n p(T_n)`. -/
theorem aeval_D_V (n : ℕ) (p : ℂ[X]) :
    aeval (𝔗.D n) p ∘L (𝔗.V n).toContinuousLinearMap =
      (𝔗.V n).toContinuousLinearMap ∘L aeval (𝔗.T n) p :=
  aeval_comp_of_comp _ _ _ (𝔗.D_V n) p

/-- `p(D_n)† V_n = V_n p(T_n)†`. -/
theorem adjoint_aeval_D_V (n : ℕ) (p : ℂ[X]) :
    adjoint (aeval (𝔗.D n) p) ∘L (𝔗.V n).toContinuousLinearMap =
      (𝔗.V n).toContinuousLinearMap ∘L adjoint (aeval (𝔗.T n) p) :=
  adjoint_aeval_comp_of_comp _ _ _ (𝔗.Dadj_V n) p

/-- `‖p(D_n)‖ ≤ max{‖p(T_n)‖, (1 + τ_n)|p|₁}` for `deg p ≤ d_n`: by (T1), `‖p(D_n)‖` is the maximum of
`‖p(T_n)‖` and of the norms of `p` at the truncated shifts. -/
theorem norm_aeval_D_le (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ 𝔗.d n) :
    ‖aeval (𝔗.D n) p‖ ≤ max ‖aeval (𝔗.T n) p‖ ((1 + 𝔗.τ n) * l1 p) := by
  have hτ := (𝔗.τ_pos n).le
  have key : ∀ z ∈ (⊥ : Submodule ℂ (𝔗.K (n + 1)))ᗮ,
      ‖aeval (𝔗.D n) p z‖ ≤ max ‖aeval (𝔗.T n) p‖ ((1 + 𝔗.τ n) * l1 p) * ‖z‖ := by
    by_cases hn : n % 3 = 2
    · obtain ⟨ι, len, w, hw, hsh⟩ := 𝔗.shifts_conv n hn
      have hB := fun z hz => hsh.norm_aeval_apply_le hτ (𝔗.d_pos n) hw p hp z hz
      rw [← bot_sup_eq (a := LinearMap.range (𝔗.V n).toLinearMap)] at hB
      have := bound_peel _ _ _ (𝔗.D_V n) (𝔗.Dadj_V n) p ⊥
        (fun v m hm => by rw [(Submodule.mem_bot ℂ).1 hm, inner_zero_right]) _ hB
      intro z hz
      rw [max_comm]
      exact this z hz
    · obtain ⟨Vt, horth, hDVt, hDadjVt, ι, len, w, hw, hsh⟩ := 𝔗.shifts_sep n hn
      have hB := fun z hz => hsh.norm_aeval_apply_le hτ (𝔗.d_pos n) hw p hp z hz
      have h1 := bound_peel _ _ _ hDVt hDadjVt p (LinearMap.range (𝔗.V n).toLinearMap)
        (by
          rintro v _ ⟨u, rfl⟩
          rw [← inner_conj_symm]
          exact (congrArg (starRingEnd ℂ) (horth u v)).trans (map_zero _)) _ hB
      rw [← bot_sup_eq (a := LinearMap.range (𝔗.V n).toLinearMap)] at h1
      have := bound_peel _ _ _ (𝔗.D_V n) (𝔗.Dadj_V n) p ⊥
        (fun v m hm => by rw [(Submodule.mem_bot ℂ).1 hm, inner_zero_right]) _ h1
      intro z hz
      refine (this z hz).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [max_comm]
      exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_left _ _))
  refine ContinuousLinearMap.opNorm_le_bound _
    ((norm_nonneg _).trans (le_max_left _ _)) fun z => key z ?_
  rw [Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

/-- (4.2) `eq:rl-spill`, first part: `‖p(T_{n+1}) V_n − V_n p(T_n)‖ ≤ η_{n+1} |p|₁` for `deg p ≤ d_n`. -/
theorem rl_spill (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ 𝔗.d n) :
    ‖aeval (𝔗.T (n + 1)) p ∘L (𝔗.V n).toContinuousLinearMap
      - (𝔗.V n).toContinuousLinearMap ∘L aeval (𝔗.T n) p‖ ≤ 𝔗.η (n + 1) * l1 p := by
  rw [← 𝔗.aeval_D_V n p, ← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 := 𝔗.low_diff n p hp
  have h2 : ‖(𝔗.V n).toContinuousLinearMap‖ ≤ 1 := (𝔗.V n).norm_toContinuousLinearMap_le
  calc _ ≤ 𝔗.η (n + 1) * l1 p * 1 := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = _ := mul_one _

/-- (4.2) `eq:rl-spill`, second part: `‖p(T_{n+1})† V_n − V_n p(T_n)†‖ ≤ η_{n+1} |p|₁`. -/
theorem rl_spill_adj (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ 𝔗.d n) :
    ‖adjoint (aeval (𝔗.T (n + 1)) p) ∘L (𝔗.V n).toContinuousLinearMap
      - (𝔗.V n).toContinuousLinearMap ∘L adjoint (aeval (𝔗.T n) p)‖ ≤ 𝔗.η (n + 1) * l1 p := by
  rw [← 𝔗.adjoint_aeval_D_V n p, ← ContinuousLinearMap.sub_comp, ← map_sub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 := 𝔗.low_diff n p hp
  rw [← LinearIsometryEquiv.norm_map (adjoint : (𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1)) ≃ₗᵢ⋆[ℂ] _)] at h1
  have h2 : ‖(𝔗.V n).toContinuousLinearMap‖ ≤ 1 := (𝔗.V n).norm_toContinuousLinearMap_le
  calc _ ≤ 𝔗.η (n + 1) * l1 p * 1 := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = _ := mul_one _

/-- (4.3) `eq:rl-norm`: `‖p(T_{n+1})‖ ≤ max{‖p(T_n)‖, (1 + τ_n)|p|₁} + η_{n+1}|p|₁` for `deg p ≤ d_n`. -/
theorem rl_norm (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ 𝔗.d n) :
    ‖aeval (𝔗.T (n + 1)) p‖ ≤
      max ‖aeval (𝔗.T n) p‖ ((1 + 𝔗.τ n) * l1 p) + 𝔗.η (n + 1) * l1 p := by
  have h1 := 𝔗.low_diff n p hp
  have h2 := 𝔗.norm_aeval_D_le n p hp
  have h3 := norm_le_norm_add_norm_sub' (aeval (𝔗.T (n + 1)) p) (aeval (𝔗.D n) p)
  linarith

theorem ηSum_nonneg (n : ℕ) : 0 ≤ 𝔗.ηSum n :=
  Finset.sum_nonneg fun j _ => (𝔗.η_pos j).le

theorem τ_le_τ_zero (n : ℕ) : 𝔗.τ n ≤ 𝔗.τ 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (𝔗.τ_anti n).trans ih

theorem τ_antitone {n m : ℕ} (h : n ≤ m) : 𝔗.τ m ≤ 𝔗.τ n :=
  antitone_nat_of_succ_le 𝔗.τ_anti h

/-- `‖T_n‖ ≤ 1 + τ₀ + Σ_{j ≤ n} η_j` (the sum over `1 ≤ j ≤ n`): (4.3) for `p(z) = z`, by induction. -/
theorem norm_T_le (n : ℕ) : ‖𝔗.T n‖ ≤ 1 + 𝔗.τ 0 + 𝔗.ηSum n := by
  induction n with
  | zero =>
    rw [𝔗.T_zero, norm_zero]
    have := 𝔗.τ_pos 0
    have := 𝔗.ηSum_nonneg 0
    linarith
  | succ n ih =>
    have h := 𝔗.rl_norm n X (by rw [natDegree_X]; exact 𝔗.d_pos n)
    have hl : l1 (X : ℂ[X]) = 1 := by simpa using Hyp.l1_X_pow 1
    rw [aeval_X, aeval_X, hl, mul_one, mul_one] at h
    have h1 : max ‖𝔗.T n‖ (1 + 𝔗.τ n) ≤ 1 + 𝔗.τ 0 + 𝔗.ηSum n :=
      max_le ih (by have := 𝔗.τ_le_τ_zero n; have := 𝔗.ηSum_nonneg n; linarith)
    have h2 : 𝔗.ηSum (n + 1) = 𝔗.ηSum n + 𝔗.η (n + 1) := Finset.sum_range_succ _ _
    linarith

end Tower

end Subset
