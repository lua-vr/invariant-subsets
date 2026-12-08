/-
The trace-norm fact used in §7.a of `subset.tex` (proof of Proposition 7.1(a), `prop:trace-calkin`):
for a norm-convergent series `K = Σ_n ι_{n+1} C_n ι_{n+1}†`, `‖K‖₁ ≤ Σ_n ‖C_n‖₁`, where `‖K‖₁` is the sum
of the singular (approximation) numbers of `K` and `‖C_n‖₁` is the nuclear norm `traceNorm`.

Route (no general singular value decomposition on `H`):
* `sNum_succ_le_add`       : `s_j` is 1-Lipschitz for the operator norm;
* `exists_basis_orth`      : for `B : E → H`, `E` finite-dimensional, an orthonormal basis `(b_k)` of `E`
  (eigenvectors of `B†B`, eigenvalues in decreasing order) with `B b_k` pairwise orthogonal and
  `‖B b_k‖` decreasing;
* `sum_sNum_le_of_rankOne` : for a finite sum `K = Σ_i ⟨·, y_i⟩ u_i` on `H`,
  `Σ_{j ≤ N} s_j(K) ≤ Σ_i ‖u_i‖ ‖y_i‖` (Schmidt truncations and Bessel's inequality);
* `Tower.traceNormInf_le_tsum'` : the statement.
-/

import Subset.Calkin

open Module Filter Topology
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (adj inner_adj)

section SNum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem sNum_nonneg (j : ℕ) (K : H →L[ℂ] H) : 0 ≤ sNum j K := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨F, -, rfl⟩
  exact norm_nonneg _

theorem sNum_le_norm_sub (j : ℕ) (K F : H →L[ℂ] H) (hF : (F : H →ₗ[ℂ] H).rank < (j : Cardinal)) :
    sNum j K ≤ ‖K - F‖ :=
  csInf_le ⟨0, by rintro r ⟨F, -, rfl⟩; exact norm_nonneg _⟩ ⟨F, hF, rfl⟩

/-- The singular numbers are 1-Lipschitz for the operator norm. -/
theorem sNum_succ_le_add (j : ℕ) (A B : H →L[ℂ] H) : sNum (j + 1) A ≤ sNum (j + 1) B + ‖A - B‖ := by
  rw [← sub_le_iff_le_add]
  refine le_csInf ⟨_, 0, ?_, rfl⟩ ?_
  · have : ((0 : H →L[ℂ] H) : H →ₗ[ℂ] H) = 0 := rfl
    rw [this, LinearMap.rank_zero]
    exact_mod_cast Nat.succ_pos j
  · rintro r ⟨F, hF, rfl⟩
    have h1 := sNum_le_norm_sub (j + 1) A F hF
    have h2 : ‖A - F‖ ≤ ‖A - B‖ + ‖B - F‖ := by
      rw [show A - F = (A - B) + (B - F) by abel]; exact norm_add_le _ _
    linarith

/-- Lower semicontinuity of the partial sums of the singular numbers. -/
theorem sum_sNum_le_of_tendsto {K : H →L[ℂ] H} {Kn : ℕ → H →L[ℂ] H}
    (h : Tendsto Kn atTop (𝓝 K)) (N : ℕ) (L : ℝ)
    (hL : ∀ M, ∑ j ∈ Finset.range N, sNum (j + 1) (Kn M) ≤ L) :
    ∑ j ∈ Finset.range N, sNum (j + 1) K ≤ L := by
  have h0 : Tendsto (fun M => ‖K - Kn M‖) atTop (𝓝 0) := by
    have := tendsto_iff_norm_sub_tendsto_zero.1 h
    simpa only [norm_sub_rev] using this
  have h1 : Tendsto (fun M => L + N * ‖K - Kn M‖) atTop (𝓝 L) := by
    simpa using (h0.const_mul (N : ℝ)).const_add L
  refine ge_of_tendsto' h1 fun M => ?_
  calc ∑ j ∈ Finset.range N, sNum (j + 1) K
      ≤ ∑ j ∈ Finset.range N, (sNum (j + 1) (Kn M) + ‖K - Kn M‖) :=
        Finset.sum_le_sum fun j _ => sNum_succ_le_add j K (Kn M)
    _ = ∑ j ∈ Finset.range N, sNum (j + 1) (Kn M) + N * ‖K - Kn M‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ L + N * ‖K - Kn M‖ := by linarith [hL M]

theorem traceNormInf_le_of_sum_le {K : H →L[ℂ] H} {L : ℝ}
    (h : ∀ N, ∑ j ∈ Finset.range N, sNum (j + 1) K ≤ L) : traceNormInf K ≤ ENNReal.ofReal L := by
  rw [traceNormInf, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => sNum_nonneg _ _]
  exact ENNReal.ofReal_le_ofReal (h N)

end SNum

section Schmidt

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For an operator `B` from a finite-dimensional space, an orthonormal basis `(b_k)` with `B b_k`
pairwise orthogonal and `‖B b_k‖` decreasing (eigenvectors of `B†B`). -/
theorem exists_basis_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (B : E →L[ℂ] H) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E,
      (∀ k l, k ≠ l → ⟪B (b k), B (b l)⟫_ℂ = 0) ∧ Antitone fun k => ‖B (b k)‖ := by
  set A : E →ₗ[ℂ] E := ((adjoint B ∘L B : E →L[ℂ] E) : E →ₗ[ℂ] E) with hA
  have hAi : ∀ x y : E, ⟪A x, y⟫_ℂ = ⟪B x, B y⟫_ℂ := fun x y =>
    ContinuousLinearMap.adjoint_inner_left B y (B x)
  have hsym : A.IsSymmetric := fun x y => by
    rw [hAi, ← inner_conj_symm x (A y), hAi, inner_conj_symm]
  let b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E := hsym.eigenvectorBasis rfl
  have hev : ∀ k, A (b k) = (hsym.eigenvalues rfl k : ℂ) • b k := fun k =>
    hsym.apply_eigenvectorBasis rfl k
  have hinner : ∀ k l, ⟪B (b k), B (b l)⟫_ℂ = (hsym.eigenvalues rfl k : ℂ) * ⟪b k, b l⟫_ℂ := by
    intro k l
    rw [← hAi, hev, inner_smul_left, Complex.conj_ofReal]
  have hnorm : ∀ k, ‖B (b k)‖ ^ 2 = hsym.eigenvalues rfl k := by
    intro k
    have h1 := hinner k k
    have h2 : ⟪b k, b k⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]; simp
    rw [h2, mul_one] at h1
    have h3 := congrArg Complex.re h1
    rw [Complex.ofReal_re] at h3
    rw [← h3]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  refine ⟨b, fun k l hkl => ?_, fun k l hkl => ?_⟩
  · rw [hinner, b.orthonormal.2 hkl, mul_zero]
  · have := hsym.eigenvalues_antitone rfl hkl
    rw [← hnorm, ← hnorm] at this
    exact le_of_sq_le_sq this (norm_nonneg _)

/-- Schmidt truncation: if `K = Σ_k ⟨·, e_k⟩ g_k` with `(e_k)` orthonormal, `(g_k)` pairwise orthogonal
and `‖g_k‖` decreasing, then `s_{j+1}(K) ≤ ‖g_j‖` (and `s_{j+1}(K) = 0` for `j ≥ n`). -/
theorem sNum_succ_le_of_schmidt {n : ℕ} (K : H →L[ℂ] H) (e g : Fin n → H) (he : Orthonormal ℂ e)
    (hg : ∀ k l, k ≠ l → ⟪g k, g l⟫_ℂ = 0) (hanti : Antitone fun k => ‖g k‖)
    (hK : ∀ x, K x = ∑ k, ⟪e k, x⟫_ℂ • g k) (j : ℕ) :
    sNum (j + 1) K ≤ if h : j < n then ‖g ⟨j, h⟩‖ else 0 := by
  classical
  set a : ℝ := if h : j < n then ‖g ⟨j, h⟩‖ else 0 with ha
  have ha0 : 0 ≤ a := by rw [ha]; split_ifs <;> simp
  set S : Finset (Fin n) := Finset.univ.filter fun k => (k : ℕ) < j with hS
  set F : H →L[ℂ] H := ∑ k ∈ S, (innerSL ℂ (e k)).smulRight (g k) with hF
  have hFx : ∀ x, F x = ∑ k ∈ S, ⟪e k, x⟫_ℂ • g k := fun x => by
    rw [hF, ContinuousLinearMap.sum_apply]; rfl
  have hrank : (F : H →ₗ[ℂ] H).rank < ((j + 1 : ℕ) : Cardinal) := by
    have hsub : LinearMap.range (F : H →ₗ[ℂ] H) ≤ Submodule.span ℂ ((S.image g : Finset H) : Set H) := by
      rintro _ ⟨x, rfl⟩
      show F x ∈ _
      rw [hFx]
      exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem g hk)))
    have hcard : (S.image g).card ≤ j := by
      refine Finset.card_image_le.trans ?_
      have := Finset.card_le_card_of_injOn (s := S) (t := Finset.range j) (fun k => (k : ℕ))
        (fun k hk => by simpa [hS] using hk) (Fin.val_injective.injOn)
      simpa using this
    calc (F : H →ₗ[ℂ] H).rank ≤ Module.rank ℂ (Submodule.span ℂ ((S.image g : Finset H) : Set H)) :=
          Submodule.rank_mono hsub
      _ ≤ ((S.image g).card : Cardinal) := rank_span_finset_le _
      _ ≤ (j : Cardinal) := by exact_mod_cast hcard
      _ < ((j + 1 : ℕ) : Cardinal) := by exact_mod_cast Nat.lt_succ_self j
  refine (sNum_le_norm_sub (j + 1) K F hrank).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ ha0 fun x => ?_
  set R : Finset (Fin n) := Finset.univ.filter fun k => ¬ (k : ℕ) < j with hR
  have hdiff : (K - F) x = ∑ k ∈ R, ⟪e k, x⟫_ℂ • g k := by
    rw [ContinuousLinearMap.sub_apply, hK, hFx, sub_eq_iff_eq_add', hS, hR]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hgR : ∀ k ∈ R, ‖g k‖ ≤ a := by
    intro k hk
    have hjk : j ≤ (k : ℕ) := by simpa [hR] using hk
    have hjn : j < n := lt_of_le_of_lt hjk k.2
    rw [ha, dif_pos hjn]
    exact hanti (show (⟨j, hjn⟩ : Fin n) ≤ k from hjk)
  have hsq : ‖(K - F) x‖ ^ 2 = ∑ k ∈ R, ‖⟪e k, x⟫_ℂ‖ ^ 2 * ‖g k‖ ^ 2 := by
    have h1 : ⟪(K - F) x, (K - F) x⟫_ℂ = ∑ k ∈ R, ((‖⟪e k, x⟫_ℂ‖ ^ 2 * ‖g k‖ ^ 2 : ℝ) : ℂ) := by
      rw [hdiff, sum_inner]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, ← mul_assoc,
          RCLike.conj_mul]
        push_cast
        rfl
      · intro l _ hlk
        rw [inner_smul_left, inner_smul_right, hg k l (Ne.symm hlk), mul_zero, mul_zero]
      · intro h; exact absurd hk h
    have h3 := congrArg Complex.re h1
    rw [← Complex.ofReal_sum, Complex.ofReal_re] at h3
    rw [← h3]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have hle : ‖(K - F) x‖ ^ 2 ≤ (a * ‖x‖) ^ 2 := by
    rw [hsq]
    calc ∑ k ∈ R, ‖⟪e k, x⟫_ℂ‖ ^ 2 * ‖g k‖ ^ 2 ≤ ∑ k ∈ R, ‖⟪e k, x⟫_ℂ‖ ^ 2 * a ^ 2 :=
          Finset.sum_le_sum fun k hk => by
            have := hgR k hk
            gcongr
      _ = a ^ 2 * ∑ k ∈ R, ‖⟪e k, x⟫_ℂ‖ ^ 2 := by rw [Finset.mul_sum]; simp only [mul_comm]
      _ ≤ a ^ 2 * ‖x‖ ^ 2 := by
          have := he.sum_inner_products_le x (s := R)
          gcongr
      _ = (a * ‖x‖) ^ 2 := by ring
  exact le_of_sq_le_sq hle (mul_nonneg ha0 (norm_nonneg _))

/-- If `K = Σ_k ⟨·, e_k⟩ g_k` with `(e_k)` orthonormal and `(g_k)` pairwise orthogonal, and also
`K = Σ_i ⟨·, y_i⟩ u_i`, then `Σ_k ‖g_k‖ ≤ Σ_i ‖u_i‖ ‖y_i‖` (Bessel's inequality). -/
theorem sum_norm_le_of_rankOne {n : ℕ} {I : Type*} [Fintype I] (e g : Fin n → H)
    (he : Orthonormal ℂ e) (hg : ∀ k l, k ≠ l → ⟪g k, g l⟫_ℂ = 0) (u y : I → H)
    (hgK : ∀ k, g k = ∑ i, ⟪y i, e k⟫_ℂ • u i) :
    ∑ k, ‖g k‖ ≤ ∑ i, ‖u i‖ * ‖y i‖ := by
  classical
  set f : {k : Fin n // g k ≠ 0} → H := fun k => ((‖g k‖ : ℂ)⁻¹) • g k with hf
  have hgn : ∀ k : {k : Fin n // g k ≠ 0}, (‖g k‖ : ℂ) ≠ 0 := fun k => by
    exact_mod_cast (norm_ne_zero_iff.2 k.2)
  have hfo : Orthonormal ℂ f := by
    refine ⟨fun k => ?_, fun k l hkl => ?_⟩
    · show ‖((‖g k‖ : ℂ)⁻¹) • g k‖ = 1
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 k.2)]
    · show ⟪((‖g k‖ : ℂ)⁻¹) • g k, ((‖g l‖ : ℂ)⁻¹) • g l⟫_ℂ = 0
      rw [inner_smul_left, inner_smul_right,
        hg k l (fun h => hkl (Subtype.ext h)), mul_zero, mul_zero]
  have heo : Orthonormal ℂ fun k : {k : Fin n // g k ≠ 0} => e k :=
    he.comp _ Subtype.val_injective
  have hterm : ∀ k : {k : Fin n // g k ≠ 0},
      ‖g k‖ ≤ ∑ i, ‖⟪e k, y i⟫_ℂ‖ * ‖⟪f k, u i⟫_ℂ‖ := by
    intro k
    have h1 : ⟪f k, g k⟫_ℂ = (‖g k‖ : ℂ) := by
      show ⟪((‖g k‖ : ℂ)⁻¹) • g k, g k⟫_ℂ = _
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal]
      have h0 := hgn k
      have e : (((‖g k‖ : ℝ) : ℂ)) ^ 2 = (‖g k‖ : ℂ) * (‖g k‖ : ℂ) := pow_two _
      exact (congrArg (fun t => ((‖g k‖ : ℂ))⁻¹ * t) e).trans (inv_mul_cancel_left₀ h0 _)
    have h2 : ⟪f k, g k⟫_ℂ = ∑ i, ⟪y i, e k⟫_ℂ * ⟪f k, u i⟫_ℂ := by
      conv_lhs => rw [hgK k, inner_sum]
      simp only [inner_smul_right]
    have h3 : ‖g k‖ = ‖∑ i, ⟪y i, e k⟫_ℂ * ⟪f k, u i⟫_ℂ‖ := by
      rw [← h2, h1, Complex.norm_real, norm_norm]
    rw [h3]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul, norm_inner_symm]
  have hsum : ∑ k, ‖g k‖ = ∑ k : {k : Fin n // g k ≠ 0}, ‖g k‖ := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => g k ≠ 0) (by simp) (fun k => ‖g k‖)]
    exact (Finset.sum_filter_of_ne fun k _ h => by simpa using h).symm
  rw [hsum]
  calc ∑ k : {k : Fin n // g k ≠ 0}, ‖g k‖
      ≤ ∑ k : {k : Fin n // g k ≠ 0}, ∑ i, ‖⟪e k, y i⟫_ℂ‖ * ‖⟪f k, u i⟫_ℂ‖ :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ∑ i, ∑ k : {k : Fin n // g k ≠ 0}, ‖⟪e k, y i⟫_ℂ‖ * ‖⟪f k, u i⟫_ℂ‖ := Finset.sum_comm
    _ ≤ ∑ i, ‖u i‖ * ‖y i‖ := Finset.sum_le_sum fun i _ => by
        refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
        have h1 : √(∑ k : {k : Fin n // g k ≠ 0}, ‖⟪e k, y i⟫_ℂ‖ ^ 2) ≤ ‖y i‖ :=
          Real.sqrt_le_iff.2 ⟨norm_nonneg _, heo.sum_inner_products_le (y i)⟩
        have h2 : √(∑ k : {k : Fin n // g k ≠ 0}, ‖⟪f k, u i⟫_ℂ‖ ^ 2) ≤ ‖u i‖ :=
          Real.sqrt_le_iff.2 ⟨norm_nonneg _, hfo.sum_inner_products_le (u i)⟩
        calc _ ≤ ‖y i‖ * ‖u i‖ := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
          _ = ‖u i‖ * ‖y i‖ := mul_comm _ _

/-- For a finite sum of rank-one operators `K = Σ_i ⟨·, y_i⟩ u_i` on `H`:
`Σ_{j ≤ N} s_j(K) ≤ Σ_i ‖u_i‖ ‖y_i‖`. -/
theorem sum_sNum_le_of_rankOne {I : Type} [Fintype I] (K : H →L[ℂ] H) (u y : I → H)
    (hK : ∀ x, K x = ∑ i, ⟪y i, x⟫_ℂ • u i) (N : ℕ) :
    ∑ j ∈ Finset.range N, sNum (j + 1) K ≤ ∑ i, ‖u i‖ * ‖y i‖ := by
  classical
  set W : Submodule ℂ H := Submodule.span ℂ (Set.range y) with hW
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range y)
  obtain ⟨b, hborth, hbanti⟩ := exists_basis_orth (K ∘L W.subtypeL)
  set e : Fin (finrank ℂ W) → H := fun k => (b k : H) with he
  set g : Fin (finrank ℂ W) → H := fun k => K (b k : H) with hg
  have heo : Orthonormal ℂ e := b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  have hKz : ∀ z ∈ Wᗮ, K z = 0 := by
    intro z hz
    rw [hK]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Submodule.inner_right_of_mem_orthogonal
      (show y i ∈ W from Submodule.subset_span (Set.mem_range_self i)) hz, zero_smul]
  have hKx : ∀ x, K x = ∑ k, ⟪e k, x⟫_ℂ • g k := by
    intro x
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W) x
    rw [map_add, hKz z hz, add_zero]
    have h1 := congrArg (fun v : W => K (v : H)) (b.sum_repr' ⟨w, hw⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_add_right, Submodule.inner_right_of_mem_orthogonal (b k).2 hz, add_zero]
    rfl
  have h1 : ∀ j, sNum (j + 1) K ≤ if h : j < finrank ℂ W then ‖g ⟨j, h⟩‖ else 0 :=
    sNum_succ_le_of_schmidt K e g heo (fun k l h => hborth k l h) (fun k l h => hbanti h) hKx
  have h2 : ∑ k, ‖g k‖ ≤ ∑ i, ‖u i‖ * ‖y i‖ :=
    sum_norm_le_of_rankOne e g heo (fun k l h => hborth k l h) u y fun k => hK _
  refine (Finset.sum_le_sum fun j _ => h1 j).trans (le_trans ?_ h2)
  rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < finrank ℂ W then ‖g ⟨j, h⟩‖ else 0) N]
  have h3 : ∑ k : Fin (finrank ℂ W), ‖g k‖ = ∑ j ∈ Finset.range (finrank ℂ W), if h : j < finrank ℂ W then ‖g ⟨j, h⟩‖ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < finrank ℂ W then ‖g ⟨j, h⟩‖ else 0) (finrank ℂ W)]
    exact Finset.sum_congr rfl fun k _ => by simp
  rw [Fin.sum_univ_eq_sum_range (fun j => if h : j < finrank ℂ W then ‖g ⟨j, h⟩‖ else 0) N, h3]
  have h4 : ∑ j ∈ Finset.range N, (if h : j < finrank ℂ W then ‖g ⟨j, h⟩‖ else 0) =
      ∑ j ∈ (Finset.range N).filter (· < finrank ℂ W), if h : j < finrank ℂ W then ‖g ⟨j, h⟩‖ else 0 := by
    refine (Finset.sum_filter_of_ne fun j _ hj => ?_).symm
    by_contra hjn
    exact hj (dif_neg hjn)
  rw [h4]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => ?_
  · exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
  · split_ifs <;> simp

end Schmidt

/-- A near-optimal representation of an operator on a finite-dimensional space as a sum of rank-one
operators. -/
theorem exists_rankOne_rep {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (C : K →L[ℂ] K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (u y : Fin n → K), C = ∑ i, rankOne (u i) (y i) ∧
      ∑ i, ‖u i‖ * ‖y i‖ < traceNorm C + δ := by
  have hne : {s : ℝ | ∃ (n : ℕ) (u y : Fin n → K), C = ∑ i, rankOne (u i) (y i) ∧
      s = ∑ i, ‖u i‖ * ‖y i‖}.Nonempty := by
    let b := stdOrthonormalBasis ℂ K
    refine ⟨_, _, fun i => C (b i), fun i => b i, ?_, rfl⟩
    ext x
    rw [ContinuousLinearMap.sum_apply]
    simp only [rankOne_apply]
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    simp only [map_smul]
  obtain ⟨_, ⟨n, u, y, hC, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hδ
  exact ⟨n, u, y, hC, hlt⟩

namespace Tower

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a norm-convergent series `K = Σ_n E_{n+1}`, `E_{n+1} = ι_{n+1} (T_{n+1} − D_n) ι_{n+1}†`:
`‖K‖₁ ≤ Σ_n ‖T_{n+1} − D_n‖₁` (the statement of `Tower.traceNormInf_le_tsum`, proved). -/
theorem traceNormInf_le_tsum' (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (K : H →L[ℂ] H)
    (hK : HasSum (fun n => 𝔗.Eop ι n) K)
    (hs : Summable fun n => traceNorm (𝔗.T (n + 1) - 𝔗.D n)) :
    traceNormInf K ≤ ENNReal.ofReal (∑' n, traceNorm (𝔗.T (n + 1) - 𝔗.D n)) := by
  refine traceNormInf_le_of_sum_le fun N => ?_
  refine sum_sNum_le_of_tendsto hK.tendsto_sum_nat N _ fun M => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (M + 1) := by positivity
  choose m u y hC hlt using fun n => exists_rankOne_rep (𝔗.T (n + 1) - 𝔗.D n) _ hδ
  have hE : ∀ n x, 𝔗.Eop ι n x = ∑ i, ⟪ι (n + 1) (y n i), x⟫_ℂ • ι (n + 1) (u n i) := by
    intro n x
    show ι (n + 1) ((𝔗.T (n + 1) - 𝔗.D n) (adj (ι (n + 1)) x)) = _
    rw [hC n, ContinuousLinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rankOne_apply, map_smul, inner_adj]
  have hrep : ∀ x, (∑ n ∈ Finset.range M, 𝔗.Eop ι n) x =
      ∑ p : (Σ n : Fin M, Fin (m n)), ⟪ι (p.1 + 1) (y p.1 p.2), x⟫_ℂ • ι (p.1 + 1) (u p.1 p.2) := by
    intro x
    rw [ContinuousLinearMap.sum_apply, Finset.sum_range, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun n _ => hE n x
  have h1 := sum_sNum_le_of_rankOne (∑ n ∈ Finset.range M, 𝔗.Eop ι n)
    (fun p : (Σ n : Fin M, Fin (m n)) => ι (p.1 + 1) (u p.1 p.2))
    (fun p : (Σ n : Fin M, Fin (m n)) => ι (p.1 + 1) (y p.1 p.2)) hrep N
  refine h1.trans ?_
  rw [Fintype.sum_sigma]
  simp only [LinearIsometry.norm_map]
  have h2 : ∑ n : Fin M, ∑ i, ‖u n i‖ * ‖y n i‖ ≤
      ∑ n : Fin M, (traceNorm (𝔗.T ((n : ℕ) + 1) - 𝔗.D n) + ε / (M + 1)) :=
    Finset.sum_le_sum fun n _ => (hlt n).le
  refine h2.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_range (fun n => traceNorm (𝔗.T (n + 1) - 𝔗.D n))]
  have h3 : ∑ n ∈ Finset.range M, traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤
      ∑' n, traceNorm (𝔗.T (n + 1) - 𝔗.D n) :=
    hs.sum_le_tsum _ fun n _ => traceNorm_nonneg _
  have h4 : (M : ℝ) * (ε / (M + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hε.le, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  linarith

end Tower

end Subset
