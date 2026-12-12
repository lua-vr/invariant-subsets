/-
The spectrum of the limit operator (`subset.tex`, §6.b, Proposition 6.1 `prop:spectrum`).

* `IsFredholm`, `IsSemiFredholm`, `essSpectrum`, `lreSpectrum` : the notions of the Conventions (§1.c),
  which are not in Mathlib;
* `Tower.SpecHyp`                        : the hypotheses of Proposition 6.1;
* `Tower.IsLimitOp.spectrum_subset`      : `r(T) ≤ 1`;
* `Tower.IsLimitOp.approx_eigen`         : weakly null approximate eigenvectors for `T` and `T†`;
* `Tower.IsLimitOp.injective_denseRange` : `T − z`, `T† − z̄` are injective with dense range;
* `Tower.IsLimitOp.spectrum_eq`          : `σ(T) = σ_ess(T) = σ_lre(T) = closed unit disc`;
* `Tower.IsLimitOp.spectral_lower`       : (6.2) `eq:spectral-lower`;
* `Tower.IsStandard.specHyp`             : a standard tower satisfies the hypotheses.
-/

import Subset.Standard
import Subset.Cyclic
import Subset.ConvLevel

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj adj_J inner_adj norm_adj_le proj norm_sub_proj_le)

section Fredholm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `A` is Fredholm: closed range, finite-dimensional kernel and finite-dimensional cokernel
`H / ran A`. -/
def IsFredholm (A : H →L[ℂ] H) : Prop :=
  IsClosed (Set.range A) ∧ FiniteDimensional ℂ (LinearMap.ker (A : H →ₗ[ℂ] H)) ∧
    FiniteDimensional ℂ (H ⧸ LinearMap.range (A : H →ₗ[ℂ] H))

/-- `A` is semi-Fredholm: the range is closed and the kernel or the cokernel `H / ran A` has finite
dimension. -/
def IsSemiFredholm (A : H →L[ℂ] H) : Prop :=
  IsClosed (Set.range A) ∧ (FiniteDimensional ℂ (LinearMap.ker (A : H →ₗ[ℂ] H)) ∨
    FiniteDimensional ℂ (H ⧸ LinearMap.range (A : H →ₗ[ℂ] H)))

set_option doc.verso true in
/-- The Fredholm essential spectrum $`\sigma_{\mathrm{ess}}(T)` is the set of $`\lambda \in \mathbb C`
for which $`T - \lambda I` is not Fredholm. -/
@[blueprint "def:ess-spectrum"]
def essSpectrum (A : H →L[ℂ] H) : Set ℂ := {z | ¬ IsFredholm (A - z • (1 : H →L[ℂ] H))}

/-- The left–right (Wolf) essential spectrum `σ_lre(A)`: the `z` for which `A − zI` is not
semi-Fredholm, i.e. the range of `A − zI` is not closed or both its kernel and its cokernel have infinite
dimension (§1.c). -/
def lreSpectrum (A : H →L[ℂ] H) : Set ℂ := {z | ¬ IsSemiFredholm (A - z • (1 : H →L[ℂ] H))}

/-- A sequence of vectors tends weakly to `0`. -/
def WeaklyNull (u : ℕ → H) : Prop := ∀ x : H, Tendsto (fun j => ⟪x, u j⟫_ℂ) atTop (𝓝 0)

/-- The component of a weakly null sequence in a finite-dimensional subspace `N` tends to `0` in norm:
`u_j = k_j + (u_j − k_j)` with `k_j ∈ N`, `u_j − k_j ⊥ N`, `k_j → 0`. -/
theorem WeaklyNull.exists_decomp {u : ℕ → H} (hw : WeaklyNull u) (N : Submodule ℂ H)
    [FiniteDimensional ℂ N] :
    ∃ k : ℕ → H, (∀ j, k j ∈ N) ∧ (∀ j, u j - k j ∈ Nᗮ) ∧ Tendsto k atTop (𝓝 0) := by
  classical
  let b := stdOrthonormalBasis ℂ N
  have hbb : ∀ k i, ⟪(b k : H), (b i : H)⟫_ℂ = if k = i then 1 else 0 :=
    fun k i => orthonormal_iff_ite.1 b.orthonormal k i
  refine ⟨fun j => ∑ i, ⟪(b i : H), u j⟫_ℂ • (b i : H), fun j => ?_, fun j => ?_, ?_⟩
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
  · rw [Submodule.mem_orthogonal]
    intro n hn
    have hrep : n = ∑ i, ⟪b i, (⟨n, hn⟩ : N)⟫_ℂ • (b i : H) := by
      have := congrArg (Subtype.val) (b.sum_repr' ⟨n, hn⟩)
      simpa using this.symm
    have hb : ∀ k, ⟪(b k : H), u j - ∑ i, ⟪(b i : H), u j⟫_ℂ • (b i : H)⟫_ℂ = 0 := by
      intro k
      rw [inner_sub_right, inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_right, hbb, if_pos rfl, mul_one, sub_self]
      · intro i _ hne
        rw [inner_smul_right, hbb, if_neg (Ne.symm hne), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ k) h
    rw [hrep, sum_inner]
    exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, hb, mul_zero]
  · have h0 : (0 : H) = ∑ i, (0 : ℂ) • (b i : H) := by simp
    rw [h0]
    exact tendsto_finsetSum _ fun i _ => (hw (b i : H)).smul_const (b i : H)

/-- An operator which is bounded below on the orthogonal complement of a finite-dimensional subspace
cannot map a weakly null sequence of unit vectors to a norm-null sequence. -/
theorem not_weaklyNull_of_bddBelow (Q : H →L[ℂ] H) (N : Submodule ℂ H) [FiniteDimensional ℂ N]
    (C : ℝ) (hQ : ∀ w ∈ Nᗮ, ‖w‖ ≤ C * ‖Q w‖) (u : ℕ → H) (hu : ∀ j, ‖u j‖ = 1)
    (hw : WeaklyNull u) (h0 : Tendsto (fun j => Q (u j)) atTop (𝓝 0)) : False := by
  obtain ⟨k, -, hk2, hk3⟩ := hw.exists_decomp N
  have h1 : Tendsto (fun j => C * ‖Q (u j - k j)‖) atTop (𝓝 0) := by
    have : Tendsto (fun j => Q (u j) - Q (k j)) atTop (𝓝 0) := by
      simpa using h0.sub ((Q.continuous.tendsto 0).comp hk3)
    simpa [map_sub] using (this.norm).const_mul C
  have h2 : Tendsto (fun j => 1 - ‖k j‖) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hk3.norm
  have h3 : ∀ j, 1 - ‖k j‖ ≤ C * ‖Q (u j - k j)‖ := fun j => by
    have := norm_sub_norm_le (u j) (k j)
    rw [hu] at this
    exact this.trans (hQ _ (hk2 j))
  have := le_of_tendsto_of_tendsto' h2 h1 h3
  linarith

/-- Open mapping theorem for an operator with closed range: every `A w` has a preimage of norm at most
`C ‖A w‖`. -/
theorem exists_preimage_bound (A : H →L[ℂ] H) (hcl : IsClosed (Set.range A)) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : H, ∃ x : H, A x = A w ∧ ‖x‖ ≤ C * ‖A w‖ := by
  set R := LinearMap.range (A : H →ₗ[ℂ] H) with hR
  haveI : CompleteSpace R := by
    have : IsClosed (R : Set H) := by
      have e : (R : Set H) = Set.range A := by ext x; simp [hR]
      rw [e]; exact hcl
    exact this.completeSpace_coe
  let f : H →L[ℂ] R := A.codRestrict R fun x => LinearMap.mem_range_self _ x
  have hsurj : Function.Surjective f := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨C, hC, h⟩ := f.exists_preimage_norm_le hsurj
  refine ⟨C, hC, fun w => ?_⟩
  obtain ⟨x, hx, hxn⟩ := h (f w)
  exact ⟨x, congrArg Subtype.val hx, hxn⟩

/-- An operator with closed range and finite-dimensional kernel cannot map a weakly null sequence of
unit vectors to a norm-null sequence (proof of Proposition 6.1). -/
theorem not_weaklyNull_of_closedRange_ker (A : H →L[ℂ] H) (hcl : IsClosed (Set.range A))
    (hfin : FiniteDimensional ℂ (LinearMap.ker (A : H →ₗ[ℂ] H))) (u : ℕ → H)
    (hu : ∀ j, ‖u j‖ = 1) (hw : WeaklyNull u) (h0 : Tendsto (fun j => A (u j)) atTop (𝓝 0)) :
    False := by
  obtain ⟨C, hC, h⟩ := exists_preimage_bound A hcl
  refine not_weaklyNull_of_bddBelow A (LinearMap.ker (A : H →ₗ[ℂ] H)) C (fun w hw' => ?_) u hu hw h0
  obtain ⟨x, hx, hxn⟩ := h w
  have hker : x - w ∈ LinearMap.ker (A : H →ₗ[ℂ] H) := by
    rw [LinearMap.mem_ker]
    change A (x - w) = 0
    rw [map_sub, hx, sub_self]
  have h1 : ⟪x - w, w⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hw' _ hker
  have h2 : ⟪x, w⟫_ℂ = ⟪w, w⟫_ℂ := by
    have : ⟪x, w⟫_ℂ = ⟪x - w, w⟫_ℂ + ⟪w, w⟫_ℂ := by rw [← inner_add_left, sub_add_cancel]
    rw [this, h1, zero_add]
  have h3 : ‖w‖ * ‖w‖ ≤ ‖x‖ * ‖w‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) x w
    rwa [h2, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at this
  have h4 : ‖w‖ ≤ ‖x‖ := by
    rcases eq_or_lt_of_le (norm_nonneg w) with h | h
    · rw [← h]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right h3 h
  exact h4.trans hxn

/-- If `A` has closed range and finite-dimensional cokernel `H / ran A`, then `A†` cannot map a weakly
null sequence of unit vectors to a norm-null sequence (proof of Proposition 6.1). -/
theorem not_weaklyNull_of_closedRange_coker (A : H →L[ℂ] H) (hcl : IsClosed (Set.range A))
    (hfin : FiniteDimensional ℂ (H ⧸ LinearMap.range (A : H →ₗ[ℂ] H))) (v : ℕ → H)
    (hv : ∀ j, ‖v j‖ = 1) (hw : WeaklyNull v)
    (h0 : Tendsto (fun j => adjoint A (v j)) atTop (𝓝 0)) : False := by
  obtain ⟨C, hC, h⟩ := exists_preimage_bound A hcl
  set R := LinearMap.range (A : H →ₗ[ℂ] H) with hR
  haveI : CompleteSpace R := by
    have : IsClosed (R : Set H) := by
      have e : (R : Set H) = Set.range A := by ext x; simp [hR]
      rw [e]; exact hcl
    exact this.completeSpace_coe
  haveI : FiniteDimensional ℂ Rᗮ := by
    refine FiniteDimensional.of_injective (R.mkQ.comp Rᗮ.subtype) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨n, hn⟩ h'
    have hnR : n ∈ R := by simpa using h'
    have : ⟪n, n⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hn n hnR
    exact Subtype.ext (inner_self_eq_zero.1 this)
  refine not_weaklyNull_of_bddBelow (adjoint A) Rᗮ C (fun w hw' => ?_) v hv hw h0
  rw [Submodule.orthogonal_orthogonal] at hw'
  obtain ⟨x', rfl⟩ := hw'
  obtain ⟨x, hx, hxn⟩ := h x'
  change ‖A x'‖ ≤ C * ‖adjoint A (A x')‖
  change A x = A x' at hx
  change ‖x‖ ≤ C * ‖A x'‖ at hxn
  set w := A x' with hw
  have h1 : ‖w‖ * ‖w‖ ≤ ‖x‖ * ‖adjoint A w‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) x (adjoint A w)
    rwa [ContinuousLinearMap.adjoint_inner_right, hx, inner_self_eq_norm_sq_to_K, norm_pow,
      RCLike.norm_ofReal, abs_norm, sq] at this
  rcases eq_or_lt_of_le (norm_nonneg w) with h' | h'
  · rw [← h']; exact mul_nonneg hC.le (norm_nonneg _)
  · have h2 : ‖x‖ * ‖adjoint A w‖ ≤ C * ‖w‖ * ‖adjoint A w‖ :=
      mul_le_mul_of_nonneg_right hxn (norm_nonneg _)
    have h3 : ‖w‖ * ‖w‖ ≤ (C * ‖adjoint A w‖) * ‖w‖ := by linarith
    exact le_of_mul_le_mul_right h3 h'

/-- Weakly null approximate eigenvectors for `B` and `B†` exclude that `B` is semi-Fredholm. -/
theorem not_isSemiFredholm (B : H →L[ℂ] H) (u v : ℕ → H) (hu : ∀ j, ‖u j‖ = 1)
    (hv : ∀ j, ‖v j‖ = 1) (hwu : WeaklyNull u) (hwv : WeaklyNull v)
    (h0 : Tendsto (fun j => B (u j)) atTop (𝓝 0))
    (h0' : Tendsto (fun j => adjoint B (v j)) atTop (𝓝 0)) : ¬ IsSemiFredholm B := by
  rintro ⟨hcl, hk | hc⟩
  · exact not_weaklyNull_of_closedRange_ker B hcl hk u hu hwu h0
  · exact not_weaklyNull_of_closedRange_coker B hcl hc v hv hwv h0'

theorem IsFredholm.isSemiFredholm {A : H →L[ℂ] H} (h : IsFredholm A) : IsSemiFredholm A :=
  ⟨h.1, Or.inl h.2.1⟩

/-- `σ_lre(A) ⊆ σ_ess(A)`. -/
theorem lreSpectrum_subset_essSpectrum (A : H →L[ℂ] H) : lreSpectrum A ⊆ essSpectrum A :=
  fun _ hz h => hz h.isSemiFredholm

/-- `σ_ess(A) ⊆ σ(A)`: an invertible operator is Fredholm. -/
theorem essSpectrum_subset_spectrum (A : H →L[ℂ] H) : essSpectrum A ⊆ spectrum ℂ A := by
  intro z hz
  by_contra hcon
  rw [spectrum.mem_iff, not_not] at hcon
  apply hz
  have hu : IsUnit (A - z • (1 : H →L[ℂ] H)) := by
    have : A - z • (1 : H →L[ℂ] H) = -(algebraMap ℂ (H →L[ℂ] H) z - A) := by
      rw [Algebra.algebraMap_eq_smul_one]; abel
    rw [this]
    exact hcon.neg
  obtain ⟨U, hU⟩ := hu
  set B := A - z • (1 : H →L[ℂ] H) with hB
  have hinj : Function.Injective B := by
    intro x y hxy
    have := congrArg (fun w => (↑U⁻¹ : H →L[ℂ] H) w) hxy
    simp only [← hU] at this
    have e : ∀ w, (↑U⁻¹ : H →L[ℂ] H) ((U : H →L[ℂ] H) w) = w := fun w => by
      rw [← ContinuousLinearMap.mul_apply, Units.inv_mul, ContinuousLinearMap.one_apply]
    rwa [e, e] at this
  have hsurj : Function.Surjective B := by
    intro y
    refine ⟨(↑U⁻¹ : H →L[ℂ] H) y, ?_⟩
    rw [← hU, ← ContinuousLinearMap.mul_apply, Units.mul_inv, ContinuousLinearMap.one_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsurj.range_eq]; exact isClosed_univ
  · have : LinearMap.ker (B : H →ₗ[ℂ] H) = ⊥ := LinearMap.ker_eq_bot.2 hinj
    rw [this]; infer_instance
  · have : LinearMap.range (B : H →ₗ[ℂ] H) = ⊤ := LinearMap.range_eq_top.2 hsurj
    haveI : Subsingleton (H ⧸ LinearMap.range (B : H →ₗ[ℂ] H)) :=
      Submodule.Quotient.subsingleton_iff.2 this
    infer_instance

theorem adjoint_sub_smul_one (A : H →L[ℂ] H) (z : ℂ) :
    adjoint (A - z • (1 : H →L[ℂ] H)) = adjoint A - (starRingEnd ℂ z) • (1 : H →L[ℂ] H) := by
  have h1 : adjoint (1 : H →L[ℂ] H) = 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_one]
  rw [map_sub, map_smulₛₗ, h1]

/-- An operator whose adjoint is injective has dense range. -/
theorem denseRange_of_adjoint_injective (B : H →L[ℂ] H) (h : Function.Injective (adjoint B)) :
    DenseRange B := by
  have h1 : (LinearMap.range (B : H →ₗ[ℂ] H))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply h
    rw [map_zero]
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact (Submodule.mem_orthogonal _ _).1 hx _ ⟨y, rfl⟩
  have h2 := Submodule.topologicalClosure_eq_top_iff.2 h1
  rw [DenseRange, dense_iff_closure_eq]
  have := congrArg (fun S : Submodule ℂ H => (S : Set H)) h2
  have e : ((LinearMap.range (B : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) = Set.range B := by
    ext x; simp
  simpa [Submodule.topologicalClosure_coe, e] using this

theorem dnorm_zero : dnorm (0 : ℂ[X]) = 0 := by
  have : (fun z : ℂ => ‖(0 : ℂ[X]).eval z‖) '' Metric.closedBall (0 : ℂ) 1 = {0} := by
    ext r
    simp only [eval_zero, norm_zero, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, by simp, h.symm⟩⟩
  rw [dnorm, this, csSup_singleton]

end Fredholm

section Gap

variable {K E : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem exists_unit_smul (B : E →L[ℂ] E) (u₀ : E) (h1 : 1 ≤ ‖u₀‖) {δ : ℝ} (hB : ‖B u₀‖ ≤ δ) :
    ∃ c : ℂ, ‖c • u₀‖ = 1 ∧ ‖B (c • u₀)‖ ≤ δ := by
  have h0 : 0 < ‖u₀‖ := by linarith
  have hc : ‖((‖u₀‖⁻¹ : ℝ) : ℂ)‖ = ‖u₀‖⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨((‖u₀‖⁻¹ : ℝ) : ℂ), ?_, ?_⟩
  · rw [norm_smul, hc, inv_mul_cancel₀ h0.ne']
  · rw [map_smul, norm_smul, hc]
    have h2 : ‖u₀‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have h3 : 0 < ‖u₀‖⁻¹ := by positivity
    have := norm_nonneg (B u₀)
    nlinarith

/-- The approximate eigenvectors of a truncated shift of weight `ρ ≥ 1` and length `l ≥ 1` (proof of
Proposition 6.1): for `|z| ≤ 1` the normalised vectors `u = Σ (z/ρ)^{l-1-i} f_i` and
`v = Σ (z̄/ρ)^i f_i` satisfy `‖(D − z)u‖ ≤ |z|^l` and `‖(D† − z̄)v‖ ≤ |z|^l`. -/
theorem GapShift.approx_eigen {V : K →ₗᵢ[ℂ] E} {D : E →L[ℂ] E} {ρ : ℝ} {l : ℕ}
    (h : GapShift V D ρ l) (hρ : 1 ≤ ρ) (hl : 0 < l) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ (∀ w, ⟪V w, u⟫_ℂ = 0) ∧ (∀ w, ⟪V w, v⟫_ℂ = 0) ∧
      ‖D u - z • u‖ ≤ ‖z‖ ^ l ∧ ‖adjoint D v - (starRingEnd ℂ z) • v‖ ≤ ‖z‖ ^ l := by
  classical
  obtain ⟨f, hf, hV, hD, hD'⟩ := h
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  have hite := orthonormal_iff_ite.1 hf
  set F : ℕ → E := fun i => if h : i < l' + 1 then f ⟨i, h⟩ else 0 with hF
  have hFV : ∀ i w, ⟪V w, F i⟫_ℂ = 0 := by
    intro i w
    simp only [hF]
    split_ifs
    exacts [hV _ w, inner_zero_right _]
  have hFF : ∀ i j, i < l' + 1 → j < l' + 1 → ⟪F i, F j⟫_ℂ = if i = j then 1 else 0 := by
    intro i j hi hj
    simp only [hF, dif_pos hi, dif_pos hj, hite, Fin.mk.injEq]
  have hFn : ∀ i, i < l' + 1 → ‖F i‖ = 1 := by
    intro i hi
    simp only [hF, dif_pos hi]
    exact hf.1 _
  have hDF : ∀ i, i < l' → D (F i) = (ρ : ℂ) • F (i + 1) := by
    intro i hi
    have h1 : i < l' + 1 := by omega
    have h2 : i + 1 < l' + 1 := by omega
    simp only [hF, dif_pos h1, dif_pos h2]
    rw [hD]
    simp only [dif_pos h2]
  have hDl : D (F l') = 0 := by
    simp only [hF, dif_pos (Nat.lt_succ_self l')]
    rw [hD]
    simp
  have hD'F : ∀ i, i < l' → adjoint D (F (i + 1)) = (ρ : ℂ) • F i := by
    intro i hi
    have h1 : i < l' + 1 := by omega
    have h2 : i + 1 < l' + 1 := by omega
    simp only [hF, dif_pos h1, dif_pos h2]
    rw [hD']
    simp
  have hD'0 : adjoint D (F 0) = 0 := by
    simp only [hF, dif_pos (Nat.succ_pos l')]
    rw [hD']
    simp
  have hρ0 : (ρ : ℂ) ≠ 0 := by
    have : ρ ≠ 0 := by linarith
    exact_mod_cast this
  have hdiv : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖w / (ρ : ℂ)‖ ≤ ‖w‖ := by
    intro w _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact div_le_self (norm_nonneg _) hρ
  have hpow : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖w * (w / (ρ : ℂ)) ^ l'‖ ≤ ‖w‖ ^ (l' + 1) := by
    intro w hw
    rw [norm_mul, norm_pow, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hdiv w hw) _)
      (norm_nonneg _)
  have hzc : ‖starRingEnd ℂ z‖ = ‖z‖ := Complex.norm_conj z
  -- the vector `u`
  set a : ℂ := z / ρ with ha
  set u₀ : E := ∑ i ∈ Finset.range (l' + 1), a ^ (l' - i) • F i with hu₀
  have eu : (D - z • (1 : E →L[ℂ] E)) u₀ = -((z * a ^ l') • F 0) := by
    have e1 : D u₀ = ∑ i ∈ Finset.range l', (z * a ^ (l' - (i + 1))) • F (i + 1) := by
      rw [hu₀, map_sum, Finset.sum_range_succ, map_smul, hDl, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [map_smul, hDF i hi', smul_smul]
      congr 1
      have : l' - i = (l' - (i + 1)) + 1 := by omega
      rw [this, pow_succ, ha]
      field_simp
    have e2 : z • u₀ =
        ∑ i ∈ Finset.range l', (z * a ^ (l' - (i + 1))) • F (i + 1) + (z * a ^ l') • F 0 := by
      rw [hu₀, Finset.smul_sum, Finset.sum_range_succ']
      simp only [smul_smul, Nat.sub_zero]
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, e1, e2, sub_add_cancel_left]
  have nu : 1 ≤ ‖u₀‖ := by
    have e : ⟪F l', u₀⟫_ℂ = 1 := by
      rw [hu₀, inner_sum, Finset.sum_eq_single l']
      · rw [inner_smul_right, hFF l' l' (Nat.lt_succ_self _) (Nat.lt_succ_self _)]
        simp
      · intro i hi hne
        rw [inner_smul_right, hFF l' i (Nat.lt_succ_self _) (Finset.mem_range.1 hi),
          if_neg (Ne.symm hne), mul_zero]
      · intro h
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_self l')) h
    have := norm_inner_le_norm (𝕜 := ℂ) (F l') u₀
    rw [e, hFn l' (Nat.lt_succ_self _), norm_one, one_mul] at this
    exact this
  have ou : ∀ w, ⟪V w, u₀⟫_ℂ = 0 := by
    intro w
    rw [hu₀, inner_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_right, hFV, mul_zero]
  -- the vector `v`
  set b : ℂ := starRingEnd ℂ z / ρ with hb
  set v₀ : E := ∑ i ∈ Finset.range (l' + 1), b ^ i • F i with hv₀
  have ev : (adjoint D - (starRingEnd ℂ z) • (1 : E →L[ℂ] E)) v₀ =
      -((starRingEnd ℂ z * b ^ l') • F l') := by
    have e1 : adjoint D v₀ = ∑ i ∈ Finset.range l', (starRingEnd ℂ z * b ^ i) • F i := by
      rw [hv₀, map_sum, Finset.sum_range_succ', map_smul, hD'0, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [map_smul, hD'F i hi', smul_smul]
      congr 1
      rw [pow_succ, hb]
      field_simp
    have e2 : (starRingEnd ℂ z) • v₀ =
        ∑ i ∈ Finset.range l', (starRingEnd ℂ z * b ^ i) • F i
          + (starRingEnd ℂ z * b ^ l') • F l' := by
      rw [hv₀, Finset.smul_sum, Finset.sum_range_succ]
      simp only [smul_smul]
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, e1, e2, sub_add_cancel_left]
  have nv : 1 ≤ ‖v₀‖ := by
    have e : ⟪F 0, v₀⟫_ℂ = 1 := by
      rw [hv₀, inner_sum, Finset.sum_eq_single 0]
      · rw [inner_smul_right, hFF 0 0 (Nat.succ_pos _) (Nat.succ_pos _)]
        simp
      · intro i hi hne
        rw [inner_smul_right, hFF 0 i (Nat.succ_pos _) (Finset.mem_range.1 hi),
          if_neg (Ne.symm hne), mul_zero]
      · intro h
        exact absurd (Finset.mem_range.2 (Nat.succ_pos l')) h
    have := norm_inner_le_norm (𝕜 := ℂ) (F 0) v₀
    rw [e, hFn 0 (Nat.succ_pos _), norm_one, one_mul] at this
    exact this
  have ov : ∀ w, ⟪V w, v₀⟫_ℂ = 0 := by
    intro w
    rw [hv₀, inner_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_right, hFV, mul_zero]
  have bu : ‖(D - z • (1 : E →L[ℂ] E)) u₀‖ ≤ ‖z‖ ^ (l' + 1) := by
    rw [eu, norm_neg, norm_smul, hFn 0 (Nat.succ_pos _), mul_one]
    exact hpow z hz
  have bv : ‖(adjoint D - (starRingEnd ℂ z) • (1 : E →L[ℂ] E)) v₀‖ ≤ ‖z‖ ^ (l' + 1) := by
    rw [ev, norm_neg, norm_smul, hFn l' (Nat.lt_succ_self _), mul_one]
    have := hpow (starRingEnd ℂ z) (by rw [hzc]; exact hz)
    rwa [hzc] at this
  obtain ⟨c, hc1, hc2⟩ := exists_unit_smul _ u₀ nu bu
  obtain ⟨c', hc'1, hc'2⟩ := exists_unit_smul _ v₀ nv bv
  refine ⟨c • u₀, c' • v₀, hc1, hc'1, fun w => by rw [inner_smul_right, ou, mul_zero],
    fun w => by rw [inner_smul_right, ov, mul_zero], ?_, ?_⟩
  · have e : D (c • u₀) - z • (c • u₀) = (D - z • (1 : E →L[ℂ] E)) (c • u₀) := rfl
    rw [e]; exact hc2
  · have e : adjoint D (c' • v₀) - (starRingEnd ℂ z) • (c' • v₀) =
        (adjoint D - (starRingEnd ℂ z) • (1 : E →L[ℂ] E)) (c' • v₀) := rfl
    rw [e]; exact hc'2

end Gap

namespace Tower

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- The hypotheses of Proposition 6.1 (`prop:spectrum`): `c_n − d_n → ∞` along the conversion levels,
and the numbers `Π_{n+1}` are bounded along some infinite set of conversion levels.
The field `gap` is not stated in the paper's proposition but is used by its proof (see the report):
`D_n` has the truncated shift of weight `ρ_n` and length `c_n − d_n` as a summand. -/
structure SpecHyp (𝔗 : Tower) : Prop where
  gap : ∀ n, n % 3 = 2 → 𝔗.HasGapShift n
  gap_tendsto : Tendsto (fun n => 𝔗.c n - 𝔗.d n) (atTop ⊓ 𝓟 {n | n % 3 = 2}) atTop
  Pi_bdd : ∃ 𝔑 : Set ℕ, 𝔑.Infinite ∧ (∀ n ∈ 𝔑, n % 3 = 2) ∧ ∃ R : ℝ, ∀ n ∈ 𝔑, 𝔗.Pi (n + 1) ≤ R

theorem SpecHyp.exists_level (hS : 𝔗.SpecHyp) (k N : ℕ) :
    ∃ n, N ≤ n ∧ n % 3 = 2 ∧ k ≤ 𝔗.c n - 𝔗.d n := by
  have h := (tendsto_atTop.1 hS.gap_tendsto) k
  rw [eventually_inf_principal, eventually_atTop] at h
  obtain ⟨M, hM⟩ := h
  exact ⟨3 * (max M N) + 2, by have := le_max_right M N; omega, by omega,
    hM _ (by have := le_max_left M N; omega) (by change _ % 3 = 2; omega)⟩

/-- Proposition 6.1, first step: `r(T) ≤ 1`, i.e. `σ(T) ⊆ closed unit disc`. -/
theorem IsLimitOp.spectrum_subset (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (hS : 𝔗.SpecHyp) :
    spectrum ℂ T ⊆ Metric.closedBall 0 1 := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨𝔑, h𝔑, hconv, R, hR⟩ := hS.Pi_bdd
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max R 2 + 1) hcon
  -- a level of `𝔑` with `c_n ≥ k`
  have h := (tendsto_atTop.1 hS.gap_tendsto) k
  rw [eventually_inf_principal, eventually_atTop] at h
  obtain ⟨M, hM⟩ := h
  obtain ⟨n, hn, hMn⟩ := h𝔑.exists_gt M
  have hkc : k ≤ 𝔗.c n := (hM n hMn.le (hconv n hn)).trans (Nat.sub_le _ _)
  have h1 : ‖T ^ 𝔗.c n‖ ≤ max R 2 + 1 := by
    refine (hT.conv_level_norm hι n (hconv n hn)).trans (add_le_add (max_le_max (hR n hn) ?_)
      (𝔗.ηTail_le_one _))
    have := 𝔗.τ_le (n + 1)
    linarith
  have h2 : ‖z ^ 𝔗.c n‖ ≤ ‖T ^ 𝔗.c n‖ := by
    exact spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow T (𝔗.c n) hz)
  rw [norm_pow] at h2
  have h5 : ‖z‖ ^ k ≤ ‖z‖ ^ 𝔗.c n := pow_le_pow_right₀ hcon.le hkc
  linarith

/-- At a conversion level `n` with the gap shift, for `|z| ≤ 1`: unit vectors `u, v` orthogonal to
`ι_n K_n` with `‖(T − z)u‖ ≤ |z|^{l_n} + η̃_n` and `‖(T† − z̄)v‖ ≤ |z|^{l_n} + η̃_n`,
`l_n = c_n − d_n` (proof of Proposition 6.1). -/
theorem IsLimitOp.conv_approx (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ)
    (hg : 𝔗.HasGapShift n) (hl : 0 < 𝔗.c n - 𝔗.d n) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ u v : H, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ (∀ w, ⟪ι n w, u⟫_ℂ = 0) ∧ (∀ w, ⟪ι n w, v⟫_ℂ = 0) ∧
      ‖T u - z • u‖ ≤ ‖z‖ ^ (𝔗.c n - 𝔗.d n) + 𝔗.ηTail n ∧
      ‖adjoint T v - (starRingEnd ℂ z) • v‖ ≤ ‖z‖ ^ (𝔗.c n - 𝔗.d n) + 𝔗.ηTail n := by
  obtain ⟨u, v, hu, hv, ou, ov, bu, bv⟩ :=
    GapShift.approx_eigen hg (one_le_rho (𝔗.τ_pos n).le _) hl z hz
  have hX : (X : ℂ[X]).natDegree ≤ 𝔗.d (n + 1) := by rw [natDegree_X]; exact 𝔗.d_pos _
  have hX' : (X : ℂ[X]).natDegree ≤ 𝔗.d n := by rw [natDegree_X]; exact 𝔗.d_pos _
  have hl1 : l1 (X : ℂ[X]) = 1 := by simpa using Hyp.l1_X_pow 1
  have hlow := 𝔗.low_diff n X hX'
  rw [aeval_X, aeval_X, hl1, mul_one] at hlow
  have hlow' : ‖adjoint (𝔗.T (n + 1)) - adjoint (𝔗.D n)‖ ≤ 𝔗.η (n + 1) := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hlow
  have hη := 𝔗.ηTail_eq n
  refine ⟨ι (n + 1) u, ι (n + 1) v, by rw [LinearIsometry.norm_map, hu],
    by rw [LinearIsometry.norm_map, hv], fun w => ?_, fun w => ?_, ?_, ?_⟩
  · rw [← hι.comp n w, LinearIsometry.inner_map_map]; exact ou w
  · rw [← hι.comp n w, LinearIsometry.inner_map_map]; exact ov w
  · have h1 := hT.transfer_apply hι (n + 1) X hX u
    rw [aeval_X, aeval_X, hl1, mul_one, hu, mul_one] at h1
    have h2 : ‖𝔗.T (n + 1) u - 𝔗.D n u‖ ≤ 𝔗.η (n + 1) := by
      have := (𝔗.T (n + 1) - 𝔗.D n).le_of_opNorm_le hlow u
      rwa [hu, mul_one] at this
    have e : T (ι (n + 1) u) - z • ι (n + 1) u = (T (ι (n + 1) u) - ι (n + 1) (𝔗.T (n + 1) u))
        + ι (n + 1) (𝔗.T (n + 1) u - 𝔗.D n u) + ι (n + 1) (𝔗.D n u - z • u) := by
      simp only [map_sub, map_smul]; abel
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
    linarith
  · have h1 := hT.transfer_adj_apply hι (n + 1) X hX v
    rw [aeval_X, aeval_X, hl1, mul_one, hv, mul_one] at h1
    have h2 : ‖adjoint (𝔗.T (n + 1)) v - adjoint (𝔗.D n) v‖ ≤ 𝔗.η (n + 1) := by
      have := (adjoint (𝔗.T (n + 1)) - adjoint (𝔗.D n)).le_of_opNorm_le hlow' v
      rwa [hv, mul_one] at this
    have e : adjoint T (ι (n + 1) v) - (starRingEnd ℂ z) • ι (n + 1) v =
        (adjoint T (ι (n + 1) v) - ι (n + 1) (adjoint (𝔗.T (n + 1)) v))
        + ι (n + 1) (adjoint (𝔗.T (n + 1)) v - adjoint (𝔗.D n) v)
        + ι (n + 1) (adjoint (𝔗.D n) v - (starRingEnd ℂ z) • v) := by
      simp only [map_sub, map_smul]; abel
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
    linarith

/-- Unit vectors `u_j ⊥ ι_{n_j} K_{n_j}` with `n_j ≥ j` tend weakly to `0`. -/
theorem weaklyNull_of_orth (hι : IsEmbed 𝔗.V ι) (n : ℕ → ℕ) (hn : ∀ j, j ≤ n j) (u : ℕ → H)
    (hu : ∀ j, ‖u j‖ = 1) (h : ∀ j w, ⟪ι (n j) w, u j⟫_ℂ = 0) : WeaklyNull u := by
  intro x
  have h0 : Tendsto (fun j => ‖x - proj (ι (n j)) x‖) atTop (𝓝 0) :=
    (Hyp.proj_tendsto hι x).comp (tendsto_atTop_mono hn tendsto_id)
  refine squeeze_zero_norm (fun j => ?_) h0
  have e : ⟪x, u j⟫_ℂ = ⟪x - proj (ι (n j)) x, u j⟫_ℂ := by
    rw [inner_sub_left, proj, h, sub_zero]
  rw [e]
  have := norm_inner_le_norm (𝕜 := ℂ) (x - proj (ι (n j)) x) (u j)
  rwa [hu, mul_one] at this

/-- Proposition 6.1 (`prop:spectrum`), approximate eigenvectors: for every `z` in the closed unit disc
there are unit vectors `u_j, v_j`, tending weakly to `0`, with `(T − z)u_j → 0` and
`(T† − z̄)v_j → 0`. -/
theorem IsLimitOp.approx_eigen (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (hS : 𝔗.SpecHyp)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ u v : ℕ → H, (∀ j, ‖u j‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧ WeaklyNull u ∧ WeaklyNull v ∧
      Tendsto (fun j => T (u j) - z • u j) atTop (𝓝 0) ∧
      Tendsto (fun j => adjoint T (v j) - (starRingEnd ℂ z) • v j) atTop (𝓝 0) := by
  -- for each `j`: the point `z_j = (1 - 1/(j+1)) z` and a conversion level `n_j ≥ j` with defect
  -- at most `2/(j+1)`
  have key : ∀ j : ℕ, ∃ (n : ℕ) (u v : H), j ≤ n ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      (∀ w, ⟪ι n w, u⟫_ℂ = 0) ∧ (∀ w, ⟪ι n w, v⟫_ℂ = 0) ∧
      ‖T u - z • u‖ ≤ 3 * (1 / ((j : ℝ) + 1)) ∧
      ‖adjoint T v - (starRingEnd ℂ z) • v‖ ≤ 3 * (1 / ((j : ℝ) + 1)) := by
    intro j
    set δ : ℝ := 1 / ((j : ℝ) + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := by
      rw [hδ, div_le_one (by positivity)]
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    set zj : ℂ := ((1 - δ : ℝ) : ℂ) * z with hzj
    have hnc : ‖((1 - δ : ℝ) : ℂ)‖ = 1 - δ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hzj1 : ‖zj‖ ≤ 1 - δ := by
      rw [hzj, norm_mul, hnc]
      exact mul_le_of_le_one_right (by linarith) hz
    have hzz : ‖zj - z‖ ≤ δ := by
      have : zj - z = ((-δ : ℝ) : ℂ) * z := by rw [hzj]; push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ0]
      exact mul_le_of_le_one_right hδ0.le hz
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ0 (show 1 - δ < 1 by linarith)
    obtain ⟨N, hN⟩ := (𝔗.ηTail_tendsto.eventually (ge_mem_nhds hδ0)).exists_forall_of_atTop
    obtain ⟨n, hn1, hn2, hn3⟩ := hS.exists_level (k + 1) (max N j)
    obtain ⟨u, v, hu, hv, ou, ov, bu, bv⟩ := hT.conv_approx hι n (hS.gap n hn2) (by omega) zj
      (hzj1.trans (by linarith))
    have hpow : ‖zj‖ ^ (𝔗.c n - 𝔗.d n) ≤ δ := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hzj1 _).trans ?_
      exact (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega : k ≤ 𝔗.c n - 𝔗.d n)).trans
        hk.le
    have hηn : 𝔗.ηTail n ≤ δ := hN n ((le_max_left _ _).trans hn1)
    refine ⟨n, u, v, (le_max_right _ _).trans hn1, hu, hv, ou, ov, ?_, ?_⟩
    · have e : T u - z • u = (T u - zj • u) + (zj - z) • u := by rw [sub_smul]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hu, mul_one]
      linarith
    · have e : adjoint T v - (starRingEnd ℂ z) • v =
          (adjoint T v - (starRingEnd ℂ zj) • v) + (starRingEnd ℂ (zj - z)) • v := by
        rw [map_sub, sub_smul]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hv, mul_one, Complex.norm_conj]
      linarith
  choose n u v hn hu hv ou ov bu bv using key
  have hlim : Tendsto (fun j : ℕ => 3 * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ)
  exact ⟨u, v, hu, hv, weaklyNull_of_orth hι n hn u hu ou, weaklyNull_of_orth hι n hn v hv ov,
    squeeze_zero_norm bu hlim, squeeze_zero_norm bv hlim⟩

/-- Proposition 6.1 (`prop:spectrum`): for every `z ∈ ℂ` the operators `T − zI` and `T† − z̄I` are
injective and have dense range. (This part holds in every tower.) -/
theorem IsLimitOp.injective_denseRange (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (z : ℂ) :
    Function.Injective (T - z • (1 : H →L[ℂ] H)) ∧ DenseRange (T - z • (1 : H →L[ℂ] H)) ∧
    Function.Injective (adjoint T - (starRingEnd ℂ z) • (1 : H →L[ℂ] H)) ∧
    DenseRange (adjoint T - (starRingEnd ℂ z) • (1 : H →L[ℂ] H)) := by
  obtain ⟨-, -, -, he, he'⟩ := hT.universal_cyclicity hι
  have i1 : Function.Injective (T - z • (1 : H →L[ℂ] H)) :=
    (injective_iff_map_eq_zero _).2 fun x hx => he z x (sub_eq_zero.1 hx)
  have i2 : Function.Injective (adjoint T - (starRingEnd ℂ z) • (1 : H →L[ℂ] H)) :=
    (injective_iff_map_eq_zero _).2 fun x hx => he' _ x (sub_eq_zero.1 hx)
  refine ⟨i1, denseRange_of_adjoint_injective _ ?_, i2, denseRange_of_adjoint_injective _ ?_⟩
  · rw [adjoint_sub_smul_one]; exact i2
  · rw [adjoint_sub_smul_one, ContinuousLinearMap.adjoint_adjoint, Complex.conj_conj]; exact i1

/-- `|p(z)| ≤ ‖p(T)‖` for `|z| ≤ 1` (the spectral mapping theorem on the approximate point
spectrum). -/
theorem IsLimitOp.norm_eval_le (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (hS : 𝔗.SpecHyp)
    (p : ℂ[X]) (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖p.eval z‖ ≤ ‖aeval T p‖ := by
  obtain ⟨u, -, hu, -, -, -, h0, -⟩ := hT.approx_eigen hι hS z hz
  set q := (p - C (p.eval z)) /ₘ (X - C z) with hq
  have hpq : p - C (p.eval z) = q * (X - C z) := by
    rw [mul_comm]
    exact (mul_divByMonic_eq_iff_isRoot.2 (by simp [IsRoot])).symm
  have e : ∀ x, aeval T p x - p.eval z • x = aeval T q (T x - z • x) := by
    intro x
    have h1 : aeval T (p - C (p.eval z)) = aeval T q * (T - z • (1 : H →L[ℂ] H)) := by
      rw [hpq, map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    have h2 := DFunLike.congr_fun h1 x
    rw [map_sub, aeval_C, Algebra.algebraMap_eq_smul_one] at h2
    exact h2
  have hlim : Tendsto (fun j => ‖aeval T p‖ + ‖aeval T q‖ * ‖T (u j) - z • u j‖) atTop
      (𝓝 (‖aeval T p‖ + ‖aeval T q‖ * 0)) := by
    have := h0.norm
    rw [norm_zero] at this
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul this)
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun j => ?_
  have h1 : ‖p.eval z‖ = ‖p.eval z • u j‖ := by rw [norm_smul, hu, mul_one]
  have h2 : p.eval z • u j = aeval T p (u j) - aeval T q (T (u j) - z • u j) := by
    rw [← e]; abel
  rw [h1, h2]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((aeval T q).le_opNorm _))
  have := (aeval T p).le_opNorm (u j)
  rwa [hu, mul_one] at this

/-- Proposition 6.1 (`prop:spectrum`): `σ(T) = σ_ess(T) = σ_lre(T) = closed unit disc`. -/
theorem IsLimitOp.spectrum_eq (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (hS : 𝔗.SpecHyp) :
    spectrum ℂ T = Metric.closedBall 0 1 ∧ essSpectrum T = Metric.closedBall 0 1 ∧
      lreSpectrum T = Metric.closedBall 0 1 := by
  have hdisc : Metric.closedBall (0 : ℂ) 1 ⊆ lreSpectrum T := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    obtain ⟨u, v, hu, hv, hwu, hwv, h0, h0'⟩ := hT.approx_eigen hι hS z hz
    refine not_isSemiFredholm _ u v hu hv hwu hwv h0 ?_
    rw [adjoint_sub_smul_one]
    exact h0'
  have h1 := lreSpectrum_subset_essSpectrum T
  have h2 := essSpectrum_subset_spectrum T
  have h3 := hT.spectrum_subset hι hS
  exact ⟨Set.Subset.antisymm h3 (hdisc.trans (h1.trans h2)),
    Set.Subset.antisymm (h2.trans h3) (hdisc.trans h1),
    Set.Subset.antisymm (h1.trans (h2.trans h3)) hdisc⟩

/-- Proposition 6.1, (6.2) `eq:spectral-lower`: `‖p‖_𝔻 ≤ ‖p(T)‖` for every polynomial `p`, and
`‖T^k‖ ≥ 1` for `k ≥ 0`. -/
theorem IsLimitOp.spectral_lower (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (hS : 𝔗.SpecHyp) :
    (∀ p : ℂ[X], dnorm p ≤ ‖aeval T p‖) ∧ ∀ k : ℕ, 1 ≤ ‖T ^ k‖ := by
  refine ⟨fun p => ?_, fun k => ?_⟩
  · refine csSup_le ⟨_, 0, by simp, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hT.norm_eval_le hι hS p z (mem_closedBall_zero_iff.1 hz)
  · have := hT.norm_eval_le hι hS (X ^ k) 1 (by simp)
    simpa using this

/-- In a standard tower the hypotheses of Proposition 6.1 hold: `c_n − d_n ≥ n`, and `Π_{n+1} ≤ 2` at
the levels with target `0` (here: `≤ 3`, counting `η_{n+1} ≤ 1`). -/
theorem IsStandard.specHyp {ε : ℝ} {qt : ℕ → ℂ[X]} (hstd : 𝔗.IsStandard ε qt)
    (hqt : IsRichSeq qt) : 𝔗.SpecHyp := by
  refine ⟨hstd.gapShift, ?_, {n | n % 9 = 2 ∧ 𝔗.q n = 0}, ?_, fun n hn => ?_, 3, ?_⟩
  · rw [tendsto_atTop]
    intro k
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop k] with n hn hconv
    have := hstd.gap_ge n hconv
    omega
  · refine Set.infinite_of_forall_exists_gt fun M => ?_
    obtain ⟨n, hn1, hn2, hn3⟩ := hqt 0 (M + 1)
    refine ⟨n, ⟨hn2, ?_⟩, by omega⟩
    have h0 : ratPoly 0 = 0 := by simp [ratPoly]
    rw [hstd.q_two n hn2, hn3, h0]
    exact ite_self 0
  · have := hn.1
    omega
  · rintro n ⟨hn1, hn2⟩
    rw [hstd.Pi_eq n (by omega), hn2, map_zero, norm_zero, dnorm_zero]
    have h1 : 𝔗.η (n + 1) ≤ 1 := (𝔗.η_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h3 : max (0 : ℝ) (max 1 0 + 1 / ((n : ℝ) + 1)) ≤ 2 := by
      rw [max_eq_left (zero_le_one' ℝ)]
      exact max_le (by norm_num) (by linarith)
    linarith

end Tower

end Subset
