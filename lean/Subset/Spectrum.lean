import Subset.GapShift
import Subset.Cyclic
import Subset.ConvLevel

/-!
# The essential spectrum

The Fredholm essential spectrum (`overleaf/subset.tex`, §1.c), with the facts about it used in the
proof of Proposition 5.7 (`prop:tower-spectrum`, `Subset/SharpLimit.lean`):

* `IsFredholm`, `essSpectrum`: the notions of the conventions (§1.c), which are not in Mathlib;
* `essSpectrum_subset_spectrum`: $`\sigma_{\mathrm{ess}}(A) \subseteq \sigma(A)`;
* `not_weaklyNull_of_closedRange_ker` : an operator with closed range and finite-dimensional kernel
  does not map a weakly null sequence of unit vectors to a norm-null sequence;
* `Tower.weaklyNull_of_orth`: unit vectors $`x_j \perp \iota_{n_j} K_{n_j}` with $`n_j \ge j` tend
  weakly to $`0`.
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj adj_J inner_adj norm_adj_le proj norm_sub_proj_le)

section Fredholm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- $`A` is Fredholm: closed range, finite-dimensional kernel and finite-dimensional cokernel
$`H / \operatorname{ran} A`. -/
def IsFredholm (A : H →L[ℂ] H) : Prop :=
  IsClosed (Set.range A) ∧ FiniteDimensional ℂ (LinearMap.ker (A : H →ₗ[ℂ] H)) ∧
    FiniteDimensional ℂ (H ⧸ LinearMap.range (A : H →ₗ[ℂ] H))

/-- Besides the spectrum $`\sigma(T)` and the spectral radius $`r(T)`, we use the approximate point
spectrum $`\sigma_{\mathrm{ap}}(T)` and the Fredholm essential spectrum $`\sigma_{\mathrm{ess}}(T)`,
the set of $`\lambda\in\mathbb C` for which $`T-\lambda I` is not Fredholm. -/
@[blueprint "def:ess-spectrum"]
def essSpectrum (A : H →L[ℂ] H) : Set ℂ := {z | ¬ IsFredholm (A - z • (1 : H →L[ℂ] H))}

/-- A sequence of vectors tends weakly to $`0`. -/
def WeaklyNull (u : ℕ → H) : Prop := ∀ x : H, Tendsto (fun j => ⟪x, u j⟫_ℂ) atTop (𝓝 0)

/-- The component of a weakly null sequence in a finite-dimensional subspace $`N` tends to $`0` in
norm: $`u_j = k_j + (u_j - k_j)` with $`k_j \in N`, $`u_j - k_j \perp N`, $`k_j \to 0`. -/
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

/-- Open mapping theorem for an operator with closed range: every $`A w` has a preimage of norm at
most $`C \|A w\|`. -/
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
unit vectors to a norm-null sequence (proof of Proposition 5.7). -/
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

/-- $`\sigma_{\mathrm{ess}}(A) \subseteq \sigma(A)`: an invertible operator is Fredholm. -/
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

end Fredholm

namespace Tower

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- Unit vectors $`u_j \perp \iota_{n_j} K_{n_j}` with $`n_j \ge j` tend weakly to $`0`. -/
theorem weaklyNull_of_orth (hι : IsEmbed 𝔗.V ι) (n : ℕ → ℕ) (hn : ∀ j, j ≤ n j) (u : ℕ → H)
    (hu : ∀ j, ‖u j‖ = 1) (h : ∀ j w, ⟪ι (n j) w, u j⟫_ℂ = 0) : WeaklyNull u := by
  intro x
  have h0 : Tendsto (fun j => ‖x - proj (ι (n j)) x‖) atTop (𝓝 0) :=
    (proj_tendsto hι x).comp (tendsto_atTop_mono hn tendsto_id)
  refine squeeze_zero_norm (fun j => ?_) h0
  have e : ⟪x, u j⟫_ℂ = ⟪x - proj (ι (n j)) x, u j⟫_ℂ := by
    rw [inner_sub_left, proj, h, sub_zero]
  rw [e]
  have := norm_inner_le_norm (𝕜 := ℂ) (x - proj (ι (n j)) x) (u j)
  rwa [hu, mul_one] at this

end Tower

end Subset
