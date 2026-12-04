/-
Auxiliary results for `Hyp.Step`: from the outputs `AOut`, `COut` of the concrete step constructions
(`Hyp.StepSpec`) to the per-step data `StepData`, with Split and (for the two-ended step) Reach.

This file depends only on the interfaces in `Hyp.StepSpec` (not on the constructions `Hyp.AStep`,
`Hyp.CStep`).

* General tools:
  - `exists_mem_Cls_of_approx` (normalisation): a polynomial `g(S)`, `X² ∣ g`, `Σ|g_k| ≤ θ'`, within `e`
    of a contraction `T₀` yields `G ∈ Cls S Q θ'` within `2 e` of `T₀`;
  - `exists_mem_Cls_re_pos` (rescaling and phase) and `exists_reach_const_of_pos` (compactness, adapted
    from `IspMinimal.reach_of_qual`): from qualitative to quantitative Reach.
* Two-ended step: `AOut.stepData` (`V = (ι0 + ιF)/√2`, `V⁻ = √2 P0`, `V⁺ = √2 PF`, error `2 η`),
  `AOut.hasSplit`, `AOut.exists_hasReach`.
* Conversion step: `COut.stepData` (`V = ι`, `V⁻ = V⁺ = ι*`), `COut.hasSplit`.
-/

import Hyp.StepSpec

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg IsBlock Alg2)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-! ### General tools -/

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- If `re ⟪y, x⟫ = ‖y‖²` then `‖y‖ ≤ ‖x‖`. -/
theorem norm_le_of_re_inner_eq_sq {x y : E} (h : (⟪y, x⟫_ℂ).re = ‖y‖ ^ 2) : ‖y‖ ≤ ‖x‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : (⟪y, x⟫_ℂ).re ≤ ‖y‖ * ‖x‖ := re_inner_le_norm (𝕜 := ℂ) y x
  have hy : 0 < ‖y‖ := lt_of_le_of_lt (norm_nonneg x) hlt
  nlinarith

/-- *Normalisation.* Let $`S^Q = 0`, and let $`g` be a polynomial with $`X^2 \mid g` and
$`\|g\|_1 \le \theta'` such that $`\|g(S) - T_0\| \le e` for some $`T_0` with $`\|T_0\| \le 1`.
Then there is $`G \in \mathcal C(S, Q, \theta')` with $`\|G - T_0\| \le 2e`, namely
$`G = (1 + e)^{-1}\tilde g(S)`, where $`\tilde g` is $`g` truncated below degree $`Q`. -/
@[blueprint]
theorem exists_mem_Cls_of_approx (S : E →L[ℂ] E) (Q : ℕ) (hSQ : S ^ Q = 0) (hQ : 0 < Q)
    (g : ℂ[X]) (hg : X ^ 2 ∣ g) (θ' e : ℝ) (he : 0 ≤ e) (hl1 : l1 g ≤ θ')
    (T₀ : E →L[ℂ] E) (hT₀ : ‖T₀‖ ≤ 1) (happ : ‖aeval S g - T₀‖ ≤ e) :
    ∃ G ∈ Cls S Q θ', ‖G - T₀‖ ≤ 2 * e := by
  have hge : ‖aeval S g‖ ≤ 1 + e := by
    have : aeval S g = T₀ + (aeval S g - T₀) := by abel
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add hT₀ happ)
  have he1 : 0 < 1 + e := by linarith
  set a : ℂ := (((1 + e : ℝ)) : ℂ)⁻¹ with ha
  have ha_norm : ‖a‖ = (1 + e)⁻¹ := by
    rw [ha, norm_inv, Complex.norm_real, Real.norm_of_nonneg he1.le]
  have ha1 : ‖a‖ ≤ 1 := by
    rw [ha_norm]; exact inv_le_one_of_one_le₀ (by linarith)
  have hG : aeval S (a • ptrunc Q g) = a • aeval S g := by
    rw [map_smul, aeval_ptrunc S Q hSQ]
  refine ⟨aeval S (a • ptrunc Q g), ⟨a • ptrunc Q g, ?_, ?_, ?_, rfl, ?_⟩, ?_⟩
  · exact dvd_smul_of_dvd a (X_pow_dvd_ptrunc Q 2 g hg)
  · exact lt_of_le_of_lt (natDegree_smul_le a _) (natDegree_ptrunc_lt Q hQ g)
  · rw [l1_smul]
    calc ‖a‖ * l1 (ptrunc Q g) ≤ 1 * l1 g :=
          mul_le_mul ha1 (l1_ptrunc_le Q g) (l1_nonneg _) zero_le_one
      _ ≤ θ' := by rw [one_mul]; exact hl1
  · rw [hG, norm_smul, ha_norm, inv_mul_le_iff₀ he1, mul_one]
    exact hge
  · rw [hG]
    have e1 : a • aeval S g - T₀ = (a - 1) • aeval S g + (aeval S g - T₀) := by module
    have h1 : ‖a - 1‖ = e / (1 + e) := by
      have : a - 1 = ((-(e / (1 + e)) : ℝ) : ℂ) := by
        rw [ha]
        push_cast
        have : ((1 : ℂ) + (e : ℂ)) ≠ 0 := by
          exact_mod_cast he1.ne'
        field_simp
        ring
      rw [this, Complex.norm_real, norm_neg, Real.norm_of_nonneg (div_nonneg he he1.le)]
    have h2 : ‖(a - 1) • aeval S g‖ ≤ e := by
      rw [norm_smul, h1]
      calc e / (1 + e) * ‖aeval S g‖ ≤ e / (1 + e) * (1 + e) :=
            mul_le_mul_of_nonneg_left hge (div_nonneg he he1.le)
        _ = e := by field_simp
    rw [e1]
    calc ‖(a - 1) • aeval S g + (aeval S g - T₀)‖ ≤ e + e := norm_add_le_of_le h2 happ
      _ = 2 * e := by ring

/-- From an operator-norm estimate to the sesquilinear form. -/
theorem norm_inner_sub_inner_le (G T₀ : E →L[ℂ] E) (γ : ℝ) (h : ‖G - T₀‖ ≤ γ) (v w : E) :
    ‖⟪w, G v⟫_ℂ - ⟪w, T₀ v⟫_ℂ‖ ≤ γ * ‖v‖ * ‖w‖ := by
  rw [← inner_sub_right, ← _root_.sub_apply]
  calc ‖⟪w, (G - T₀) v⟫_ℂ‖ ≤ ‖w‖ * ‖(G - T₀) v‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * (γ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((G - T₀).le_of_opNorm_le h v) (norm_nonneg _)
    _ = γ * ‖v‖ * ‖w‖ := by ring

/-- *Rescaling and phase.* Let $`S^Q = 0` and $`\theta' > 0`. If $`A \in S^2\mathbb C[S]` and
$`\langle w, Av\rangle \ne 0`, then a scalar multiple $`A'` of $`A` lies in
$`\mathcal C(S, Q, \theta')` and satisfies $`\operatorname{Re}\langle w, A'v\rangle > 0`. -/
@[blueprint]
theorem exists_mem_Cls_re_pos (S : E →L[ℂ] E) (Q : ℕ) (hSQ : S ^ Q = 0) (hQ : 0 < Q)
    (θ' : ℝ) (hθ' : 0 < θ') {A : E →L[ℂ] E} (hA : A ∈ Alg2 S) {v w : E}
    (hne : ⟪w, A v⟫_ℂ ≠ 0) :
    ∃ A' ∈ Cls S Q θ', 0 < (⟪w, A' v⟫_ℂ).re := by
  obtain ⟨f, rfl⟩ := hA
  set z := ⟪w, aeval S (X ^ 2 * f) v⟫_ℂ with hz
  set g := ptrunc Q (X ^ 2 * f) with hg
  have hgS : aeval S g = aeval S (X ^ 2 * f) := aeval_ptrunc S Q hSQ _
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hne
  have hl1g : 0 ≤ l1 g := l1_nonneg g
  have hnA : 0 ≤ ‖aeval S (X ^ 2 * f)‖ := norm_nonneg _
  set M : ℝ := 1 + ‖aeval S (X ^ 2 * f)‖ + l1 g / θ' with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ l1 g / θ' := div_nonneg hl1g hθ'.le
    linarith
  have hM0 : 0 < M := by linarith
  set c : ℂ := (((‖z‖ * M)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) z with hc
  have hcn : ‖c‖ = M⁻¹ := by
    rw [hc, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine ⟨aeval S (c • g), ⟨c • g, dvd_smul_of_dvd c (X_pow_dvd_ptrunc Q 2 _ (dvd_mul_right _ _)),
    lt_of_le_of_lt (natDegree_smul_le c _) (natDegree_ptrunc_lt Q hQ _), ?_, rfl, ?_⟩, ?_⟩
  · rw [l1_smul, hcn, inv_mul_le_iff₀ hM0]
    have h1 : l1 g / θ' * θ' = l1 g := by field_simp
    have h2 : 0 ≤ (1 + ‖aeval S (X ^ 2 * f)‖) * θ' := by positivity
    calc l1 g = l1 g / θ' * θ' := h1.symm
      _ ≤ M * θ' := by rw [hM]; nlinarith
  · rw [map_smul, hgS, norm_smul, hcn, inv_mul_le_iff₀ hM0, mul_one, hM]
    have : 0 ≤ l1 g / θ' := div_nonneg hl1g hθ'.le
    linarith
  · rw [map_smul, hgS, _root_.smul_apply, inner_smul_right, ← hz, hc, mul_assoc,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity

/-- *Compactness for Reach.* Let $`\mathcal C` be a set of operators on a finite-dimensional space $`E`
and $`P^-, P^+` bounded linear maps from $`E` to a normed space. Assume that whenever $`P^-\xi \ne 0` and $`P^+\zeta \ne 0`
there is $`A \in \mathcal C` with $`\operatorname{Re}\langle\zeta, A\xi\rangle > 0`. Then there is
$`\mu > 0` such that for all $`\xi, \zeta` with $`\|\xi\|, \|\zeta\| \le 2` and
$`\|P^-\xi\|, \|P^+\zeta\| \ge \tfrac12` some $`A \in \mathcal C` has
$`\operatorname{Re}\langle\zeta, A\xi\rangle \ge \mu`. The set of such pairs is compact, and an
operator that works for one pair works, with a smaller constant, on a neighbourhood of it. -/
@[blueprint]
theorem exists_reach_const_of_pos {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (𝒞 : Set (E →L[ℂ] E)) (Pm Pp : E →L[ℂ] F)
    (h : ∀ ξ η : E, Pm ξ ≠ 0 → Pp η ≠ 0 → ∃ S ∈ 𝒞, 0 < (⟪η, S ξ⟫_ℂ).re) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ξ η : E, ‖ξ‖ ≤ 2 → ‖η‖ ≤ 2 → 1 / 2 ≤ ‖Pm ξ‖ → 1 / 2 ≤ ‖Pp η‖ →
      ∃ S ∈ 𝒞, μ ≤ (⟪η, S ξ⟫_ℂ).re := by
  have := FiniteDimensional.proper ℂ E
  let A : Set (E × E) := (Metric.closedBall (0 : E) 2 ×ˢ Metric.closedBall (0 : E) 2) ∩
    ({z | 1 / 2 ≤ ‖Pm z.1‖} ∩ {z | 1 / 2 ≤ ‖Pp z.2‖})
  have hA : IsCompact A := by
    refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)
  let U : ℕ → Set (E × E) := fun n =>
    {z | ∃ S ∈ 𝒞, 1 / ((n : ℝ) + 1) < (⟪z.2, S z.1⟫_ℂ).re}
  have hUo : ∀ n, IsOpen (U n) := by
    intro n
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨S, hS, hz⟩
    refine ⟨{z | 1 / ((n : ℝ) + 1) < (⟪z.2, S z.1⟫_ℂ).re}, fun y hy => ⟨S, hS, hy⟩, ?_, hz⟩
    exact isOpen_lt continuous_const (by fun_prop)
  have hmono : Monotone U := by
    rintro m n hmn z ⟨S, hS, hz⟩
    exact ⟨S, hS, lt_of_le_of_lt (Nat.one_div_le_one_div hmn) hz⟩
  have hcov : A ⊆ ⋃ n, U n := by
    rintro z ⟨-, h1, h2⟩
    have h1' : Pm z.1 ≠ 0 := by
      intro h0
      simp only [Set.mem_ofPred_eq, h0, norm_zero] at h1
      linarith
    have h2' : Pp z.2 ≠ 0 := by
      intro h0
      simp only [Set.mem_ofPred_eq, h0, norm_zero] at h2
      linarith
    obtain ⟨S', hS', hpos⟩ := h _ _ h1' h2'
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.2 ⟨n, S', hS', hn'⟩
  obtain ⟨n, hn⟩ := hA.elim_directed_cover U hUo hcov hmono.directed_le
  refine ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, fun ξ η hξ hη h1 h2 => ?_⟩
  obtain ⟨S, hS, hlt⟩ :=
    hn (show (ξ, η) ∈ A from ⟨⟨by simpa using hξ, by simpa using hη⟩, h1, h2⟩)
  exact ⟨S, hS, hlt.le⟩

end General

/-! ### The algebra behind the two-ended Split -/

section Key

/-- In a normed algebra, let $`\tau^2 = D_1 + D_2`, $`\|S\tau - (D_1 - D_2)\| \le a`, and
$`W = \tau + cZ` with $`|c| = \lambda^{-1}`, $`\|Z\| \le 2`, $`\|\tau\| \le 2B` and
$`\|S\| \le B + 1`. Then
$$`\Bigl\|\tfrac12(W^2 + SW) - D_1\Bigr\| \le \frac a2 + \frac{5B + 3}{\lambda}.` -/
@[blueprint]
theorem split_key_bound {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (S τ Z D₁ D₂ : A) (c : ℂ)
    (B a lam : ℝ) (hB : 0 ≤ B) (hlam : 1 ≤ lam) (hc : ‖c‖ = lam⁻¹)
    (hττ : τ * τ = D₁ + D₂) (hSτ : ‖S * τ - (D₁ - D₂)‖ ≤ a)
    (hτ : ‖τ‖ ≤ 2 * B) (hZ : ‖Z‖ ≤ 2) (hS : ‖S‖ ≤ B + 1) :
    ‖(1 / 2 : ℂ) • ((τ + c • Z) * (τ + c • Z) + S * (τ + c • Z)) - D₁‖
      ≤ a / 2 + (5 * B + 3) / lam := by
  have e : (1 / 2 : ℂ) • ((τ + c • Z) * (τ + c • Z) + S * (τ + c • Z)) - D₁ =
      (1 / 2 : ℂ) • (S * τ - (D₁ - D₂)) + (c / 2) • (τ * Z) + (c / 2) • (Z * τ)
        + (c * c / 2) • (Z * Z) + (c / 2) • (S * Z) := by
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hττ]
    module
  have hlam0 : 0 < lam := by linarith
  have hli : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam0.le
  have hli1 : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
  have h1 : ‖τ * Z‖ ≤ 2 * B * 2 :=
    (norm_mul_le _ _).trans (mul_le_mul hτ hZ (norm_nonneg _) (by positivity))
  have h2 : ‖Z * τ‖ ≤ 2 * (2 * B) :=
    (norm_mul_le _ _).trans (mul_le_mul hZ hτ (norm_nonneg _) (by positivity))
  have h3 : ‖Z * Z‖ ≤ 2 * 2 :=
    (norm_mul_le _ _).trans (mul_le_mul hZ hZ (norm_nonneg _) (by positivity))
  have h4 : ‖S * Z‖ ≤ (B + 1) * 2 :=
    (norm_mul_le _ _).trans (mul_le_mul hS hZ (norm_nonneg _) (by positivity))
  have hc2 : ‖c / 2‖ = lam⁻¹ / 2 := by rw [norm_div, hc]; simp
  have hcc : ‖c * c / 2‖ = lam⁻¹ * lam⁻¹ / 2 := by rw [norm_div, norm_mul, hc]; simp
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have n0 : ‖(1 / 2 : ℂ) • (S * τ - (D₁ - D₂))‖ ≤ 1 / 2 * a := by
    rw [norm_smul, hhalf]; exact mul_le_mul_of_nonneg_left hSτ (by norm_num)
  have n1 : ‖(c / 2) • (τ * Z)‖ ≤ lam⁻¹ / 2 * (2 * B * 2) := by
    rw [norm_smul, hc2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have n2 : ‖(c / 2) • (Z * τ)‖ ≤ lam⁻¹ / 2 * (2 * (2 * B)) := by
    rw [norm_smul, hc2]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have n3 : ‖(c * c / 2) • (Z * Z)‖ ≤ lam⁻¹ * lam⁻¹ / 2 * (2 * 2) := by
    rw [norm_smul, hcc]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have n4 : ‖(c / 2) • (S * Z)‖ ≤ lam⁻¹ / 2 * ((B + 1) * 2) := by
    rw [norm_smul, hc2]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
  rw [e]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le n0 n1) n2) n3)
    n4).trans ?_
  have h5 : lam⁻¹ * lam⁻¹ ≤ lam⁻¹ := by
    calc lam⁻¹ * lam⁻¹ ≤ lam⁻¹ * 1 := mul_le_mul_of_nonneg_left hli1 hli
      _ = lam⁻¹ := mul_one _
  rw [div_eq_mul_inv (5 * B + 3) lam]
  nlinarith

/-- One side of the two-ended Split. Let $`\iota` be an isometry on which polynomials of $`S` of degree
less than $`d` act as those of $`t` up to $`\eta\|p\|_1`, $`P` a contraction, and $`B \ge 2` a
bound for all powers of $`t`. If $`\|W - \iota\,t^2P\| \le \omega`, then for every polynomial $`r` of
degree less than $`d` with $`\|r\|_1 \le \theta`,
$$`\|r(S)W - \iota\,(X^2r)(t)\,P\| \le \theta(B + 1)\omega + \eta\theta B.` -/
@[blueprint]
theorem split_side_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {t : K →L[ℂ] K} {d : ℕ} (S : E →L[ℂ] E) (ι : K →ₗᵢ[ℂ] E) (P : E →L[ℂ] K) (η B θ ω : ℝ)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hB2 : 2 ≤ B) (hB : ∀ k, ‖t ^ k‖ ≤ B)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (poly_le : ∀ p : ℂ[X], p.natDegree < d →
      ‖aeval S p‖ ≤ max ‖aeval t p‖ (2 * l1 p) + η * l1 p)
    (spill : ∀ p : ℂ[X], p.natDegree < d → ∀ v : K,
      ‖aeval S p (ι v) - ι (aeval t p v)‖ ≤ η * l1 p * ‖v‖)
    (r : ℂ[X]) (hr : r.natDegree < d) (hl1 : l1 r ≤ θ)
    (W : E →L[ℂ] E) (hW : ‖W - ι.toContinuousLinearMap ∘L (t ^ 2) ∘L P‖ ≤ ω) :
    ‖aeval S r * W - ι.toContinuousLinearMap ∘L aeval t (X ^ 2 * r) ∘L P‖
      ≤ θ * (B + 1) * ω + η * θ * B := by
  have hl0 : 0 ≤ l1 r := l1_nonneg r
  have hθ0 : 0 ≤ θ := hl0.trans hl1
  have htr : ‖aeval t r‖ ≤ l1 r * B := norm_aeval_le_of_pow_le t B d (fun k _ => hB k) r hr
  have hSr : ‖aeval S r‖ ≤ θ * (B + 1) := by
    refine (poly_le r hr).trans ?_
    have h1 : max ‖aeval t r‖ (2 * l1 r) ≤ l1 r * B := max_le htr (by nlinarith)
    have h2 : η * l1 r ≤ l1 r := by nlinarith
    nlinarith
  have e : aeval S r * W - ι.toContinuousLinearMap ∘L aeval t (X ^ 2 * r) ∘L P =
      aeval S r * (W - ι.toContinuousLinearMap ∘L (t ^ 2) ∘L P) +
      (aeval S r * (ι.toContinuousLinearMap ∘L (t ^ 2) ∘L P) -
        ι.toContinuousLinearMap ∘L aeval t (X ^ 2 * r) ∘L P) := by
    rw [mul_sub]; abel
  have n1 : ‖aeval S r * (W - ι.toContinuousLinearMap ∘L (t ^ 2) ∘L P)‖ ≤ θ * (B + 1) * ω :=
    (norm_mul_le _ _).trans (mul_le_mul hSr hW (norm_nonneg _) (by positivity))
  have n2 : ‖aeval S r * (ι.toContinuousLinearMap ∘L (t ^ 2) ∘L P) -
        ι.toContinuousLinearMap ∘L aeval t (X ^ 2 * r) ∘L P‖ ≤ η * θ * B := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hmul : aeval t (X ^ 2 * r) = aeval t r * t ^ 2 := by
      rw [mul_comm, map_mul, map_pow, aeval_X]
    have e2 : (aeval S r * (ι.toContinuousLinearMap ∘L (t ^ 2) ∘L P) -
        ι.toContinuousLinearMap ∘L aeval t (X ^ 2 * r) ∘L P) x =
        aeval S r (ι ((t ^ 2) (P x))) - ι (aeval t r ((t ^ 2) (P x))) := by
      rw [hmul]
      rfl
    rw [e2]
    have h3 : ‖(t ^ 2) (P x)‖ ≤ B * ‖x‖ :=
      ((t ^ 2).le_opNorm_of_le (hP x)).trans
        (mul_le_mul_of_nonneg_right (hB 2) (norm_nonneg _))
    calc ‖aeval S r (ι ((t ^ 2) (P x))) - ι (aeval t r ((t ^ 2) (P x)))‖
        ≤ η * l1 r * ‖(t ^ 2) (P x)‖ := spill r hr _
      _ ≤ η * θ * (B * ‖x‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl1 hη) h3 (norm_nonneg _) (by positivity)
      _ = η * θ * B * ‖x‖ := by ring
  rw [e]
  exact norm_add_le_of_le n1 n2

end Key

/-! ### The two-ended step -/

section AStep

variable {t : K →L[ℂ] K} {d : ℕ} {lam η : ℝ} (O : AOut K t d lam η)

/-- `√2`, as a complex number. -/
local notation "rt2" => ((Real.sqrt 2 : ℝ) : ℂ)

private theorem rt2_ne_zero : rt2 ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt 2 := by positivity
  exact_mod_cast this.ne'

private theorem rt2_mul_self : rt2 * rt2 = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem AOut.P0_ι0 (v : K) : O.P0 (O.ι0 v) = v := by
  refine ext_inner_left ℂ fun u => ?_
  rw [← O.adj0, O.ι0.inner_map_map]

theorem AOut.P0_ιF (v : K) : O.P0 (O.ιF v) = 0 := by
  refine ext_inner_left ℂ fun u => ?_
  rw [← O.adj0, O.orth, inner_zero_right]

theorem AOut.PF_ιF (v : K) : O.PF (O.ιF v) = v := by
  refine ext_inner_left ℂ fun u => ?_
  rw [← O.adjF, O.ιF.inner_map_map]

theorem AOut.PF_ι0 (v : K) : O.PF (O.ι0 v) = 0 := by
  refine ext_inner_left ℂ fun u => ?_
  rw [← O.adjF, ← inner_conj_symm, O.orth, map_zero, inner_zero_right]

theorem AOut.inner_ι0 (x : O.E) (v : K) : ⟪x, O.ι0 v⟫_ℂ = ⟪O.P0 x, v⟫_ℂ := by
  rw [← inner_conj_symm, O.adj0, inner_conj_symm]

theorem AOut.inner_ιF (x : O.E) (v : K) : ⟪x, O.ιF v⟫_ℂ = ⟪O.PF x, v⟫_ℂ := by
  rw [← inner_conj_symm, O.adjF, inner_conj_symm]

/-- The two copies are orthogonal: `‖ι0 a + ιF b‖² = ‖a‖² + ‖b‖²`. -/
theorem AOut.norm_add_sq (a b : K) : ‖O.ι0 a + O.ιF b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [_root_.norm_add_sq (𝕜 := ℂ), O.orth]
  simp

/-- Bessel/Pythagoras for the two copies: `‖P0 x‖² + ‖PF x‖² ≤ ‖x‖²`. -/
theorem AOut.pyth (x : O.E) : ‖O.P0 x‖ ^ 2 + ‖O.PF x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  set y := O.ι0 (O.P0 x) + O.ιF (O.PF x) with hy
  have hy2 : ‖y‖ ^ 2 = ‖O.P0 x‖ ^ 2 + ‖O.PF x‖ ^ 2 := O.norm_add_sq _ _
  have hre : (⟪y, x⟫_ℂ).re = ‖y‖ ^ 2 := by
    rw [hy2, hy, inner_add_left, O.adj0, O.adjF, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have := norm_le_of_re_inner_eq_sq hre
  rw [← hy2]
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

theorem AOut.norm_P0_le (x : O.E) : ‖O.P0 x‖ ≤ ‖x‖ := by
  have h := O.pyth x
  have h2 : ‖O.P0 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖O.PF x‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem AOut.norm_PF_le (x : O.E) : ‖O.PF x‖ ≤ ‖x‖ := by
  have h := O.pyth x
  have h2 : ‖O.PF x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖O.P0 x‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- The diagonal embedding $`V = \tfrac1{\sqrt2}(\iota_0 + \iota_F)` of the two-ended step. -/
@[blueprint]
def AOut.V : K →ₗᵢ[ℂ] O.E where
  toLinearMap := rt2⁻¹ • (O.ι0.toLinearMap + O.ιF.toLinearMap)
  norm_map' := fun v => by
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearIsometry.coe_toLinearMap]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have h := O.norm_add_sq v v
    have h2 : ‖O.ι0 v + O.ιF v‖ = Real.sqrt 2 * ‖v‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (O.ι0 v + O.ιF v)), h, ← two_mul,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg v)]
    rw [h2, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem AOut.V_apply (v : K) : O.V v = rt2⁻¹ • (O.ι0 v + O.ιF v) := rfl

/-- `V⁻ = √2 P0`. -/
def AOut.Vm : O.E →L[ℂ] K := rt2 • O.P0

/-- `V⁺ = √2 PF`. -/
def AOut.Vp : O.E →L[ℂ] K := rt2 • O.PF

theorem AOut.Vm_apply (x : O.E) : O.Vm x = rt2 • O.P0 x := rfl

theorem AOut.Vp_apply (x : O.E) : O.Vp x = rt2 • O.PF x := rfl

theorem AOut.Vm_V (b : K) : O.Vm (O.V b) = b := by
  rw [O.Vm_apply, O.V_apply, map_smul, map_add, O.P0_ι0, O.P0_ιF, add_zero, smul_smul,
    mul_inv_cancel₀ rt2_ne_zero, one_smul]

theorem AOut.Vp_V (b : K) : O.Vp (O.V b) = b := by
  rw [O.Vp_apply, O.V_apply, map_smul, map_add, O.PF_ι0, O.PF_ιF, zero_add, smul_smul,
    mul_inv_cancel₀ rt2_ne_zero, one_smul]

theorem AOut.pyth_V (x : O.E) : (‖O.Vm x‖ ^ 2 + ‖O.Vp x‖ ^ 2) / 2 ≤ ‖x‖ ^ 2 := by
  rw [O.Vm_apply, O.Vp_apply, norm_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [O.pyth x]

/-- If `L` intertwines `M` on both copies up to `a`, it intertwines `M` along `V` up to `2 a`
(indeed up to `√2 a`). -/
theorem AOut.norm_V_intertwine_le (L : O.E →L[ℂ] O.E) (M : K →L[ℂ] K) (a : ℝ)
    (h0 : ∀ v, ‖L (O.ι0 v) - O.ι0 (M v)‖ ≤ a * ‖v‖)
    (hF : ∀ v, ‖L (O.ιF v) - O.ιF (M v)‖ ≤ a * ‖v‖) (v : K) :
    ‖L (O.V v) - O.V (M v)‖ ≤ 2 * a * ‖v‖ := by
  have e : L (O.V v) - O.V (M v) =
      rt2⁻¹ • ((L (O.ι0 v) - O.ι0 (M v)) + (L (O.ιF v) - O.ιF (M v))) := by
    rw [O.V_apply, O.V_apply, map_smul, map_add]
    module
  rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have h1 : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  have h2 : ‖(L (O.ι0 v) - O.ι0 (M v)) + (L (O.ιF v) - O.ιF (M v))‖ ≤ a * ‖v‖ + a * ‖v‖ :=
    norm_add_le_of_le (h0 v) (hF v)
  calc (Real.sqrt 2)⁻¹ * ‖(L (O.ι0 v) - O.ι0 (M v)) + (L (O.ιF v) - O.ιF (M v))‖
      ≤ 1 * (a * ‖v‖ + a * ‖v‖) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 2 * a * ‖v‖ := by ring

/-- The step data of the two-ended step: $`V = \tfrac1{\sqrt2}(\iota_0 + \iota_F)`,
$`V^- = \sqrt2\,P_0`, $`V^+ = \sqrt2\,P_F`, and error $`2\eta`. Then (T3) holds, and (T1), (T2) hold
with error $`2\eta`. -/
@[blueprint]
def AOut.stepData (hη : 0 < η) : StepData K t d where
  E := O.E
  S := O.S
  Q := O.Q
  V := O.V
  Vm := O.Vm
  Vp := O.Vp
  η := 2 * η
  block := O.block
  lt := O.lt
  η_pos := by positivity
  norm_S := O.norm_S.trans (by linarith)
  inter := fun v => O.norm_V_intertwine_le O.S t η O.inter0 O.interF v
  poly_le := fun p hp => (O.poly_le p hp).trans (by nlinarith [l1_nonneg p])
  spill := fun p hp v => by
    have := O.norm_V_intertwine_le (aeval O.S p) (aeval t p) (η * l1 p) (O.spill0 p hp)
      (O.spillF p hp) v
    calc ‖aeval O.S p (O.V v) - O.V (aeval t p v)‖ ≤ 2 * (η * l1 p) * ‖v‖ := this
      _ = 2 * η * l1 p * ‖v‖ := by ring
  Vm_V := O.Vm_V
  Vp_V := O.Vp_V
  pyth := O.pyth_V

/-- The target operator $`T_0 = \iota_F A^+ P_F + \iota_0 A^- P_0` of the two-ended Split. Its sesquilinear
form is the average required in (T5). -/
@[blueprint]
def AOut.T₀ (Ap Am : K →L[ℂ] K) : O.E →L[ℂ] O.E :=
  O.ιF.toContinuousLinearMap ∘L Ap ∘L O.PF + O.ι0.toContinuousLinearMap ∘L Am ∘L O.P0

theorem AOut.T₀_apply (Ap Am : K →L[ℂ] K) (x : O.E) :
    O.T₀ Ap Am x = O.ιF (Ap (O.PF x)) + O.ι0 (Am (O.P0 x)) := rfl

theorem AOut.norm_T₀_le (Ap Am : K →L[ℂ] K) (hAp : ‖Ap‖ ≤ 1) (hAm : ‖Am‖ ≤ 1) :
    ‖O.T₀ Ap Am‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have h1 : ‖Ap (O.PF x)‖ ≤ ‖O.PF x‖ := by
    simpa using Ap.le_of_opNorm_le hAp (O.PF x)
  have h2 : ‖Am (O.P0 x)‖ ≤ ‖O.P0 x‖ := by
    simpa using Am.le_of_opNorm_le hAm (O.P0 x)
  have h3 : ‖O.T₀ Ap Am x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [O.T₀_apply, add_comm, O.norm_add_sq]
    have := O.pyth x
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

theorem AOut.inner_T₀ (Ap Am : K →L[ℂ] K) (v w : O.E) :
    ⟪w, O.T₀ Ap Am v⟫_ℂ = (⟪O.Vp w, Ap (O.Vp v)⟫_ℂ + ⟪O.Vm w, Am (O.Vm v)⟫_ℂ) / 2 := by
  rw [O.T₀_apply, inner_add_right, O.inner_ιF, O.inner_ι0, O.Vp_apply, O.Vp_apply, O.Vm_apply,
    O.Vm_apply, map_smul, map_smul, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  linear_combination
    (-(⟪O.PF w, Ap (O.PF v)⟫_ℂ + ⟪O.P0 w, Am (O.P0 v)⟫_ℂ) / 2) * rt2_mul_self

/-- *Split for the two-ended step*, operator form. Let $`B \ge 2` bound all powers of $`t`, and
$`A^\pm = (X^2r_\pm)(t) \in \mathcal C(t, d, \theta)`. With $`W = \lambda^{-1}S^\pi` and
$`W_\pm = \tfrac12(W^2 \pm SW)`, we have $`W_+ \approx \iota_F\,t^2P_F` and
$`W_- \approx \iota_0\,t^2P_0`, and the operator $`r_+(S)W_+ + r_-(S)W_-`, normalised, is an element
$`G \in \mathcal C(S, Q, 2\theta/\lambda)` with
$$`\|G - T_0\| \le 4\theta\Bigl((B + 1)\Bigl(\frac{5B + 3}{\lambda} + \eta B\Bigr) + \eta B\Bigr).`
It is $`g(S)` for the polynomial
$`g = \tfrac12 r_+(\lambda^{-2}X^{2\pi} + \lambda^{-1}X^{\pi+1}) + \tfrac12 r_-(\lambda^{-2}X^{2\pi} - \lambda^{-1}X^{\pi+1})`,
which is divisible by $`X^2` and has $`\|g\|_1 \le 2\theta/\lambda`. -/
@[blueprint]
theorem AOut.exists_split (hlam : 1 ≤ lam) (hη : 0 < η) (hη1 : η ≤ 1) (B : ℝ) (hB2 : 2 ≤ B)
    (hB : ∀ k, ‖t ^ k‖ ≤ B) (θ : ℝ) (Ap Am : K →L[ℂ] K) (hAp : Ap ∈ Cls t d θ)
    (hAm : Am ∈ Cls t d θ) :
    ∃ G ∈ Cls O.S O.Q (2 * θ / lam),
      ‖G - O.T₀ Ap Am‖ ≤ 4 * θ * ((B + 1) * ((5 * B + 3) / lam + η * B) + η * B) := by
  obtain ⟨pp, hpp2, hppd, hppl, rfl, hApn⟩ := hAp
  obtain ⟨pm, hpm2, hpmd, hpml, rfl, hAmn⟩ := hAm
  obtain ⟨rp, rfl⟩ := hpp2
  obtain ⟨rm, rfl⟩ := hpm2
  rw [l1_X_pow_mul] at hppl hpml
  have hrpd : rp.natDegree < d := by
    by_cases h : rp = 0
    · rw [h, natDegree_zero]; exact lt_of_le_of_lt (Nat.zero_le _) hppd
    · rw [natDegree_X_pow_mul 2 h] at hppd; omega
  have hrmd : rm.natDegree < d := by
    by_cases h : rm = 0
    · rw [h, natDegree_zero]; exact lt_of_le_of_lt (Nat.zero_le _) hpmd
    · rw [natDegree_X_pow_mul 2 h] at hpmd; omega
  have hθ0 : 0 ≤ θ := (l1_nonneg _).trans hppl
  have hlam0 : 0 < lam := by linarith
  have hB1 : ‖t‖ ≤ B := by simpa using hB 1
  have hB0 : 0 ≤ B := by linarith
  have ht2 : ∀ y : K, (t ^ 2) y = t (t y) := fun y => by rw [pow_two]; rfl
  have htP : ∀ x : O.E, ‖t (O.PF x)‖ ≤ B * ‖x‖ := fun x =>
    (t.le_opNorm_of_le (O.norm_PF_le x)).trans (mul_le_mul_of_nonneg_right hB1 (norm_nonneg _))
  have htP0 : ∀ x : O.E, ‖t (O.P0 x)‖ ≤ B * ‖x‖ := fun x =>
    (t.le_opNorm_of_le (O.norm_P0_le x)).trans (mul_le_mul_of_nonneg_right hB1 (norm_nonneg _))
  set c : ℂ := ((lam : ℝ) : ℂ)⁻¹ with hc
  have hcn : ‖c‖ = lam⁻¹ := by
    rw [hc, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
  -- the operators: `S ^ P = lam • τ + Z`, `τ² = DF + D0`, `S τ ≈ DF − D0`
  let τ : O.E →L[ℂ] O.E :=
    O.ιF.toContinuousLinearMap ∘L t ∘L O.PF - O.ι0.toContinuousLinearMap ∘L t ∘L O.P0
  let DF : O.E →L[ℂ] O.E := O.ιF.toContinuousLinearMap ∘L (t ^ 2) ∘L O.PF
  let D0 : O.E →L[ℂ] O.E := O.ι0.toContinuousLinearMap ∘L (t ^ 2) ∘L O.P0
  let Z : O.E →L[ℂ] O.E := O.S ^ O.P - (lam : ℂ) • τ
  have hτx : ∀ y, τ y = O.ιF (t (O.PF y)) - O.ι0 (t (O.P0 y)) := fun y => rfl
  have hZn : ‖Z‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => O.pow_P x
  have hW : c • O.S ^ O.P = τ + c • Z := by
    have h1 : c * (lam : ℂ) = 1 := by
      rw [hc]; exact inv_mul_cancel₀ (by exact_mod_cast hlam0.ne')
    have h2 : c • Z = c • O.S ^ O.P - τ := by
      show c • (O.S ^ O.P - (lam : ℂ) • τ) = _
      rw [smul_sub, smul_smul, h1, one_smul]
    rw [h2]; abel
  have hττ : τ * τ = DF + D0 := by
    ext x
    have e1 : (τ * τ) x = τ (τ x) := rfl
    have e2 : (DF + D0) x = O.ιF ((t ^ 2) (O.PF x)) + O.ι0 ((t ^ 2) (O.P0 x)) := rfl
    rw [e1, e2, hτx (τ x), hτx x]
    simp only [map_sub, O.PF_ιF, O.PF_ι0, O.P0_ιF, O.P0_ι0, sub_zero, zero_sub, map_neg,
      sub_neg_eq_add, ht2]
  have hSτ : ‖O.S * τ - (DF - D0)‖ ≤ 2 * η * B := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have e1 : (O.S * τ - (DF - D0)) x = O.S (τ x) -
        (O.ιF ((t ^ 2) (O.PF x)) - O.ι0 ((t ^ 2) (O.P0 x))) := rfl
    have e2 : O.S (τ x) - (O.ιF ((t ^ 2) (O.PF x)) - O.ι0 ((t ^ 2) (O.P0 x))) =
        (O.S (O.ιF (t (O.PF x))) - O.ιF (t (t (O.PF x)))) -
        (O.S (O.ι0 (t (O.P0 x))) - O.ι0 (t (t (O.P0 x)))) := by
      rw [hτx, map_sub, ht2, ht2]; abel
    rw [e1, e2]
    have n1 := O.interF (t (O.PF x))
    have n2 := O.inter0 (t (O.P0 x))
    have m1 := mul_le_mul_of_nonneg_left (htP x) hη.le
    have m2 := mul_le_mul_of_nonneg_left (htP0 x) hη.le
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hτn : ‖τ‖ ≤ 2 * B := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [hτx]
    refine (norm_sub_le _ _).trans ?_
    rw [O.ιF.norm_map, O.ι0.norm_map]
    linarith [htP x, htP0 x]
  have hSn : ‖O.S‖ ≤ B + 1 := by
    refine O.norm_S.trans ?_
    have : max ‖t‖ 2 ≤ B := max_le hB1 hB2
    linarith
  -- the polynomials `w₊`, `w₋` with `w_±(S) = (W² ± S W)/2`, `W = lam⁻¹ S ^ P = τ + lam⁻¹ Z`
  let wp : ℂ[X] := (c * c / 2) • X ^ (2 * O.P) + (c / 2) • X ^ (O.P + 1)
  let wm : ℂ[X] := (c * c / 2) • X ^ (2 * O.P) + (-(c / 2)) • X ^ (O.P + 1)
  have hWp : aeval O.S wp =
      (1 / 2 : ℂ) • ((τ + c • Z) * (τ + c • Z) + O.S * (τ + c • Z)) := by
    rw [← hW]
    simp only [wp, map_add, map_smul, map_pow, aeval_X, smul_mul_assoc, mul_smul_comm,
      ← pow_add, ← pow_succ', ← two_mul]
    module
  have hWm : aeval O.S wm =
      (1 / 2 : ℂ) • ((τ + c • Z) * (τ + c • Z) + (-O.S) * (τ + c • Z)) := by
    rw [← hW]
    simp only [wm, map_add, map_smul, map_pow, aeval_X, smul_mul_assoc, mul_smul_comm,
      neg_mul, ← pow_add, ← pow_succ', ← two_mul]
    module
  have hp := split_key_bound O.S τ Z DF D0 c B (2 * η * B) lam hB0 hlam hcn hττ hSτ hτn hZn hSn
  have hm := split_key_bound (-O.S) τ Z D0 DF c B (2 * η * B) lam hB0 hlam hcn
    (by rw [hττ, add_comm])
    (by
      have : -O.S * τ - (D0 - DF) = -(O.S * τ - (DF - D0)) := by rw [neg_mul]; abel
      rw [this, norm_neg]; exact hSτ)
    hτn hZn (by rwa [norm_neg])
  rw [← hWp] at hp
  rw [← hWm] at hm
  have hω : 2 * η * B / 2 + (5 * B + 3) / lam = (5 * B + 3) / lam + η * B := by ring
  rw [hω] at hp hm
  have sp := split_side_bound O.S O.ιF O.PF η B θ ((5 * B + 3) / lam + η * B) hη.le hη1 hB2 hB
    O.norm_PF_le O.poly_le O.spillF rp hrpd hppl (aeval O.S wp) hp
  have sm := split_side_bound O.S O.ι0 O.P0 η B θ ((5 * B + 3) / lam + η * B) hη.le hη1 hB2 hB
    O.norm_P0_le O.poly_le O.spill0 rm hrmd hpml (aeval O.S wm) hm
  -- the polynomial `g = r₊ w₊ + r₋ w₋`
  let g : ℂ[X] := rp * wp + rm * wm
  have hgS : aeval O.S g - O.T₀ (aeval t (X ^ 2 * rp)) (aeval t (X ^ 2 * rm)) =
      (aeval O.S rp * aeval O.S wp -
        O.ιF.toContinuousLinearMap ∘L aeval t (X ^ 2 * rp) ∘L O.PF) +
      (aeval O.S rm * aeval O.S wm -
        O.ι0.toContinuousLinearMap ∘L aeval t (X ^ 2 * rm) ∘L O.P0) := by
    simp only [g, map_add, map_mul, AOut.T₀]
    abel
  have happ : ‖aeval O.S g - O.T₀ (aeval t (X ^ 2 * rp)) (aeval t (X ^ 2 * rm))‖
      ≤ 2 * θ * ((B + 1) * ((5 * B + 3) / lam + η * B) + η * B) := by
    rw [hgS]
    exact (norm_add_le_of_le sp sm).trans (le_of_eq (by ring))
  have hP1 : 2 ≤ 2 * O.P := by have := O.P_pos; omega
  have hP2 : 2 ≤ O.P + 1 := by have := O.P_pos; omega
  have hX2wp : X ^ 2 ∣ wp :=
    dvd_add (dvd_smul_of_dvd _ (pow_dvd_pow X hP1)) (dvd_smul_of_dvd _ (pow_dvd_pow X hP2))
  have hX2wm : X ^ 2 ∣ wm :=
    dvd_add (dvd_smul_of_dvd _ (pow_dvd_pow X hP1)) (dvd_smul_of_dvd _ (pow_dvd_pow X hP2))
  have hX2g : X ^ 2 ∣ g :=
    dvd_add (dvd_mul_of_dvd_right hX2wp _) (dvd_mul_of_dvd_right hX2wm _)
  have hli : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam0.le
  have hli1 : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
  have hc2 : ‖c / 2‖ = lam⁻¹ / 2 := by rw [norm_div, hcn]; simp
  have hcc : ‖c * c / 2‖ = lam⁻¹ * lam⁻¹ / 2 := by rw [norm_div, norm_mul, hcn]; simp
  have hll : lam⁻¹ * lam⁻¹ ≤ lam⁻¹ := by
    calc lam⁻¹ * lam⁻¹ ≤ lam⁻¹ * 1 := mul_le_mul_of_nonneg_left hli1 hli
      _ = lam⁻¹ := mul_one _
  have hl1wp : l1 wp ≤ lam⁻¹ := by
    refine (l1_add_le _ _).trans ?_
    rw [l1_smul, l1_smul, l1_X_pow, l1_X_pow, hc2, hcc]
    linarith
  have hl1wm : l1 wm ≤ lam⁻¹ := by
    refine (l1_add_le _ _).trans ?_
    rw [l1_smul, l1_smul, l1_X_pow, l1_X_pow, norm_neg, hc2, hcc]
    linarith
  have hl1g : l1 g ≤ 2 * θ / lam := by
    refine (l1_add_le _ _).trans ?_
    have h1 : l1 (rp * wp) ≤ θ * lam⁻¹ :=
      (l1_mul_le _ _).trans (mul_le_mul hppl hl1wp (l1_nonneg _) hθ0)
    have h2 : l1 (rm * wm) ≤ θ * lam⁻¹ :=
      (l1_mul_le _ _).trans (mul_le_mul hpml hl1wm (l1_nonneg _) hθ0)
    rw [div_eq_mul_inv]
    linarith
  have hQ : 0 < O.Q := lt_of_le_of_lt (Nat.zero_le _) O.lt
  obtain ⟨G, hG, hGT⟩ := exists_mem_Cls_of_approx O.S O.Q O.block.pow_eq_zero hQ g hX2g
    (2 * θ / lam) (2 * θ * ((B + 1) * ((5 * B + 3) / lam + η * B) + η * B)) (by positivity) hl1g
    (O.T₀ (aeval t (X ^ 2 * rp)) (aeval t (X ^ 2 * rm))) (O.norm_T₀_le _ _ hApn hAmn) happ
  exact ⟨G, hG, hGT.trans (le_of_eq (by ring))⟩

/-- *Split for the two-ended step.* From $`\mathcal C(t, d, \theta)` to
$`\mathcal C(S, Q, 2\theta/\lambda)`, with error
$`\gamma = 4\theta\bigl((B + 1)(\frac{5B + 3}{\lambda} + \eta B) + \eta B\bigr)`. Both
$`2\theta/\lambda` and $`\gamma` are as small as we wish for $`\lambda` large and $`\eta` small. -/
@[blueprint]
theorem AOut.hasSplit (hlam : 1 ≤ lam) (hη : 0 < η) (hη1 : η ≤ 1) (B : ℝ) (hB2 : 2 ≤ B)
    (hB : ∀ k, ‖t ^ k‖ ≤ B) (θ : ℝ) :
    (O.stepData hη).HasSplit θ (2 * θ / lam)
      (4 * θ * ((B + 1) * ((5 * B + 3) / lam + η * B) + η * B)) := by
  intro Ap Am hAp hAm
  obtain ⟨G, hG, hGT⟩ := O.exists_split hlam hη hη1 B hB2 hB θ Ap Am hAp hAm
  refine ⟨G, hG, fun (v w : O.E) => ?_⟩
  have h := norm_inner_sub_inner_le G (O.T₀ Ap Am) _ hGT v w
  rw [O.inner_T₀] at h
  exact h

/-- *Reach for the two-ended step.* In every class $`\mathcal C(S, Q, \theta')` with $`\theta' > 0`, the
step data has Reach with some constant $`\mu > 0`: by qualitative Reach,
{name}`exists_mem_Cls_re_pos` and {name}`exists_reach_const_of_pos`. -/
@[blueprint]
theorem AOut.exists_hasReach (hη : 0 < η) (θ' : ℝ) (hθ' : 0 < θ') :
    ∃ μ : ℝ, 0 < μ ∧ (O.stepData hη).HasReach θ' μ := by
  have hQ : 0 < O.Q := lt_of_le_of_lt (Nat.zero_le _) O.lt
  have hq : ∀ ξ ζ : O.E, O.Vm ξ ≠ 0 → O.Vp ζ ≠ 0 →
      ∃ A ∈ Cls O.S O.Q θ', 0 < (⟪ζ, A ξ⟫_ℂ).re := by
    intro ξ ζ hξ hζ
    have h0 : O.P0 ξ ≠ 0 := fun h => hξ (by rw [O.Vm_apply, h, smul_zero])
    have hF : O.PF ζ ≠ 0 := fun h => hζ (by rw [O.Vp_apply, h, smul_zero])
    obtain ⟨A, hA, hne⟩ := O.reach ξ ζ h0 hF
    exact exists_mem_Cls_re_pos O.S O.Q O.block.pow_eq_zero hQ θ' hθ' hA hne
  obtain ⟨μ, hμ, h⟩ := exists_reach_const_of_pos (Cls O.S O.Q θ') O.Vm O.Vp hq
  exact ⟨μ, hμ, h⟩

end AStep

/-! ### The conversion step -/

section CStep

variable {t : K →L[ℂ] K} {d : ℕ} {α β : ℂ} {η : ℝ} (O : COut K t d α β η)

theorem COut.Pr_ι (v : K) : O.Pr (O.ι v) = v := by
  refine ext_inner_left ℂ fun u => ?_
  rw [← O.adj, O.ι.inner_map_map]

theorem COut.norm_Pr_le (x : O.E) : ‖O.Pr x‖ ≤ ‖x‖ := by
  have hre : (⟪O.ι (O.Pr x), x⟫_ℂ).re = ‖O.ι (O.Pr x)‖ ^ 2 := by
    rw [O.adj, inner_self_eq_norm_sq_to_K, O.ι.norm_map]
    norm_cast
  have := norm_le_of_re_inner_eq_sq hre
  rwa [O.ι.norm_map] at this

theorem COut.inner_ι (x : O.E) (v : K) : ⟪x, O.ι v⟫_ℂ = ⟪O.Pr x, v⟫_ℂ := by
  rw [← inner_conj_symm, O.adj, inner_conj_symm]

/-- The step data of the conversion step: $`V = \iota`, $`V^- = V^+ = \iota^*`, and error $`\eta`; here
(T3) is Bessel's inequality. -/
@[blueprint]
def COut.stepData (hη : 0 < η) : StepData K t d where
  E := O.E
  S := O.S
  Q := O.Q
  V := O.ι
  Vm := O.Pr
  Vp := O.Pr
  η := η
  block := O.block
  lt := O.lt
  η_pos := hη
  norm_S := O.norm_S
  inter := O.inter
  poly_le := O.poly_le
  spill := O.spill
  Vm_V := O.Pr_ι
  Vp_V := O.Pr_ι
  pyth := fun v => by
    have := pow_le_pow_left₀ (norm_nonneg _) (O.norm_Pr_le v) 2
    linarith

/-- *Split for the conversion step*, from $`\mathcal C(t, d, \theta)` to $`\mathcal C(S, Q, \theta)` with
error $`6\theta`. For $`A^\pm = q_\pm(t)` let $`\bar q = \tfrac12(q_+ + q_-)`; by the bound off the
copy, $`\bar q(S)` differs from $`\iota\,\bar q(t)\,\iota^*` by at most
$`(2 + \eta)\|\bar q\|_1 \le 3\theta`, and $`\bar q(S)/(1 + 3\theta)` is the required element. The
same polynomial is used on the copy and off it, so the error is controlled only by the $`\ell^1`
norm. -/
@[blueprint]
theorem COut.hasSplit (hη : 0 < η) (hη1 : η ≤ 1) (θ : ℝ) :
    (O.stepData hη).HasSplit θ θ (6 * θ) := by
  intro Ap Am hAp hAm
  obtain ⟨pp, hpp2, hppd, hppl, rfl, hApn⟩ := hAp
  obtain ⟨pm, hpm2, hpmd, hpml, rfl, hAmn⟩ := hAm
  have hθ0 : 0 ≤ θ := (l1_nonneg _).trans hppl
  let q : ℂ[X] := (1 / 2 : ℂ) • (pp + pm)
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have hq2 : X ^ 2 ∣ q := dvd_smul_of_dvd _ (dvd_add hpp2 hpm2)
  have hqd : q.natDegree < d :=
    lt_of_le_of_lt (natDegree_smul_le _ _)
      (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hppd hpmd))
  have hql : l1 q ≤ θ := by
    have h1 : l1 q = 1 / 2 * l1 (pp + pm) := by rw [← hhalf]; exact l1_smul _ _
    have h2 := l1_add_le pp pm
    rw [h1]; linarith
  have hqt : aeval t q = (1 / 2 : ℂ) • (aeval t pp + aeval t pm) := by
    simp only [q, map_smul, map_add]
  have hqn : ‖aeval t q‖ ≤ 1 := by
    rw [hqt, norm_smul, hhalf]
    have := norm_add_le (aeval t pp) (aeval t pm)
    linarith
  let T₀ : O.E →L[ℂ] O.E := O.ι.toContinuousLinearMap ∘L aeval t q ∘L O.Pr
  have hT₀x : ∀ x, T₀ x = O.ι (aeval t q (O.Pr x)) := fun x => rfl
  have hT₀n : ‖T₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [hT₀x, O.ι.norm_map]
    exact ((aeval t q).le_of_opNorm_le hqn _).trans
      (mul_le_mul_of_nonneg_left (O.norm_Pr_le x) zero_le_one)
  have happ : ‖aeval O.S q - T₀‖ ≤ 3 * θ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have e1 : (aeval O.S q - T₀) x = aeval O.S q x - O.ι (aeval t q (O.Pr x)) := rfl
    rw [e1]
    refine (O.off_head q hqd x).trans ?_
    have : (2 + η) * l1 q ≤ 3 * θ := by nlinarith [l1_nonneg q]
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hQ : 0 < O.Q := lt_of_le_of_lt (Nat.zero_le _) O.lt
  obtain ⟨G, hG, hGT⟩ := exists_mem_Cls_of_approx O.S O.Q O.block.pow_eq_zero hQ q hq2 θ (3 * θ)
    (by positivity) hql T₀ hT₀n happ
  refine ⟨G, hG, fun (v w : O.E) => ?_⟩
  have h := norm_inner_sub_inner_le G T₀ _ hGT v w
  have e : ⟪w, T₀ v⟫_ℂ =
      (⟪O.Pr w, aeval t pp (O.Pr v)⟫_ℂ + ⟪O.Pr w, aeval t pm (O.Pr v)⟫_ℂ) / 2 := by
    rw [hT₀x, O.inner_ι, hqt, _root_.smul_apply, _root_.add_apply, inner_smul_right,
      inner_add_right]
    ring
  rw [e] at h
  calc ‖⟪w, G v⟫_ℂ - (⟪O.Pr w, aeval t pp (O.Pr v)⟫_ℂ + ⟪O.Pr w, aeval t pm (O.Pr v)⟫_ℂ) / 2‖
      ≤ 2 * (3 * θ) * ‖v‖ * ‖w‖ := h
    _ = 6 * θ * ‖v‖ * ‖w‖ := by ring

end CStep

end Hyp
