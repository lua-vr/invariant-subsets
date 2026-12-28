import Mathlib

/-!
# Random signs

The probabilistic step in the proof of Proposition 6.4(b) of `convex-ISP-05.tex`.
-/

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal

noncomputable section

namespace ConvexISP

/-- The interval $`[-1, 1]`. -/
abbrev SignI : Type := Icc (-1 : ℝ) 1

/-- The point $`0` of $`[-1, 1]`. -/
def SignI.zero : SignI := ⟨0, by norm_num⟩

@[simp] lemma SignI.coe_zero : (SignI.zero : ℝ) = 0 := rfl

instance : Nonempty SignI := ⟨SignI.zero⟩

/-- The uniform distribution on $`[-1, 1]`. -/
def signμ : Measure SignI := (2 : ℝ≥0∞)⁻¹ • Measure.comap (↑) (volume : Measure ℝ)

instance : IsProbabilityMeasure signμ := by
  refine ⟨?_⟩
  rw [signμ, Measure.smul_apply, comap_subtype_coe_apply measurableSet_Icc, image_univ,
    Subtype.range_coe, Real.volume_Icc, smul_eq_mul, show (1 : ℝ) - -1 = 2 by norm_num,
    ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel (by simp) (by simp)]

/-- For $`\xi` uniformly distributed in $`[-1, 1]`, $`|\beta + \xi/a| < \delta` has probability at
most $`\delta a`. -/
lemma signμ_le {a : ℝ} (ha : 0 < a) (β δ : ℝ) :
    signμ {t : SignI | |β + a⁻¹ * t| < δ} ≤ ENNReal.ofReal (δ * a) := by
  have hsub : ((↑) '' {t : SignI | |β + a⁻¹ * t| < δ} : Set ℝ) ⊆
      Ioo (a * (-δ - β)) (a * (δ - β)) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |β + a⁻¹ * t| < δ from ht)
    have e : (t : ℝ) = a * (a⁻¹ * t) := by rw [mul_inv_cancel_left₀ ha.ne']
    rw [e]
    exact ⟨mul_lt_mul_of_pos_left (by linarith) ha, mul_lt_mul_of_pos_left (by linarith) ha⟩
  rw [signμ, Measure.smul_apply, smul_eq_mul, comap_subtype_coe_apply measurableSet_Icc]
  refine (mul_le_mul_right (measure_mono hsub) _).trans ?_
  rw [Real.volume_Ioo, show a * (δ - β) - a * (-δ - β) = 2 * (δ * a) by ring,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- If, for every choice of the other coordinates, the $`i`th coordinate lies in a slice of $`A` of
probability at most $`\varepsilon`, then $`A` has probability at most $`\varepsilon`. -/
lemma pi_measure_le_of_slice {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*}
    [MeasurableSpace X] [Nonempty X] (μ : Measure X) [IsProbabilityMeasure μ] {A : Set (ι → X)}
    (hA : MeasurableSet A) (i : ι) (ε : ℝ≥0∞)
    (h : ∀ x : ι → X, μ {t | Function.update x i t ∈ A} ≤ ε) :
    Measure.pi (fun _ => μ) A ≤ ε := by
  classical
  let x₀ : ι → X := fun _ => Classical.arbitrary X
  rw [← lintegral_indicator_one hA, lintegral_eq_lmarginal_univ x₀,
    lmarginal_erase' _ (measurable_one.indicator hA) (Finset.mem_univ i)]
  calc _ ≤ (∫⋯∫⁻_Finset.univ.erase i, (fun _ => ε) ∂fun _ => μ) x₀ := by
        refine lmarginal_mono (fun x => ?_) x₀
        have hm : MeasurableSet {t | Function.update x i t ∈ A} := measurable_update x hA
        have e : (fun t => A.indicator (1 : (ι → X) → ℝ≥0∞) (Function.update x i t)) =
            {t | Function.update x i t ∈ A}.indicator 1 := by
          ext t; simp [indicator]
        simp only [e]
        rw [lintegral_indicator_one hm]
        exact h x
    _ = ε := by simp [lmarginal]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The probabilistic step of Proposition 6.4(b): if $`u_n \ne 0` and
$`\sum_n \|u_n\|^{-1/2} < \infty`, there are $`y \in H` and $`\delta > 0` with
$`|\operatorname{Re}\langle u_n, y\rangle| \ge \delta` for all $`n`.

As in the paper, $`y = \sum_n a_n\xi_n u_n/\|u_n\|` with $`a_n = \|u_n\|^{-1/2}` and
$`\xi_n \in [-1, 1]`. For finitely many $`n` the $`\xi_n` are chosen at random, the others being
$`0`; the compactness of $`[-1, 1]^{\mathbb N}` then gives all $`n`. -/
theorem exists_forall_le_abs_re_inner {u : ℕ → H} (hu : ∀ n, u n ≠ 0)
    (hsum : Summable fun n => (√‖u n‖)⁻¹) :
    ∃ y : H, ∃ δ > 0, ∀ n, δ ≤ |(⟪y, u n⟫_ℂ).re| := by
  classical
  set a : ℕ → ℝ := fun n => (√‖u n‖)⁻¹ with ha
  have hsq : ∀ n, 0 < √‖u n‖ := fun n => Real.sqrt_pos.2 (norm_pos_iff.2 (hu n))
  have ha0 : ∀ n, 0 < a n := fun n => inv_pos.2 (hsq n)
  -- the terms of the series, and its sum
  let v : ℕ → SignI → H := fun n t => ((a n * t / ‖u n‖ : ℝ) : ℂ) • u n
  have hv : ∀ n t, ‖v n t‖ ≤ a n := by
    intro n t
    have h0 : ‖u n‖ ≠ 0 := norm_ne_zero_iff.2 (hu n)
    rw [norm_smul, Complex.norm_real, norm_div, norm_norm, div_mul_cancel₀ _ h0, norm_mul,
      Real.norm_of_nonneg (ha0 n).le]
    exact mul_le_of_le_one_right (ha0 n).le (abs_le.2 t.2)
  have hvs : ∀ ξ : ℕ → SignI, Summable fun n => v n (ξ n) := fun ξ =>
    Summable.of_norm_bounded hsum fun n => hv n _
  let y : (ℕ → SignI) → H := fun ξ => ∑' n, v n (ξ n)
  have hvc : ∀ n, Continuous (v n) := fun n => by fun_prop
  have hy : Continuous y := continuous_tsum (fun n => (hvc n).comp (continuous_apply n)) hsum
    fun n ξ => hv n _
  let g : ℕ → (ℕ → SignI) → ℝ := fun n ξ => (⟪y ξ, u n⟫_ℂ).re
  have hg : ∀ n, Continuous (g n) := fun n =>
    Complex.continuous_re.comp (hy.inner continuous_const)
  -- `Re ⟨y, uₙ⟩ = β + ξₙ/aₙ`, where `β` does not depend on `ξₙ`
  have hupd : ∀ n (ξ : ℕ → SignI) (t : SignI),
      g n (Function.update ξ n t) = g n (Function.update ξ n .zero) + (a n)⁻¹ * t := by
    intro n ξ t
    have h1 : y (Function.update ξ n t) - y (Function.update ξ n .zero) = v n t := by
      rw [← (hvs _).tsum_sub (hvs _), tsum_eq_single n]
      · simp [v]
      · intro m hm
        simp [Function.update_of_ne hm]
    have h2 : (⟪v n t, u n⟫_ℂ).re = (a n)⁻¹ * t := by
      have h0 : ‖u n‖ ≠ 0 := norm_ne_zero_iff.2 (hu n)
      rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
      change (((a n * t / ‖u n‖ : ℝ) : ℂ) * ((‖u n‖ : ℝ) : ℂ) ^ 2).re = _
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h4 : a n * ‖u n‖ = (a n)⁻¹ := by
        rw [ha, inv_inv]; exact (inv_mul_eq_div _ _).trans Real.div_sqrt
      rw [← h4]; field_simp
    have h5 : y (Function.update ξ n t) = y (Function.update ξ n .zero) + v n t := by
      rw [← h1, add_sub_cancel]
    change (⟪y (Function.update ξ n t), u n⟫_ℂ).re = _
    rw [h5, inner_add_left, Complex.add_re, h2]
  -- the choice of `δ`
  have hS : 0 ≤ ∑' n, a n := tsum_nonneg fun n => (ha0 n).le
  set δ : ℝ := (∑' n, a n + 1)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ * ∑' n, a n < 1 := by
    rw [hδ, inv_mul_lt_one₀ (by positivity)]; linarith
  -- finitely many `n`
  have hfin : ∀ s : Finset ℕ, (univ ∩ ⋂ n ∈ s, {ξ : ℕ → SignI | δ ≤ |g n ξ|}).Nonempty := by
    intro s
    let ext : (s → SignI) → (ℕ → SignI) := fun η n => if h : n ∈ s then η ⟨n, h⟩ else .zero
    have hext : Continuous ext := by
      refine continuous_pi fun n => ?_
      by_cases h : n ∈ s
      · simpa [ext, h] using continuous_apply (⟨n, h⟩ : s)
      · simpa [ext, h] using continuous_const
    have hextu : ∀ (η : s → SignI) (n : s) (t : SignI),
        ext (Function.update η n t) = Function.update (ext η) n t := by
      intro η n t
      ext m
      by_cases hm : m = n
      · subst hm; simp [ext]
      · by_cases h : m ∈ s
        · have : (⟨m, h⟩ : s) ≠ n := fun h' => hm (congrArg Subtype.val h')
          simp [ext, h, Function.update_of_ne hm, Function.update_of_ne this]
        · simp [ext, h, Function.update_of_ne hm]
    let A : s → Set (s → SignI) := fun n => {η | |g n (ext η)| < δ}
    have hA : ∀ n, MeasurableSet (A n) := fun n =>
      (isOpen_lt (((hg n).comp hext).abs) continuous_const).measurableSet
    have hAle : ∀ n : s, Measure.pi (fun _ => signμ) (A n) ≤ ENNReal.ofReal (δ * a n) := by
      intro n
      refine pi_measure_le_of_slice signμ (hA n) n _ fun η => ?_
      have : {t | Function.update η n t ∈ A n} =
          {t : SignI | |g n (Function.update (ext η) n .zero) + (a n)⁻¹ * t| < δ} := by
        ext t
        simp only [A, mem_ofPred_eq, hextu]
        rw [hupd]
      rw [this]
      exact signμ_le (ha0 n) _ _
    have hlt : Measure.pi (fun _ : s => signμ) (⋃ n, A n) < 1 := by
      calc _ ≤ ∑ n : s, Measure.pi (fun _ : s => signμ) (A n) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ n : s, ENNReal.ofReal (δ * a n) := Finset.sum_le_sum fun n _ => hAle n
        _ = ENNReal.ofReal (δ * ∑ n ∈ s, a n) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun (n : s) _ => (mul_pos hδ0 (ha0 n)).le,
            ← Finset.mul_sum, Finset.sum_coe_sort s a]
        _ < 1 := by
          rw [ENNReal.ofReal_lt_one]
          exact (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum s fun n _ => (ha0 n).le)
            hδ0.le).trans_lt hδ1
    obtain ⟨η, hη⟩ : ∃ η, η ∉ ⋃ n, A n := by
      by_contra hcon
      push Not at hcon
      rw [eq_univ_of_forall hcon, measure_univ] at hlt
      exact lt_irrefl _ hlt
    refine ⟨ext η, trivial, mem_iInter₂.2 fun n hn => ?_⟩
    have : η ∉ A ⟨n, hn⟩ := fun h => hη (mem_iUnion.2 ⟨_, h⟩)
    exact not_lt.1 (show ¬|g n (ext η)| < δ from this)
  obtain ⟨ξ, -, hξ⟩ := isCompact_univ.inter_iInter_nonempty _
    (fun n => isClosed_le continuous_const (hg n).abs) hfin
  exact ⟨y ξ, δ, hδ0, fun n => mem_iInter.1 hξ n⟩

end ConvexISP
