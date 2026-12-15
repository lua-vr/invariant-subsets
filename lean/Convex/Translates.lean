import Convex.TheoremA

/-!
# Translates and affine images of invariant sets

§3.d of `convex-ISP-05.tex`: Corollary 3.9 (`cor:translate`) and Corollary 3.10 (`cor:affine`).
Theorem 3.11 (`thm:additive`, §3.e) is in `Convex/Additive.lean`.
-/

open Set Filter Topology Metric
open scoped ComplexConjugate NNReal ENNReal Pointwise

noncomputable section

namespace ConvexISP

section Generic

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The operators $`\lambda I + Q` and $`Q` have the same invariant subspaces. -/
lemma Lat_smul_one_add (Q : X →L[𝕜] X) (c : 𝕜) : Lat (c • (1 : X →L[𝕜] X) + Q) = Lat Q := by
  ext M
  constructor
  · rintro ⟨hcl, hinv⟩
    refine ⟨hcl, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 : (c • (1 : X →L[𝕜] X) + Q) y ∈ M := hinv ⟨y, hy, rfl⟩
    have h2 : Q y = (c • (1 : X →L[𝕜] X) + Q) y - c • y := by simp
    rw [SetLike.mem_coe, h2]
    exact M.sub_mem h1 (M.smul_mem c hy)
  · rintro ⟨hcl, hinv⟩
    refine ⟨hcl, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 : Q y ∈ M := hinv ⟨y, hy, rfl⟩
    have h2 : (c • (1 : X →L[𝕜] X) + Q) y = c • y + Q y := by simp
    rw [SetLike.mem_coe, h2]
    exact M.add_mem (M.smul_mem c hy) h1

lemma ltriv_smul_one_add {Q : X →L[𝕜] X} (hL : Ltriv Q) (c : 𝕜) :
    Ltriv (c • (1 : X →L[𝕜] X) + Q) := by
  rw [Ltriv, Lat_smul_one_add]
  exact hL

/-- If the closed invariant convex sets of $`S` are its closed invariant subspaces and
$`\operatorname{Lat}(S)` is trivial, then $`S` has no non-trivial closed invariant convex set. -/
lemma ctriv_of_ltriv [NormedSpace ℝ X] (S : X →L[𝕜] X) (hL : Ltriv S)
    (h : ∀ C : Set X, IsClosedConvexInvariant S C ↔ ∃ M ∈ Lat S, (M : Set X) = C) : Ctriv S := by
  rintro ⟨C, hconv, hne, hcl, hinv, h0, h1⟩
  obtain ⟨M, hM, rfl⟩ := (h C).1 ⟨hne, hcl, hconv, hinv⟩
  rw [hL] at hM
  rcases hM with rfl | rfl
  · exact h0 (Submodule.bot_coe)
  · exact h1 (Submodule.top_coe)

/-- If $`a_n^{1/n} \to L > 1`, then $`a_n \to \infty`. -/
lemma tendsto_atTop_of_root (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (L : ℝ) (hL : 1 < L)
    (h : Tendsto (fun n : ℕ => a n ^ (1 / (n : ℝ))) atTop (𝓝 L)) : Tendsto a atTop atTop := by
  have hq : 1 < (1 + L) / 2 := by linarith
  have hev : ∀ᶠ n : ℕ in atTop, ((1 + L) / 2) ^ n ≤ a n := by
    filter_upwards [h.eventually (lt_mem_nhds (show (1 + L) / 2 < L by linarith)),
      eventually_ge_atTop 1] with n hn hn1
    exact (Real.le_rpow_one_div_natCast_iff (by linarith) (ha n) (by omega)).1 hn.le
  exact tendsto_atTop_mono' _ hev (tendsto_pow_atTop_atTop_of_one_lt hq)

end Generic

section Spectrum

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

lemma enorm_le_spectralRadius_of_mem {B : Y →L[ℂ] Y} {z : ℂ} (hz : z ∈ spectrum ℂ B) :
    ‖z‖ₑ ≤ spectralRadius ℂ B := by
  by_contra h
  push Not at h
  exact hz (spectrum.mem_resolventSet_of_spectralRadius_lt h)

/-- The spectrum of a quasinilpotent operator is contained in $`\{0\}`. -/
lemma spectrum_subset_zero_of_quasinilpotent (Q : Y →L[ℂ] Y) (hQ : Quasinilpotent Q) :
    spectrum ℂ Q ⊆ {0} := by
  intro z hz
  have h0 := (quasinilpotent_iff_spectralRadius Q).1 hQ
  have := enorm_le_spectralRadius_of_mem hz
  rw [h0] at this
  simpa using this

/-- $`\sigma(\lambda I + Q) \subset \{\lambda\}` for quasinilpotent $`Q`. -/
lemma spectrum_translate (Q : Y →L[ℂ] Y) (hQ : Quasinilpotent Q) (lam : ℂ) :
    spectrum ℂ (lam • (1 : Y →L[ℂ] Y) + Q) ⊆ {lam} := by
  intro z hz
  have h1 : z - lam ∈ spectrum ℂ Q := by
    rw [spectrum.mem_iff] at hz ⊢
    convert hz using 2
    simp only [Algebra.algebraMap_eq_smul_one, sub_smul]
    abel
  have := spectrum_subset_zero_of_quasinilpotent Q hQ h1
  simpa [sub_eq_zero] using this

/-- $`c > r(B) + 1` bounds the spectrum of $`B`. -/
lemma norm_add_one_lt_of_mem_spectrum {B : Y →L[ℂ] Y} {z : ℂ} (hz : z ∈ spectrum ℂ B) {c : ℝ}
    (hc : spectralRadius ℂ B + 1 < ENNReal.ofReal c) : ‖z‖ + 1 < c := by
  have h1 := enorm_le_spectralRadius_of_mem hz
  have h2 : ENNReal.ofReal (‖z‖ + 1) < ENNReal.ofReal c := by
    rw [ENNReal.ofReal_add (norm_nonneg _) zero_le_one, ofReal_norm, ENNReal.ofReal_one]
    exact lt_of_le_of_lt (by gcongr) hc
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 h2

/-- If $`\sigma \subset \{\lambda\}` with $`\lambda \notin \mathbb{R}`, then
$`(\mathrm{P}_\mathbb{C})` holds with $`K = \{1/\lambda\}`. -/
lemma PC_singleton (σ : Set ℂ) (lam : ℂ) (hσ : σ ⊆ {lam}) (him : lam.im ≠ 0) :
    PC σ {1 / lam} := by
  have htilde : tilde ({1 / lam} : Set ℂ) ⊆ {conj (1 / lam)} := by
    intro w hw
    have := mem_tilde.1 hw
    rw [mem_singleton_iff] at this ⊢
    rw [← this, Complex.conj_conj]
  refine ⟨isCompact_singleton, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hσ hz]; rfl
  · rw [eq_empty_iff_forall_notMem]
    rintro w ⟨h1, h2⟩
    have h3 := htilde h2
    rw [mem_singleton_iff] at h1 h3
    have h4 : conj (1 / lam) = 1 / lam := by rw [← h3, h1]
    have h5 := Complex.conj_eq_iff_im.1 h4
    simp only [one_div, Complex.inv_im, div_eq_zero_iff, neg_eq_zero, Complex.normSq_eq_zero]
      at h5
    rcases h5 with h | h
    · exact him h
    · exact him (by simp [h])
  · apply Set.Countable.isConnected_compl_of_one_lt_rank
    · rw [Complex.rank_real_complex]; norm_num
    · exact (countable_singleton _).union ((countable_singleton _).mono htilde)

/-- If $`\sigma(S) \subset \{\lambda\}` with $`\lambda \ne 0`, then
$`\|S^n x\|^{1/n} \to |\lambda|` for $`x \ne 0`: we have
$`\|x\| / \|S^{-n}\| \le \|S^n x\| \le \|S^n\| \|x\|`, and both bounds have $`n`th roots which
tend to $`|\lambda|`. -/
lemma norm_pow_apply_tendsto (B : Y →L[ℂ] Y) (lam : ℂ) (hσ : spectrum ℂ B ⊆ {lam})
    (hlam : lam ≠ 0) (y : Y) (hy : y ≠ 0) :
    Tendsto (fun n : ℕ => ‖(B ^ n) y‖ ^ (1 / (n : ℝ))) atTop (𝓝 ‖lam‖) := by
  have : Nontrivial Y := ⟨⟨y, 0, hy⟩⟩
  have hσeq : spectrum ℂ B = {lam} := by
    apply subset_antisymm hσ
    obtain ⟨z, hz⟩ := spectrum.nonempty B
    rw [singleton_subset_iff]
    rwa [← mem_singleton_iff.1 (hσ hz)]
  have hu : IsUnit B := (spectrum.zero_notMem_iff ℂ).1 (fun h => hlam (hσ h).symm)
  obtain ⟨u, rfl⟩ := hu
  have hσinv : spectrum ℂ ((↑u⁻¹ : Y →L[ℂ] Y)) = {lam⁻¹} := by
    rw [← spectrum.map_inv, hσeq, Set.inv_singleton]
  have hrad : spectralRadius ℂ (u : Y →L[ℂ] Y) = ‖lam‖ₑ := by
    rw [spectralRadius_eq_of_unital, hσeq]; simp
  have hrad' : spectralRadius ℂ ((↑u⁻¹ : Y →L[ℂ] Y)) = ‖lam⁻¹‖ₑ := by
    rw [spectralRadius_eq_of_unital, hσinv]; simp
  have gel : ∀ (T : Y →L[ℂ] Y) (μ : ℂ), spectralRadius ℂ T = ‖μ‖ₑ →
      Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 ‖μ‖) := by
    intro T μ hT
    have h1 := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
    rw [hT] at h1
    have h2 := (ENNReal.tendsto_toReal eNorm_ne_top).comp h1
    rw [toReal_eNorm] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
  have hA := gel _ _ hrad
  have hC := gel _ _ hrad'
  rw [norm_inv] at hC
  have hyroot : Tendsto (fun n : ℕ => ‖y‖ ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have h1 := (Real.continuous_const_rpow (norm_pos_iff.2 hy).ne').tendsto 0
    have h2 : Tendsto (fun n : ℕ => ‖y‖ ^ (1 / (n : ℝ))) atTop (𝓝 (‖y‖ ^ (0 : ℝ))) :=
      h1.comp tendsto_one_div_atTop_nhds_zero_nat
    simpa using h2
  have hupper : Tendsto (fun n : ℕ => ‖(u : Y →L[ℂ] Y) ^ n‖ ^ (1 / (n : ℝ)) *
      ‖y‖ ^ (1 / (n : ℝ))) atTop (𝓝 ‖lam‖) := by simpa using hA.mul hyroot
  have hlower : Tendsto (fun n : ℕ => ‖y‖ ^ (1 / (n : ℝ)) /
      ‖(↑u⁻¹ : Y →L[ℂ] Y) ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 ‖lam‖) := by
    have : Tendsto (fun n : ℕ => ‖y‖ ^ (1 / (n : ℝ)) /
        ‖(↑u⁻¹ : Y →L[ℂ] Y) ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 (1 / ‖lam‖⁻¹)) :=
      hyroot.div hC (inv_ne_zero (norm_ne_zero_iff.2 hlam))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper (fun n => ?_) (fun n => ?_)
  · have he : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have h1 : ‖y‖ ≤ ‖(↑u⁻¹ : Y →L[ℂ] Y) ^ n‖ * ‖((u : Y →L[ℂ] Y) ^ n) y‖ := by
      have e : ((↑u⁻¹ : Y →L[ℂ] Y) ^ n) (((u : Y →L[ℂ] Y) ^ n) y) = y := by
        have : (↑u⁻¹ : Y →L[ℂ] Y) ^ n * (u : Y →L[ℂ] Y) ^ n = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
            inv_pow, inv_mul_cancel, Units.val_one]
        rw [← mul_apply_eq_comp, this]
        rfl
      calc ‖y‖ = ‖((↑u⁻¹ : Y →L[ℂ] Y) ^ n) (((u : Y →L[ℂ] Y) ^ n) y)‖ := by rw [e]
        _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
    have h2 := Real.rpow_le_rpow (norm_nonneg _) h1 he
    rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at h2
    rw [mul_comm] at h2
    exact div_le_of_le_mul₀ (by positivity) (by positivity) h2
  · have he : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have h1 := ((u : Y →L[ℂ] Y) ^ n).le_opNorm y
    have h2 := Real.rpow_le_rpow (norm_nonneg _) h1 he
    rwa [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at h2

end Spectrum

section Complex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- For $`S = \lambda I + Q`, Theorem A applies with $`K = \{1/\lambda\}`. -/
lemma translate_complex_hyp (Q : X →L[ℂ] X) (hQ : Quasinilpotent Q) (lam : ℂ)
    (hlam : lam.im ≠ 0) (hlam1 : 1 < ‖lam‖) :
    spectrum ℂ (lam • (1 : X →L[ℂ] X) + Q) ∩ 𝔻bar = ∅ ∧
    PC (spectrum ℂ (lam • (1 : X →L[ℂ] X) + Q)) {1 / lam} ∧ ({1 / lam} : Set ℂ) ⊆ 𝔻 := by
  have hσ := spectrum_translate Q hQ lam
  refine ⟨?_, PC_singleton _ lam hσ hlam, ?_⟩
  · rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hz, hzD⟩
    rw [mem_singleton_iff.1 (hσ hz)] at hzD
    have : ‖lam‖ ≤ 1 := by simpa using hzD
    linarith
  · rintro _ rfl
    simp only [Metric.mem_ball, dist_zero_right, one_div, norm_inv]
    exact inv_lt_one_of_one_lt₀ hlam1

/-- Complex case: $`S = \lambda I + Q` has no non-trivial closed invariant convex set. -/
theorem translate_complex (Q : X →L[ℂ] X) (hQ : Quasinilpotent Q) (hL : Ltriv Q) (lam : ℂ)
    (hlam : lam.im ≠ 0) (hlam1 : 1 < ‖lam‖) : Ctriv (lam • (1 : X →L[ℂ] X) + Q) := by
  obtain ⟨hD, hK, hKD⟩ := translate_complex_hyp Q hQ lam hlam hlam1
  exact ctriv_of_ltriv _ (ltriv_smul_one_add hL lam)
    (theoremA_complex_b _ hD _ hK hKD)

/-- Complex case: every non-zero vector is convex-cyclic for $`S`. -/
theorem translate_complex_convexCyclic (Q : X →L[ℂ] X) (hQ : Quasinilpotent Q) (hL : Ltriv Q)
    (lam : ℂ) (hlam : lam.im ≠ 0) (hlam1 : 1 < ‖lam‖) (x : X) (hx : x ≠ 0) :
    IsConvexCyclic (lam • (1 : X →L[ℂ] X) + Q) x := by
  exact convex_basic_i_ii _ (translate_complex Q hQ hL lam hlam hlam1) x hx

/-- Complex case: $`\|S^n x\| \to \infty` and $`\|S^n x\|^{1/n} \to |\lambda|` for $`x \ne 0`. -/
theorem translate_complex_norm (Q : X →L[ℂ] X) (hQ : Quasinilpotent Q) (hL : Ltriv Q)
    (lam : ℂ) (hlam : lam.im ≠ 0) (hlam1 : 1 < ‖lam‖) (x : X) (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => ‖((lam • (1 : X →L[ℂ] X) + Q) ^ n) x‖) atTop atTop ∧
    Tendsto (fun n : ℕ => ‖((lam • (1 : X →L[ℂ] X) + Q) ^ n) x‖ ^ (1 / (n : ℝ))) atTop
      (𝓝 ‖lam‖) := by
  have hl0 : lam ≠ 0 := by rintro rfl; simp at hlam
  have h := norm_pow_apply_tendsto _ lam (spectrum_translate Q hQ lam) hl0 x hx
  exact ⟨tendsto_atTop_of_root _ (fun n => norm_nonneg _) _ hlam1 h, h⟩

/-- Complex case: for $`c > r(B) + 1` and $`S = B + icI`, the non-empty closed invariant convex
sets of $`S` are exactly the closed invariant subspaces of $`B`. -/
theorem affine_complex (B : X →L[ℂ] X) (c : ℝ) (hc : spectralRadius ℂ B + 1 < ENNReal.ofReal c)
    (C : Set X) :
    IsClosedConvexInvariant (B + (Complex.I * (c : ℂ)) • (1 : X →L[ℂ] X)) C ↔
      ∃ M ∈ Lat B, (M : Set X) = C := by
  set S := B + (Complex.I * (c : ℂ)) • (1 : X →L[ℂ] X) with hS
  have hmem : ∀ w ∈ spectrum ℂ S, 1 < w.im := by
    intro w hw
    have h1 : w - Complex.I * c ∈ spectrum ℂ B := by
      rw [spectrum.mem_iff] at hw ⊢
      convert hw using 2
      simp only [hS, Algebra.algebraMap_eq_smul_one, sub_smul]
      abel
    have h2 := norm_add_one_lt_of_mem_spectrum h1 hc
    have h3 : |(w - Complex.I * c).im| ≤ ‖w - Complex.I * c‖ := Complex.abs_im_le_norm _
    have h4 : (w - Complex.I * c).im = w.im - c := by simp
    rw [h4] at h3
    linarith [neg_abs_le (w.im - c)]
  have hup : spectrum ℂ S ⊆ {z | 0 < z.im} := fun w hw => lt_trans one_pos (hmem w hw)
  have hD : spectrum ℂ S ∩ 𝔻bar = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro w ⟨hw, hwD⟩
    have h1 : ‖w‖ ≤ 1 := by simpa using hwD
    have h2 := Complex.abs_im_le_norm w
    linarith [hmem w hw, le_abs_self w.im]
  obtain ⟨hK, hKD⟩ := half_plane_upper _ (spectrum.isCompact (𝕜 := ℂ) S) hup
  rw [theoremA_complex_b S hD _ hK (hKD hD) C]
  have hLat : Lat S = Lat B := by
    rw [hS, add_comm]; exact Lat_smul_one_add B _
  rw [hLat]

end Complex

section Real

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
lemma complexify_translate (Q : X →L[ℝ] X) (lam : ℝ) :
    Cx.complexify X (lam • (1 : X →L[ℝ] X) + Q) =
      (lam : ℂ) • (1 : Cx X →L[ℂ] Cx X) + Cx.complexify X Q := by
  rw [map_add, Cx.complexify_smul, map_one]

/-- For $`S = \lambda I + Q` on a real space with $`\lambda < -1`, $`\sigma(S) \subset \{\lambda\}`
and Theorem A applies. -/
lemma translate_real_hyp (Q : X →L[ℝ] X) (hQ : Quasinilpotent Q) (lam : ℝ) (hlam : lam < -1) :
    σℝ (lam • (1 : X →L[ℝ] X) + Q) ⊆ {(lam : ℂ)} ∧
    σℝ (lam • (1 : X →L[ℝ] X) + Q) ∩ 𝔻bar = ∅ ∧
    σℝ (lam • (1 : X →L[ℝ] X) + Q) ∩ realIci 1 = ∅ := by
  have hσ : σℝ (lam • (1 : X →L[ℝ] X) + Q) ⊆ {(lam : ℂ)} := by
    unfold σℝ
    rw [complexify_translate]
    exact spectrum_translate _ ((quasinilpotent_complexify Q).2 hQ) _
  refine ⟨hσ, ?_, ?_⟩
  · rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hz, hzD⟩
    rw [mem_singleton_iff.1 (hσ hz)] at hzD
    have : |lam| ≤ 1 := by simpa using hzD
    rw [abs_of_neg (by linarith)] at this
    linarith
  · rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hz, t, ht, rfl⟩
    have : t = lam := by exact_mod_cast mem_singleton_iff.1 (hσ hz)
    have ht' : (1 : ℝ) ≤ t := ht
    linarith

/-- Real case: for real $`\lambda < -1`, $`S = \lambda I + Q` has no non-trivial closed invariant
convex set. -/
theorem translate_real (Q : X →L[ℝ] X) (hQ : Quasinilpotent Q) (hL : Ltriv Q) (lam : ℝ)
    (hlam : lam < -1) : Ctriv (lam • (1 : X →L[ℝ] X) + Q) := by
  obtain ⟨-, hD, hA⟩ := translate_real_hyp Q hQ lam hlam
  exact ctriv_of_ltriv _ (ltriv_smul_one_add hL lam)
    (theoremA_real_b _ hD hA)

/-- Real case: every non-zero vector is convex-cyclic for $`S`. -/
theorem translate_real_convexCyclic (Q : X →L[ℝ] X) (hQ : Quasinilpotent Q) (hL : Ltriv Q)
    (lam : ℝ) (hlam : lam < -1) (x : X) (hx : x ≠ 0) :
    IsConvexCyclic (lam • (1 : X →L[ℝ] X) + Q) x := by
  exact convex_basic_i_ii _ (translate_real Q hQ hL lam hlam) x hx

/-- Real case: $`\|S^n x\| \to \infty` and $`\|S^n x\|^{1/n} \to |\lambda|` for $`x \ne 0`. -/
theorem translate_real_norm (Q : X →L[ℝ] X) (hQ : Quasinilpotent Q) (hL : Ltriv Q)
    (lam : ℝ) (hlam : lam < -1) (x : X) (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => ‖((lam • (1 : X →L[ℝ] X) + Q) ^ n) x‖) atTop atTop ∧
    Tendsto (fun n : ℕ => ‖((lam • (1 : X →L[ℝ] X) + Q) ^ n) x‖ ^ (1 / (n : ℝ))) atTop
      (𝓝 |lam|) := by
  obtain ⟨hσ, -, -⟩ := translate_real_hyp Q hQ lam hlam
  have hl0 : (lam : ℂ) ≠ 0 := by
    intro h; have : lam = 0 := by exact_mod_cast h
    linarith
  have hx' : Cx.ι x ≠ 0 := fun h => hx (Cx.ι_injective (by rw [h, Cx.ι_zero]))
  have h := norm_pow_apply_tendsto _ (lam : ℂ) hσ hl0 (Cx.ι x) hx'
  simp only [Cx.complexify_pow_ι, Cx.norm_ι, Complex.norm_real, Real.norm_eq_abs] at h
  have h1 : 1 < |lam| := by rw [abs_of_neg (by linarith)]; linarith
  exact ⟨tendsto_atTop_of_root _ (fun n => norm_nonneg _) _ h1 h, h⟩

/-- Real case: for $`c > r(B) + 1` and $`S = B - cI`, the non-empty closed invariant convex sets
of $`S` are exactly the closed invariant subspaces of $`B`. -/
theorem affine_real (B : X →L[ℝ] X) (c : ℝ)
    (hc : spectralRadius ℂ (Cx.complexify X B) + 1 < ENNReal.ofReal c) (C : Set X) :
    IsClosedConvexInvariant (B - c • (1 : X →L[ℝ] X)) C ↔ ∃ M ∈ Lat B, (M : Set X) = C := by
  set S := B - c • (1 : X →L[ℝ] X) with hS
  have hSc : Cx.complexify X S = Cx.complexify X B - (c : ℂ) • (1 : Cx X →L[ℂ] Cx X) := by
    rw [hS, map_sub, Cx.complexify_smul, map_one]
  have hmem : ∀ w ∈ σℝ S, w.re < -1 := by
    intro w hw
    have h1 : w + c ∈ spectrum ℂ (Cx.complexify X B) := by
      unfold σℝ at hw
      rw [spectrum.mem_iff] at hw ⊢
      convert hw using 2
      simp only [hSc, Algebra.algebraMap_eq_smul_one, add_smul]
      abel
    have h2 := norm_add_one_lt_of_mem_spectrum h1 hc
    have h3 : |(w + c).re| ≤ ‖w + c‖ := Complex.abs_re_le_norm _
    have h4 : (w + (c : ℂ)).re = w.re + c := by simp
    rw [h4] at h3
    linarith [le_abs_self (w.re + c)]
  have hD : σℝ S ∩ 𝔻bar = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro w ⟨hw, hwD⟩
    have h1 : ‖w‖ ≤ 1 := by simpa using hwD
    have h2 := Complex.abs_re_le_norm w
    linarith [hmem w hw, neg_abs_le w.re]
  have hA : σℝ S ∩ realIci 1 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨hw, t, ht, rfl⟩
    have := hmem _ hw
    have ht' : (1 : ℝ) ≤ t := ht
    simp at this
    linarith
  rw [theoremA_real_b S hD hA C]
  have hLat : Lat S = Lat B := by
    rw [hS, sub_eq_add_neg, add_comm, ← neg_smul]; exact Lat_smul_one_add B _
  rw [hLat]

end Real

universe u in
/-- *Translates of quasinilpotent operators.* Let $`Q` be a quasinilpotent operator on a complex Banach
space $`X` with $`\operatorname{Lat}(Q)=\{\{0\},X\}`, and let $`\lambda\in\mathbb C\setminus\mathbb
R` with $`|\lambda|>1`; for instance $`\lambda=2i`. Then the operator $`S=\lambda I+Q` has no
non-trivial closed invariant convex set, and every non-zero vector is convex-cyclic for $`S`.
Nevertheless
$$`\lVert S^nx\rVert\longrightarrow\infty\qquad\text{and}\qquad \lVert
S^nx\rVert^{1/n}\longrightarrow|\lambda|\qquad(x\ne0).`
If $`X` is real, the same statements hold for $`S=\lambda I+Q` with $`\lambda` real and
$`\lambda<-1`. -/
@[blueprint "cor:translate", paper_env corollary "3.9"]
theorem translate :
    (∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (Q : X →L[ℂ] X),
      Quasinilpotent Q → Ltriv Q → ∀ lam : ℂ, lam.im ≠ 0 → 1 < ‖lam‖ →
      Ctriv (lam • (1 : X →L[ℂ] X) + Q) ∧
      ∀ x : X, x ≠ 0 → IsConvexCyclic (lam • (1 : X →L[ℂ] X) + Q) x ∧
        Tendsto (fun n : ℕ => ‖((lam • (1 : X →L[ℂ] X) + Q) ^ n) x‖) atTop atTop ∧
        Tendsto (fun n : ℕ => ‖((lam • (1 : X →L[ℂ] X) + Q) ^ n) x‖ ^ (1 / (n : ℝ))) atTop
          (𝓝 ‖lam‖)) ∧
    ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (Q : X →L[ℝ] X),
      Quasinilpotent Q → Ltriv Q → ∀ lam : ℝ, lam < -1 →
      Ctriv (lam • (1 : X →L[ℝ] X) + Q) ∧
      ∀ x : X, x ≠ 0 → IsConvexCyclic (lam • (1 : X →L[ℝ] X) + Q) x ∧
        Tendsto (fun n : ℕ => ‖((lam • (1 : X →L[ℝ] X) + Q) ^ n) x‖) atTop atTop ∧
        Tendsto (fun n : ℕ => ‖((lam • (1 : X →L[ℝ] X) + Q) ^ n) x‖ ^ (1 / (n : ℝ))) atTop
          (𝓝 |lam|) :=
  ⟨fun Q hQ hL lam hlam hlam1 => ⟨translate_complex Q hQ hL lam hlam hlam1, fun x hx =>
      ⟨translate_complex_convexCyclic Q hQ hL lam hlam hlam1 x hx,
        translate_complex_norm Q hQ hL lam hlam hlam1 x hx⟩⟩,
    fun Q hQ hL lam hlam => ⟨translate_real Q hQ hL lam hlam, fun x hx =>
      ⟨translate_real_convexCyclic Q hQ hL lam hlam x hx,
        translate_real_norm Q hQ hL lam hlam x hx⟩⟩⟩

universe u in
/-- *A reformulation of the invariant subspace problem.* Let $`B` be an operator on a complex Banach
space, let $`c>r(B)+1`, and put $`S=B+icI`. The non-empty closed invariant convex sets of $`S` are
exactly the closed invariant subspaces of $`B`. On a real Banach space the same holds for $`S=B-cI`. -/
@[blueprint "cor:affine", paper_env corollary "3.10"]
theorem affine :
    (∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (B : X →L[ℂ] X)
      (c : ℝ), spectralRadius ℂ B + 1 < ENNReal.ofReal c → ∀ C : Set X,
      IsClosedConvexInvariant (B + (Complex.I * (c : ℂ)) • (1 : X →L[ℂ] X)) C ↔
        ∃ M ∈ Lat B, (M : Set X) = C) ∧
    ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (B : X →L[ℝ] X)
      (c : ℝ), spectralRadius ℂ (Cx.complexify X B) + 1 < ENNReal.ofReal c → ∀ C : Set X,
      IsClosedConvexInvariant (B - c • (1 : X →L[ℝ] X)) C ↔ ∃ M ∈ Lat B, (M : Set X) = C :=
  ⟨fun B c hc C => affine_complex B c hc C, fun B c hc C => affine_real B c hc C⟩

end ConvexISP
