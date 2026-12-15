import Convex.Basic

/-!
# The half-plane lemma and Pringsheim's theorem

§3.a–3.b of `convex-ISP-05.tex`: the half-plane lemma (Lemma 3.2), Pringsheim's theorem (Lemma 3.3),
the form in which it is used (Lemma 3.4), and the topological Lemma 3.5.
-/

open Set Filter Topology Metric
open scoped ComplexConjugate NNReal ENNReal

noncomputable section

namespace ConvexISP

lemma mem_tilde {E : Set ℂ} {w : ℂ} : w ∈ tilde E ↔ conj w ∈ E := by
  constructor
  · rintro ⟨z, hz, rfl⟩; simpa using hz
  · intro h; exact ⟨conj w, h, by simp⟩

lemma tilde_eq_preimage (E : Set ℂ) : tilde E = (starRingEnd ℂ) ⁻¹' E := by
  ext w; exact mem_tilde

lemma isClosed_tilde {E : Set ℂ} (h : IsClosed E) : IsClosed (tilde E) := by
  rw [tilde_eq_preimage]; exact h.preimage Complex.continuous_conj

lemma isCompact_tilde {E : Set ℂ} (h : IsCompact E) : IsCompact (tilde E) := by
  have : tilde E = (starRingEnd ℂ) '' E := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
  rw [this]; exact h.image Complex.continuous_conj

/-- Sets of the form $`\{z : |z| \in I\}` (annuli, exteriors of discs) are connected. -/
lemma isPreconnected_norm_preimage {I : Set ℝ} (hI : IsPreconnected I) (h0 : I ⊆ Ici 0) :
    IsPreconnected {z : ℂ | ‖z‖ ∈ I} := by
  have : {z : ℂ | ‖z‖ ∈ I} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (I ×ˢ univ) := by
    ext z; constructor
    · intro hz; exact ⟨(‖z‖, Complex.arg z), ⟨hz, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, -⟩, rfl⟩
      have : ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (h0 hρ)]
      show ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ ∈ I
      rw [this]; exact hρ
  rw [this]
  exact (hI.prod isPreconnected_univ).image _ (by fun_prop : Continuous _).continuousOn

/-- Condition $`(\mathrm{P}_\mathbb{C})` for a set $`\sigma \subset \mathbb{C}` (the spectrum):
$`\sigma^{-1} \subset K` for a compact set $`K \subset \mathbb{C}` such that
$`K \cap \widetilde K = \emptyset` and $`\mathbb{C} \setminus (K \cup \widetilde K)` is
connected. -/
structure PC (σ : Set ℂ) (K : Set ℂ) : Prop where
  /-- $`K` is compact. -/
  compact : IsCompact K
  /-- $`\sigma^{-1} \subset K`. -/
  sub : invSet σ ⊆ K
  /-- $`K \cap \widetilde K = \emptyset`. -/
  disj : K ∩ tilde K = ∅
  /-- $`\mathbb{C} \setminus (K \cup \widetilde K)` is connected. -/
  conn : IsConnected (K ∪ tilde K)ᶜ

lemma tilde_tilde (E : Set ℂ) : tilde (tilde E) = E := by
  ext w; rw [mem_tilde, mem_tilde, Complex.conj_conj]

lemma tilde_mono {E F : Set ℂ} (h : E ⊆ F) : tilde E ⊆ tilde F :=
  fun _ hw => mem_tilde.2 (h (mem_tilde.1 hw))

lemma convex_tilde {E : Set ℂ} (h : Convex ℝ E) : Convex ℝ (tilde E) := by
  rw [tilde_eq_preimage]
  exact h.linear_preimage Complex.conjAe.toLinearMap

lemma tilde_closedConvexHull (E : Set ℂ) :
    tilde (closedConvexHull ℝ E) = closedConvexHull ℝ (tilde E) := by
  apply subset_antisymm
  · have : closedConvexHull ℝ E ⊆ tilde (closedConvexHull ℝ (tilde E)) :=
      closedConvexHull_min
        (fun e he => mem_tilde.2 (subset_closedConvexHull (mem_tilde.2 (by simpa using he))))
        (convex_tilde convex_closedConvexHull) (isClosed_tilde isClosed_closedConvexHull)
    have := tilde_mono this
    rwa [tilde_tilde] at this
  · exact closedConvexHull_min (tilde_mono subset_closedConvexHull)
      (convex_tilde convex_closedConvexHull) (isClosed_tilde isClosed_closedConvexHull)

/-- A compact set in $`\mathbb C` lies in a closed disc; if it lies in $`\mathbb D`, the radius can
be taken $`< 1`. -/
lemma exists_radius {L : Set ℂ} (hL : IsCompact L) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (∀ z ∈ L, ‖z‖ ≤ ρ) ∧ (L ⊆ 𝔻 → ρ < 1) := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp, fun _ => one_pos⟩
  · obtain ⟨x₀, hx₀, hmax⟩ := hL.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨‖x₀‖, norm_nonneg _, fun z hz => hmax hz, fun h => by simpa using h hx₀⟩

/-- The path of the proof of Lemma 3.2: a point $`z` below the real axis and outside the compact
convex set $`K` (in the lower half-plane) is joined to the real axis inside
$`\mathbb C \setminus (K \cup \tilde{K})`, by a horizontal segment (found by Hahn--Banach
separation) followed by a vertical one. -/
lemma half_plane_path {K : Set ℂ} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (hKlow : K ⊆ {z | z.im < 0}) {z : ℂ} (hz : z.im < 0) (hzK : z ∉ K) :
    ∃ t : Set ℂ, IsPreconnected t ∧ z ∈ t ∧ (∃ r : ℝ, (r : ℂ) ∈ t) ∧ t ⊆ (K ∪ tilde K)ᶜ := by
  obtain ⟨ρ, hρ0, hρ, -⟩ := exists_radius hKc
  have hρt : ∀ w ∈ tilde K, ‖w‖ ≤ ρ := fun w hw => by
    have := hρ _ (mem_tilde.1 hw); rwa [Complex.norm_conj] at this
  obtain ⟨f, u, hfu, huz⟩ := geometric_hahn_banach_closed_point hKconv hKc.isClosed hzK
  -- the direction `ε = ±1` with `ε ℓ(1) ≥ 0`, and the length of the horizontal segment
  obtain ⟨d, hd1, hd2⟩ : ∃ d : ℝ, 0 ≤ d * f 1 ∧ |d| = ρ + |z.re| + 1 := by
    have hpos : 0 ≤ ρ + |z.re| + 1 := by positivity
    by_cases h : 0 ≤ f 1
    · exact ⟨ρ + |z.re| + 1, mul_nonneg hpos h, abs_of_nonneg hpos⟩
    · refine ⟨-(ρ + |z.re| + 1), ?_, by rw [abs_neg, abs_of_nonneg hpos]⟩
      nlinarith [not_le.1 h]
  have hfreal : ∀ a : ℝ, f (a : ℂ) = a * f 1 := fun a => by
    have : (a : ℂ) = a • (1 : ℂ) := by simp
    rw [this, map_smul, smul_eq_mul]
  set p : ℂ := z + (d : ℂ) with hp
  have hpre : ρ < |p.re| := by
    have h1 : p.re = z.re + d := by simp [hp]
    rw [h1]
    have := abs_sub_abs_le_abs_sub d (-z.re)
    rw [abs_neg, sub_neg_eq_add, add_comm d] at this
    linarith
  refine ⟨segment ℝ z p ∪ segment ℝ p (p.re : ℂ),
    IsPreconnected.union p (right_mem_segment ℝ z p) (left_mem_segment ℝ p _)
      (convex_segment z p).isPreconnected (convex_segment p _).isPreconnected,
    Or.inl (left_mem_segment ℝ z p), ⟨p.re, Or.inr (right_mem_segment ℝ p _)⟩, ?_⟩
  rintro w (hw | hw)
  · -- the horizontal segment
    rw [segment_eq_image'] at hw
    obtain ⟨θ, hθ, rfl⟩ := hw
    have e : z + θ • (p - z) = z + ((θ * d : ℝ) : ℂ) := by simp [hp]
    show z + θ • (p - z) ∈ _
    rw [e]
    rintro (hK | hK)
    · have := hfu _ hK
      rw [map_add, hfreal] at this
      nlinarith [hθ.1, mul_nonneg hθ.1 hd1]
    · have := hKlow (mem_tilde.1 hK)
      simp only [mem_ofPred_eq, map_add, Complex.add_im, Complex.conj_im, Complex.conj_ofReal,
        Complex.ofReal_im] at this
      linarith
  · -- the vertical segment stays in `{|Re w| > ρ}`
    rw [segment_eq_image'] at hw
    obtain ⟨θ, hθ, rfl⟩ := hw
    show p + θ • ((p.re : ℂ) - p) ∈ _
    have hre : (p + θ • ((p.re : ℂ) - p)).re = p.re := by simp
    have hnorm : ρ < ‖p + θ • ((p.re : ℂ) - p)‖ :=
      lt_of_lt_of_le (by rw [hre]; exact hpre) (Complex.abs_re_le_norm _)
    rintro (hK | hK)
    · exact absurd (hρ _ hK) (not_le.2 hnorm)
    · exact absurd (hρt _ hK) (not_le.2 hnorm)

/-- Let $`E \subset \mathbb{C}` be compact and contained in the open lower half-plane, and let
$`K` be its closed convex hull. Then $`K` is a compact subset of the open lower half-plane,
$`K \cap \widetilde K = \emptyset`, and $`\mathbb{C} \setminus (K \cup \widetilde K)` is connected.
If $`E \subset \mathbb{D}`, then $`K \subset \mathbb{D}`. -/
theorem half_plane (E : Set ℂ) (hE : IsCompact E) (hlow : E ⊆ {z | z.im < 0}) :
    IsCompact (closedConvexHull ℝ E) ∧ closedConvexHull ℝ E ⊆ {z | z.im < 0} ∧
    closedConvexHull ℝ E ∩ tilde (closedConvexHull ℝ E) = ∅ ∧
    IsConnected (closedConvexHull ℝ E ∪ tilde (closedConvexHull ℝ E))ᶜ ∧
    (E ⊆ 𝔻 → closedConvexHull ℝ E ⊆ 𝔻) := by
  set K := closedConvexHull ℝ E with hKdef
  obtain ⟨ρ, hρ0, hρ, hρ1⟩ := exists_radius hE
  have hKρ : K ⊆ closedBall (0 : ℂ) ρ :=
    closedConvexHull_min (fun z hz => by simpa using hρ z hz) (convex_closedBall 0 ρ)
      isClosed_closedBall
  have hKc : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closedConvexHull
      (Metric.isBounded_closedBall.subset hKρ)
  -- `E`, hence `K`, lies in a half-plane `{Im z ≤ -δ}` with `δ > 0`
  obtain ⟨δ, hδ, hEδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ E, z.im ≤ -δ := by
    rcases E.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hE.exists_isMaxOn hne Complex.continuous_im.continuousOn
      exact ⟨-x₀.im, by simpa using hlow hx₀, fun z hz => by simpa using hmax hz⟩
  have hKδ : K ⊆ {z | z.im ≤ -δ} :=
    closedConvexHull_min hEδ (convex_halfSpace_im_le _) (isClosed_le Complex.continuous_im
      continuous_const)
  have hKlow : K ⊆ {z | z.im < 0} := fun z hz =>
    lt_of_le_of_lt (show z.im ≤ -δ from hKδ hz) (by linarith : -δ < 0)
  have hdisj : K ∩ tilde K = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨h1, h2⟩
    have a1 := hKlow h1
    have a2 := hKlow (mem_tilde.1 h2)
    simp only [mem_ofPred_eq, Complex.conj_im] at a1 a2
    linarith
  have hKconv : Convex ℝ K := convex_closedConvexHull
  have hreal : ∀ r : ℝ, (r : ℂ) ∈ (K ∪ tilde K)ᶜ := by
    rintro r (h | h)
    · simpa using hKlow h
    · simpa using hKlow (mem_tilde.1 h)
  have haxis : IsPreconnected (range ((↑) : ℝ → ℂ)) :=
    isPreconnected_range Complex.continuous_ofReal
  refine ⟨hKc, hKlow, hdisj, ⟨⟨0, by simpa using hreal 0⟩, ?_⟩, fun hED => ?_⟩
  · -- every point of `G` is joined to the real axis inside `G`
    have key : ∀ z ∈ (K ∪ tilde K)ᶜ, ∃ t : Set ℂ, IsPreconnected t ∧ z ∈ t ∧
        (∃ r : ℝ, (r : ℂ) ∈ t) ∧ t ⊆ (K ∪ tilde K)ᶜ := by
      intro z hz
      rcases lt_trichotomy z.im 0 with h | h | h
      · exact half_plane_path hKc hKconv hKlow h (fun hK => hz (Or.inl hK))
      · refine ⟨{z}, isPreconnected_singleton, rfl, ⟨z.re, ?_⟩, by simpa using hz⟩
        rw [mem_singleton_iff]; exact Complex.ext rfl (by simpa using h.symm)
      · have hcz : (conj z).im < 0 := by simpa using h
        obtain ⟨t, ht1, ht2, ⟨r, hr⟩, ht3⟩ := half_plane_path hKc hKconv hKlow hcz
          (fun hK => hz (Or.inr (mem_tilde.2 hK)))
        refine ⟨(starRingEnd ℂ) '' t, ht1.image _ Complex.continuous_conj.continuousOn,
          ⟨conj z, ht2, by simp⟩, ⟨r, ⟨r, hr, by simp⟩⟩, ?_⟩
        rintro _ ⟨w, hw, rfl⟩ (hK | hK)
        · exact ht3 hw (Or.inr (mem_tilde.2 (by simpa using hK)))
        · exact ht3 hw (Or.inl (by simpa using mem_tilde.1 hK))
    apply isPreconnected_of_forall (0 : ℂ)
    intro z hz
    obtain ⟨t, ht1, ht2, ⟨r, hr⟩, ht3⟩ := key z hz
    refine ⟨t ∪ range ((↑) : ℝ → ℂ), union_subset ht3 ?_, Or.inr ⟨0, by simp⟩, Or.inl ht2,
      IsPreconnected.union (r : ℂ) hr ⟨r, rfl⟩ ht1 haxis⟩
    rintro _ ⟨r', rfl⟩
    exact hreal r'
  · intro z hz
    have := hKρ hz
    rw [mem_closedBall, dist_zero_right] at this
    simpa using lt_of_le_of_lt this (hρ1 hED)

lemma invSet_eq_image (σ : Set ℂ) : invSet σ = (fun z : ℂ => z⁻¹) '' σ := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, by simp⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, by simp⟩

lemma isCompact_invSet {σ : Set ℂ} (hσ : IsCompact σ) (h0 : (0 : ℂ) ∉ σ) :
    IsCompact (invSet σ) := by
  rw [invSet_eq_image]
  exact hσ.image_of_continuousOn (continuousOn_inv₀.mono fun z hz => by
    rintro rfl; exact h0 hz)

lemma invSet_subset_disc {σ : Set ℂ} (h : σ ∩ 𝔻bar = ∅) : invSet σ ⊆ 𝔻 := by
  rintro _ ⟨z, hz, rfl⟩
  have h1 : 1 < ‖z‖ := by
    by_contra hle
    have : z ∈ σ ∩ 𝔻bar := ⟨hz, by simpa using not_lt.1 hle⟩
    rw [h] at this; exact this
  simp only [Metric.mem_ball, dist_zero_right, one_div, norm_inv]
  exact inv_lt_one_of_one_lt₀ h1

/-- If a compact set $`\sigma` lies in the open lower half-plane, then $`(\mathrm{P}_\mathbb{C})`
holds with $`K` the closed convex hull of $`\sigma^{-1}`, and $`K \subset \mathbb{D}` if
$`\sigma \cap \overline{\mathbb{D}} = \emptyset`. -/
theorem half_plane_lower (σ : Set ℂ) (hσ : IsCompact σ) (hlow : σ ⊆ {z | z.im < 0}) :
    PC σ (closedConvexHull ℝ (invSet σ)) ∧
    (σ ∩ 𝔻bar = ∅ → closedConvexHull ℝ (invSet σ) ⊆ 𝔻) := by
  have h0 : (0 : ℂ) ∉ σ := fun h => by simpa using hlow h
  have hE : IsCompact (tilde (invSet σ)) := isCompact_tilde (isCompact_invSet hσ h0)
  have hElow : tilde (invSet σ) ⊆ {z | z.im < 0} := by
    intro w hw
    obtain ⟨z, hz, hwz⟩ := mem_tilde.1 hw
    have him : (conj w).im = (1 / z).im := by rw [hwz]
    have hz' := hlow hz
    simp only [Complex.conj_im, one_div, Complex.inv_im, mem_ofPred_eq] at him hz' ⊢
    have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 (by rintro rfl; exact h0 hz)
    have : 0 < -z.im / Complex.normSq z := div_pos (by linarith) hn
    linarith
  obtain ⟨h1, -, h3, h4, h5⟩ := half_plane _ hE hElow
  rw [← tilde_closedConvexHull] at h1 h3 h4 h5
  rw [tilde_tilde] at h3 h4
  set K := closedConvexHull ℝ (invSet σ) with hK
  refine ⟨⟨?_, subset_closedConvexHull, by rw [inter_comm]; exact h3,
    by rw [union_comm]; exact h4⟩, fun hD => ?_⟩
  · have := isCompact_tilde h1
    rwa [tilde_tilde] at this
  · have hsub := h5 (fun w hw => by
      have := invSet_subset_disc hD (mem_tilde.1 hw)
      simpa using this)
    intro w hw
    have := hsub (mem_tilde.2 (show conj (conj w) ∈ K by simpa using hw))
    simpa using this

/-- If a compact set $`\sigma` lies in the open upper half-plane, then $`(\mathrm{P}_\mathbb{C})`
holds with $`K` the closed convex hull of $`\sigma^{-1}`, and $`K \subset \mathbb{D}` if
$`\sigma \cap \overline{\mathbb{D}} = \emptyset`. -/
theorem half_plane_upper (σ : Set ℂ) (hσ : IsCompact σ) (hup : σ ⊆ {z | 0 < z.im}) :
    PC σ (closedConvexHull ℝ (invSet σ)) ∧
    (σ ∩ 𝔻bar = ∅ → closedConvexHull ℝ (invSet σ) ⊆ 𝔻) := by
  have h0 : (0 : ℂ) ∉ σ := fun h => by simpa using hup h
  have hE : IsCompact (invSet σ) := isCompact_invSet hσ h0
  have hElow : invSet σ ⊆ {z | z.im < 0} := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' := hup hz
    simp only [one_div, Complex.inv_im, mem_ofPred_eq] at hz' ⊢
    have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 (by rintro rfl; exact h0 hz)
    have : 0 < z.im / Complex.normSq z := div_pos hz' hn
    rw [neg_div]; linarith
  obtain ⟨h1, -, h3, h4, h5⟩ := half_plane _ hE hElow
  exact ⟨⟨h1, subset_closedConvexHull, h3, h4⟩, fun hD => h5 (invSet_subset_disc hD)⟩

/-- *Half-planes.* Let $`E\subset\mathbb C` be a compact set contained in the open lower half-plane, and
let $`K` be its closed convex hull. Then $`K` is a compact subset of the open lower half-plane,
$`K\cap\widetilde K=\emptyset`, and $`\mathbb C\setminus(K\cup\widetilde K)` is connected. If
$`E\subset\mathbb D`, then $`K\subset\mathbb D`. In particular, if $`\sigma(A)` lies in the open
upper half-plane, then (P$`_{\mathbb C}`) holds with $`K` the closed convex hull of
$`\sigma(A)^{-1}`, and $`K\subset\mathbb D` if $`\sigma(A)\cap\overline{\mathbb D}=\emptyset`; the
same holds, with the roles of the half-planes exchanged, if $`\sigma(A)` lies in the open lower
half-plane. -/
@[blueprint "lem:half-plane", paper_env lemma "3.2"]
theorem half_plane_lemma :
    (∀ E : Set ℂ, IsCompact E → E ⊆ {z | z.im < 0} →
      IsCompact (closedConvexHull ℝ E) ∧ closedConvexHull ℝ E ⊆ {z | z.im < 0} ∧
      closedConvexHull ℝ E ∩ tilde (closedConvexHull ℝ E) = ∅ ∧
      IsConnected (closedConvexHull ℝ E ∪ tilde (closedConvexHull ℝ E))ᶜ ∧
      (E ⊆ 𝔻 → closedConvexHull ℝ E ⊆ 𝔻)) ∧
    (∀ σ : Set ℂ, IsCompact σ → σ ⊆ {z | 0 < z.im} →
      PC σ (closedConvexHull ℝ (invSet σ)) ∧
      (σ ∩ 𝔻bar = ∅ → closedConvexHull ℝ (invSet σ) ⊆ 𝔻)) ∧
    ∀ σ : Set ℂ, IsCompact σ → σ ⊆ {z | z.im < 0} →
      PC σ (closedConvexHull ℝ (invSet σ)) ∧
      (σ ∩ 𝔻bar = ∅ → closedConvexHull ℝ (invSet σ) ⊆ 𝔻) :=
  ⟨half_plane, half_plane_upper, half_plane_lower⟩

open FormalMultilinearSeries in
/-- The Taylor coefficients of $`\sum c_n z^n` at a point $`x_0` of the disc of convergence:
$`h^{(k)}(x_0)/k! = \sum_l \binom{k+l}{l} c_{k+l} x_0^l` (proof of Lemma 3.3). -/
lemma changeOrigin_coeff_hasSum (c : ℕ → ℂ) (x0 : ℂ)
    (hx0 : (‖x0‖₊ : ℝ≥0∞) < (ofScalars ℂ c).radius) (k : ℕ) :
    HasSum (fun l : ℕ => ((k + l).choose l : ℂ) * c (k + l) * x0 ^ l)
      (((ofScalars ℂ c).changeOrigin x0 k) fun _ => 1) := by
  set p := ofScalars ℂ c with hp
  have hpos : 0 < p.radius := lt_of_le_of_lt bot_le hx0
  have hmem : x0 ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero]; exact hx0
  have h1 := (p.hasFPowerSeriesOnBall_changeOrigin k hpos).hasSum hmem
  rw [zero_add] at h1
  have h2 := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => ℂ) ℂ (fun _ => 1)).hasSum h1
  have key : ∀ l : ℕ, (p.changeOriginSeries k l (fun _ => x0)) (fun _ => 1) =
      ((k + l).choose l : ℂ) * c (k + l) * x0 ^ l := by
    intro l
    have hterm : ∀ s : {s : Finset (Fin (k + l)) // s.card = l},
        p (k + l) ((s : Finset _).piecewise (fun _ => x0) fun _ => 1) = c (k + l) * x0 ^ l := by
      intro s
      have h := Finset.prod_piecewise Finset.univ (s : Finset (Fin (k + l))) (fun _ => x0)
        (fun _ => (1 : ℂ))
      simp only [hp, ofScalars, _root_.smul_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, smul_eq_mul]
      rw [h]
      simp [s.2]
    simp only [changeOriginSeries, sum_apply,
      changeOriginSeriesTerm_apply, hterm, Finset.sum_const, Finset.card_univ,
      Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul]
    ring
  have e : (fun l : ℕ => ((k + l).choose l : ℂ) * c (k + l) * x0 ^ l) =
      fun l => (p.changeOriginSeries k l fun _ => x0) fun _ => 1 := funext fun l => (key l).symm
  rw [e]
  exact h2

/-- *Pringsheim.* Let $`h(z)=\sum_{n\ge0}c_nz^n` be a power series with $`c_n\ge0` and radius of
convergence $`R\in(0,\infty)`. Then $`h` cannot be continued holomorphically to a neighbourhood of
$`R`: for no $`\varepsilon>0` is there a holomorphic function on $`D(0,R)\cup D(R,\varepsilon)`
which agrees with $`h` on $`D(0,R)`. Here $`D(a,r)=\{z\in\mathbb C:|z-a|<r\}` denotes the open disc
with centre $`a` and radius $`r`. -/
@[blueprint "lem:pringsheim", paper_env lemma "3.3"]
theorem pringsheim (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (R : ℝ) (hR : 0 < R)
    (hrad : (FormalMultilinearSeries.ofScalars ℂ fun n => (c n : ℂ)).radius = ENNReal.ofReal R)
    (ε : ℝ) (hε : 0 < ε) (ht : ℂ → ℂ) (hd : DifferentiableOn ℂ ht (ball 0 R ∪ ball (R : ℂ) ε))
    (heq : ∀ z ∈ ball (0 : ℂ) R, ht z = ∑' n, (c n : ℂ) * z ^ n) : False := by
  set p := FormalMultilinearSeries.ofScalars ℂ fun n => (c n : ℂ) with hp
  have hpos : 0 < p.radius := by rw [hrad]; exact ENNReal.ofReal_pos.2 hR
  set x0 : ℂ := ((R / 2 : ℝ) : ℂ) with hx0
  have hx0n : ‖x0‖ = R / 2 := by
    rw [hx0, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hx0r : (‖x0‖₊ : ℝ≥0∞) < p.radius := by
    rw [hrad, ← enorm_eq_nnnorm, ← ofReal_norm, hx0n]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 (by linarith)
  -- the closed disc `D̄(R/2, R/2)` meets `|z| = R` only at `R`
  have hsub0 : closedBall x0 (R / 2) ⊆ ball (0 : ℂ) R ∪ ball (R : ℂ) ε := by
    intro z hz
    by_cases hzR : ‖z‖ < R
    · left; simpa using hzR
    · right
      have h1 : ‖z - x0‖ ≤ R / 2 := by simpa [dist_eq_norm] using hz
      have h2 : R ≤ ‖z‖ := not_lt.1 hzR
      have h1' : ‖z - x0‖ ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2' : R ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hR.le h2 2
      rw [Complex.sq_norm, Complex.normSq_apply] at h1' h2'
      simp only [hx0, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        sub_zero] at h1'
      have h3 : R * R ≤ R * z.re := by nlinarith
      have ha1 : R ≤ z.re := le_of_mul_le_mul_left h3 hR
      have ha2 : z.re ≤ R := by
        by_contra hgt
        push Not at hgt
        nlinarith [mul_self_nonneg z.im]
      have ha : z.re = R := le_antisymm ha2 ha1
      have hb : z.im = 0 := by
        rw [ha] at h1'
        have : z.im * z.im ≤ 0 := by nlinarith
        nlinarith [mul_self_nonneg z.im]
      have : z = (R : ℂ) := Complex.ext (by simp [ha]) (by simp [hb])
      rw [this]; exact mem_ball_self hε
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall x0 (R / 2)).exists_cthickening_subset_open
    (isOpen_ball.union isOpen_ball) hsub0
  rw [cthickening_closedBall hδ.le (by positivity)] at hδsub
  set ρ : ℝ≥0 := ⟨R / 2 + δ, by positivity⟩ with hρ
  have hρsub : closedBall x0 (ρ : ℝ) ⊆ ball (0 : ℂ) R ∪ ball (R : ℂ) ε := by
    have e : (ρ : ℝ) = R / 2 + δ := rfl
    rw [e, add_comm]; exact hδsub
  have hρpos : 0 < ρ := by rw [← NNReal.coe_pos]; show 0 < R / 2 + δ; positivity
  -- the Taylor series of the continuation at `R/2` converges on `D(R/2, R/2 + δ)`
  have hC := (hd.mono hρsub).hasFPowerSeriesOnBall hρpos
  have hco := (p.hasFPowerSeriesOnBall hpos).changeOrigin hx0r
  rw [zero_add] at hco
  have hev : ht =ᶠ[𝓝 x0] p.sum := by
    have : ball (0 : ℂ) R ∈ 𝓝 x0 := isOpen_ball.mem_nhds (by
      rw [mem_ball, dist_zero_right, hx0n]; linarith)
    filter_upwards [this] with z hz
    rw [heq z hz]
    show _ = ∑' n : ℕ, p n (fun _ => z)
    congr 1
    ext n
    simp [hp, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm]
  have hq : cauchyPowerSeries ht x0 ρ = p.changeOrigin x0 :=
    hC.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hco.hasFPowerSeriesAt hev
  set q := p.changeOrigin x0 with hqdef
  have hqrad : (ρ : ℝ≥0∞) ≤ q.radius := by rw [← hq]; exact hC.r_le
  set t : ℝ≥0 := ⟨R / 2 + δ / 2, by positivity⟩ with htdef
  have htval : (t : ℝ) = R / 2 + δ / 2 := rfl
  have htρ : (t : ℝ≥0∞) < q.radius := by
    refine lt_of_lt_of_le ?_ hqrad
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    show R / 2 + δ / 2 < R / 2 + δ
    linarith
  have hsum := q.summable_norm_mul_pow htρ
  -- the Taylor coefficients at `R/2` dominate the partial sums of the rearranged series
  have hcoef : ∀ (k : ℕ) (s : Finset ℕ),
      ∑ l ∈ s, ((k + l).choose l : ℝ) * c (k + l) * (R / 2) ^ l ≤ ‖q k‖ := by
    intro k s
    have h1 := changeOrigin_coeff_hasSum (fun n => (c n : ℂ)) x0 hx0r k
    have h2 := Complex.reCLM.hasSum h1
    have e : (fun l : ℕ => ((k + l).choose l : ℝ) * c (k + l) * (R / 2) ^ l) =
        fun l : ℕ => Complex.reCLM (((k + l).choose l : ℂ) * (c (k + l) : ℂ) * x0 ^ l) := by
      funext l
      have e' : ((k + l).choose l : ℂ) * (c (k + l) : ℂ) * x0 ^ l =
          ((((k + l).choose l : ℝ) * c (k + l) * (R / 2) ^ l : ℝ) : ℂ) := by
        rw [hx0]; push_cast; ring
      rw [e']
      exact (Complex.ofReal_re _).symm
    have h3 : HasSum (fun l : ℕ => ((k + l).choose l : ℝ) * c (k + l) * (R / 2) ^ l)
        (Complex.reCLM (q k fun _ => 1)) := by rw [e]; exact h2
    calc _ ≤ Complex.reCLM (q k fun _ => 1) :=
          sum_le_hasSum s (fun l _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc _))
            (by positivity)) h3
      _ ≤ ‖q k fun _ => 1‖ := Complex.re_le_norm _
      _ ≤ ‖q k‖ := by
        have := (q k).le_opNorm (fun _ => 1)
        simpa using this
  -- interchange of summations (all terms are non-negative)
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, c n * ((t : ℝ) + R / 2) ^ n ≤
      ∑' k : ℕ, ‖q k‖ * (t : ℝ) ^ k := by
    intro N
    have e1 : ∀ n : ℕ, c n * ((t : ℝ) + R / 2) ^ n =
        ∑ k ∈ Finset.range (n + 1), (t : ℝ) ^ k * (c n * (R / 2) ^ (n - k) * (n.choose k)) := by
      intro n
      rw [add_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [e1]
    calc _ = ∑ k ∈ Finset.range N, ∑ n ∈ Finset.Ico k N,
            (t : ℝ) ^ k * (c n * (R / 2) ^ (n - k) * (n.choose k)) :=
          Finset.sum_comm' (by
            intro n k
            simp only [Finset.mem_range, Finset.mem_Ico]
            omega)
      _ ≤ ∑ k ∈ Finset.range N, ‖q k‖ * (t : ℝ) ^ k := by
          apply Finset.sum_le_sum
          intro k _
          rw [Finset.sum_Ico_eq_sum_range, ← Finset.mul_sum, mul_comm]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          refine le_trans (le_of_eq ?_) (hcoef k (Finset.range (N - k)))
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Nat.add_sub_cancel_left, Nat.choose_symm_add]
          ring
      _ ≤ ∑' k : ℕ, ‖q k‖ * (t : ℝ) ^ k :=
          hsum.sum_le_tsum _ (fun k _ => by positivity)
  -- so `∑ cₙ (R + δ/2)ⁿ < ∞`, contradicting the definition of `R`
  have hsm : Summable (fun n : ℕ => c n * ((t : ℝ) + R / 2) ^ n) :=
    summable_of_sum_range_le (fun n => mul_nonneg (hc n) (by positivity)) hbound
  have hr0 : (0 : ℝ) ≤ (t : ℝ) + R / 2 := by positivity
  set r : ℝ≥0 := ⟨(t : ℝ) + R / 2, hr0⟩ with hr
  have hrval : (r : ℝ) = (t : ℝ) + R / 2 := rfl
  have hle : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable
    have e : (fun n : ℕ => ‖p n‖ * (r : ℝ) ^ n) =
        fun n : ℕ => c n * ((t : ℝ) + R / 2) ^ n := by
      funext n
      simp [hp, hrval, FormalMultilinearSeries.ofScalars_norm, abs_of_nonneg (hc n)]
    rw [e]; exact hsm
  rw [hrad] at hle
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal hR.le] at h4
  have h5 : (t : ℝ) + R / 2 ≤ R := by rw [← hrval]; exact h4
  rw [htval] at h5
  linarith

/-- Let $`0<R<\infty`, and let $`g` be holomorphic on an open set $`G` which contains the segment
$`[0,R]`. Suppose that $`g(z)=\sum_nb_nz^n` near $`0`, where the $`b_n` are real numbers with
$`b_n\le M` for all $`n`, for some $`M\in\mathbb R`. Suppose also that $`R<1` if $`M\ne0`. Then the
radius of convergence of the series $`\sum_nb_nz^n` is not $`R`. -/
@[blueprint "lem:pringsheim-use", paper_env lemma "3.4"]
theorem pringsheim_use (R : ℝ) (hR : 0 < R) (G : Set ℂ) (hG : IsOpen G)
    (hseg : ∀ t : ℝ, t ∈ Icc 0 R → (t : ℂ) ∈ G) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g G)
    (b : ℕ → ℝ)
    (hgb : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ fun n => (b n : ℂ)) 0)
    (M : ℝ) (hb : ∀ n, b n ≤ M) (hM : M ≠ 0 → R < 1) :
    (FormalMultilinearSeries.ofScalars ℂ fun n => (b n : ℂ)).radius ≠ ENNReal.ofReal R := by
  classical
  intro hrad
  set pb := FormalMultilinearSeries.ofScalars ℂ fun n => (b n : ℂ) with hpb
  -- the series `h(z) = ∑ (M - bₙ) zⁿ` has non-negative coefficients
  let c : ℕ → ℝ := fun n => M - b n
  set pM := FormalMultilinearSeries.ofScalars ℂ fun _ : ℕ => (M : ℂ) with hpM
  set pc := FormalMultilinearSeries.ofScalars ℂ fun n => (c n : ℂ) with hpc
  have hpc' : pc = pM - pb := by
    rw [hpc, hpM, hpb, ← FormalMultilinearSeries.ofScalars_sub]
    congr 1
    ext n
    simp [c]
  -- `∑ M zⁿ` is zero or has radius `1 > R`
  have hpMrad : ENNReal.ofReal R < pM.radius := by
    by_cases hM0 : M = 0
    · have : pM = 0 := by
        rw [hpM, hM0]
        exact (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).2 (by ext; simp)
      rw [this, FormalMultilinearSeries.radius_eq_top_of_forall_image_add_eq_zero 0 0 (by simp)]
      exact ENNReal.ofReal_lt_top
    · have h1 : (1 : ℝ≥0∞) ≤ pM.radius := by
        have := pM.le_radius_of_bound (C := |M|) (r := 1) (fun n => by
          simp [hpM])
        simpa using this
      exact lt_of_lt_of_le (ENNReal.ofReal_lt_one.2 (hM hM0)) h1
  -- so the radius of convergence of `h` is also `R`
  have hradc : pc.radius = ENNReal.ofReal R := by
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      have h1 : min pM.radius pc.radius ≤ (pM + -pc).radius := by
        simpa [FormalMultilinearSeries.radius_neg] using
          FormalMultilinearSeries.min_radius_le_radius_add pM (-pc)
      have e : pM + -pc = pb := by rw [hpc']; abel
      rw [e, hrad] at h1
      exact absurd h1 (not_le.2 (lt_min hpMrad hlt))
    · have h1 : min pM.radius pb.radius ≤ (pM + -pb).radius := by
        simpa [FormalMultilinearSeries.radius_neg] using
          FormalMultilinearSeries.min_radius_le_radius_add pM (-pb)
      rw [← sub_eq_add_neg, ← hpc', hrad, min_eq_right hpMrad.le] at h1
      exact h1
  -- the stadium `N` around `[0, R]`, inside `G`, and avoiding `1` if `M ≠ 0`
  set seg : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Icc 0 R with hsegdef
  have hsegc : IsCompact seg := isCompact_Icc.image Complex.continuous_ofReal
  have hsegconv : Convex ℝ seg := (convex_Icc 0 R).linear_image Complex.ofRealCLM.toLinearMap
  have hG' : IsOpen (G ∩ {z : ℂ | M ≠ 0 → z ≠ 1}) := by
    apply hG.inter
    by_cases hM0 : M = 0
    · simp [hM0]
    · have : {z : ℂ | M ≠ 0 → z ≠ 1} = {1}ᶜ := by ext z; simp [hM0]
      rw [this]; exact isOpen_compl_singleton
  have hsegG : seg ⊆ G ∩ {z : ℂ | M ≠ 0 → z ≠ 1} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hseg t ht, fun hM0 h1 => ?_⟩
    have h1' : ((t : ℝ) : ℂ) = 1 := h1
    have : t = 1 := by exact_mod_cast h1'
    linarith [hM hM0, ht.2]
  obtain ⟨ε, hε, hN⟩ := hsegc.exists_thickening_subset_open hG' hsegG
  set N := thickening ε seg with hNdef
  have h0seg : (0 : ℂ) ∈ seg := ⟨0, ⟨le_rfl, hR.le⟩, by simp⟩
  have hRseg : (R : ℂ) ∈ seg := ⟨R, ⟨hR.le, le_rfl⟩, rfl⟩
  have h0N : (0 : ℂ) ∈ N := Metric.self_subset_thickening hε seg h0seg
  have hRN : ball (R : ℂ) ε ⊆ N := Metric.ball_subset_thickening hRseg ε
  -- `q = M/(1-z) - g` is holomorphic on `N`
  let q : ℂ → ℂ := fun z => M / (1 - z) - g z
  have hq : ∀ z ∈ N, AnalyticAt ℂ q z := by
    intro z hz
    have hzG := hN hz
    have h1 : AnalyticAt ℂ (fun z : ℂ => (M : ℂ) / (1 - z)) z := by
      by_cases hM0 : M = 0
      · have : (fun z : ℂ => (M : ℂ) / (1 - z)) = fun _ => 0 := by funext z; simp [hM0]
        rw [this]; exact analyticAt_const
      · have hnum : AnalyticAt ℂ (fun _ : ℂ => (M : ℂ)) z := analyticAt_const
        have hden : AnalyticAt ℂ (fun w : ℂ => 1 - w) z := by fun_prop
        refine hnum.div hden ?_
        intro h
        exact hzG.2 hM0 (by rw [sub_eq_zero] at h; exact h.symm)
    exact h1.sub (hg.analyticAt (hG.mem_nhds hzG.1))
  have hpos : 0 < pc.radius := by rw [hradc]; exact ENNReal.ofReal_pos.2 hR
  have hballsub : ball (0 : ℂ) R ⊆ Metric.eball 0 pc.radius := by
    intro z hz
    rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero, ← ofReal_norm, hradc]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 (by simpa using hz)
  have hh : AnalyticOnNhd ℂ pc.sum (Metric.eball 0 pc.radius) :=
    (pc.hasFPowerSeriesOnBall hpos).analyticOnNhd
  -- near `0`, `h = M/(1-z) - g`
  have hev : pc.sum =ᶠ[𝓝 0] q := by
    obtain ⟨r, hr⟩ := hgb
    filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr.r_pos, Metric.ball_mem_nhds (0 : ℂ) one_pos]
      with z hz hz1
    have h1 := hr.hasSum hz
    rw [zero_add] at h1
    simp only [hpb, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h1
    have h2 : HasSum (fun n : ℕ => (M : ℂ) * z ^ n) ((M : ℂ) / (1 - z)) := by
      rw [div_eq_mul_inv]
      have hzn : ‖z‖ < 1 := by simpa using hz1
      have hgeo : HasSum (fun n : ℕ => z ^ n) (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hzn
      exact hgeo.mul_left (M : ℂ)
    have h3 := h2.sub h1
    have h4 : pc.sum z = ∑' n : ℕ, ((M : ℂ) * z ^ n - (b n : ℂ) * z ^ n) := by
      show ∑' n : ℕ, pc n (fun _ => z) = _
      congr 1
      ext n
      simp only [hpc, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, c]
      push_cast
      ring
    rw [h4]
    exact h3.tsum_eq
  -- identity theorem on the convex set `D(0,R) ∩ N`
  have hEq : EqOn pc.sum q (ball (0 : ℂ) R ∩ N) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => hh z (hballsub hz.1))
      (fun z hz => hq z hz.2)
      ((convex_ball (0 : ℂ) R).inter (hsegconv.thickening ε)).isPreconnected
      ⟨by simpa using hR, h0N⟩ hev
  -- the continuation of `h` to `D(0,R) ∪ D(R,ε)`, contradicting Pringsheim's theorem
  refine pringsheim c (fun n => sub_nonneg.2 (hb n)) R hR hradc ε hε
    (fun z => if z ∈ ball (0 : ℂ) R then pc.sum z else q z) ?_ ?_
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    by_cases hz0 : z ∈ ball (0 : ℂ) R
    · refine (hh z (hballsub hz0)).differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz0] with w hw
      exact if_pos hw
    · have hzR : z ∈ ball (R : ℂ) ε := hz.resolve_left hz0
      refine (hq z (hRN hzR)).differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hzR] with w hw
      by_cases hw0 : w ∈ ball (0 : ℂ) R
      · rw [if_pos hw0]; exact hEq ⟨hw0, hRN hw⟩
      · exact if_neg hw0
  · intro z hz
    rw [if_pos hz]
    show ∑' n : ℕ, pc n (fun _ => z) = _
    congr 1
    ext n
    simp [hpc, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

/-- Let $`L\subset\mathbb D` be a compact set such that $`\mathbb C\setminus L` is connected. Then
$`\mathbb D\setminus L` is connected. -/
@[blueprint "lem:topology", paper_env lemma "3.5"]
theorem topology (L : Set ℂ) (hL : IsCompact L) (hLD : L ⊆ 𝔻) (hconn : IsConnected Lᶜ) :
    IsConnected (𝔻 \ L) := by
  -- choose `r < 1` with `L ⊂ {|z| ≤ r}`
  obtain ⟨r, hr0, hr1, hLr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z ∈ L, ‖z‖ ≤ r := by
    rcases L.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, by simp⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hL.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖x₀‖, norm_nonneg _, by simpa using hLD hx₀, fun z hz => hmax hz⟩
  -- the annulus `{r < |z| < 1}` is connected and contained in `𝔻 ∖ L`
  set Ann : Set ℂ := {z : ℂ | ‖z‖ ∈ Ioo r 1} with hAnn
  have hAnnc : IsPreconnected Ann :=
    isPreconnected_norm_preimage isPreconnected_Ioo (fun t ht => hr0.trans ht.1.le)
  have hAnnsub : Ann ⊆ 𝔻 \ L := by
    intro z hz
    exact ⟨by simpa using hz.2, fun hzL => not_lt.2 (hLr z hzL) hz.1⟩
  have hopen : IsOpen (𝔻 \ L) := Metric.isOpen_ball.sdiff hL.isClosed
  have hw0 : (((r + 1) / 2 : ℝ) : ℂ) ∈ Ann := by
    show ‖(((r + 1) / 2 : ℝ) : ℂ)‖ ∈ Ioo r 1
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    constructor <;> linarith
  -- every component of `𝔻 ∖ L` meets the annulus
  have hmeet : ∀ z ∈ 𝔻 \ L, (connectedComponentIn (𝔻 \ L) z ∩ Ann).Nonempty := by
    intro z hz
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    set U := connectedComponentIn (𝔻 \ L) z with hU
    have hUo : IsOpen U := hopen.connectedComponentIn
    have hUsub : U ⊆ 𝔻 \ L := connectedComponentIn_subset _ _
    have hzU : z ∈ U := mem_connectedComponentIn hz
    have hUr : U ⊆ closedBall (0 : ℂ) r := by
      intro w hw
      rw [mem_closedBall, dist_zero_right]
      by_contra hlt
      have : w ∈ U ∩ Ann := ⟨hw, not_le.1 hlt, by simpa using (hUsub hw).1⟩
      rw [hemp] at this; exact this
    have hcl : closure U ⊆ closedBall (0 : ℂ) r := closure_minimal hUr isClosed_closedBall
    -- `U` is open and closed in `ℂ ∖ L`
    have hsub : Lᶜ ⊆ U := by
      apply hconn.isPreconnected.subset_of_closure_inter_subset hUo ⟨z, hz.2, hzU⟩
      rintro q ⟨hqcl, hqL⟩
      have hqD : q ∈ 𝔻 \ L := by
        refine ⟨?_, hqL⟩
        have := hcl hqcl
        rw [mem_closedBall, dist_zero_right] at this
        simpa using lt_of_le_of_lt this hr1
      have hU'o : IsOpen (connectedComponentIn (𝔻 \ L) q) := hopen.connectedComponentIn
      obtain ⟨q', hq'1, hq'2⟩ :=
        mem_closure_iff.1 hqcl _ hU'o (mem_connectedComponentIn hqD)
      have e1 := connectedComponentIn_eq hq'1
      have e2 := connectedComponentIn_eq hq'2
      rw [hU, e2, ← e1]
      exact mem_connectedComponentIn hqD
    have h2 : (2 : ℂ) ∈ Lᶜ := by
      intro h
      have := hLD h
      simp at this
    have := hUr (hsub h2)
    rw [mem_closedBall, dist_zero_right] at this
    norm_num at this
    linarith
  refine ⟨⟨_, hAnnsub hw0⟩, ?_⟩
  apply isPreconnected_of_forall (((r + 1) / 2 : ℝ) : ℂ)
  intro z hz
  obtain ⟨q, hq1, hq2⟩ := hmeet z hz
  refine ⟨connectedComponentIn (𝔻 \ L) z ∪ Ann,
    union_subset (connectedComponentIn_subset _ _) hAnnsub, Or.inr hw0,
    Or.inl (mem_connectedComponentIn hz), ?_⟩
  exact IsPreconnected.union q hq1 hq2 isPreconnected_connectedComponentIn hAnnc

end ConvexISP
