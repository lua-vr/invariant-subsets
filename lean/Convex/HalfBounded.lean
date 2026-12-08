/-
§3.a and §3.c of `convex-ISP-05.tex`: Theorem 3.1 (`thm:half-bounded`), functionals which are bounded
above on an orbit.

The theorem is stated separately for complex spaces (hypothesis (P_ℂ), structure `PC`) and for real
spaces (hypothesis (P_ℝ); the spectrum is that of the complexification, `σℝ`).
-/
import Convex.Pringsheim

open Set Filter Topology Metric
open scoped ComplexConjugate NNReal ENNReal

noncomputable section

namespace ConvexISP

/-- The half-line `[a, ∞)` as a subset of `ℂ`. -/
def realIci (a : ℝ) : Set ℂ := ((↑) : ℝ → ℂ) '' Ici a


open FormalMultilinearSeries in
/-- `g(z) = ∑ cₙ zⁿ` on a disc, as a `HasFPowerSeriesOnBall` statement. -/
lemma hasFPowerSeriesOnBall_ofScalars_of_hasSum {c : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ≥0∞} (hr : 0 < r)
    (h : ∀ z ∈ Metric.eball (0 : ℂ) r, HasSum (fun n => c n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 r := by
  refine ⟨?_, hr, ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r' hr' => ?_
    have hz : ((r' : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) r := by
      have h1 : ‖((r' : ℝ) : ℂ)‖ₑ = (r' : ℝ≥0∞) := by
        rw [← ofReal_norm]; simp
      rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero, h1]
      exact hr'
    have h1 := ((h _ hz).summable.tendsto_atTop_zero).norm
    apply FormalMultilinearSeries.le_radius_of_tendsto (l := 0)
    simpa [ofScalars_norm, norm_mul, norm_pow] using h1
  · intro z hz
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using h z hz

/-- Gluing and Liouville, as used three times in the proof of Theorem 3.1: `g₁` holomorphic on the
open set `Ω`, `f` holomorphic on the open set `V`, `Ω ∪ V = ℂ`, `g₁ = f` on `Ω ∩ V`, `V` contains a
neighbourhood of infinity and `f → 0` at infinity. Then `g₁ = 0` on `Ω` and `f = 0` on `V`. -/
lemma glue_liouville {Ω V : Set ℂ} (hΩ : IsOpen Ω) (hV : IsOpen V) (hcov : Ω ∪ V = univ)
    {g₁ f : ℂ → ℂ} (hg₁ : DifferentiableOn ℂ g₁ Ω) (hf : DifferentiableOn ℂ f V)
    (heq : ∀ z ∈ Ω ∩ V, g₁ z = f z) (hVc : V ∈ cocompact ℂ)
    (hlim : Tendsto f (cocompact ℂ) (𝓝 0)) : (∀ z ∈ Ω, g₁ z = 0) ∧ ∀ z ∈ V, f z = 0 := by
  classical
  let F : ℂ → ℂ := fun z => if z ∈ Ω then g₁ z else f z
  have hFΩ : ∀ z ∈ Ω, F z = g₁ z := fun z hz => if_pos hz
  have hFV : ∀ z ∈ V, F z = f z := by
    intro z hz
    by_cases hzΩ : z ∈ Ω
    · rw [hFΩ z hzΩ]; exact heq z ⟨hzΩ, hz⟩
    · exact if_neg hzΩ
  have hF : Differentiable ℂ F := by
    intro z
    have hz : z ∈ Ω ∪ V := hcov ▸ mem_univ z
    rcases hz with hz | hz
    · exact ((hg₁ z hz).differentiableAt (hΩ.mem_nhds hz)).congr_of_eventuallyEq
        (eventually_of_mem (hΩ.mem_nhds hz) hFΩ)
    · exact ((hf z hz).differentiableAt (hV.mem_nhds hz)).congr_of_eventuallyEq
        (eventually_of_mem (hV.mem_nhds hz) hFV)
  have hFlim : Tendsto F (cocompact ℂ) (𝓝 0) :=
    hlim.congr' (eventually_of_mem hVc fun z hz => (hFV z hz).symm)
  have hF0 := hF.eq_const_of_tendsto_cocompact hFlim
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [← hFΩ z hz, hF0]; rfl
  · rw [← hFV z hz, hF0]; rfl

section GenFun

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- The generating function of an orbit: `f(z) = ⟨(I - zB)⁻¹ y, y*⟩` (proof of Theorem 3.1). -/
def genFun (B : Y →L[ℂ] Y) (y : Y) (ys : StrongDual ℂ Y) (z : ℂ) : ℂ :=
  ys (Ring.inverse (1 - z • B) y)

/-- `I - zB` is invertible when `z = 0` or `1/z ∉ σ(B)`. -/
lemma isUnit_one_sub_smul (B : Y →L[ℂ] Y) {z : ℂ} (hz : z = 0 ∨ z⁻¹ ∉ spectrum ℂ B) :
    IsUnit (1 - z • B) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · have h := hz.resolve_left hz0
    rw [spectrum.notMem_iff] at h
    have : (1 - z • B) = (Units.mk0 z hz0) • (algebraMap ℂ (Y →L[ℂ] Y) z⁻¹ - B) := by
      rw [Units.smul_def, Units.val_mk0, smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul,
        mul_inv_cancel₀ hz0, one_smul]
    rw [this]
    exact h.smul _

/-- `f` is holomorphic where `I - zB` is invertible. -/
lemma genFun_analyticAt (B : Y →L[ℂ] Y) (y : Y) (ys : StrongDual ℂ Y) {z : ℂ}
    (hz : IsUnit (1 - z • B)) : AnalyticAt ℂ (genFun B y ys) z := by
  have h1 : AnalyticAt ℂ (fun w : ℂ => (1 : Y →L[ℂ] Y) - w • B) z :=
    analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  have h2 : AnalyticAt ℂ (Ring.inverse : (Y →L[ℂ] Y) → (Y →L[ℂ] Y)) (1 - z • B) := by
    obtain ⟨u, hu⟩ := hz
    rw [← hu]
    exact analyticAt_inverse u
  have h3 : AnalyticAt ℂ (fun w : ℂ => Ring.inverse ((1 : Y →L[ℂ] Y) - w • B)) z :=
    AnalyticAt.comp (g := Ring.inverse) (f := fun w : ℂ => (1 : Y →L[ℂ] Y) - w • B) h2 h1
  exact ((ys.comp (ContinuousLinearMap.apply ℂ Y y)).analyticAt _).comp h3

/-- Near `0`, `f(z) = ∑ ⟨Bⁿ y, y*⟩ zⁿ`. -/
lemma genFun_hasSum (B : Y →L[ℂ] Y) (y : Y) (ys : StrongDual ℂ Y) {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) ‖B‖ₑ⁻¹) :
    HasSum (fun n : ℕ => ys ((B ^ n) y) * z ^ n) (genFun B y ys z) := by
  have h := (hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ B).hasSum hz
  have h2 := (ys.comp (ContinuousLinearMap.apply ℂ Y y)).hasSum h
  simp only [zero_add] at h2
  have h3 : HasSum (fun n : ℕ => (ys.comp (ContinuousLinearMap.apply ℂ Y y))
      ((ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (B ^ n)) fun _ => z)) (genFun B y ys z) := h2
  convert h3 using 2 with n
  simp [mul_comm]

lemma genFun_hasFPowerSeriesOnBall (B : Y →L[ℂ] Y) (y : Y) (ys : StrongDual ℂ Y) :
    HasFPowerSeriesOnBall (genFun B y ys)
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ => ys ((B ^ n) y)) 0 ‖B‖ₑ⁻¹ :=
  hasFPowerSeriesOnBall_ofScalars_of_hasSum (by simp) fun _ hz => genFun_hasSum B y ys hz

/-- `(I - zB)⁻¹ = z⁻¹ (z⁻¹ - B)⁻¹` for `z ≠ 0`. -/
lemma genFun_eq_resolvent (B : Y →L[ℂ] Y) (y : Y) (ys : StrongDual ℂ Y) {z : ℂ} (hz : z ≠ 0) :
    genFun B y ys z = z⁻¹ * ys (resolvent B z⁻¹ y) := by
  have h := spectrum.units_smul_resolvent (r := (Units.mk0 z hz)⁻¹) (s := z⁻¹) (a := B)
  simp only [inv_inv, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul,
    mul_inv_cancel₀ hz] at h
  have h2 : resolvent (z • B) (1 : ℂ) = Ring.inverse (1 - z • B) := by
    simp [resolvent]
  rw [genFun, ← h2, ← h]
  simp

/-- `f(z) → 0` as `z → ∞`, if `B` is invertible. -/
lemma genFun_tendsto_cocompact (B : Y →L[ℂ] Y) (y : Y) (ys : StrongDual ℂ Y)
    (h0 : (0 : ℂ) ∉ spectrum ℂ B) : Tendsto (genFun B y ys) (cocompact ℂ) (𝓝 0) := by
  have hc : ContinuousAt (fun w : ℂ => ys (resolvent B w y)) 0 := by
    have h1 : ContinuousAt (resolvent B) (0 : ℂ) :=
      (spectrum.hasDerivAt_resolvent_const_left (a := B) (k := (0 : ℂ)) (by simpa [spectrum] using h0)).continuousAt
    exact (ys.comp (ContinuousLinearMap.apply ℂ Y y)).continuous.continuousAt.comp h1
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]; exact Filter.tendsto_inv₀_cobounded
  have h2 : Tendsto (fun z : ℂ => z⁻¹ * ys (resolvent B z⁻¹ y)) (cocompact ℂ)
      (𝓝 (0 * ys (resolvent B (0 : ℂ) y))) := hinv.mul (hc.tendsto.comp hinv)
  rw [zero_mul] at h2
  refine h2.congr' ?_
  have : ({0} : Set ℂ)ᶜ ∈ cocompact ℂ := isCompact_singleton.compl_mem_cocompact
  exact eventually_of_mem this fun z hz => (genFun_eq_resolvent B y ys hz).symm

end GenFun

open FormalMultilinearSeries in
/-- The claim in the proof of Theorem 3.1: if `g` is holomorphic near `[0, ∞)`, and
`g(z) = ∑ bₙ zⁿ` near `0` with real `bₙ ≤ M`, then the radius of convergence is `∞` if `M = 0`, and
it is at least `1` in general. This is where Lemma 3.4 (Pringsheim) is used. -/
lemma radius_claim (g : ℂ → ℂ) (b : ℕ → ℝ) (hg : ∀ t : ℝ, 0 ≤ t → AnalyticAt ℂ g t)
    (hgb : HasFPowerSeriesAt g (ofScalars ℂ fun n => (b n : ℂ)) 0) (M : ℝ) (hb : ∀ n, b n ≤ M) :
    (M = 0 → (ofScalars ℂ fun n => (b n : ℂ)).radius = ⊤) ∧
      1 ≤ (ofScalars ℂ fun n => (b n : ℂ)).radius := by
  set p := ofScalars ℂ fun n => (b n : ℂ) with hp
  have hpos : 0 < p.radius := hgb.radius_pos
  have key : p.radius ≠ ⊤ → M ≠ 0 ∧ 1 ≤ p.radius.toReal := by
    intro htop
    have hR : 0 < p.radius.toReal := ENNReal.toReal_pos hpos.ne' htop
    by_contra hcon
    have hM : M ≠ 0 → p.radius.toReal < 1 := by
      intro hM0
      by_contra h1
      exact hcon ⟨hM0, not_lt.1 h1⟩
    refine pringsheim_use p.radius.toReal hR {z | AnalyticAt ℂ g z} (isOpen_analyticAt ℂ g)
      (fun t ht => hg t ht.1) g (fun z hz => hz.differentiableAt.differentiableWithinAt) b hgb M hb
      hM ?_
    rw [ENNReal.ofReal_toReal htop]
  constructor
  · intro hM
    by_contra htop
    exact (key htop).1 hM
  · by_cases htop : p.radius = ⊤
    · rw [htop]; exact le_top
    · have := (key htop).2
      rw [← ENNReal.ofReal_toReal htop]
      exact ENNReal.one_le_ofReal.2 this

section Core

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

lemma unitDisc_subset_eball {r : ℝ≥0∞} (h : 1 ≤ r) : 𝔻 ⊆ Metric.eball (0 : ℂ) r := by
  intro z hz
  rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero, ← ofReal_norm]
  exact lt_of_lt_of_le (ENNReal.ofReal_lt_one.2 (by simpa using hz)) h

open FormalMultilinearSeries in
/-- The complex case of Theorem 3.1 (§3.c), parts (a) (`M = 0`, `Ω = ℂ`) and (b) (`K ⊂ 𝔻`, `Ω = 𝔻`)
together: if `Re ⟨Bⁿ y, y*⟩ ≤ M` for all `n`, then `⟨Bⁿ y, y*⟩ = 0` for all `n`. -/
theorem core_complex (B : Y →L[ℂ] Y) (h0 : (0 : ℂ) ∉ spectrum ℂ B) (K : Set ℂ)
    (hK : PC (spectrum ℂ B) K) (y : Y) (ys : StrongDual ℂ Y) (M : ℝ)
    (hM : ∀ n : ℕ, (ys ((B ^ n) y)).re ≤ M) (hcase : M = 0 ∨ K ⊆ 𝔻) :
    ∀ n : ℕ, ys ((B ^ n) y) = 0 := by
  classical
  set a : ℕ → ℂ := fun n => ys ((B ^ n) y) with ha
  set f := genFun B y ys with hf
  have hKcl := hK.compact.isClosed
  have hKtcl := isClosed_tilde hKcl
  -- `f` is holomorphic on `ℂ ∖ K`
  have hfK : ∀ z, z ∉ K → AnalyticAt ℂ f z := by
    intro z hz
    apply genFun_analyticAt
    apply isUnit_one_sub_smul
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right; intro hmem; exact hz (hK.sub ⟨z⁻¹, hmem, by simp⟩)
  -- `K ∪ K̃` contains no real number
  have hreal : ∀ t : ℝ, (t : ℂ) ∉ K ∪ tilde K := by
    intro t ht
    have h1 : (t : ℂ) ∈ K := by
      rcases ht with h | h
      · exact h
      · simpa using mem_tilde.1 h
    have h2 : (t : ℂ) ∈ tilde K := mem_tilde.2 (by simpa using h1)
    have : (t : ℂ) ∈ K ∩ tilde K := ⟨h1, h2⟩
    rw [hK.disj] at this; exact this
  -- the reflected function `f#`
  let fs : ℂ → ℂ := fun z => conj (f (conj z))
  have hfs : ∀ z, z ∉ tilde K → AnalyticAt ℂ fs z := by
    intro z hz
    have hd : DifferentiableOn ℂ fs (tilde K)ᶜ := by
      intro w hw
      have hw' : conj w ∉ K := fun h => hw (mem_tilde.2 h)
      have := (hfK _ hw').differentiableAt.conj_conj
      rw [Complex.conj_conj] at this
      exact this.differentiableWithinAt
    exact hd.analyticAt (hKtcl.isOpen_compl.mem_nhds hz)
  let g : ℂ → ℂ := fun z => (f z + fs z) / 2
  let b : ℕ → ℝ := fun n => (a n).re
  have hgb : HasFPowerSeriesOnBall g (ofScalars ℂ fun n => (b n : ℂ)) 0 ‖B‖ₑ⁻¹ := by
    apply hasFPowerSeriesOnBall_ofScalars_of_hasSum (by simp)
    intro z hz
    have h1 := genFun_hasSum B y ys hz
    have hz' : conj z ∈ Metric.eball (0 : ℂ) ‖B‖ₑ⁻¹ := by
      rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero] at hz ⊢
      rwa [← ofReal_norm, Complex.norm_conj, ofReal_norm]
    have h2 := (genFun_hasSum B y ys hz').star
    have h3 := (h1.add h2).div_const 2
    have h4 : HasSum (fun i : ℕ => (ys ((B ^ i) y) * z ^ i +
        star (ys ((B ^ i) y) * (starRingEnd ℂ) z ^ i)) / 2) (g z) := h3
    convert h4 using 2 with n
    have hbn : (b n : ℂ) = (a n + conj (a n)) / 2 := by
      rw [Complex.add_conj]; push_cast; ring
    rw [hbn]
    simp only [star_mul', star_pow, Complex.star_def, Complex.conj_conj, ha]
    ring
  have hg : ∀ z, z ∉ K ∪ tilde K → AnalyticAt ℂ g z := fun z hz =>
    ((hfK z (fun h => hz (Or.inl h))).add (hfs z (fun h => hz (Or.inr h)))).div
      analyticAt_const two_ne_zero
  set p := ofScalars ℂ fun n => (b n : ℂ) with hp
  -- the claim: `R = ∞` in case (a), `R ≥ 1` in case (b)
  obtain ⟨hrad0, hrad1⟩ :=
    radius_claim g b (fun t _ => hg _ (hreal t)) hgb.hasFPowerSeriesAt M hM
  -- `Ω = ℂ` in case (a), `Ω = 𝔻` in case (b)
  obtain ⟨Ω, hΩo, hKΩ, hΩ0, hΩsub, hΩconn⟩ : ∃ Ω : Set ℂ, IsOpen Ω ∧ K ⊆ Ω ∧ (0 : ℂ) ∈ Ω ∧
      Ω ⊆ Metric.eball 0 p.radius ∧ IsPreconnected (Ω \ (K ∪ tilde K)) := by
    rcases hcase with hM0 | hKD
    · refine ⟨univ, isOpen_univ, subset_univ _, mem_univ _, ?_, ?_⟩
      · rw [hrad0 hM0]; simp
      · rw [← compl_eq_univ_sdiff]; exact hK.conn.isPreconnected
    · refine ⟨𝔻, Metric.isOpen_ball, hKD, by simp, unitDisc_subset_eball hrad1, ?_⟩
      have hL : K ∪ tilde K ⊆ 𝔻 := union_subset hKD
        (fun w hw => by have := hKD (mem_tilde.1 hw); simpa using this)
      exact (topology _ (hK.compact.union (isCompact_tilde hK.compact)) hL hK.conn).isPreconnected
  have hpos : 0 < p.radius := hgb.radius_pos
  have hg0 : AnalyticOnNhd ℂ p.sum (Metric.eball 0 p.radius) :=
    (p.hasFPowerSeriesOnBall hpos).analyticOnNhd
  have hev : p.sum =ᶠ[𝓝 0] g := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hgb.r_pos] with z hz
    have := hgb.sum hz
    rw [zero_add] at this
    exact this.symm
  have hU0 : (0 : ℂ) ∈ Ω \ (K ∪ tilde K) := ⟨hΩ0, by simpa using hreal 0⟩
  -- identity theorem: `g₀ = g` on `Ω ∖ (K ∪ K̃)`
  have hEq : EqOn p.sum g (Ω \ (K ∪ tilde K)) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => hg0 z (hΩsub hz.1))
      (fun z hz => hg z hz.2) hΩconn hU0 hev
  -- `f` and `2 g₀ - f#` glue to an entire function vanishing at infinity
  have hglue := glue_liouville (Ω := Ω \ tilde K) (V := Kᶜ) (hΩo.sdiff hKtcl) hKcl.isOpen_compl
    (by
      ext z
      simp only [mem_union, Set.mem_sdiff, mem_compl_iff, mem_univ, iff_true]
      by_cases h : z ∈ K
      · left
        refine ⟨hKΩ h, fun ht => ?_⟩
        have : z ∈ K ∩ tilde K := ⟨h, ht⟩
        rw [hK.disj] at this; exact this
      · exact Or.inr h)
    (g₁ := fun z => 2 * p.sum z - fs z) (f := f)
    (fun z hz => (((hg0 z (hΩsub hz.1)).differentiableAt.const_mul 2).sub
      (hfs z hz.2).differentiableAt).differentiableWithinAt)
    (fun z hz => (hfK z hz).differentiableAt.differentiableWithinAt)
    (by
      rintro z ⟨⟨hzΩ, hzt⟩, hzK⟩
      have := hEq ⟨hzΩ, fun h => h.elim hzK hzt⟩
      simp only [this, g]
      ring)
    hK.compact.compl_mem_cocompact (genFun_tendsto_cocompact B y ys h0)
  have h0K : (0 : ℂ) ∉ K := fun h => hreal 0 (Or.inl (by simpa using h))
  have hf0 : f =ᶠ[𝓝 0] 0 := eventually_of_mem (hKcl.isOpen_compl.mem_nhds h0K) hglue.2
  have hpa := (genFun_hasFPowerSeriesOnBall B y ys).hasFPowerSeriesAt.eq_zero_of_eventually hf0
  intro n
  exact congrFun ((ofScalars_series_eq_zero (E := ℂ)).1 hpa) n

open FormalMultilinearSeries in
/-- The real case of Theorem 3.1 (§3.c), in the form used after complexification: `B` is an operator
on a complex space with `σ(B) ∩ [0,∞) = ∅`, the Taylor coefficients `⟨Bⁿ y, y*⟩ = bₙ` are real and
`bₙ ≤ M`; case (a) is `M = 0`, case (b) is `σ(B) ∩ 𝔻̄ = ∅`. Then all `bₙ` vanish. -/
theorem core_real (B : Y →L[ℂ] Y) (h0 : (0 : ℂ) ∉ spectrum ℂ B)
    (hP : spectrum ℂ B ∩ realIci 0 = ∅) (y : Y) (ys : StrongDual ℂ Y) (b : ℕ → ℝ)
    (hb : ∀ n : ℕ, ys ((B ^ n) y) = (b n : ℂ)) (M : ℝ) (hM : ∀ n, b n ≤ M)
    (hcase : M = 0 ∨ spectrum ℂ B ∩ 𝔻bar = ∅) : ∀ n, b n = 0 := by
  set f := genFun B y ys with hf
  set p := ofScalars ℂ fun n => (b n : ℂ) with hp
  have hfp : HasFPowerSeriesOnBall f p 0 ‖B‖ₑ⁻¹ := by
    have := genFun_hasFPowerSeriesOnBall B y ys
    have e : (fun n : ℕ => ys ((B ^ n) y)) = fun n => (b n : ℂ) := funext hb
    rwa [e] at this
  -- `[0,∞) ⊂ ℂ ∖ K`
  have hunit_real : ∀ t : ℝ, 0 ≤ t → IsUnit (1 - (t : ℂ) • B) := by
    intro t ht
    apply isUnit_one_sub_smul
    by_cases h : (t : ℂ) = 0
    · exact Or.inl h
    · right; intro hmem
      have : (t : ℂ)⁻¹ ∈ spectrum ℂ B ∩ realIci 0 :=
        ⟨hmem, t⁻¹, inv_nonneg.2 ht, by push_cast; rfl⟩
      rw [hP] at this; exact this
  obtain ⟨hrad0, hrad1⟩ := radius_claim f b
    (fun t ht => genFun_analyticAt B y ys (hunit_real t ht)) hfp.hasFPowerSeriesAt M hM
  have hpos : 0 < p.radius := hfp.radius_pos
  have hg0 : AnalyticOnNhd ℂ p.sum (Metric.eball 0 p.radius) :=
    (p.hasFPowerSeriesOnBall hpos).analyticOnNhd
  have hev : p.sum =ᶠ[𝓝 0] f := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hfp.r_pos] with z hz
    have := hfp.sum hz
    rw [zero_add] at this
    exact this.symm
  suffices hs : ∀ᶠ z in 𝓝 (0 : ℂ), p.sum z = 0 by
    have hp0 : p = 0 := (p.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt.eq_zero_of_eventually hs
    intro n
    have := congrFun ((ofScalars_series_eq_zero (E := ℂ)).1 hp0) n
    simpa using this
  have hlim := genFun_tendsto_cocompact B y ys h0
  have hspcl : IsOpen (spectrum ℂ B)ᶜ := (spectrum.isClosed (𝕜 := ℂ) B).isOpen_compl
  rcases hcase with hM0 | hD
  · -- case (a): `g₀` is entire and equals `f` near infinity
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hspcl 0 h0
    have hρ : 0 < 1 / δ := by positivity
    have hV : ∀ z : ℂ, 1 / δ < ‖z‖ → IsUnit (1 - z • B) := by
      intro z hz
      apply isUnit_one_sub_smul
      right
      have hzpos : 0 < ‖z‖ := lt_trans hρ hz
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_inv, inv_lt_comm₀ hzpos hδ]
      simpa [one_div] using hz
    have hW : IsPreconnected (realIci 0 ∪ {z : ℂ | ‖z‖ ∈ Ioi (1 / δ)}) := by
      refine IsPreconnected.union ((1 / δ + 1 : ℝ) : ℂ) ⟨1 / δ + 1, by
        simp only [mem_Ici]; positivity, rfl⟩ ?_ ?_
        (isPreconnected_norm_preimage isPreconnected_Ioi (fun t ht => (lt_trans hρ ht).le))
      · show ‖((1 / δ + 1 : ℝ) : ℂ)‖ ∈ Ioi (1 / δ)
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        simp
      · exact isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn
    have htop := hrad0 hM0
    have hEq : EqOn p.sum f (realIci 0 ∪ {z : ℂ | ‖z‖ ∈ Ioi (1 / δ)}) :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun z _ => hg0 z (by rw [htop]; simp))
        (fun z hz => by
          rcases hz with ⟨t, ht, rfl⟩ | hz
          · exact genFun_analyticAt B y ys (hunit_real t ht)
          · exact genFun_analyticAt B y ys (hV z hz))
        hW (Or.inl ⟨0, by simp, by simp⟩) hev
    have hglue := glue_liouville (Ω := univ) (V := {z : ℂ | ‖z‖ ∈ Ioi (1 / δ)}) isOpen_univ
      (isOpen_lt continuous_const continuous_norm) (by simp) (g₁ := p.sum) (f := f)
      (fun z _ => (hg0 z (by rw [htop]; simp)).differentiableAt.differentiableWithinAt)
      (fun z hz => (genFun_analyticAt B y ys (hV z hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => hEq (Or.inr hz.2))
      (by
        refine mem_of_superset (isCompact_closedBall (0 : ℂ) (1 / δ)).compl_mem_cocompact ?_
        intro z hz
        simpa using hz)
      hlim
    exact Eventually.of_forall fun z => hglue.1 z trivial
  · -- case (b): `K ⊂ {|z| ≤ r}` with `r < 1`
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hspcl
      (by
        intro z hz hzs
        have : z ∈ spectrum ℂ B ∩ 𝔻bar := ⟨hzs, hz⟩
        rw [hD] at this; exact this)
    rw [cthickening_closedBall hδ.le zero_le_one] at hsub
    have hr0 : 0 < 1 / (1 + δ) := by positivity
    have hr1 : 1 / (1 + δ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hV : ∀ z : ℂ, 1 / (1 + δ) < ‖z‖ → IsUnit (1 - z • B) := by
      intro z hz
      apply isUnit_one_sub_smul
      right
      have hzpos : 0 < ‖z‖ := lt_trans hr0 hz
      apply hsub
      rw [Metric.mem_closedBall, dist_zero_right, norm_inv, inv_le_comm₀ hzpos (by positivity)]
      simpa [one_div, add_comm] using hz.le
    have hW : IsPreconnected (((↑) : ℝ → ℂ) '' Ico 0 1 ∪ {z : ℂ | ‖z‖ ∈ Ioo (1 / (1 + δ)) 1}) := by
      have hmid0 : 0 ≤ (1 / (1 + δ) + 1) / 2 := by positivity
      refine IsPreconnected.union (((1 / (1 + δ) + 1) / 2 : ℝ) : ℂ)
        ⟨(1 / (1 + δ) + 1) / 2, ⟨hmid0, by linarith⟩, rfl⟩ ?_ ?_
        (isPreconnected_norm_preimage isPreconnected_Ioo (fun t ht => (lt_trans hr0 ht.1).le))
      · show ‖(((1 / (1 + δ) + 1) / 2 : ℝ) : ℂ)‖ ∈ Ioo (1 / (1 + δ)) 1
        rw [Complex.norm_real, Real.norm_of_nonneg hmid0]
        constructor <;> linarith
      · exact isPreconnected_Ico.image _ Complex.continuous_ofReal.continuousOn
    have hWD : ((↑) : ℝ → ℂ) '' Ico 0 1 ∪ {z : ℂ | ‖z‖ ∈ Ioo (1 / (1 + δ)) 1} ⊆ 𝔻 := by
      rintro z (⟨t, ht, rfl⟩ | hz)
      · simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact ht.2
      · simpa using hz.2
    have hEq : EqOn p.sum f (((↑) : ℝ → ℂ) '' Ico 0 1 ∪ {z : ℂ | ‖z‖ ∈ Ioo (1 / (1 + δ)) 1}) :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun z hz => hg0 z (unitDisc_subset_eball hrad1 (hWD hz)))
        (fun z hz => by
          rcases hz with ⟨t, ht, rfl⟩ | hz
          · exact genFun_analyticAt B y ys (hunit_real t ht.1)
          · exact genFun_analyticAt B y ys (hV z hz.1))
        hW (Or.inl ⟨0, by simp, by simp⟩) hev
    have hglue := glue_liouville (Ω := 𝔻) (V := {z : ℂ | 1 / (1 + δ) < ‖z‖}) Metric.isOpen_ball
      (isOpen_lt continuous_const continuous_norm)
      (by
        ext z
        simp only [mem_union, Metric.mem_ball, dist_zero_right, mem_ofPred_eq, mem_univ, iff_true]
        by_cases h : ‖z‖ < 1
        · exact Or.inl h
        · exact Or.inr (lt_of_lt_of_le hr1 (not_lt.1 h)))
      (g₁ := p.sum) (f := f)
      (fun z hz => (hg0 z (unitDisc_subset_eball hrad1 hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => (genFun_analyticAt B y ys (hV z hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => hEq (Or.inr ⟨hz.2, by simpa using hz.1⟩))
      (by
        refine mem_of_superset (isCompact_closedBall (0 : ℂ) (1 / (1 + δ))).compl_mem_cocompact ?_
        intro z hz
        simpa using hz)
      hlim
    exact eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) hglue.1

end Core

section Complex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Theorem 3.1 (`thm:half-bounded`) (a), complex case, in the stronger form stated at the end of the
theorem: if `Re ⟨Aⁿ x, x*⟩ ≤ 0` for all `n`, then `⟨Aⁿ x, x*⟩ = 0` for all `n`. -/
theorem half_bounded_complex_a (A : X →L[ℂ] X) (h0 : (0 : ℂ) ∉ spectrum ℂ A) (K : Set ℂ)
    (hK : PC (spectrum ℂ A) K) (x : X) (xs : StrongDual ℂ X)
    (h : ∀ n : ℕ, (xs ((A ^ n) x)).re ≤ 0) : ∀ n : ℕ, xs ((A ^ n) x) = 0 :=
  core_complex A h0 K hK x xs 0 h (Or.inl rfl)

/-- Theorem 3.1 (`thm:half-bounded`) (b), complex case, stronger form: assume in addition
`σ(A) ∩ 𝔻̄ = ∅` and `K ⊂ 𝔻`; if `sup_n Re ⟨Aⁿ x, x*⟩ < ∞`, then `⟨Aⁿ x, x*⟩ = 0` for all `n`.
(The hypothesis `σ(A) ∩ 𝔻̄ = ∅` is not used: it follows from `σ(A)⁻¹ ⊂ K ⊂ 𝔻`.) -/
theorem half_bounded_complex_b (A : X →L[ℂ] X) (h0 : (0 : ℂ) ∉ spectrum ℂ A) (K : Set ℂ)
    (hK : PC (spectrum ℂ A) K) (_hD : spectrum ℂ A ∩ 𝔻bar = ∅) (hKD : K ⊆ 𝔻) (x : X)
    (xs : StrongDual ℂ X) (h : BddAbove (range fun n : ℕ => (xs ((A ^ n) x)).re)) :
    ∀ n : ℕ, xs ((A ^ n) x) = 0 := by
  obtain ⟨M, hM⟩ := h
  exact core_complex A h0 K hK x xs M (fun n => hM ⟨n, rfl⟩) (Or.inr hKD)

/-- On a complex space every continuous real-linear functional is `Re x*` (§1.b). -/
lemma exists_re_eq (φ : X →L[ℝ] ℝ) : ∃ xs : StrongDual ℂ X, ∀ u, (xs u).re = φ u :=
  ⟨StrongDual.extendRCLike φ, fun u => by
    have := StrongDual.re_extendRCLike_apply (𝕜 := ℂ) φ u
    exact this⟩

/-- Theorem 3.1 (`thm:half-bounded`) (a), complex case, for a continuous real-linear functional. -/
theorem half_bounded_complex_a' (A : X →L[ℂ] X) (h0 : (0 : ℂ) ∉ spectrum ℂ A) (K : Set ℂ)
    (hK : PC (spectrum ℂ A) K) (x : X) (φ : X →L[ℝ] ℝ)
    (h : ∀ n : ℕ, φ ((A ^ n) x) ≤ 0) : ∀ n : ℕ, φ ((A ^ n) x) = 0 := by
  obtain ⟨xs, hxs⟩ := exists_re_eq φ
  intro n
  rw [← hxs, half_bounded_complex_a A h0 K hK x xs (fun n => by rw [hxs]; exact h n) n]
  rfl

/-- Theorem 3.1 (`thm:half-bounded`) (b), complex case, for a continuous real-linear functional. -/
theorem half_bounded_complex_b' (A : X →L[ℂ] X) (h0 : (0 : ℂ) ∉ spectrum ℂ A) (K : Set ℂ)
    (hK : PC (spectrum ℂ A) K) (hD : spectrum ℂ A ∩ 𝔻bar = ∅) (hKD : K ⊆ 𝔻) (x : X)
    (φ : X →L[ℝ] ℝ) (h : BddAbove (range fun n : ℕ => φ ((A ^ n) x))) :
    ∀ n : ℕ, φ ((A ^ n) x) = 0 := by
  obtain ⟨xs, hxs⟩ := exists_re_eq φ
  intro n
  rw [← hxs, half_bounded_complex_b A h0 K hK hD hKD x xs (by simpa only [hxs] using h) n]
  rfl

end Complex

section Real

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

lemma dualCx_complexify_pow (A : X →L[ℝ] X) (x : X) (φ : X →L[ℝ] ℝ) (n : ℕ) :
    Cx.dualCx φ ((Cx.complexify X A ^ n) (Cx.ι x)) = ((φ ((A ^ n) x) : ℝ) : ℂ) := by
  rw [Cx.complexify_pow_ι, Cx.dualCx_ι]

/-- Theorem 3.1 (`thm:half-bounded`) (a), real case: `0 ∉ σ(A)`, (P_ℝ) `σ(A) ∩ [0,∞) = ∅`;
if `φ(Aⁿ x) ≤ 0` for all `n`, then `φ(Aⁿ x) = 0` for all `n`. -/
theorem half_bounded_real_a (A : X →L[ℝ] X) (h0 : (0 : ℂ) ∉ σℝ A)
    (hP : σℝ A ∩ realIci 0 = ∅) (x : X) (φ : X →L[ℝ] ℝ)
    (h : ∀ n : ℕ, φ ((A ^ n) x) ≤ 0) : ∀ n : ℕ, φ ((A ^ n) x) = 0 :=
  core_real (Cx.complexify X A) h0 hP (Cx.ι x) (Cx.dualCx φ) (fun n => φ ((A ^ n) x))
    (dualCx_complexify_pow A x φ) 0 h (Or.inl rfl)

/-- Theorem 3.1 (`thm:half-bounded`) (b), real case: assume in addition `σ(A) ∩ 𝔻̄ = ∅`;
if `sup_n φ(Aⁿ x) < ∞`, then `φ(Aⁿ x) = 0` for all `n`. -/
theorem half_bounded_real_b (A : X →L[ℝ] X) (h0 : (0 : ℂ) ∉ σℝ A)
    (hP : σℝ A ∩ realIci 0 = ∅) (hD : σℝ A ∩ 𝔻bar = ∅) (x : X) (φ : X →L[ℝ] ℝ)
    (h : BddAbove (range fun n : ℕ => φ ((A ^ n) x))) : ∀ n : ℕ, φ ((A ^ n) x) = 0 := by
  obtain ⟨M, hM⟩ := h
  exact core_real (Cx.complexify X A) h0 hP (Cx.ι x) (Cx.dualCx φ) (fun n => φ ((A ^ n) x))
    (dualCx_complexify_pow A x φ) M (fun n => hM ⟨n, rfl⟩) (Or.inr hD)

end Real

end ConvexISP
