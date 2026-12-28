import Convex.Additive
import Convex.TheoremC

/-!
# Remarks

`convex-ISP-05.tex`: Remark 3.12 (connected invariant sets), Remark 4.2 (`rem:angles`),
Remark 4.3 (`rem:pringsheim`) and Remark 5.6 (`rem:near`).
-/

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace ConvexISP

section Connected

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- If $`\sigma(S) \subset \{\lambda\}` with $`|\lambda| > 1`, then $`\|S^n v\| \ge c\|v\|r^n` for
some $`c > 0` and $`r > 1`. -/
lemma exists_le_norm_pow_apply (S : X →L[ℂ] X) {lam : ℂ} (hσ : spectrum ℂ S ⊆ {lam})
    (hlam : 1 < ‖lam‖) :
    ∃ C > 0, ∃ q < 1, 0 ≤ q ∧ ∀ (n : ℕ) (v : X), ‖v‖ ≤ C * q ^ n * ‖(S ^ n) v‖ := by
  have h0 : lam ≠ 0 := by rintro rfl; simp at hlam; linarith
  obtain ⟨U, rfl⟩ : IsUnit S := by
    rw [← spectrum.zero_notMem_iff ℂ]
    exact fun h => h0 (hσ h).symm
  set T : X →L[ℂ] X := ↑U⁻¹ with hT
  have hr : gelfandRadius T < 1 := by
    have h1 : spectralRadius ℂ T ≤ ‖lam⁻¹‖₊ := by
      refine iSup₂_le fun k hk => ?_
      rw [quasispectrum_eq_spectrum_union_zero] at hk
      rcases hk with hk | hk
      · rw [hT, ← spectrum.map_inv, Set.mem_inv] at hk
        rw [show k = lam⁻¹ from by rw [← show k⁻¹ = lam from hσ hk, inv_inv]]; rfl
      · rw [show k = 0 from hk]; simp
    rw [spectrum.spectralRadius_eq_gelfandRadius] at h1
    have h2 : ((‖lam⁻¹‖₊ : ℝ≥0∞)) < 1 := by
      have : ‖lam⁻¹‖₊ < 1 := by
        rw [← NNReal.coe_lt_coe, coe_nnNorm, norm_inv]
        exact inv_lt_one_of_one_lt₀ hlam
      exact_mod_cast this
    exact ENNReal.ofReal_lt_one.1 (h1.trans_lt h2)
  obtain ⟨q, hq, hq1⟩ := exists_between hr
  obtain ⟨C, hC, hTn⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hq
  refine ⟨C, hC, q, hq1, (gelfandRadius_nonneg T).trans hq.le, fun n v => ?_⟩
  have h1 : T ^ n * (U : X →L[ℂ] X) ^ n = 1 := by
    rw [hT, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
      inv_mul_cancel, Units.val_one]
  calc ‖v‖ = ‖(T ^ n) (((U : X →L[ℂ] X) ^ n) v)‖ := by
        rw [← mul_apply_eq_comp, h1]; rfl
    _ ≤ _ := (T ^ n).le_of_opNorm_le (hTn n) _

/-- *Connected invariant sets.* Connectedness alone is a weaker requirement. Let $`Q` be as in
Theorem 3.11, let $`S=2iI+Q` and $`x\ne0`, and let $`L` be the segment with end points $`x` and
$`Sx`. It does not contain $`0`: otherwise $`(1-s)x+sSx=0` for some $`s\in(0,1]`, and $`s\ne1`
because $`S` is invertible, so that $`-(1-s)/s<0` would be an eigenvalue of $`S`, whereas
$`\sigma(S)=\{2i\}`. The segments $`S^nL`, $`n\ge0`, are joined end to end, and $`\min_{v\in
L}\lVert S^nv\rVert\ge\min_{v\in L}\lVert v\rVert/\lVert S^{-n}\rVert\to\infty`. So their union is a
locally finite union of compact sets. It is a closed, connected, invariant set which does not
contain $`0`, although $`S` has no non-trivial closed invariant convex set. -/
@[blueprint "rem:connected", paper_env remark "3.12"]
theorem connected_invariant (Q : X →L[ℂ] X) (hQ : Quasinilpotent Q) (hL : Ltriv Q) {x : X}
    (hx : x ≠ 0) (S : X →L[ℂ] X) (hS : S = (2 * Complex.I) • (1 : X →L[ℂ] X) + Q)
    (L : Set X) (hLdef : L = segment ℝ x (S x)) :
    (0 : X) ∉ L ∧ (∀ R : ℝ, ∀ᶠ n : ℕ in atTop, ∀ v ∈ L, R ≤ ‖(S ^ n) v‖) ∧
      LocallyFinite (fun n : ℕ => (S ^ n) '' L) ∧ (∀ n : ℕ, IsCompact ((S ^ n) '' L)) ∧
      IsClosed (⋃ n : ℕ, (S ^ n) '' L) ∧ IsConnected (⋃ n : ℕ, (S ^ n) '' L) ∧
      IsInvariant S (⋃ n : ℕ, (S ^ n) '' L) ∧ (0 : X) ∉ ⋃ n : ℕ, (S ^ n) '' L ∧ Ctriv S := by
  have hσ : spectrum ℂ S ⊆ {2 * Complex.I} := hS ▸ spectrum_translate Q hQ _
  have h2 : 1 < ‖2 * Complex.I‖ := by simp
  have hLc : IsCompact L := by
    rw [hLdef, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hLconn : IsConnected L := by
    rw [hLdef]; exact ⟨⟨x, left_mem_segment ℝ _ _⟩, (convex_segment _ _).isPreconnected⟩
  -- `0 ∉ L`
  have h0 : (0 : X) ∉ L := by
    rw [hLdef]
    rintro ⟨a, b, ha, hb, hab, h⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [add_zero] at hab
      subst hab
      simp [hx] at h
    have hSx : S x = ((-(a / b) : ℝ) : ℂ) • x := by
      rw [Complex.coe_smul, neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg,
        ← eq_neg_of_add_eq_zero_right h, smul_smul, inv_mul_cancel₀ hb0, one_smul]
    have hmem : ((-(a / b) : ℝ) : ℂ) ∈ spectrum ℂ S := by
      rw [spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective]
      intro hbij
      refine hx (hbij.1 ?_)
      rw [map_zero, sub_apply, hSx, Algebra.algebraMap_eq_smul_one]
      simp
    have := congrArg Complex.im (show _ = 2 * Complex.I from hσ hmem)
    rw [Complex.ofReal_im] at this
    simp at this
  obtain ⟨C, hC, q, hq1, hq0, hgrow⟩ := exists_le_norm_pow_apply S hσ h2
  -- `min_{v ∈ L} ‖Sⁿv‖ → ∞`
  have hlim : ∀ R : ℝ, ∀ᶠ n : ℕ in atTop, ∀ v ∈ L, R ≤ ‖(S ^ n) v‖ := by
    intro R
    obtain ⟨v₀, hv₀, hmin⟩ := hLc.exists_isMinOn hLconn.nonempty continuous_norm.continuousOn
    have hm : 0 < ‖v₀‖ := norm_pos_iff.2 fun h => h0 (h ▸ hv₀)
    have ht : Tendsto (fun n : ℕ => C * q ^ n * R) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C).mul_const R
    filter_upwards [ht.eventually (gt_mem_nhds hm)] with n hn v hv
    by_contra hcon
    have h1 : C * q ^ n * ‖(S ^ n) v‖ ≤ C * q ^ n * R :=
      mul_le_mul_of_nonneg_left (not_le.1 hcon).le (by positivity)
    exact absurd ((show ‖v₀‖ ≤ ‖v‖ from hmin hv).trans ((hgrow n v).trans h1)) (not_le.2 hn)
  have hcomp : ∀ n : ℕ, IsCompact ((S ^ n) '' L) := fun n => hLc.image (S ^ n).continuous
  have hlf : LocallyFinite (fun n : ℕ => (S ^ n) '' L) := by
    intro z
    refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos, ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim (‖z‖ + 1))
    refine (finite_lt_nat N).subset fun n hn => ?_
    obtain ⟨_, ⟨v, hv, rfl⟩, hz⟩ := hn
    by_contra hcon
    have h1 := hN n (not_lt.1 hcon) v hv
    have h3 := norm_lt_of_mem_ball hz
    linarith
  refine ⟨h0, hlim, hlf, hcomp, hlf.isClosed_iUnion fun n => (hcomp n).isClosed, ?_, ?_, ?_,
    hS ▸ translate_complex Q hQ hL _ (by simp) h2⟩
  · refine IsConnected.iUnion_of_chain (fun n => hLconn.image _ (S ^ n).continuous.continuousOn)
      fun n => ⟨(S ^ n) (S x), ⟨S x, hLdef ▸ right_mem_segment ℝ _ _, rfl⟩, x,
        hLdef ▸ left_mem_segment ℝ _ _, ?_⟩
    rw [Nat.succ_eq_succ, Nat.succ_eq_add_one, pow_succ]; rfl
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨n, v, hv, rfl⟩ := mem_iUnion.1 hw
    exact mem_iUnion.2 ⟨n + 1, v, hv, by rw [pow_succ']; rfl⟩
  · intro h
    obtain ⟨n, v, hv, hv0⟩ := mem_iUnion.1 h
    have h1 := hgrow n v
    rw [hv0, norm_zero, mul_zero] at h1
    exact h0 (norm_le_zero_iff.1 h1 ▸ hv)

end Connected

section Angles

/-- *The excluded angles.* The proof of (a) needs $`1-\cos\theta>0`, that is,
$`\theta\notin2\pi\mathbb Z`, and $`1-\cos2\theta>0`, that is, $`\theta\notin\pi\mathbb Z`. The
second condition comes from the term with $`\overline{b_n}`, which appears because only the real
part of $`e^{in\theta}b_n` is controlled. For $`\theta=0` the factor $`e^{-t(1-\cos\theta)}` does
not decay. For $`\theta=\pi` the factor $`e^{-t(1-\cos2\theta)}` equals $`1` and
$`F(te^{2i\theta})=F(t)`, so that the inequality becomes vacuous. In the real case (b) the numbers
$`b_n` are real, no conjugate term appears, and $`\theta=\pi` is allowed. This is why negative real
scalars can be treated on real spaces (Corollary B2), but not by part (a) on complex spaces (compare
Proposition 6.5), and why positive real scalars are not covered at all (Section 6.b). -/
@[blueprint "rem:angles", paper_env remark "4.2"]
theorem excluded_angles :
    (∀ θ : ℝ, 0 < 1 - Real.cos θ ↔ ∀ k : ℤ, θ ≠ k * (2 * Real.pi)) ∧
    (∀ θ : ℝ, 0 < 1 - Real.cos (2 * θ) ↔ ∀ k : ℤ, θ ≠ k * Real.pi) ∧
    (∀ t : ℝ, Real.exp (-t * (1 - Real.cos 0)) = 1) ∧
    (∀ t : ℝ, Real.exp (-t * (1 - Real.cos (2 * Real.pi))) = 1) ∧
    ∀ (F : ℂ → ℂ) (t : ℝ), F (t * Complex.exp (2 * Complex.I * Real.pi)) = F t := by
  have h : ∀ θ : ℝ, 0 < 1 - Real.cos θ ↔ ∀ k : ℤ, θ ≠ k * (2 * Real.pi) := fun θ => by
    rw [sub_pos, (Real.cos_le_one θ).lt_iff_ne, Ne, Real.cos_eq_one_iff, not_exists]
    exact forall_congr' fun k => not_congr eq_comm
  refine ⟨h, fun θ => (h _).trans (forall_congr' fun k => not_congr ?_), by simp, by simp,
    fun F t => ?_⟩
  · constructor <;> intro h <;> linarith
  · rw [mul_right_comm, Complex.exp_two_pi_mul_I, mul_one]

end Angles

section Pringsheim

open Metric

/-- A function which is holomorphic off $`a`, tends to $`0` at infinity and has a removable
singularity at $`a` vanishes off $`a`, by Liouville's theorem. -/
lemma eq_zero_of_removable {f g : ℂ → ℂ} {a : ℂ} (hf : ∀ z, z ≠ a → AnalyticAt ℂ f z)
    (hlim : Tendsto f (cocompact ℂ) (𝓝 0)) (hg : AnalyticAt ℂ g a) (hfg : g =ᶠ[𝓝[≠] a] f)
    {z : ℂ} (hz : z ≠ a) : f z = 0 := by
  classical
  set F := Function.update f a (g a) with hF
  have hoff : ∀ w, w ≠ a → F =ᶠ[𝓝 w] f := fun w hw =>
    eventually_of_mem (isOpen_ne.mem_nhds hw) fun v hv => Function.update_of_ne hv _ _
  have hdiff : Differentiable ℂ F := by
    intro w
    rcases eq_or_ne w a with rfl | hw
    · refine (hg.congr ?_).differentiableAt
      filter_upwards [eventually_nhdsWithin_iff.1 hfg] with v hv
      rcases eq_or_ne v w with rfl | hvw
      · simp [hF]
      · rw [hF, Function.update_of_ne hvw]; exact hv hvw
    · exact ((hf w hw).congr (hoff w hw).symm).differentiableAt
  have hFlim : Tendsto F (cocompact ℂ) (𝓝 0) := by
    refine hlim.congr' ?_
    exact eventually_of_mem isCompact_singleton.compl_mem_cocompact fun v hv =>
      (Function.update_of_ne hv _ _).symm
  rw [← hdiff.apply_eq_of_tendsto_cocompact z hFlim, hF, Function.update_of_ne hz]

/-- If $`\operatorname{Re}\langle(I+Q)^nx,x^*\rangle\le C` for all $`n`, then
$`\operatorname{Re}F(t)\le C` on $`[0,\infty)`: (4.2) with $`w = 1`. -/
lemma re_F_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (Q : X →L[ℂ] X) (x : X) (xs : StrongDual ℂ X) {C : ℝ}
    (hC : ∀ n : ℕ, (xs (((1 + Q) ^ n) x)).re ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    (xs (NormedSpace.exp ((t : ℂ) • Q) x)).re ≤ C := by
  have h1 := Complex.reCLM.hasSum (hasSum_poisson_complex Q x xs t 1)
  have h2 : HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ) * C) (Real.exp t * C) := by
    have := (NormedSpace.expSeries_div_hasSum_exp t).mul_right C
    rwa [← Real.exp_eq_exp_ℝ] at this
  have h3 := hasSum_le (fun n => ?_) h1 h2
  · simp only [mul_one, Complex.reCLM_apply, ← Complex.ofReal_exp, Complex.re_ofReal_mul] at h3
    exact le_of_mul_le_mul_left h3 (Real.exp_pos t)
  · simp only [one_pow, one_mul, Complex.reCLM_apply, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hC n) (by positivity)

universe u in
/-- *Comparison with Theorem 3.1.* Let $`S=\lambda(I+Q)` with $`\lambda\ne0`. The generating
function $`f(z)=\sum_n\langle S^nx,x^*\rangle z^n=\langle(I-zS)^{-1}x,x^*\rangle` is holomorphic on
$`\mathbb C\setminus\{1/\lambda\}` and tends to $`0` at infinity. So $`1/\lambda` is its only
possible singularity, and, by Liouville's theorem, it is a genuine singularity unless $`f` vanishes
identically. Suppose that $`|\lambda|>1`, with $`\lambda\notin\mathbb R` if $`X` is complex and
$`\lambda<-1` if $`X` is real, and that the real parts of the coefficients $`\langle
S^nx,x^*\rangle` are bounded above by $`C`. Then Theorem 3.1(b) forces all the coefficients to
vanish. In the complex case, Pringsheim's theorem, applied to the series with non-negative
coefficients $`C-\operatorname{Re}\langle S^nx,x^*\rangle`, first shows that the Taylor series of
the symmetrised function $`\frac12(f+f^\#)` converges on the unit disc; reflection then continues
$`f` across $`1/\lambda`, and Liouville's theorem gives $`f=0`. The restriction on $`\lambda` is
needed. On $`X=\mathbb C`, with $`Q=0` and $`x=1`, the functional $`x^*(z)=-z` gives the
coefficients $`-2^n` for $`\lambda=2`, which are bounded above and do not vanish; and $`x^*(z)=iz`
gives the coefficients $`i(-2)^n` for $`\lambda=-2`, whose real parts vanish. If $`|\lambda|=1`, the
point $`1/\lambda` lies on the circle of convergence, and nothing of this survives. Lemma 4.1 uses
instead the nature of the singularity: the averages $`e^{t(w-1)}F(tw)` decay along $`|w|=1`,
$`w\ne1`, because $`F` has exponential type zero. The price is that the conclusion is only
boundedness of $`F` on a half-line. The twist by $`e^{-in\theta}` is what isolates $`F(t)`. Without
it ($`\theta=0`) one only obtains the one-sided bound $`\operatorname{Re} F(t)\le C`, which carries
no information on the size of the Taylor coefficients of $`F`; see Section 6.b. -/
@[blueprint "rem:pringsheim", paper_env remark "4.3"]
theorem pringsheim_comparison :
    (∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (Q : X →L[ℂ] X),
      Quasinilpotent Q → ∀ lam : ℂ, lam ≠ 0 → ∀ (x : X) (xs : StrongDual ℂ X),
      (∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => xs (((lam • (1 + Q)) ^ n) x) * z ^ n)
        (genFun (lam • (1 + Q)) x xs z)) ∧
      (∀ z, z ≠ 1 / lam → AnalyticAt ℂ (genFun (lam • (1 + Q)) x xs) z) ∧
      Tendsto (genFun (lam • (1 + Q)) x xs) (cocompact ℂ) (𝓝 0) ∧
      (∀ g : ℂ → ℂ, AnalyticAt ℂ g (1 / lam) →
        g =ᶠ[𝓝[≠] (1 / lam)] genFun (lam • (1 + Q)) x xs →
        ∀ z, z ≠ 1 / lam → genFun (lam • (1 + Q)) x xs z = 0) ∧
      (1 < ‖lam‖ → lam.im ≠ 0 →
        BddAbove (range fun n : ℕ => (xs (((lam • (1 + Q)) ^ n) x)).re) →
        ∀ n : ℕ, xs (((lam • (1 + Q)) ^ n) x) = 0) ∧
      ∀ C : ℝ, (∀ n : ℕ, (xs (((1 + Q) ^ n) x)).re ≤ C) →
        ∀ t : ℝ, 0 ≤ t → (xs (NormedSpace.exp ((t : ℂ) • Q) x)).re ≤ C) ∧
    (∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (Q : X →L[ℝ] X),
      Quasinilpotent Q → ∀ lam : ℝ, lam < -1 → ∀ (x : X) (xs : StrongDual ℝ X),
      BddAbove (range fun n : ℕ => xs (((lam • (1 + Q)) ^ n) x)) →
      ∀ n : ℕ, xs (((lam • (1 + Q)) ^ n) x) = 0) ∧
    (∀ n : ℕ, (-1 : StrongDual ℂ ℂ) ((((2 : ℂ) • (1 + 0 : ℂ →L[ℂ] ℂ)) ^ n) 1) = -2 ^ n) ∧
    ∀ n : ℕ, (Complex.I • (1 : StrongDual ℂ ℂ)) ((((-2 : ℂ) • (1 + 0 : ℂ →L[ℂ] ℂ)) ^ n) 1) =
      Complex.I * (-2) ^ n := by
  refine ⟨fun Q hQ lam hlam x xs => ?_, fun Q hQ lam hlam x xs h => ?_, fun n => ?_, fun n => ?_⟩
  · have e : lam • (1 + Q) = lam • 1 + lam • Q := smul_add _ _ _
    have hσ := spectrum_translate (lam • Q) (hQ.smul lam) lam
    rw [← e] at hσ
    have h0 : (0 : ℂ) ∉ spectrum ℂ (lam • (1 + Q)) := fun h => hlam (hσ h).symm
    have han : ∀ z, z ≠ 1 / lam → AnalyticAt ℂ (genFun (lam • (1 + Q)) x xs) z := fun z hz =>
      genFun_analyticAt _ _ _ <| isUnit_one_sub_smul _ <| .inr fun h => hz <| by
        rw [← show z⁻¹ = lam from hσ h, one_div, inv_inv]
    have hlim := genFun_tendsto_cocompact (lam • (1 + Q)) x xs h0
    refine ⟨?_, han, hlim, fun g hg hfg z hz => eq_zero_of_removable han hlim hg hfg hz,
      fun h1 him h => ?_, fun C hC t ht => re_F_le Q x xs hC ht⟩
    · exact eventually_of_mem (Metric.eball_mem_nhds 0 (by simp)) fun z hz => genFun_hasSum _ x xs hz
    · obtain ⟨-, hK, hKD⟩ := translate_complex_hyp (lam • Q) (hQ.smul lam) lam him h1
      rw [← e] at hK
      exact half_bounded_complex_b _ h0 _ hK hKD x xs h
  · have e : lam • (1 + Q) = lam • 1 + lam • Q := smul_add _ _ _
    obtain ⟨hσ, hD, -⟩ := translate_real_hyp (lam • Q) (hQ.smul lam) lam hlam
    rw [← e] at hσ hD
    refine half_bounded_real_b _ (fun h0 => ?_) ?_ hD x xs h
    · have : (0 : ℝ) = lam := by exact_mod_cast mem_singleton_iff.1 (hσ h0)
      linarith
    · rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hz, t, ht, rfl⟩
      have : t = lam := by exact_mod_cast mem_singleton_iff.1 (hσ hz)
      have ht' : (0 : ℝ) ≤ t := ht
      linarith
  · rw [add_zero, smul_pow, one_pow]; simp
  · rw [add_zero, smul_pow, one_pow]; simp

end Pringsheim

section Near

open TauCeti (Complexification)

/-- If $`\|T^{d_n}\| \le e^{-d_n^2}` for a strictly increasing sequence $`d_n`, then $`T` satisfies
(∗): $`d_n^2\|T^{d_n}\|^{1/d_n} \le d_n^2e^{-d_n} \to 0`. -/
lemma PowStar.of_norm_pow_le {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {T : X →L[𝕜] X} {d : ℕ → ℕ} (hd : StrictMono d)
    (h : ∀ n, ‖T ^ d n‖ ≤ Real.exp (-(d n : ℝ) ^ 2)) : PowStar T := by
  have h1 : Tendsto (fun n => ENNReal.ofReal
      ((d n : ℝ) ^ 2 * ‖T ^ d n‖ ^ (1 / (d n : ℝ)))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => (d n : ℝ) ^ 2 * Real.exp (-(d n : ℝ))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_natCast_atTop_atTop.comp hd.tendsto_atTop)
    have h3 : Tendsto (fun n => (d n : ℝ) ^ 2 * ‖T ^ d n‖ ^ (1 / (d n : ℝ))) atTop (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h2
      filter_upwards [hd.tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.rpow_one_div_natCast_le_iff (norm_nonneg _) (Real.exp_pos _).le (by omega),
        ← Real.exp_natCast_mul]
      exact (h n).trans_eq (by congr 1; ring)
    simpa using ENNReal.tendsto_ofReal h3
  refine le_antisymm ?_ bot_le
  rw [← h1.liminf_eq]
  exact liminf_le_liminf_of_le (u := fun d : ℕ => ENNReal.ofReal
    ((d : ℝ) ^ 2 * ‖T ^ d‖ ^ (1 / (d : ℝ)))) (f := map d atTop) hd.tendsto_atTop

lemma PowStar.complexify {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : X →L[ℝ] X}
    (hT : PowStar T) : PowStar T.complexify := by
  unfold PowStar at hT ⊢
  simpa only [norm_complexify_pow] using hT

lemma two_le_rank_complexification {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hdim : 2 ≤ Module.rank ℝ X) : 2 ≤ Module.rank ℂ (Complexification X) := by
  have : Nontrivial X := rank_pos_iff_nontrivial.1 (lt_of_lt_of_le (by norm_num) hdim)
  obtain ⟨a, ha⟩ := exists_ne (0 : X)
  obtain ⟨b, hab⟩ := exists_linearIndependent_pair_of_one_lt_rank
    (lt_of_lt_of_le (by norm_num) hdim) ha
  rw [LinearIndependent.pair_iff] at hab
  have h : LinearIndependent ℂ ![Complexification.ofReal a, Complexification.ofReal b] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := hab s.re t.re (by simpa using congrArg Complexification.re hst)
    have h2 := hab s.im t.im (by simpa using congrArg Complexification.im hst)
    exact ⟨Complex.ext h1.1 h2.1, Complex.ext h1.2 h2.2⟩
  simpa using h.cardinal_lift_le_rank

/-- For real $`\lambda`, $`w`, the operator $`\lambda(I+wT_{\mathbb C})` leaves the real space
invariant. -/
lemma not_ctriv_real_complexify {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] (T : X →L[ℝ] X) (lam w : ℝ) :
    ¬Ctriv ((lam : ℂ) • (1 + (w : ℂ) • T.complexify)) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : X)
  refine fun h => h ⟨{z | z.im = 0}, ?_, ⟨0, by simp⟩, ?_, ?_, fun h0 => ?_, fun h1 => ?_⟩
  · intro z hz z' hz' s t _ _ _
    simp only [mem_ofPred_eq] at hz hz' ⊢
    rw [← Complex.coe_smul, ← Complex.coe_smul]
    simp [hz, hz']
  · have : {z : Complexification X | z.im = 0} = Complexification.imCLM X ⁻¹' {0} := by
      ext z; simp
    rw [this]
    exact isClosed_singleton.preimage (Complexification.imCLM X).continuous
  · rintro _ ⟨z, hz, rfl⟩
    simp only [mem_ofPred_eq] at hz ⊢
    simp [hz]
  · have : Complexification.ofReal a ∈ ({0} : Set (Complexification X)) := h0 ▸ (by simp)
    exact ofReal_ne_zero ha this
  · have : Complex.I • Complexification.ofReal a ∈ {z : Complexification X | z.im = 0} :=
      h1 ▸ mem_univ _
    exact ha (by simpa using this)

universe u in
/-- *Operators near an amplified nilpotent matrix.* Operators to which Theorem B applies can also be
obtained directly from the statement of \[Bad26b, Theorem A\]. Let $`N` be a nilpotent operator on a
non-zero finite-dimensional Hilbert space $`K` over $`\mathbb F`, let $`\delta>0`, and let
$`(a_k)_{k\ge1}` be a sequence of positive numbers. By \[Bad26b, Theorem A\] there are an operator
$`T\in\mathcal Q_{\mathrm{triv}}(K\otimes\ell^2(\mathbb N,\mathbb F))` with $`\lVert T-N\otimes
I\rVert<\delta` and a strictly increasing sequence of integers $`d_n` with $`\lVert T^{d_n}\rVert\le
a_{d_n}` for every $`n`. For $`a_k=e^{-k^2}` we obtain $`d_n^{\,2}\lVert T^{d_n}\rVert^{1/d_n}\le
d_n^{\,2}e^{-d_n}\to0`, so that $`T` satisfies ($`\ast`). As $`T\in\mathcal Q_{\mathrm{triv}}`, the
lattices of $`T` and of $`T_{\mathbb C}` are trivial, and $`T_{\mathbb C}` satisfies ($`\ast`) as
well, because $`\lVert T_{\mathbb C}^{\,d}\rVert=\lVert T^d\rVert`. Hence Corollaries B1 and B2
apply. If $`\mathbb F=\mathbb C`, the operator $`\lambda(I+wT)` has no non-trivial closed invariant
convex set for all $`\lambda\in\mathbb C\setminus\mathbb R` with $`|\lambda|\ge1` and all $`w\ne0`.
If $`\mathbb F=\mathbb R`, the same holds for $`-\rho(I+wT)` with $`\rho\ge1` and $`w\in\mathbb
R\setminus\{0\}`, and for $`\lambda(I+wT_{\mathbb C})` with $`\lambda\in\mathbb C\setminus\mathbb
R`, $`|\lambda|\ge1` and $`w\in\mathbb C\setminus\{0\}`; moreover, as in Theorem C(b), for real
$`w\ne0` the operator $`\lambda(I+wT_{\mathbb C})` has no non-trivial closed invariant convex set if
and only if $`\lambda\notin\mathbb R` and $`|\lambda|\ge1`. -/
@[blueprint "rem:near", paper_env remark "5.6"]
theorem near_amplified_nilpotent :
    -- `A` is `N ⊗ I`; the hypothesis `hA` is the statement of [Bad26b, Theorem A] for it
    (∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
      2 ≤ Module.rank ℂ X → ∀ (A : X →L[ℂ] X) (δ : ℝ),
      (∀ a : ℕ → ℝ, (∀ k, 0 < a k) → ∃ T : X →L[ℂ] X, (Quasinilpotent T ∧ Ltriv T) ∧
        ‖T - A‖ < δ ∧ ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ n, ‖T ^ d n‖ ≤ a (d n)) →
      ∃ T : X →L[ℂ] X, (Quasinilpotent T ∧ Ltriv T) ∧ ‖T - A‖ < δ ∧ PowStar T ∧
        ∀ lam : ℂ, lam.im ≠ 0 → 1 ≤ ‖lam‖ → ∀ w : ℂ, w ≠ 0 → Ctriv (lam • (1 + w • T))) ∧
    ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      2 ≤ Module.rank ℝ X → ∀ (A : X →L[ℝ] X) (δ : ℝ),
      (∀ a : ℕ → ℝ, (∀ k, 0 < a k) → ∃ T : X →L[ℝ] X, QtrivR T ∧
        ‖T - A‖ < δ ∧ ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ n, ‖T ^ d n‖ ≤ a (d n)) →
      ∃ T : X →L[ℝ] X, QtrivR T ∧ ‖T - A‖ < δ ∧ PowStar T ∧ PowStar T.complexify ∧
        (∀ ρ : ℝ, 1 ≤ ρ → ∀ w : ℝ, w ≠ 0 → Ctriv ((-ρ) • (1 + w • T))) ∧
        (∀ lam : ℂ, lam.im ≠ 0 → 1 ≤ ‖lam‖ → ∀ w : ℂ, w ≠ 0 →
          Ctriv (lam • (1 + w • T.complexify) : Complexification X →L[ℂ] Complexification X)) ∧
        ∀ w : ℝ, w ≠ 0 → ∀ lam : ℂ,
          (Ctriv (lam • (1 + (w : ℂ) • T.complexify) :
            Complexification X →L[ℂ] Complexification X) ↔ lam.im ≠ 0 ∧ 1 ≤ ‖lam‖) := by
  refine ⟨fun hdim A δ hA => ?_, fun {X} _ _ _ hdim A δ hA => ?_⟩
  · obtain ⟨T, hT, hδ, d, hd, hTd⟩ := hA _ fun k => Real.exp_pos (-(k : ℝ) ^ 2)
    have hs := PowStar.of_norm_pow_le hd hTd
    exact ⟨T, hT, hδ, hs, fun lam him h1 w hw => corB1 hdim (.inr hs) hT.2 him h1 hw⟩
  · obtain ⟨T, hT, hδ, d, hd, hTd⟩ := hA _ fun k => Real.exp_pos (-(k : ℝ) ^ 2)
    have hs := PowStar.of_norm_pow_le hd hTd
    have : Nontrivial X := rank_pos_iff_nontrivial.1 (lt_of_lt_of_le (by norm_num) hdim)
    have hdimC := two_le_rank_complexification hdim
    have : Nontrivial (Complexification X) :=
      rank_pos_iff_nontrivial.1 (lt_of_lt_of_le (by norm_num) hdimC)
    have hC : ∀ lam : ℂ, lam.im ≠ 0 → 1 ≤ ‖lam‖ → ∀ w : ℂ, w ≠ 0 →
        Ctriv (lam • (1 + w • T.complexify)) := fun lam him h1 w hw =>
      corB1 hdimC (.inr hs.complexify) hT.2 him h1 hw
    refine ⟨T, hT, hδ, hs, hs.complexify, fun ρ hρ w hw =>
      corB2 hdim (.inr hs) (ltriv_of_ltriv_complexify T hT.2) hρ hw, hC,
      fun w hw lam => ⟨fun h => ?_, fun h => hC lam h.1 h.2 w (by exact_mod_cast hw)⟩⟩
    refine ⟨fun him => ?_, not_lt.1 fun h1 =>
      not_ctriv_of_norm_lt_one ((quasinilpotent_complexify T).2 hT.1) lam w h1 h⟩
    rw [show lam = (lam.re : ℂ) from Complex.ext rfl (by simp [him])] at h
    exact not_ctriv_real_complexify T _ _ h

end Near

end ConvexISP
