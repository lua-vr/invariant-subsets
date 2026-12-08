/-
§3.f of `convex-ISP-05.tex`: Corollary 3.9 (`cor:additive`), closed invariant sets which are stable
under addition.

Step 1 of the paper's proof uses the holomorphic functional calculus (`Q = g(S₂)` is a norm limit
of polynomials in `S₂`, hence `Lat(S₂) = Lat(Q)`); this fact is `additive_step1`, proved with
Cauchy's estimates in place of the functional calculus. Steps 2 and 3 are formalized.
-/
import Convex.Translates
import Convex.Poisson

open Set Filter Topology Metric
open scoped ComplexConjugate NNReal ENNReal Pointwise

noncomputable section

namespace ConvexISP

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- A subspace invariant under `A` is invariant under every polynomial in `A`. -/
lemma aeval_mem_of_invariant (A : X →L[ℂ] X) (M : Submodule ℂ X) (hM : IsInvariant A (M : Set X))
    (h : Polynomial ℂ) {x : X} (hx : x ∈ M) : (Polynomial.aeval A h) x ∈ M := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simpa using M.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact M.smul_mem a (pow_mem_of_invariant hM hx n)

/-- Cauchy's estimate for the coefficients of a polynomial: if `|P| ≤ η` on `|z| = ρ`, then
`|Pₙ| ≤ η / ρⁿ`. -/
lemma norm_coeff_le_of_sphere (P : Polynomial ℂ) {ρ η : ℝ} (hρ : 0 < ρ)
    (h : ∀ z ∈ sphere (0 : ℂ) ρ, ‖P.eval z‖ ≤ η) (n : ℕ) : ‖P.coeff n‖ ≤ η / ρ ^ n := by
  have hit : ∀ k, iteratedDeriv k (fun z => P.eval z) =
      fun z => (Polynomial.derivative^[k] P).eval z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      ext z
      exact Polynomial.deriv _
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ
    P.differentiable.diffContOnCl h
  rw [hit] at hc
  beta_reduce at hc
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul, norm_mul, mul_div_assoc] at hc
  have hf : (0 : ℝ) < n.factorial := by positivity
  simp only [Complex.norm_natCast] at hc
  exact le_of_mul_le_mul_left hc hf

omit [CompleteSpace X] in
/-- If `|P| ≤ η` on `|z| = ρ`, then `‖P(Q)‖ ≤ η ∑ ‖Qⁿ‖ / ρⁿ`. -/
lemma norm_aeval_le_of_sphere (Q : X →L[ℂ] X) (P : Polynomial ℂ) {ρ η : ℝ} (hρ : 0 < ρ)
    (hη : 0 ≤ η) (h : ∀ z ∈ sphere (0 : ℂ) ρ, ‖P.eval z‖ ≤ η)
    (hs : Summable fun n : ℕ => ‖Q ^ n‖ / ρ ^ n) :
    ‖Polynomial.aeval Q P‖ ≤ η * ∑' n : ℕ, ‖Q ^ n‖ / ρ ^ n := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i • Q ^ i‖
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), η * (‖Q ^ i‖ / ρ ^ i) := by
        gcongr with i
        rw [norm_smul]
        calc ‖P.coeff i‖ * ‖Q ^ i‖ ≤ η / ρ ^ i * ‖Q ^ i‖ :=
              mul_le_mul_of_nonneg_right (norm_coeff_le_of_sphere P hρ h i) (norm_nonneg _)
          _ = η * (‖Q ^ i‖ / ρ ^ i) := by ring
    _ = η * ∑ i ∈ Finset.range (P.natDegree + 1), ‖Q ^ i‖ / ρ ^ i := (Finset.mul_sum ..).symm
    _ ≤ η * ∑' n : ℕ, ‖Q ^ n‖ / ρ ^ n :=
        mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun _ _ => by positivity) hη

/-- Step 1 of the proof of Corollary 3.9 (`cor:additive`): for `Q` quasinilpotent and a complex
polynomial `p` with `p'(λ) ≠ 0`, the operators `S₂ = p(λ I + Q)` and `Q` have the same invariant
subspaces. As in the paper, `Q` is the norm limit of `gₖ(S₂)`, where `gₖ` are the Taylor polynomials
at `μ = p(λ)` of the local inverse `g` of `f(z) = p(λ + z)`. Instead of the holomorphic functional
calculus we use: `gₖ ∘ f - X → 0` uniformly on a small circle `|z| = ρ`, Cauchy's estimate for the
coefficients of this polynomial, and `∑ ‖Qⁿ‖ / ρⁿ < ∞` (`Q` quasinilpotent). -/
theorem additive_step1 (Q : X →L[ℂ] X) (hQ : Quasinilpotent Q) (lam : ℂ) (p : Polynomial ℂ)
    (hp' : (Polynomial.derivative p).eval lam ≠ 0) :
    Lat (Polynomial.aeval (lam • (1 : X →L[ℂ] X) + Q) p) = Lat Q := by
  set T := Polynomial.aeval (lam • (1 : X →L[ℂ] X) + Q) p with hTdef
  set pp : Polynomial ℂ := p.comp (Polynomial.X + Polynomial.C lam) with hpp
  have hT : T = Polynomial.aeval Q pp := by
    rw [hTdef, hpp, Polynomial.aeval_comp]
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      add_comm]
  set f : ℂ → ℂ := fun z => pp.eval z with hf
  have hfa : AnalyticAt ℂ f 0 := pp.differentiable.analyticAt 0
  have hd : deriv f 0 ≠ 0 := by
    rw [hf, Polynomial.deriv]
    simpa [hpp, Polynomial.derivative_comp] using hp'
  set φ := hfa.hasStrictDerivAt.localInverse _ _ _ hd with hφdef
  have hφ : AnalyticAt ℂ φ (f 0) := hfa.analyticAt_localInverse hd
  have hleft : ∀ᶠ z in 𝓝 0, φ (f z) = z :=
    HasStrictDerivAt.eventually_left_inverse hfa.hasStrictDerivAt hd
  obtain ⟨P, r, hP⟩ := hφ
  obtain ⟨r', hr'0, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hP.r_pos
  have hr'pos : (0 : ℝ) < r' := by exact_mod_cast hr'0
  have hU := hP.tendstoUniformlyOn hr'
  have hfc : ∀ᶠ z in 𝓝 0, f z - f 0 ∈ ball (0 : ℂ) r' := by
    filter_upwards [hfa.continuousAt.eventually (ball_mem_nhds (f 0) hr'pos)] with z hz
    rwa [mem_ball, dist_eq_norm, sub_zero, ← dist_eq_norm]
  obtain ⟨ρ0, hρ0, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hleft.and hfc)
  set ρ := ρ0 / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hsph : ∀ z ∈ sphere (0 : ℂ) ρ, φ (f z) = z ∧ f z - f 0 ∈ ball (0 : ℂ) r' := by
    intro z hz
    apply hball
    rw [mem_ball, mem_sphere.1 hz]
    linarith
  clear_value ρ
  -- Taylor polynomials of `g = φ` at `μ = f 0`
  let hK : ℕ → Polynomial ℂ := fun k => ∑ i ∈ Finset.range k,
    Polynomial.C (P.coeff i) * (Polynomial.X - Polynomial.C (f 0)) ^ i
  have hKeval : ∀ k w, (hK k).eval w = P.partialSum k (w - f 0) := by
    intro k w
    simp only [hK]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp [FormalMultilinearSeries.partialSum, mul_comm]
  -- summability of `‖Qⁿ‖ / ρⁿ`
  obtain ⟨C, hC0, hCb⟩ := hQ.exists_bound (half_pos hρpos)
  have hs : Summable fun n : ℕ => ‖Q ^ n‖ / ρ ^ n := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((summable_geometric_two).mul_left C)
    rw [div_le_iff₀ (by positivity)]
    calc ‖Q ^ n‖ ≤ C * (ρ / 2) ^ n := hCb n
      _ = C * (1 / 2) ^ n * ρ ^ n := by ring
  set S := ∑' n : ℕ, ‖Q ^ n‖ / ρ ^ n with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => by positivity
  -- `gₖ(T) → Q`
  have hconv : Tendsto (fun k => Polynomial.aeval T (hK k)) atTop (𝓝 Q) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hη : 0 < ε / (S + 1) := by positivity
    obtain ⟨K, hK'⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hU _ hη)
    refine ⟨K, fun k hk => ?_⟩
    have he : Polynomial.aeval T (hK k) - Q =
        Polynomial.aeval Q ((hK k).comp pp - Polynomial.X) := by
      rw [map_sub, Polynomial.aeval_comp, ← hT, Polynomial.aeval_X]
    have hb : ∀ z ∈ sphere (0 : ℂ) ρ, ‖((hK k).comp pp - Polynomial.X).eval z‖ ≤ ε / (S + 1) := by
      intro z hz
      obtain ⟨h1, h2⟩ := hsph z hz
      have h3 := hK' k hk _ h2
      rw [add_sub_cancel, h1] at h3
      rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, hKeval, ← dist_eq_norm,
        dist_comm]
      exact h3.le
    rw [dist_eq_norm, he]
    calc _ ≤ ε / (S + 1) * S := norm_aeval_le_of_sphere Q _ hρpos hη.le hb hs
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  ext M
  constructor
  · rintro ⟨hcl, hinv⟩
    refine ⟨hcl, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have ht : Tendsto (fun k => (Polynomial.aeval T (hK k)) x) atTop (𝓝 (Q x)) :=
      ((ContinuousLinearMap.apply ℂ X x).continuous.tendsto Q).comp hconv
    exact hcl.mem_of_tendsto ht (Eventually.of_forall fun k => aeval_mem_of_invariant T M hinv _ hx)
  · rintro ⟨hcl, hinv⟩
    refine ⟨hcl, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hT]
    exact aeval_mem_of_invariant Q M hinv pp hx

omit [CompleteSpace X] in
/-- Step 1, first part: a set `F` with `F + F ⊂ F` which is invariant under `S` is invariant under
`P(S)`, for a non-zero polynomial `P` with non-negative integer coefficients. -/
lemma aeval_mem_of_add (S : X →L[ℂ] X) (F : Set X) (hinv : IsInvariant S F) (hadd : F + F ⊆ F)
    (P : Polynomial ℕ) (hP : P ≠ 0) (u : X) (hu : u ∈ F) : (Polynomial.aeval S P) u ∈ F := by
  have hadd' : ∀ a b, a ∈ F → b ∈ F → a + b ∈ F := fun a b ha hb => hadd ⟨a, ha, b, hb, rfl⟩
  have hnsmul : ∀ (a : ℕ), 1 ≤ a → ∀ v ∈ F, a • v ∈ F := by
    intro a ha v hv
    induction a, ha using Nat.le_induction with
    | base => simpa using hv
    | succ n _ ih => rw [succ_nsmul]; exact hadd' _ _ ih hv
  have e : (Polynomial.aeval S P) u = ∑ k ∈ P.support, P.coeff k • (S ^ k) u := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eq_natCast, ← nsmul_eq_mul]
    rfl
  rw [e]
  apply Finset.sum_induction_nonempty _ (· ∈ F) hadd'
  · exact Polynomial.nonempty_support_iff.2 hP
  · intro k hk
    exact hnsmul _ (Nat.one_le_iff_ne_zero.2 (Polynomial.mem_support_iff.1 hk)) _
      (pow_mem_of_invariant hinv hu k)

/-- Step 2: if `σ(T) ⊂ {μ}` with `|μ| < 1`, then `∑ ‖Tⁿ x‖ < ∞`. -/
lemma summable_norm_pow_apply (T : X →L[ℂ] X) (μ : ℂ) (hσ : spectrum ℂ T ⊆ {μ}) (hμ1 : ‖μ‖ < 1)
    (x : X) : Summable fun n : ℕ => ‖(T ^ n) x‖ := by
  obtain ⟨q, hq1, hq2⟩ := exists_between hμ1
  have hq0 : 0 < q := lt_of_le_of_lt (norm_nonneg _) hq1
  have hrad : spectralRadius ℂ T < ENNReal.ofReal q := by
    refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hq0).2 hq1)
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz => ?_
    rw [mem_singleton_iff.1 (hσ hz), ofReal_norm]
  have h1 := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  have hev : ∀ᶠ n : ℕ in atTop, ‖(T ^ n) x‖ ≤ q ^ n * ‖x‖ := by
    filter_upwards [h1.eventually (gt_mem_nhds hrad), eventually_ge_atTop 1] with n hn hn1
    have hn0 : n ≠ 0 := by omega
    have h2 : ‖T ^ n‖ ^ (1 / (n : ℝ)) < q := (ENNReal.ofReal_lt_ofReal_iff hq0).1 hn
    have h3 : ‖T ^ n‖ ≤ q ^ n := by
      rw [← Real.rpow_inv_natCast_pow (norm_nonneg (T ^ n)) hn0, ← one_div]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h2.le n
    exact ((T ^ n).le_opNorm x).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one hq0.le hq2).mul_right ‖x‖) ?_
  filter_upwards [hev] with n hn
  rwa [norm_norm]

/-- Corollary 3.9 (`cor:additive`): `Q` quasinilpotent on a complex Banach space with trivial
`Lat(Q)`, `λ ∈ ℂ ∖ ℝ`, `|λ| > 1`, and `P ≠ 0` a polynomial with non-negative integer coefficients
such that `μ = P(λ)` satisfies `0 < |μ| < 1`, `μ ∉ ℝ`, `P'(λ) ≠ 0`. Then `S = λ I + Q` has no
non-trivial closed invariant convex set, and no non-trivial closed invariant set `F` with
`F + F ⊂ F`. -/
theorem additive (Q : X →L[ℂ] X) (hQ : Quasinilpotent Q) (hL : Ltriv Q) (lam : ℂ)
    (hlam : lam.im ≠ 0) (hlam1 : 1 < ‖lam‖) (P : Polynomial ℕ) (hP : P ≠ 0) (μ : ℂ)
    (hμ : μ = (P.map (Nat.castRingHom ℂ)).eval lam) (hμ0 : 0 < ‖μ‖) (hμ1 : ‖μ‖ < 1)
    (hμr : μ.im ≠ 0) (hP' : (Polynomial.derivative (P.map (Nat.castRingHom ℂ))).eval lam ≠ 0) :
    Ctriv (lam • (1 : X →L[ℂ] X) + Q) ∧
    ¬∃ F : Set X, IsNontrivialClosedInvariant (lam • (1 : X →L[ℂ] X) + Q) F ∧ F + F ⊆ F := by
  refine ⟨translate_complex Q hQ hL lam hlam hlam1, ?_⟩
  rintro ⟨F, ⟨⟨x₀, hx₀⟩, hcl, hinv, hne0, hneuniv⟩, hadd⟩
  -- a vector `x ∈ F`, `x ≠ 0`
  obtain ⟨x, hxF, hx⟩ : ∃ x ∈ F, x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne0
    ext y
    constructor
    · intro hy; exact hall y hy
    · rintro rfl; exact hall x₀ hx₀ ▸ hx₀
  set S := lam • (1 : X →L[ℂ] X) + Q with hS
  -- Step 1: the auxiliary operator `S₂ = P(S)`
  set S₂ : X →L[ℂ] X := Polynomial.aeval S P with hS₂
  have hS₂' : S₂ = Polynomial.aeval S (P.map (Nat.castRingHom ℂ)) :=
    (Polynomial.aeval_map_algebraMap ℂ S P).symm
  have hF₂ : IsInvariant S₂ F := by
    rintro _ ⟨u, hu, rfl⟩
    exact aeval_mem_of_add S F hinv hadd P hP u hu
  have hσ₂ : spectrum ℂ S₂ ⊆ {μ} := by
    rw [hS₂', spectrum.map_polynomial_aeval]
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_singleton_iff.1 (spectrum_translate Q hQ lam hz), hμ]
    rfl
  have hμne : μ ≠ 0 := norm_pos_iff.1 hμ0
  have h0σ : (0 : ℂ) ∉ spectrum ℂ S₂ := fun h => hμne (hσ₂ h).symm
  have hL₂ : Ltriv S₂ := by
    unfold Ltriv
    rw [hS₂', additive_step1 Q hQ lam _ hP']
    exact hL
  have hpowF : ∀ n : ℕ, (S₂ ^ n) x ∈ F := fun n => pow_mem_of_invariant hF₂ hxF n
  -- Step 2: summability of the orbit; `0 ∈ F`
  have hsum := summable_norm_pow_apply S₂ μ hσ₂ hμ1 x
  have h0F : (0 : X) ∈ F := by
    have ht : Tendsto (fun n : ℕ => (S₂ ^ n) x) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 hsum.tendsto_atTop_zero
    exact hcl.mem_of_tendsto ht (Eventually.of_forall hpowF)
  let FM : AddSubmonoid X :=
    { carrier := F
      zero_mem' := h0F
      add_mem' := fun {a b} ha hb => hadd ⟨a, ha, b, hb, rfl⟩ }
  -- Step 3: approximation
  apply hneuniv
  rw [eq_univ_iff_forall]
  intro v
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro η hη
  have htail := tendsto_sum_nat_add fun n : ℕ => ‖(S₂ ^ n) x‖
  obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds (half_pos hη))).exists
  set y := (S₂ ^ N) x with hy
  have hyne : y ≠ 0 := by
    intro h0
    obtain ⟨w, hw⟩ := ((spectrum.zero_notMem_iff ℂ).1 h0σ).pow N
    have : x = (↑w⁻¹ : X →L[ℂ] X) ((w : X →L[ℂ] X) x) := by
      rw [← mul_apply_eq_comp, Units.inv_mul]; rfl
    rw [hw, ← hy, h0, map_zero] at this
    exact hx this
  -- the closed linear span of `S₂ⁿ x`, `n ≥ N`, is `X`
  have hspan : orbitSpan S₂ y = ⊤ := by
    have hmem : orbitSpan S₂ y ∈ Lat S₂ := by
      refine ⟨Submodule.isClosed_topologicalClosure _, ?_⟩
      have h1 : Submodule.span ℂ (orbit S₂ y) ≤
          (Submodule.span ℂ (orbit S₂ y)).comap (S₂ : X →ₗ[ℂ] X) :=
        Submodule.span_le.2 fun o ho => Submodule.subset_span (orbit_invariant S₂ y ⟨o, ho, rfl⟩)
      have h2 : S₂ '' (Submodule.span ℂ (orbit S₂ y) : Set X) ⊆ Submodule.span ℂ (orbit S₂ y) := by
        rintro _ ⟨z, hz, rfl⟩; exact h1 hz
      exact (image_closure_subset_closure_image S₂.continuous).trans (closure_mono h2)
    rw [hL₂] at hmem
    rcases hmem with h | h
    · have hy0 : y ∈ orbitSpan S₂ y := orbit_subset_orbitSpan S₂ y (self_mem_orbit S₂ y)
      rw [h] at hy0
      exact absurd ((Submodule.mem_bot ℂ).1 hy0) hyne
    · exact h
  -- Corollary 3.6 (a) for `S₂`, with `K = {1/μ}`
  have hcone := hull_complex_a S₂ h0σ {1 / μ} (PC_singleton _ μ hσ₂ hμr) y
  have hv : v ∈ closure (Submodule.span ℝ≥0 (orbit S₂ y) : Set X) := by
    rw [hcone, show (Submodule.span ℂ (orbit S₂ y)).topologicalClosure = ⊤ from hspan]
    trivial
  obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.1 hv (η / 2) (half_pos hη)
  -- `w = ∑ cₙ S₂ⁿ⁺ᴺ x` with `cₙ ≥ 0`; take integer parts
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hw
  refine ⟨∑ n ∈ c.support, ⌊(c n : ℝ)⌋₊ • (S₂ ^ n) y, ?_, ?_⟩
  · refine FM.sum_mem fun n _ => FM.nsmul_mem ?_ _
    show (S₂ ^ n) ((S₂ ^ N) x) ∈ F
    rw [← mul_apply_eq_comp, ← pow_add]
    exact hpowF _
  · have hdiff : ‖(c.sum fun n a => a • (S₂ ^ n) y) - ∑ n ∈ c.support, ⌊(c n : ℝ)⌋₊ • (S₂ ^ n) y‖
        ≤ ∑' n : ℕ, ‖(S₂ ^ (n + N)) x‖ := by
      rw [Finsupp.sum, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ c.support, ‖c n • (S₂ ^ n) y - ⌊(c n : ℝ)⌋₊ • (S₂ ^ n) y‖
          ≤ ‖(S₂ ^ (n + N)) x‖ := by
        intro n _
        have e : c n • (S₂ ^ n) y - ⌊(c n : ℝ)⌋₊ • (S₂ ^ n) y =
            ((c n : ℝ) - ⌊(c n : ℝ)⌋₊) • (S₂ ^ n) y := by
          rw [sub_smul, Nat.cast_smul_eq_nsmul]; rfl
        have e2 : (S₂ ^ n) y = (S₂ ^ (n + N)) x := by
          rw [hy, ← mul_apply_eq_comp, ← pow_add]
        rw [e, e2, norm_smul]
        have h1 : 0 ≤ (c n : ℝ) - ⌊(c n : ℝ)⌋₊ := sub_nonneg.2 (Nat.floor_le (c n).2)
        have h2 : (c n : ℝ) - ⌊(c n : ℝ)⌋₊ ≤ 1 := by
          linarith [(Nat.lt_floor_add_one (c n : ℝ)).le]
        rw [Real.norm_of_nonneg h1]
        exact mul_le_of_le_one_left (norm_nonneg _) h2
      refine (Finset.sum_le_sum hterm).trans ?_
      exact ((summable_nat_add_iff N).2 hsum).sum_le_tsum _ (fun _ _ => norm_nonneg _)
    calc dist v (∑ n ∈ c.support, ⌊(c n : ℝ)⌋₊ • (S₂ ^ n) y)
        ≤ dist v (c.sum fun n a => a • (S₂ ^ n) y) +
          dist (c.sum fun n a => a • (S₂ ^ n) y) (∑ n ∈ c.support, ⌊(c n : ℝ)⌋₊ • (S₂ ^ n) y) :=
          dist_triangle _ _ _
      _ < η / 2 + η / 2 := by
          rw [dist_eq_norm (c.sum _)]
          exact add_lt_add_of_lt_of_le hvw (hdiff.trans hN.le)
      _ = η := by ring

end ConvexISP
