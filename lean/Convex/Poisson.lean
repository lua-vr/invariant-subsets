/-
§4.a of `convex-ISP-05.tex`: Poisson averages of orbits (eq. (4.1) `eq:growth`,
eq. (4.2) `eq:poisson`, Lemma 4.1 `lem:poisson`).

Notation of the paper: `π_n(t) = e^{-t} t^n / n!`, `b_n = ⟨(I+Q)^n x, x*⟩`,
`F(z) = ⟨e^{zQ} x, x*⟩`.  Here the factor `e^{-t}` is kept on the other side of the identities.
-/
import Convex.Basic

open NormedSpace Filter Topology
open scoped Nat

namespace ConvexISP

section Growth

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- First half of (4.1): if $`\|Q^k\| \le C\varepsilon^k` for all $`k`, then
$`\|(I+Q)^n\| \le C(1+\varepsilon)^n`, by the binomial formula. -/
@[blueprint]
theorem norm_one_add_pow_le {Q : X →L[𝕜] X} {ε C : ℝ}
    (hQ : ∀ k, ‖Q ^ k‖ ≤ C * ε ^ k) (n : ℕ) : ‖(1 + Q) ^ n‖ ≤ C * (1 + ε) ^ n := by
  rw [add_comm, (Commute.one_right Q).add_pow, add_comm 1 ε, add_pow, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  have : Q ^ m * 1 ^ (n - m) * (n.choose m : X →L[𝕜] X) = (n.choose m) • Q ^ m := by
    rw [one_pow, mul_one, nsmul_eq_mul, Nat.cast_comm]
  rw [this, one_pow, mul_one]
  refine (norm_nsmul_le).trans ?_
  calc (n.choose m : ℝ) * ‖Q ^ m‖ ≤ (n.choose m : ℝ) * (C * ε ^ m) := by
        gcongr; exact hQ m
    _ = C * (ε ^ m * (n.choose m : ℝ)) := by ring

variable [CompleteSpace X]

/-- Second half of (4.1): if $`\|Q^k\| \le C\varepsilon^k` for all $`k`, then
$`\|e^{zQ}\| \le C e^{\varepsilon|z|}` for all scalars $`z`. -/
@[blueprint]
theorem norm_exp_smul_le {Q : X →L[𝕜] X} {ε C : ℝ}
    (hQ : ∀ k, ‖Q ^ k‖ ≤ C * ε ^ k) (z : 𝕜) :
    ‖exp (z • Q)‖ ≤ C * Real.exp (ε * ‖z‖) := by
  have h := exp_series_hasSum_exp' (𝕂 := 𝕜) (z • Q)
  have hg : HasSum (fun n : ℕ => C * ((ε * ‖z‖) ^ n / n !)) (C * Real.exp (ε * ‖z‖)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (expSeries_div_hasSum_exp (ε * ‖z‖)).mul_left C
  refine h.norm_le_of_bounded hg fun n => ?_
  rw [smul_pow, norm_smul, norm_smul, norm_inv, norm_pow, RCLike.norm_natCast]
  calc ((n ! : ℝ))⁻¹ * (‖z‖ ^ n * ‖Q ^ n‖) ≤ ((n ! : ℝ))⁻¹ * (‖z‖ ^ n * (C * ε ^ n)) := by
        gcongr; exact hQ n
    _ = C * ((ε * ‖z‖) ^ n / n !) := by rw [mul_pow]; ring

/-- Consequence of (4.1) for $`F(z) = \langle e^{zQ}x, x^*\rangle`:
$`|F(z)| \le C\|x\|\|x^*\| e^{\varepsilon|z|}`. -/
@[blueprint]
theorem norm_F_le {Q : X →L[𝕜] X} {ε C : ℝ}
    (hQ : ∀ k, ‖Q ^ k‖ ≤ C * ε ^ k) (x : X) (xs : StrongDual 𝕜 X) (z : 𝕜) :
    ‖xs (exp (z • Q) x)‖ ≤ C * ‖x‖ * ‖xs‖ * Real.exp (ε * ‖z‖) := by
  calc ‖xs (exp (z • Q) x)‖ ≤ ‖xs‖ * (‖exp (z • Q)‖ * ‖x‖) :=
        (xs.le_opNorm _).trans (by gcongr; exact ContinuousLinearMap.le_opNorm _ _)
    _ ≤ ‖xs‖ * ((C * Real.exp (ε * ‖z‖)) * ‖x‖) := by
        gcongr; exact norm_exp_smul_le hQ z
    _ = C * ‖x‖ * ‖xs‖ * Real.exp (ε * ‖z‖) := by ring

/-- Operator form of (4.2), without the factor $`e^{-t}`:
$`\sum_n c^n (I+Q)^n / n! = e^{c(I+Q)} = e^c e^{cQ}`; the paper's identity is the case
$`c = tw`. -/
@[blueprint]
theorem exp_smul_one_add (Q : X →L[𝕜] X) (c : 𝕜) :
    exp (c • (1 + Q)) = exp c • exp (c • Q) := by
  let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 _
  have hc : Commute (c • (1 : X →L[𝕜] X)) (c • Q) :=
    ((Commute.one_left Q).smul_left c).smul_right c
  rw [smul_add, exp_add_of_commute hc, ← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- Scalar form of (4.2), without the factor $`e^{-t}`: for every scalar $`c`,
$`\sum_n c^n b_n / n! = e^c F(c)`, where $`b_n = \langle (I+Q)^n x, x^*\rangle` and
$`F(c) = \langle e^{cQ}x, x^*\rangle`. The paper's identity is the case $`c = tw`, multiplied by
$`e^{-t}`. -/
@[blueprint]
theorem hasSum_poisson (Q : X →L[𝕜] X) (x : X) (xs : StrongDual 𝕜 X) (c : 𝕜) :
    HasSum (fun n : ℕ => ((n ! : 𝕜)⁻¹ * c ^ n) * xs (((1 + Q) ^ n) x))
      (exp c * xs (exp (c • Q) x)) := by
  have h := exp_series_hasSum_exp' (𝕂 := 𝕜) (c • (1 + Q))
  rw [exp_smul_one_add] at h
  have h2 := (xs ∘L (ContinuousLinearMap.apply 𝕜 X x)).hasSum h
  have e : ∀ n : ℕ, (xs ∘L (ContinuousLinearMap.apply 𝕜 X x)) ((n ! : 𝕜)⁻¹ • (c • (1 + Q)) ^ n)
      = ((n ! : 𝕜)⁻¹ * c ^ n) * xs (((1 + Q) ^ n) x) := by
    intro n
    rw [smul_pow]
    simp [mul_assoc]
  simp only [e] at h2
  simpa using h2

omit [CompleteSpace X] in
/-- The remark before (4.1): if $`Q` is quasinilpotent, then for every $`\varepsilon > 0` there
is $`C_\varepsilon` with $`\|Q^k\| \le C_\varepsilon\varepsilon^k` for all $`k \ge 0`. -/
@[blueprint]
theorem Quasinilpotent.exists_bound {Q : X →L[𝕜] X} (hQ : Quasinilpotent Q) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖Q ^ k‖ ≤ C * ε ^ k := by
  have hev : ∀ᶠ n : ℕ in atTop, ‖Q ^ n‖ ^ (1 / (n : ℝ)) < ε := hQ.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hlarge : ∀ n, max N 1 ≤ n → ‖Q ^ n‖ ≤ ε ^ n := by
    intro n hn
    have hn0 : n ≠ 0 := by have := le_of_max_le_right hn; omega
    have h1 := (hN n (le_of_max_le_left hn)).le
    have h2 : (‖Q ^ n‖ ^ (1 / (n : ℝ))) ^ n = ‖Q ^ n‖ := by
      rw [one_div]; exact Real.rpow_inv_natCast_pow (norm_nonneg _) hn0
    rw [← h2]
    exact pow_le_pow_left₀ (by positivity) h1 n
  refine ⟨∑ k ∈ Finset.range (max N 1), ‖Q ^ k‖ / ε ^ k + 1, by positivity, fun k => ?_⟩
  have hs0 : 0 ≤ ∑ k ∈ Finset.range (max N 1), ‖Q ^ k‖ / ε ^ k :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hεk : 0 < ε ^ k := by positivity
  by_cases hk : k < max N 1
  · have hterm : ‖Q ^ k‖ / ε ^ k ≤ ∑ k ∈ Finset.range (max N 1), ‖Q ^ k‖ / ε ^ k :=
      Finset.single_le_sum (f := fun k => ‖Q ^ k‖ / ε ^ k) (fun _ _ => by positivity)
        (Finset.mem_range.mpr hk)
    calc ‖Q ^ k‖ = ‖Q ^ k‖ / ε ^ k * ε ^ k := by field_simp
      _ ≤ (∑ k ∈ Finset.range (max N 1), ‖Q ^ k‖ / ε ^ k + 1) * ε ^ k := by
        gcongr; linarith
  · calc ‖Q ^ k‖ ≤ 1 * ε ^ k := by rw [one_mul]; exact hlarge k (not_lt.mp hk)
      _ ≤ (∑ k ∈ Finset.range (max N 1), ‖Q ^ k‖ / ε ^ k + 1) * ε ^ k := by
        gcongr; linarith

/-- The bounds (4.1) for a quasinilpotent $`Q`: for every $`\varepsilon > 0` there is
$`C_\varepsilon` with
$$`\|(I+Q)^n\| \le C_\varepsilon(1+\varepsilon)^n, \qquad \|e^{zQ}\| \le C_\varepsilon e^{\varepsilon|z|}.` -/
@[blueprint "eq:growth"]
theorem Quasinilpotent.growth {Q : X →L[𝕜] X} (hQ : Quasinilpotent Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, (∀ n : ℕ, ‖(1 + Q) ^ n‖ ≤ C * (1 + ε) ^ n) ∧
      ∀ z : 𝕜, ‖exp (z • Q)‖ ≤ C * Real.exp (ε * ‖z‖) := by
  obtain ⟨C, -, hC⟩ := hQ.exists_bound hε
  exact ⟨C, norm_one_add_pow_le hC, norm_exp_smul_le hC⟩

/-- The Poisson identities (4.2), multiplied by $`e^t` and written with $`c = tw`: with
$`b_n = \langle (I+Q)^n x, x^*\rangle` and $`F(z) = \langle e^{zQ}x, x^*\rangle`,
$$`\sum_n \frac{c^n}{n!}(I+Q)^n = e^{c(I+Q)} = e^c e^{cQ}, \qquad \sum_n \frac{c^n}{n!} b_n = e^c F(c).` -/
@[blueprint "eq:poisson"]
theorem hasSum_poisson_identity (Q : X →L[𝕜] X) (c : 𝕜) :
    HasSum (fun n : ℕ => ((n ! : 𝕜)⁻¹ * c ^ n) • (1 + Q) ^ n) (exp c • exp (c • Q)) ∧
      ∀ (x : X) (xs : StrongDual 𝕜 X),
        HasSum (fun n : ℕ => ((n ! : 𝕜)⁻¹ * c ^ n) * xs (((1 + Q) ^ n) x))
          (exp c * xs (exp (c • Q) x)) := by
  refine ⟨?_, fun x xs => hasSum_poisson Q x xs c⟩
  have h := exp_series_hasSum_exp' (𝕂 := 𝕜) (c • (1 + Q))
  rw [exp_smul_one_add] at h
  simpa only [smul_pow, mul_smul] using h

end Growth

section Complex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- (4.2) for complex $`w`, with the real weights $`t^n/n!`:
$`\sum_n (t^n/n!) w^n b_n = e^{tw} F(tw)`. -/
@[blueprint]
theorem hasSum_poisson_complex (Q : X →L[ℂ] X) (x : X) (xs : StrongDual ℂ X) (t : ℝ) (w : ℂ) :
    HasSum (fun n : ℕ => ((t ^ n / n ! : ℝ) : ℂ) * (w ^ n * xs (((1 + Q) ^ n) x)))
      (Complex.exp (t * w) * xs (exp (((t : ℂ) * w) • Q) x)) := by
  have h := hasSum_poisson Q x xs ((t : ℂ) * w)
  rw [← Complex.exp_eq_exp_ℂ] at h
  convert h using 2 with n
  push_cast
  rw [mul_pow]
  ring

/-- The displayed inequality in the proof of Lemma 4.1(a): if
$`\operatorname{Re}(e^{in\theta} b_n) \le C` for all $`n`, with $`C \ge 0`, then for $`t \ge 0`
$$`|F(t)| \le 4C + 2e^{-t(1-\cos\theta)}|F(te^{i\theta})| + e^{-t(1-\cos 2\theta)}|F(te^{2i\theta})|.`
It is obtained from (4.2) with $`w = 1, e^{i\theta}, e^{2i\theta}`, applied to the non-negative
numbers $`C - \operatorname{Re}(e^{in\theta} b_n)`. -/
@[blueprint]
theorem poisson_ineq_complex (Q : X →L[ℂ] X) (x : X) (xs : StrongDual ℂ X) (θ : ℝ) {C : ℝ}
    (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, (Complex.exp (Complex.I * n * θ) * xs (((1 + Q) ^ n) x)).re ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖xs (exp ((t : ℂ) • Q) x)‖ ≤ 4 * C
      + 2 * Real.exp (-t * (1 - Real.cos θ))
          * ‖xs (exp (((t : ℂ) * Complex.exp (Complex.I * θ)) • Q) x)‖
      + Real.exp (-t * (1 - Real.cos (2 * θ)))
          * ‖xs (exp (((t : ℂ) * Complex.exp (2 * Complex.I * θ)) • Q) x)‖ := by
  set b : ℕ → ℂ := fun n => xs (((1 + Q) ^ n) x) with hbdef
  set F : ℂ → ℂ := fun z => xs (exp (z • Q) x) with hFdef
  set ω : ℂ := Complex.exp (Complex.I * θ) with hω
  set ωc : ℂ := (starRingEnd ℂ) ω with hωc
  set a : ℕ → ℝ := fun n => t ^ n / n ! with hadef
  have ha0 : ∀ n, 0 ≤ a n := fun n => by positivity
  have hωn : ∀ n : ℕ, Complex.exp (Complex.I * n * θ) = ω ^ n := by
    intro n
    rw [hω, ← Complex.exp_natCast_mul]
    congr 1
    ring
  have hω2 : Complex.exp (2 * Complex.I * θ) = ω ^ 2 := by
    rw [hω, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hωnorm : ‖ω‖ = 1 := by
    rw [hω, mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  have hωωc : ωc * ω = 1 := by
    rw [hωc, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hωnorm]
    simp
  have hωcnorm : ‖ωc‖ = 1 := by rw [hωc, RCLike.norm_conj, hωnorm]
  have hωre : ω.re = Real.cos θ := by
    rw [hω, mul_comm]
    exact Complex.exp_ofReal_mul_I_re θ
  have hωcre : ωc.re = Real.cos θ := by rw [hωc, Complex.conj_re, hωre]
  have hω2re : (ω ^ 2).re = Real.cos (2 * θ) := by
    rw [← hω2]
    have : (2 * Complex.I * (θ : ℂ)) = ((2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]
    exact Complex.exp_ofReal_mul_I_re _
  -- the non-negative numbers `u_n`
  set u : ℕ → ℝ := fun n => C - (ω ^ n * b n).re with hudef
  have hu0 : ∀ n, 0 ≤ u n := fun n => by
    have := hb n
    rw [hωn] at this
    simp only [hudef]
    linarith
  -- the four instances of (4.2)
  have hP1 := hasSum_poisson_complex Q x xs t 1
  have hPω := hasSum_poisson_complex Q x xs t ω
  have hPω2 := hasSum_poisson_complex Q x xs t (ω ^ 2)
  have hE0 : HasSum (fun n : ℕ => ((a n : ℝ) : ℂ) * ωc ^ n) (Complex.exp (t * ωc)) := by
    have := expSeries_div_hasSum_exp ((t : ℂ) * ωc)
    rw [← Complex.exp_eq_exp_ℂ] at this
    convert this using 2 with n
    simp only [hadef]
    push_cast
    rw [mul_pow]
    ring
  have hEr : HasSum a (Real.exp t) := by
    have := expSeries_div_hasSum_exp t
    rwa [← Real.exp_eq_exp_ℝ] at this
  -- first sum
  have hS1 : HasSum (fun n : ℕ => ((a n : ℝ) : ℂ) * (ωc ^ n * (u n : ℂ)))
      ((C : ℂ) * Complex.exp (t * ωc) - 1 / 2 * (Complex.exp (t * 1) * F (t * 1))
        - 1 / 2 * (starRingEnd ℂ) (Complex.exp (t * ω ^ 2) * F (t * ω ^ 2))) := by
    have h3 := (hPω2.map (starRingEnd ℂ) Complex.continuous_conj).mul_left (1 / 2 : ℂ)
    have := ((hE0.mul_left (C : ℂ)).sub (hP1.mul_left (1 / 2 : ℂ))).sub h3
    convert this using 2 with n
    simp only [Function.comp_apply, map_mul, Complex.conj_ofReal, one_pow, one_mul, map_pow]
    have hre : ((u n : ℝ) : ℂ)
        = (C : ℂ) - (ω ^ n * b n + ωc ^ n * (starRingEnd ℂ) (b n)) / 2 := by
      simp only [hudef]
      rw [Complex.ofReal_sub, Complex.re_eq_add_conj, map_mul, map_pow]
    have h1 : ωc ^ n * ω ^ n = 1 := by rw [← mul_pow, hωωc, one_pow]
    rw [hre]
    have hpow : (ωc ^ 2) ^ n = ωc ^ n * ωc ^ n := by rw [← pow_mul, two_mul, pow_add]
    rw [hpow]
    linear_combination (-(((a n : ℝ) : ℂ) * b n / 2)) * h1
  -- second sum
  have hS2 : HasSum (fun n : ℕ => a n * u n)
      (C * Real.exp t - (Complex.exp (t * ω) * F (t * ω)).re) := by
    have := (hEr.mul_left C).sub (Complex.reCLM.hasSum hPω)
    convert this using 2 with n
    · simp only [hudef, Complex.reCLM_apply, Complex.re_ofReal_mul]
      ring
    · rfl
  have hle := hS1.norm_le_of_bounded hS2 fun n => by
    rw [norm_mul, norm_mul, norm_pow, hωcnorm, one_pow, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (ha0 n), Real.norm_of_nonneg (hu0 n)]
  -- norms of the exponential factors
  have hn0 : ‖Complex.exp (t * ωc)‖ = Real.exp (t * Real.cos θ) := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul, hωcre]
  have hn1 : ‖Complex.exp (t * ω)‖ = Real.exp (t * Real.cos θ) := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul, hωre]
  have hn2 : ‖Complex.exp (t * ω ^ 2)‖ = Real.exp (t * Real.cos (2 * θ)) := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul, hω2re]
  have hnt : ‖Complex.exp ((t : ℂ) * 1)‖ = Real.exp t := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul]; simp
  set A := Complex.exp (t * ωc)
  set P := Complex.exp ((t : ℂ) * 1) * F (t * 1)
  set R1 := Complex.exp (t * ω) * F (t * ω)
  set R2 := Complex.exp (t * ω ^ 2) * F (t * ω ^ 2)
  have hP : ‖P‖ = Real.exp t * ‖F t‖ := by
    simp only [P]; rw [norm_mul, hnt, mul_one]
  have hR1 : ‖R1‖ = Real.exp (t * Real.cos θ) * ‖F (t * ω)‖ := by
    simp only [R1]; rw [norm_mul, hn1]
  have hR2 : ‖R2‖ = Real.exp (t * Real.cos (2 * θ)) * ‖F (t * ω ^ 2)‖ := by
    simp only [R2]; rw [norm_mul, hn2]
  have htri : ‖(1 / 2 : ℂ) * P‖
      ≤ ‖(C : ℂ) * A - 1 / 2 * P - 1 / 2 * (starRingEnd ℂ) R2‖ + ‖(C : ℂ) * A‖
        + ‖(1 / 2 : ℂ) * (starRingEnd ℂ) R2‖ := by
    have : (1 / 2 : ℂ) * P = -((C : ℂ) * A - 1 / 2 * P - 1 / 2 * (starRingEnd ℂ) R2)
        + (C : ℂ) * A - 1 / 2 * (starRingEnd ℂ) R2 := by ring
    conv_lhs => rw [this]
    refine (norm_sub_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
  have hre1 : -(R1.re) ≤ ‖R1‖ := by
    have := Complex.abs_re_le_norm R1
    exact (neg_le_abs _).trans this
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have e1 : ‖(1 / 2 : ℂ) * P‖ = 1 / 2 * ‖P‖ := by rw [norm_mul, hhalf]
  have e2 : ‖(C : ℂ) * A‖ = C * ‖A‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
  have e3 : ‖(1 / 2 : ℂ) * (starRingEnd ℂ) R2‖ = 1 / 2 * ‖R2‖ := by
    rw [norm_mul, hhalf, RCLike.norm_conj]
  rw [e1, e2, e3, hn0, hP, hR2] at htri
  rw [hR1] at hre1
  -- divide by `e^t`
  have hcos1 : Real.exp (t * Real.cos θ) = Real.exp t * Real.exp (-t * (1 - Real.cos θ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcos2 : Real.exp (t * Real.cos (2 * θ))
      = Real.exp t * Real.exp (-t * (1 - Real.cos (2 * θ))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hle1 : Real.exp (-t * (1 - Real.cos θ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := Real.cos_le_one θ
    nlinarith
  have het : 0 < Real.exp t := Real.exp_pos t
  have hF1 : 0 ≤ ‖F (t * ω)‖ := norm_nonneg _
  have hF2 : 0 ≤ ‖F (t * ω ^ 2)‖ := norm_nonneg _
  have hmain : Real.exp t * ‖F t‖ ≤ Real.exp t * (4 * C
      + 2 * Real.exp (-t * (1 - Real.cos θ)) * ‖F (t * ω)‖
      + Real.exp (-t * (1 - Real.cos (2 * θ))) * ‖F (t * ω ^ 2)‖) := by
    rw [hcos1] at htri hre1
    rw [hcos2] at htri
    have h4 : C * (Real.exp t * Real.exp (-t * (1 - Real.cos θ))) ≤ C * Real.exp t := by
      have := mul_le_mul_of_nonneg_left hle1 (mul_nonneg hC het.le)
      nlinarith
    nlinarith
  have := le_of_mul_le_mul_left hmain het
  simpa only [hFdef, hω2] using this

/-- Lemma 4.1(a), $`X` complex: if $`Q` is quasinilpotent, $`\theta \in \mathbb{R} \setminus \pi\mathbb{Z}`
and $`\sup_n \operatorname{Re}(e^{in\theta} b_n) < \infty`, where
$`b_n = \langle (I+Q)^n x, x^*\rangle`, then $`\sup_{t \ge 0} |F(t)| < \infty`, where
$`F(z) = \langle e^{zQ}x, x^*\rangle`. -/
@[blueprint]
theorem poisson_a {Q : X →L[ℂ] X} (hQ : Quasinilpotent Q) (x : X) (xs : StrongDual ℂ X)
    {θ : ℝ} (hθ : ∀ k : ℤ, θ ≠ k * Real.pi)
    (hb : ∃ C : ℝ, ∀ n : ℕ, (Complex.exp (Complex.I * n * θ) * xs (((1 + Q) ^ n) x)).re ≤ C) :
    ∃ C' : ℝ, ∀ t : ℝ, 0 ≤ t → ‖xs (exp ((t : ℂ) • Q) x)‖ ≤ C' := by
  obtain ⟨C₀, hC₀⟩ := hb
  set C := max C₀ 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  have hbC : ∀ n : ℕ, (Complex.exp (Complex.I * n * θ) * xs (((1 + Q) ^ n) x)).re ≤ C :=
    fun n => (hC₀ n).trans (le_max_left _ _)
  have hδ₁ : 0 < 1 - Real.cos θ := by
    have h1 : Real.cos θ ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff θ).mp h
      exact hθ (2 * n) (by push_cast; linarith)
    have := Real.cos_le_one θ
    exact sub_pos.mpr (lt_of_le_of_ne this h1)
  have hδ₂ : 0 < 1 - Real.cos (2 * θ) := by
    have h1 : Real.cos (2 * θ) ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (2 * θ)).mp h
      exact hθ n (by linarith)
    have := Real.cos_le_one (2 * θ)
    exact sub_pos.mpr (lt_of_le_of_ne this h1)
  obtain ⟨K₁, hK₁0, hK₁⟩ := hQ.exists_bound hδ₁
  obtain ⟨K₂, hK₂0, hK₂⟩ := hQ.exists_bound hδ₂
  refine ⟨4 * C + 2 * (K₁ * ‖x‖ * ‖xs‖) + K₂ * ‖x‖ * ‖xs‖, fun t ht => ?_⟩
  have h := poisson_ineq_complex Q x xs θ hC hbC ht
  have hnorm1 : ‖(t : ℂ) * Complex.exp (Complex.I * θ)‖ = t := by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ht]
  have hnorm2 : ‖(t : ℂ) * Complex.exp (2 * Complex.I * θ)‖ = t := by
    have : (2 * Complex.I * (θ : ℂ)) = ((2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ht]
  have h1 := norm_F_le hK₁ x xs ((t : ℂ) * Complex.exp (Complex.I * θ))
  have h2 := norm_F_le hK₂ x xs ((t : ℂ) * Complex.exp (2 * Complex.I * θ))
  rw [hnorm1] at h1
  rw [hnorm2] at h2
  have e1 : Real.exp (-t * (1 - Real.cos θ))
      * (K₁ * ‖x‖ * ‖xs‖ * Real.exp ((1 - Real.cos θ) * t)) = K₁ * ‖x‖ * ‖xs‖ := by
    rw [mul_comm, mul_assoc, ← Real.exp_add]
    have : (1 - Real.cos θ) * t + -t * (1 - Real.cos θ) = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  have e2 : Real.exp (-t * (1 - Real.cos (2 * θ)))
      * (K₂ * ‖x‖ * ‖xs‖ * Real.exp ((1 - Real.cos (2 * θ)) * t)) = K₂ * ‖x‖ * ‖xs‖ := by
    rw [mul_comm, mul_assoc, ← Real.exp_add]
    have : (1 - Real.cos (2 * θ)) * t + -t * (1 - Real.cos (2 * θ)) = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  have g1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-t * (1 - Real.cos θ))).le
  have g2 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-t * (1 - Real.cos (2 * θ)))).le
  rw [e1] at g1
  rw [e2] at g2
  linarith

end Complex

section Real

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The displayed inequality in the proof of Lemma 4.1(b): if $`(-1)^n b_n \le C` for all $`n`,
with $`C \ge 0`, then for $`t \ge 0`
$$`|F(t)| \le 2C + e^{-2t}|F(-t)|.`
It is obtained from (4.2) with $`w = \pm 1`. -/
@[blueprint]
theorem poisson_ineq_real (Q : X →L[ℝ] X) (x : X) (xs : StrongDual ℝ X) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, (-1) ^ n * xs (((1 + Q) ^ n) x) ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    |xs (exp (t • Q) x)| ≤ 2 * C + Real.exp (-2 * t) * |xs (exp ((-t) • Q) x)| := by
  set b : ℕ → ℝ := fun n => xs (((1 + Q) ^ n) x) with hbdef
  set a : ℕ → ℝ := fun n => t ^ n / n ! with hadef
  have ha0 : ∀ n, 0 ≤ a n := fun n => by positivity
  set u : ℕ → ℝ := fun n => C - (-1) ^ n * b n with hudef
  have hu0 : ∀ n, 0 ≤ u n := fun n => by
    have := hb n
    simp only [hudef]
    linarith
  -- (4.2) with `w = 1` and `w = -1`
  have hP1 : HasSum (fun n : ℕ => a n * b n) (Real.exp t * xs (exp (t • Q) x)) := by
    have h := hasSum_poisson Q x xs t
    rw [← Real.exp_eq_exp_ℝ] at h
    convert h using 2 with n
    simp only [hadef, hbdef]
    ring
  have hPm : HasSum (fun n : ℕ => a n * ((-1) ^ n * b n))
      (Real.exp (-t) * xs (exp ((-t) • Q) x)) := by
    have h := hasSum_poisson Q x xs (-t)
    rw [← Real.exp_eq_exp_ℝ] at h
    convert h using 2 with n
    simp only [hadef, hbdef]
    rw [neg_pow]
    ring
  have hEr : HasSum a (Real.exp t) := by
    have := expSeries_div_hasSum_exp t
    rwa [← Real.exp_eq_exp_ℝ] at this
  have hEm : HasSum (fun n : ℕ => a n * (-1) ^ n) (Real.exp (-t)) := by
    have := expSeries_div_hasSum_exp (-t)
    rw [← Real.exp_eq_exp_ℝ] at this
    convert this using 2 with n
    simp only [hadef]
    rw [neg_pow]
    ring
  have hS1 : HasSum (fun n : ℕ => a n * ((-1) ^ n * u n))
      (C * Real.exp (-t) - Real.exp t * xs (exp (t • Q) x)) := by
    have := (hEm.mul_left C).sub hP1
    convert this using 2 with n
    simp only [hudef]
    have h1 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    linear_combination (-(a n * b n)) * h1
  have hS2 : HasSum (fun n : ℕ => a n * u n)
      (C * Real.exp t - Real.exp (-t) * xs (exp ((-t) • Q) x)) := by
    have := (hEr.mul_left C).sub hPm
    convert this using 2 with n
    simp only [hudef]
    ring
  have hle := hS1.norm_le_of_bounded hS2 fun n => by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (ha0 n), Real.norm_of_nonneg (hu0 n)]
  rw [Real.norm_eq_abs] at hle
  set F1 := xs (exp (t • Q) x)
  set F2 := xs (exp ((-t) • Q) x)
  have het : 0 < Real.exp t := Real.exp_pos t
  have hem : Real.exp (-t) = Real.exp t * Real.exp (-2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hle1 : Real.exp (-2 * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have h1 : |Real.exp t * F1| ≤ |C * Real.exp (-t) - Real.exp t * F1| + |C * Real.exp (-t)| := by
    have : Real.exp t * F1 = -(C * Real.exp (-t) - Real.exp t * F1) + C * Real.exp (-t) := by
      ring
    conv_lhs => rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
  have h2 : -(Real.exp (-t) * F2) ≤ Real.exp (-t) * |F2| := by
    have := neg_abs_le F2
    have hpos := (Real.exp_pos (-t)).le
    nlinarith
  rw [abs_mul, abs_of_pos het, abs_of_nonneg (mul_nonneg hC (Real.exp_pos _).le)] at h1
  have hmain : Real.exp t * |F1| ≤ Real.exp t * (2 * C + Real.exp (-2 * t) * |F2|) := by
    rw [hem] at h1 h2 hle
    have h4 : C * (Real.exp t * Real.exp (-2 * t)) ≤ C * Real.exp t := by
      have := mul_le_mul_of_nonneg_left hle1 (mul_nonneg hC het.le)
      nlinarith
    nlinarith
  exact le_of_mul_le_mul_left hmain het

/-- Lemma 4.1(b), $`X` real: if $`Q` is quasinilpotent and $`\sup_n (-1)^n b_n < \infty`, where
$`b_n = \langle (I+Q)^n x, x^*\rangle`, then $`\sup_{t \ge 0} |F(t)| < \infty`, where
$`F(z) = \langle e^{zQ}x, x^*\rangle`. -/
@[blueprint]
theorem poisson_b {Q : X →L[ℝ] X} (hQ : Quasinilpotent Q) (x : X) (xs : StrongDual ℝ X)
    (hb : ∃ C : ℝ, ∀ n : ℕ, (-1) ^ n * xs (((1 + Q) ^ n) x) ≤ C) :
    ∃ C' : ℝ, ∀ t : ℝ, 0 ≤ t → |xs (exp (t • Q) x)| ≤ C' := by
  obtain ⟨C₀, hC₀⟩ := hb
  set C := max C₀ 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  have hbC : ∀ n : ℕ, (-1) ^ n * xs (((1 + Q) ^ n) x) ≤ C :=
    fun n => (hC₀ n).trans (le_max_left _ _)
  obtain ⟨K, hK0, hK⟩ := hQ.exists_bound (ε := 2) two_pos
  refine ⟨2 * C + K * ‖x‖ * ‖xs‖, fun t ht => ?_⟩
  have h := poisson_ineq_real Q x xs hC hbC ht
  have h1 := norm_F_le hK x xs (-t)
  rw [norm_neg, Real.norm_of_nonneg ht, Real.norm_eq_abs] at h1
  have e1 : Real.exp (-2 * t) * (K * ‖x‖ * ‖xs‖ * Real.exp (2 * t)) = K * ‖x‖ * ‖xs‖ := by
    rw [mul_comm, mul_assoc, ← Real.exp_add]
    have : 2 * t + -2 * t = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  have g1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-2 * t)).le
  rw [e1] at g1
  linarith

end Real

universe u in
/-- Poisson averaging. Let $`Q` be a quasinilpotent operator on $`X`, let $`x \in X`,
$`x^* \in X^*`, and put $`b_n = \langle (I+Q)^n x, x^*\rangle`, $`F(z) = \langle e^{zQ}x, x^*\rangle`.
(a) If $`X` is complex, $`\theta \in \mathbb{R} \setminus \pi\mathbb{Z}` and
$`\sup_n \operatorname{Re}(e^{in\theta} b_n) < \infty`, then $`\sup_{t \ge 0}|F(t)| < \infty`.
(b) If $`X` is real and $`\sup_n (-1)^n b_n < \infty`, then $`\sup_{t \ge 0}|F(t)| < \infty`. -/
@[blueprint "lem:poisson"]
theorem poisson :
    (∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {Q : X →L[ℂ] X},
      Quasinilpotent Q → ∀ (x : X) (xs : StrongDual ℂ X) {θ : ℝ}, (∀ k : ℤ, θ ≠ k * Real.pi) →
      (∃ C : ℝ, ∀ n : ℕ, (Complex.exp (Complex.I * n * θ) * xs (((1 + Q) ^ n) x)).re ≤ C) →
      ∃ C' : ℝ, ∀ t : ℝ, 0 ≤ t → ‖xs (exp ((t : ℂ) • Q) x)‖ ≤ C') ∧
    ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {Q : X →L[ℝ] X},
      Quasinilpotent Q → ∀ (x : X) (xs : StrongDual ℝ X),
      (∃ C : ℝ, ∀ n : ℕ, (-1) ^ n * xs (((1 + Q) ^ n) x) ≤ C) →
      ∃ C' : ℝ, ∀ t : ℝ, 0 ≤ t → |xs (exp (t • Q) x)| ≤ C' :=
  ⟨fun hQ x xs _ hθ hb => poisson_a hQ x xs hθ hb, fun hQ x xs hb => poisson_b hQ x xs hb⟩

end ConvexISP
