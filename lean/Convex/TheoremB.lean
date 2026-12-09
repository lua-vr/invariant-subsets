/-
§4.b–c of `convex-ISP-05.tex`: Propositions 4.8 (`prop:markov`) and 4.9 (`prop:markov-star`), and
the proofs of Theorem B (`thm:B`) and Corollaries B1, B2 (`cor:B1`, `cor:B2`); §4.d, orbit hulls on
the unit circle (`thm:hull`).
-/
import Convex.SA
import Convex.Markov
import Convex.Poisson
import Convex.TheoremA

open Filter Topology NormedSpace
open scoped Nat

namespace ConvexISP

section PropMarkov

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- The estimate which the paper derives from Duhamel's formula in the proof of
Proposition 4.8: for operators $`A, B` of norm at most $`M`,
$`\|e^{zA} - e^{zB}\| \le |z| e^{M|z|}\|A - B\|`. It is proved here from the power series and
$`\|A^n - B^n\| \le nM^{n-1}\|A - B\|` instead of the integral formula. -/
@[blueprint]
theorem norm_exp_smul_sub_exp_smul_le {A B : X →L[𝕜] X} {M : ℝ} (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M)
    (z : 𝕜) : ‖exp (z • A) - exp (z • B)‖ ≤ ‖z‖ * Real.exp (M * ‖z‖) * ‖A - B‖ := by
  have hs := (exp_series_hasSum_exp' (𝕂 := 𝕜) (z • A)).sub
    (exp_series_hasSum_exp' (𝕂 := 𝕜) (z • B))
  set g : ℕ → ℝ := fun n => ‖z‖ ^ n / n ! * (n * M ^ (n - 1) * ‖A - B‖) with hg
  have h0 : HasSum (fun n : ℕ => (‖z‖ * ‖A - B‖) * ((M * ‖z‖) ^ n / n !))
      ((‖z‖ * ‖A - B‖) * Real.exp (M * ‖z‖)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (expSeries_div_hasSum_exp (M * ‖z‖)).mul_left _
  have hgsum : HasSum g (‖z‖ * Real.exp (M * ‖z‖) * ‖A - B‖) := by
    have hshift : (fun n : ℕ => g (n + 1))
        = fun n : ℕ => (‖z‖ * ‖A - B‖) * ((M * ‖z‖) ^ n / n !) := by
      funext n
      simp only [hg, Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    have := HasSum.zero_add (f := g) (hshift ▸ h0)
    have hg0 : g 0 = 0 := by simp [hg]
    rw [hg0, zero_add] at this
    convert this using 1
    ring
  refine hs.norm_le_of_bounded hgsum fun n => ?_
  rw [smul_pow, smul_pow, ← smul_sub, ← smul_sub, norm_smul, norm_smul, norm_inv, norm_pow,
    RCLike.norm_natCast]
  have := norm_pow_sub_pow_le hA hB n
  simp only [hg]
  calc ((n ! : ℝ))⁻¹ * (‖z‖ ^ n * ‖A ^ n - B ^ n‖)
      ≤ ((n ! : ℝ))⁻¹ * (‖z‖ ^ n * (n * M ^ (n - 1) * ‖A - B‖)) := by gcongr
    _ = ‖z‖ ^ n / n ! * (n * M ^ (n - 1) * ‖A - B‖) := by ring

/-- The inclusion of the scalar field `𝔽 = ℝ` or `ℂ` into `ℂ`, as an additive map. -/
private noncomputable def ι : 𝕜 →+ ℂ where
  toFun c := ⟨RCLike.re c, RCLike.im c⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' a b := by apply Complex.ext <;> simp

private theorem ι_mul_ofReal (c : 𝕜) (r : ℝ) : ι (c * (r : 𝕜)) = ι c * (r : ℂ) := by
  apply Complex.ext <;> simp [ι]

private theorem norm_ι (c : 𝕜) : ‖ι c‖ = ‖c‖ := by
  have h : ‖ι c‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [Complex.sq_norm, RCLike.norm_sq_eq_def, Complex.normSq_apply]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- If $`N^d = 0`, then $`\langle e^{cN}x, x^*\rangle = \sum_{k<d} c^k\langle N^k x, x^*\rangle/k!`
is a polynomial in $`c` of degree less than $`d`. -/
@[blueprint]
theorem apply_exp_smul_of_pow_eq_zero {N : X →L[𝕜] X} {d : ℕ} (hN : N ^ d = 0) (x : X)
    (xs : StrongDual 𝕜 X) (c : 𝕜) :
    xs (exp (c • N) x) = ∑ k ∈ Finset.range d, ((k ! : 𝕜)⁻¹ * c ^ k) * xs ((N ^ k) x) := by
  have h := exp_series_hasSum_exp' (𝕂 := 𝕜) (c • N)
  have hz : ∀ n ∉ Finset.range d, ((n ! : 𝕜)⁻¹) • (c • N) ^ n = 0 := by
    intro n hn
    have hdn : d ≤ n := not_lt.mp (fun h => hn (Finset.mem_range.mpr h))
    have : N ^ n = 0 := by
      rw [← Nat.sub_add_cancel hdn, pow_add, hN, mul_zero]
    rw [smul_pow, this, smul_zero, smul_zero]
  have h2 := h.unique (hasSum_sum_of_ne_finset_zero hz)
  rw [h2]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_sum, smul_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_assoc]

/-- The Markov step of Propositions 4.8 and 4.9: if the polynomial
$`p(t) = \sum_{i<d} (t\omega)^i c_i/i!` satisfies $`|p| \le B` on $`[0, L]`, then
$`|c_k| \le (2d^2/L)^k B` for $`k < d`, by Lemma 4.7 applied to $`p`, as
$`p^{(k)}(0) = \omega^k c_k`. -/
@[blueprint]
theorem norm_le_of_taylor_bound (c : ℕ → 𝕜) {ω : 𝕜} (hω : ‖ω‖ = 1) {d : ℕ} {L B : ℝ}
    (hL : 0 < L)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) L,
      ‖∑ i ∈ Finset.range d, ((i ! : 𝕜)⁻¹ * ((t : 𝕜) * ω) ^ i) * c i‖ ≤ B)
    {k : ℕ} (hk : k < d) : ‖c k‖ ≤ (2 * (d : ℝ) ^ 2 / L) ^ k * B := by
  set a : ℕ → 𝕜 := fun i => ((i ! : 𝕜)⁻¹ * ω ^ i) * c i with ha
  set p : Polynomial ℂ := ∑ i ∈ Finset.range d, Polynomial.monomial i (ι (a i)) with hp
  have hpdeg : p.natDegree ≤ d :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (Polynomial.natDegree_monomial_le _).trans (Finset.mem_range.mp hi).le
  have hpb : ∀ t ∈ Set.Icc (0 : ℝ) L, ‖p.eval (t : ℂ)‖ ≤ B := by
    intro t ht
    have hpeval : p.eval (t : ℂ)
        = ι (∑ i ∈ Finset.range d, ((i ! : 𝕜)⁻¹ * ((t : 𝕜) * ω) ^ i) * c i) := by
      rw [map_sum, hp, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, ← Complex.ofReal_pow, ← ι_mul_ofReal]
      congr 1
      simp only [ha]
      push_cast
      rw [mul_pow]
      ring
    rw [hpeval, norm_ι]
    exact hb t ht
  have hmk := markov_of_bound hpdeg hL k hpb
  have hcoeff : p.coeff k = ι (a k) := by
    rw [hp, Polynomial.finsetSum_coeff]
    have hm : ∀ i, (Polynomial.monomial i (ι (a i)) : Polynomial ℂ).coeff k
        = if i = k then ι (a i) else 0 := fun i => by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    simp only [hm]
    rw [Finset.sum_ite_eq' (Finset.range d) k]
    split_ifs with hkd
    · rfl
    · exact absurd (Finset.mem_range.mpr hk) hkd
  have hder : ‖(Polynomial.derivative^[k] p).eval 0‖ = ‖c k‖ := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, hcoeff, nsmul_eq_mul, norm_mul, norm_ι]
    simp only [ha]
    rw [norm_mul, norm_mul, norm_inv, norm_pow, hω, one_pow, mul_one, RCLike.norm_natCast,
      RCLike.norm_natCast (K := 𝕜), ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  rwa [hder] at hmk

/-- Let $`T \in \mathrm{SA}(X)`, let $`x \in X` and $`x^* \in X^*`, and let $`\omega \in \mathbb{F}`
with $`|\omega| = 1`. If $`\sup_{t \ge 0}|\langle e^{t\omega T}x, x^*\rangle| < \infty`, then
$`\langle T^k x, x^*\rangle = 0` for every $`k \ge 1`. -/
@[blueprint "prop:markov"]
theorem prop_markov {T : X →L[𝕜] X} (hT : SA T) (x : X) (xs : StrongDual 𝕜 X) {ω : 𝕜}
    (hω : ‖ω‖ = 1)
    (hF : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖xs (exp (((t : 𝕜) * ω) • T) x)‖ ≤ C) :
    ∀ k : ℕ, 1 ≤ k → xs ((T ^ k) x) = 0 := by
  obtain ⟨N, d, M, ℓ, h⟩ := hT
  obtain ⟨C, hC⟩ := hF
  intro k hk
  have hM := h.M_nonneg
  set C' : ℝ := C + ‖x‖ * ‖xs‖ with hC'
  have hC'0 : 0 ≤ C' := add_nonneg ((norm_nonneg _).trans (hC 0 le_rfl)) (by positivity)
  -- Markov's inequality for the polynomial `p_j(t) = ⟨e^{tωN_j}x, x*⟩`
  have hbound : ∀ j, ‖xs ((N j ^ k) x)‖ ≤ (2 * (d j : ℝ) ^ 2 / ℓ j) ^ k * C' := by
    intro j
    rcases lt_or_ge k (d j) with hkd | hdk
    · refine norm_le_of_taylor_bound (fun i => xs ((N j ^ i) x)) hω (h.ℓ_pos j)
        (fun t ht => ?_) hkd
      rw [← apply_exp_smul_of_pow_eq_zero (h.nilp j)]
      have hnorm : ‖(t : 𝕜) * ω‖ = t := by
        rw [norm_mul, hω, mul_one, RCLike.norm_ofReal, abs_of_nonneg ht.1]
      have hD := norm_exp_smul_sub_exp_smul_le h.norm_T_le (h.norm_N_le j) ((t : 𝕜) * ω)
      rw [hnorm] at hD
      have hmono : t * Real.exp (M * t) ≤ ℓ j * Real.exp (M * ℓ j) :=
        mul_le_mul ht.2 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hM))
          (Real.exp_pos _).le (h.ℓ_pos j).le
      have hD' : ‖exp (((t : 𝕜) * ω) • T) - exp (((t : 𝕜) * ω) • N j)‖ ≤ 1 :=
        hD.trans ((mul_le_mul_of_nonneg_right hmono (norm_nonneg _)).trans (h.approx j))
      have hdiff : ‖xs (exp (((t : 𝕜) * ω) • T) x) - xs (exp (((t : 𝕜) * ω) • N j) x)‖
          ≤ ‖x‖ * ‖xs‖ := by
        rw [← map_sub, ← sub_apply]
        calc _ ≤ ‖xs‖ * (‖exp (((t : 𝕜) * ω) • T) - exp (((t : 𝕜) * ω) • N j)‖ * ‖x‖) :=
              (xs.le_opNorm _).trans (by gcongr; exact ContinuousLinearMap.le_opNorm _ _)
          _ ≤ ‖xs‖ * (1 * ‖x‖) := by gcongr
          _ = ‖x‖ * ‖xs‖ := by ring
      have hFt := hC t ht.1
      have := norm_sub_norm_le (xs (exp (((t : 𝕜) * ω) • N j) x))
        (xs (exp (((t : 𝕜) * ω) • T) x))
      rw [norm_sub_rev] at this
      linarith
    · have h0 : N j ^ k = 0 := by
        rw [← Nat.sub_add_cancel hdk, pow_add, h.nilp j, mul_zero]
      rw [h0, zero_apply, map_zero, norm_zero]
      exact mul_nonneg (pow_nonneg (div_nonneg (by positivity) (h.ℓ_pos j).le) _) hC'0
  -- passage to the limit `j → ∞`
  have hlimR : Tendsto (fun j => (2 * (d j : ℝ) ^ 2 / ℓ j) ^ k * C') atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => 2 * (ℓ j / (d j : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp h.tendsto).const_mul (2 : ℝ)
    have h2 : Tendsto (fun j => 2 * (d j : ℝ) ^ 2 / ℓ j) atTop (𝓝 0) := by
      refine h1.congr fun j => ?_
      rw [inv_div]; ring
    have h3 := (h2.pow k).mul_const C'
    rwa [zero_pow (by omega), zero_mul] at h3
  have hlimL : Tendsto (fun j => ‖xs ((N j ^ k) x)‖) atTop (𝓝 ‖xs ((T ^ k) x)‖) := by
    have h1 : Tendsto (fun j => N j ^ k) atTop (𝓝 (T ^ k)) :=
      ((continuous_pow k).tendsto T).comp h.tendsto_N
    have h2 := ((xs ∘L (ContinuousLinearMap.apply 𝕜 X x)).continuous.tendsto (T ^ k)).comp h1
    exact h2.norm
  have := le_of_tendsto_of_tendsto' hlimL hlimR hbound
  exact norm_le_zero_iff.mp this

/-- The tail estimate in the proof of Proposition 4.9: if $`\|A^n\|/n! \le 2^{-n}` for
$`n \ge d \ge 1`, then
$`\bigl|\langle e^A x, x^*\rangle - \langle \sum_{i<d} A^i x/i!, x^*\rangle\bigr| \le \|x\|\|x^*\|`. -/
@[blueprint]
theorem norm_apply_exp_sub_taylor_le {A : X →L[𝕜] X} {d : ℕ} (hd : 1 ≤ d)
    (hA : ∀ n, d ≤ n → ‖A ^ n‖ / n ! ≤ (1 / 2 : ℝ) ^ n) (x : X) (xs : StrongDual 𝕜 X) :
    ‖xs (exp A x) - xs ((∑ i ∈ Finset.range d, (i ! : 𝕜)⁻¹ • A ^ i) x)‖ ≤ ‖x‖ * ‖xs‖ := by
  have hs := (hasSum_nat_add_iff' d).2 (exp_series_hasSum_exp' (𝕂 := 𝕜) A)
  have hg : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ n) ((1 / 2 : ℝ) ^ d * 2) :=
    hasSum_geometric_two.mul_left _
  have htail : ‖exp A - ∑ i ∈ Finset.range d, (i ! : 𝕜)⁻¹ • A ^ i‖ ≤ 1 := by
    refine (hs.norm_le_of_bounded hg fun n => ?_).trans ?_
    · rw [norm_smul, norm_inv, RCLike.norm_natCast, ← pow_add, add_comm d n, inv_mul_eq_div]
      exact hA _ (by omega)
    · have : (1 / 2 : ℝ) ^ d ≤ 1 / 2 := by
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hd
      linarith
  rw [← map_sub, ← sub_apply]
  calc _ ≤ ‖xs‖ * (‖exp A - ∑ i ∈ Finset.range d, (i ! : 𝕜)⁻¹ • A ^ i‖ * ‖x‖) :=
        (xs.le_opNorm _).trans (by gcongr; exact ContinuousLinearMap.le_opNorm _ _)
    _ ≤ ‖xs‖ * (1 * ‖x‖) := by gcongr
    _ = ‖x‖ * ‖xs‖ := by ring

/-- Let $`T \in \mathcal{B}(X)` satisfy (∗), let $`x \in X` and $`x^* \in X^*`, and let
$`\omega \in \mathbb{F}` with $`|\omega| = 1`. If
$`\sup_{t \ge 0}|\langle e^{t\omega T}x, x^*\rangle| < \infty`, then $`\langle T^k x, x^*\rangle = 0`
for every $`k \ge 1`. -/
@[blueprint "prop:markov-star"]
theorem prop_markov_star {T : X →L[𝕜] X} (hT : PowStar T) (x : X) (xs : StrongDual 𝕜 X) {ω : 𝕜}
    (hω : ‖ω‖ = 1)
    (hF : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖xs (exp (((t : 𝕜) * ω) • T) x)‖ ≤ C) :
    ∀ k : ℕ, 1 ≤ k → xs ((T ^ k) x) = 0 := by
  obtain ⟨C₀, hC₀⟩ := hF
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0 le_rfl)
  set B : ℝ := C₀ + ‖x‖ * ‖xs‖ with hB
  have hB0 : 0 ≤ B := add_nonneg hC₀0 (by positivity)
  intro k hk
  have hsum : ∀ (d : ℕ) (t : ℝ), xs ((∑ i ∈ Finset.range d, (i ! : 𝕜)⁻¹ • (((t : 𝕜) * ω) • T) ^ i) x)
      = ∑ i ∈ Finset.range d, ((i ! : 𝕜)⁻¹ * ((t : 𝕜) * ω) ^ i) * xs ((T ^ i) x) := by
    intro d t
    simp only [FunLike.coe_sum, Finset.sum_apply, map_sum, smul_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_assoc]
  by_cases hnil : ∃ n, T ^ n = 0
  · -- `T` nilpotent: `F` is a polynomial of degree less than `n` which is bounded on `[0, ∞)`, so
    -- its derivatives of order `k ≥ 1` at `0` vanish (Lemma 4.7 on `[0, L]`, `L → ∞`)
    obtain ⟨n, hn⟩ := hnil
    rcases lt_or_ge k n with hkn | hnk
    · have key : ∀ L : ℝ, 0 < L → ‖xs ((T ^ k) x)‖ ≤ (2 * (n : ℝ) ^ 2 / L) ^ k * C₀ := by
        intro L hL
        refine norm_le_of_taylor_bound (fun i => xs ((T ^ i) x)) hω hL (fun t ht => ?_) hkn
        rw [← apply_exp_smul_of_pow_eq_zero hn]
        exact hC₀ t ht.1
      have hlim : Tendsto (fun L : ℝ => (2 * (n : ℝ) ^ 2 / L) ^ k * C₀) atTop (𝓝 0) := by
        have h1 := ((tendsto_const_nhds (x := 2 * (n : ℝ) ^ 2)).div_atTop tendsto_id).pow k
        have h2 := h1.mul_const C₀
        rwa [zero_pow (by omega), zero_mul] at h2
      exact norm_le_zero_iff.1 (ge_of_tendsto hlim ((eventually_gt_atTop 0).mono key))
    · have h0 : T ^ k = 0 := by rw [← Nat.sub_add_cancel hnk, pow_add, hn, mul_zero]
      rw [h0, zero_apply, map_zero]
  push Not at hnil
  set C : ℝ := max 1 ‖T‖ with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  -- it suffices to show `|⟨T^k x, x*⟩| ≤ B ε` for every `ε ∈ (0, 1]`
  suffices hε : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ‖xs ((T ^ k) x)‖ ≤ B * ε by
    by_contra hne
    have hpos : 0 < ‖xs ((T ^ k) x)‖ := norm_pos_iff.2 hne
    have h1 := hε (min 1 (‖xs ((T ^ k) x)‖ / (B + 1))) (lt_min one_pos (by positivity))
      (min_le_left _ _)
    have h2 : B * min 1 (‖xs ((T ^ k) x)‖ / (B + 1)) < ‖xs ((T ^ k) x)‖ :=
      calc B * min 1 (‖xs ((T ^ k) x)‖ / (B + 1)) ≤ B * (‖xs ((T ^ k) x)‖ / (B + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hB0
        _ < ‖xs ((T ^ k) x)‖ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  intro ε hε hε1
  set η : ℝ := ε / (4 * Real.exp 1 * C) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  -- a level `d > k` with `d² ‖T^d‖^{1/d} < η²`
  obtain ⟨d, hd, hdk⟩ :=
    ((hT.frequently_lt (pow_pos hη0 2)).and_eventually (eventually_gt_atTop k)).exists
  have hd1 : 1 ≤ d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hTd : 0 < ‖T ^ d‖ := norm_pos_iff.2 (hnil d)
  -- `a_d = ‖T^d‖^{1/(2d)}`
  set b : ℝ := ‖T ^ d‖ ^ (1 / (d : ℝ)) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos hTd _
  set a : ℝ := Real.sqrt b with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hb0
  have ha2 : a ^ 2 = b := Real.sq_sqrt hb0.le
  have hTda : ‖T ^ d‖ = a ^ (2 * d) := by
    rw [pow_mul, ha2, hb, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)]
  have hda : d * a < η := by
    refine lt_of_pow_lt_pow_left₀ 2 hη0.le ?_
    rw [mul_pow, ha2]
    exact hd
  have ha1 : a ≤ 1 := by
    have : a ^ 2 ≤ 1 := by
      rw [ha2]
      have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hdR
      have h2 : b ≤ (d : ℝ) ^ 2 * b := le_mul_of_one_le_left hb0.le h1
      nlinarith [pow_le_one₀ hη0.le hη1 (n := 2)]
    nlinarith
  -- `‖T^m‖ ≤ (C a_d)^m` for `m ≥ d`
  have hpow : ∀ m, d ≤ m → ‖T ^ m‖ ≤ (C * a) ^ m := by
    intro m hm
    have hq : 1 ≤ m / d := (Nat.one_le_div_iff (by omega)).2 hm
    have hmd : m ≤ 2 * d * (m / d) := by
      have := Nat.div_add_mod m d
      have := Nat.mod_lt m (show d > 0 by omega)
      nlinarith
    have hdecomp : T ^ m = (T ^ d) ^ (m / d) * T ^ (m % d) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    calc ‖T ^ m‖ ≤ ‖(T ^ d) ^ (m / d)‖ * ‖T ^ (m % d)‖ := by rw [hdecomp]; exact norm_mul_le _ _
      _ ≤ (a ^ (2 * d)) ^ (m / d) * C ^ m := by
          refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
          · rw [← hTda]; exact opNorm_pow_le' _ _
          · exact (opNorm_pow_le' _ _).trans ((pow_le_pow_left₀ (norm_nonneg _)
              (le_max_right _ _) _).trans (pow_le_pow_right₀ hC1 (Nat.mod_le _ _)))
      _ ≤ a ^ m * C ^ m := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha0.le ha1 hmd) (by positivity)
      _ = (C * a) ^ m := by rw [mul_pow, mul_comm]
  -- the interval `[0, L_d]` with `L_d = d / (2 e C a_d)`
  set L : ℝ := d / (2 * Real.exp 1 * C * a) with hL
  have hL0 : 0 < L := by positivity
  have hpb : ∀ t ∈ Set.Icc (0 : ℝ) L,
      ‖∑ i ∈ Finset.range d, ((i ! : 𝕜)⁻¹ * ((t : 𝕜) * ω) ^ i) * xs ((T ^ i) x)‖ ≤ B := by
    intro t ht
    have hnorm : ‖(t : 𝕜) * ω‖ = t := by
      rw [norm_mul, hω, mul_one, RCLike.norm_ofReal, abs_of_nonneg ht.1]
    have hA : ∀ n, d ≤ n → ‖(((t : 𝕜) * ω) • T) ^ n‖ / n ! ≤ (1 / 2 : ℝ) ^ n := by
      intro n hn
      have hfac : (n : ℝ) ^ n ≤ n ! * Real.exp 1 ^ n := by
        have := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
        rw [div_le_iff₀ (by positivity), ← Real.exp_one_pow] at this
        linarith
      have htL : t * (C * a) ≤ d / (2 * Real.exp 1) := by
        calc t * (C * a) ≤ L * (C * a) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
          _ = d / (2 * Real.exp 1) := by rw [hL]; field_simp
      rw [smul_pow, norm_smul, norm_pow, hnorm, div_le_iff₀ (by positivity)]
      calc t ^ n * ‖T ^ n‖ ≤ t ^ n * (C * a) ^ n :=
            mul_le_mul_of_nonneg_left (hpow n hn) (pow_nonneg ht.1 _)
        _ = (t * (C * a)) ^ n := by ring
        _ ≤ ((n : ℝ) / (2 * Real.exp 1)) ^ n := by
            refine pow_le_pow_left₀ (mul_nonneg ht.1 (by positivity)) (htL.trans ?_) n
            gcongr
        _ = (1 / 2) ^ n * ((n : ℝ) ^ n / Real.exp 1 ^ n) := by
            rw [div_pow, mul_pow, div_pow, one_pow]; field_simp
        _ ≤ (1 / 2) ^ n * n ! := by
            gcongr
            rw [div_le_iff₀ (by positivity)]; exact hfac
    have h1 := norm_apply_exp_sub_taylor_le hd1 hA x xs
    rw [hsum] at h1
    have h2 := hC₀ t ht.1
    have := norm_sub_norm_le (∑ i ∈ Finset.range d,
      ((i ! : 𝕜)⁻¹ * ((t : 𝕜) * ω) ^ i) * xs ((T ^ i) x)) (xs (exp (((t : 𝕜) * ω) • T) x))
    rw [norm_sub_rev] at this
    linarith
  have hmk := norm_le_of_taylor_bound (fun i => xs ((T ^ i) x)) hω hL0 hpb hdk
  have hr : 2 * (d : ℝ) ^ 2 / L = 4 * Real.exp 1 * C * (d * a) := by
    rw [hL]; field_simp; ring
  have hr1 : 4 * Real.exp 1 * C * (d * a) ≤ ε := by
    have := mul_lt_mul_of_pos_left hda (show 0 < 4 * Real.exp 1 * C by positivity)
    rw [hη, mul_div_cancel₀ _ (by positivity)] at this
    exact this.le
  have hr0 : 0 ≤ 4 * Real.exp 1 * C * (d * a) := by positivity
  rw [hr] at hmk
  calc ‖xs ((T ^ k) x)‖ ≤ (4 * Real.exp 1 * C * (d * a)) ^ k * B := hmk
    _ ≤ (4 * Real.exp 1 * C * (d * a)) * B :=
        mul_le_mul_of_nonneg_right (pow_le_of_le_one hr0 (hr1.trans hε1) (by omega)) hB0
    _ ≤ ε * B := mul_le_mul_of_nonneg_right hr1 hB0
    _ = B * ε := mul_comm _ _

end PropMarkov

section ThmB

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

omit [CompleteSpace X] in
/-- A scalar multiple of a quasinilpotent operator is quasinilpotent. -/
@[blueprint]
theorem Quasinilpotent.smul {T : X →L[𝕜] X} (hT : Quasinilpotent T) (c : 𝕜) :
    Quasinilpotent (c • T) := by
  unfold Quasinilpotent at *
  have := hT.const_mul ‖c‖
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [smul_pow, norm_smul, norm_pow c n, Real.mul_rpow (by positivity) (norm_nonneg _), one_div,
    Real.pow_rpow_inv_natCast (norm_nonneg _) hn.ne']

/-- Entire functions along half-lines. Let $`X` be a Banach space over
$`\mathbb{F} = \mathbb{R}` or $`\mathbb{C}` with $`\dim X \ge 2`, and let $`T \in \mathcal{B}(X)`
satisfy $`\operatorname{Lat}(T) = \{\{0\}, X\}`. Assume that $`T \in \mathrm{SA}(X)`, or that
$`T` satisfies (∗). Then $`T` is quasinilpotent, and for all non-zero $`x \in X` and
$`x^* \in X^*` the entire function
$$`F_{x,x^*}(z) = \sum_{k \ge 0}\frac{\langle T^k x, x^*\rangle}{k!}z^k`
is unbounded on every closed half-line $`\{z_0 + t\omega : t \ge 0\}` in $`\mathbb{F}`, where
$`z_0, \omega \in \mathbb{F}` and $`|\omega| = 1`. For $`z \in \mathbb{F}` we have
$`F_{x,x^*}(z) = \langle e^{zT}x, x^*\rangle`, which is the form stated here. -/
@[blueprint "thm:B"]
theorem thmB (hdim : 2 ≤ Module.rank 𝕜 X) {T : X →L[𝕜] X} (hT : SA T ∨ PowStar T)
    (hL : Ltriv T) :
    Quasinilpotent T ∧ ∀ x : X, x ≠ 0 → ∀ xs : StrongDual 𝕜 X, xs ≠ 0 → ∀ z₀ ω : 𝕜, ‖ω‖ = 1 →
      ¬∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖xs (exp ((z₀ + (t : 𝕜) * ω) • T) x)‖ ≤ C := by
  refine ⟨hT.elim SA.quasinilpotent PowStar.quasinilpotent, ?_⟩
  rintro x hx xs hxs z₀ ω hω ⟨C, hC⟩
  let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 _
  -- `x' = e^{z₀T}x ≠ 0`
  set x' := exp (z₀ • T) x with hx'
  have hx'0 : x' ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := isUnit_exp (z₀ • T)
    apply hx
    have h1 : ((↑u⁻¹ : X →L[𝕜] X) * (u : X →L[𝕜] X)) x = x := by rw [Units.inv_mul]; rfl
    rw [← h1]
    show (↑u⁻¹ : X →L[𝕜] X) ((u : X →L[𝕜] X) x) = 0
    rw [hu, ← hx', h0, map_zero]
  have hsplit : ∀ t : ℝ, exp ((z₀ + (t : 𝕜) * ω) • T) x = exp (((t : 𝕜) * ω) • T) x' := by
    intro t
    have hc : Commute (((t : 𝕜) * ω) • T) (z₀ • T) :=
      ((Commute.refl T).smul_left _).smul_right _
    rw [add_comm, add_smul, exp_add_of_commute hc]
    rfl
  -- Proposition 4.8, respectively Proposition 4.9
  have hF : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖xs (exp (((t : 𝕜) * ω) • T) x')‖ ≤ C :=
    ⟨C, fun t ht => by rw [← hsplit]; exact hC t ht⟩
  have hk := hT.elim (fun h => prop_markov h x' xs hω hF) (fun h => prop_markov_star h x' xs hω hF)
  -- `Z`: the closed linear span of `{T^k x' : k ≥ 1}`
  set S : Set X := Set.range fun k : ℕ => (T ^ (k + 1)) x' with hS
  set Z := (Submodule.span 𝕜 S).topologicalClosure with hZdef
  have hZker : Z ≤ LinearMap.ker (xs : X →ₗ[𝕜] 𝕜) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) xs.isClosed_ker
    rintro _ ⟨k, rfl⟩
    exact hk (k + 1) (by omega)
  have hZLat : Z ∈ Lat T := by
    refine ⟨Submodule.isClosed_topologicalClosure _, ?_⟩
    have hle : Z ≤ Z.comap (T : X →ₗ[𝕜] X) := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨k, rfl⟩
        have e : T ((T ^ (k + 1)) x') = (T ^ (k + 1 + 1)) x' := by
          rw [pow_succ' T (k + 1)]; rfl
        show T ((T ^ (k + 1)) x') ∈ Z
        rw [e]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k + 1, rfl⟩)
      · exact (Submodule.isClosed_topologicalClosure _).preimage T.continuous
    rintro _ ⟨y, hy, rfl⟩
    exact hle hy
  rw [Ltriv] at hL
  have htriv : ∀ W : Submodule 𝕜 X, W ∈ Lat T → W = ⊥ ∨ W = ⊤ := fun W hW => by
    have := hL ▸ hW
    simpa using this
  have hZbot : Z = ⊥ := by
    rcases htriv Z hZLat with h | h
    · exact h
    · exfalso
      apply hxs
      ext y
      have : y ∈ LinearMap.ker (xs : X →ₗ[𝕜] 𝕜) := hZker (h ▸ Submodule.mem_top)
      simpa using this
  have hTx' : T x' = 0 := by
    have : T x' ∈ Z :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp⟩)
    rw [hZbot] at this
    simpa using this
  -- `ker T` is a non-zero invariant subspace, so `T = 0`
  have hkerLat : LinearMap.ker (T : X →ₗ[𝕜] X) ∈ Lat T := by
    refine ⟨T.isClosed_ker, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy' : T y = 0 := hy
    show T (T y) = 0
    rw [hy', map_zero]
  have hker : LinearMap.ker (T : X →ₗ[𝕜] X) = ⊤ := by
    rcases htriv _ hkerLat with h | h
    · exfalso
      apply hx'0
      have : x' ∈ LinearMap.ker (T : X →ₗ[𝕜] X) := hTx'
      rw [h] at this
      simpa using this
    · exact h
  -- `Lat(0)` is not trivial when `dim X ≥ 2`
  have hspanLat : Submodule.span 𝕜 {x'} ∈ Lat T := by
    refine ⟨Submodule.isClosed_of_finiteDimensional _, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    have hy : y ∈ LinearMap.ker (T : X →ₗ[𝕜] X) := hker ▸ Submodule.mem_top
    have hy' : T y = 0 := hy
    rw [hy']
    exact Submodule.zero_mem _
  rcases htriv _ hspanLat with h | h
  · exact hx'0 (Submodule.span_singleton_eq_bot.mp h)
  · have h1 : Module.rank 𝕜 (Submodule.span 𝕜 ({x'} : Set X)) ≤ 1 :=
      (rank_span_le _).trans (by simp)
    rw [h, rank_top] at h1
    have h2 : (2 : Cardinal) ≤ 1 := hdim.trans h1
    exact absurd h2 (by norm_num)

end ThmB

section CorB1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  [IsScalarTower ℝ ℂ X] [CompleteSpace X]

omit [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] in
/-- The equivalent formulation in Corollary B1: for $`\lambda \in \mathbb{C} \setminus \mathbb{R}`,
$`|\lambda| \ge 1`, $`w \ne 0` and $`S = \lambda(I + wT)`,
$`\sup_n \operatorname{Re}\langle S^n x, x^*\rangle = +\infty` for all non-zero $`x`, $`x^*`. -/
@[blueprint]
theorem corB1_condIII (hdim : 2 ≤ Module.rank ℂ X) {T : X →L[ℂ] X} (hT : SA T ∨ PowStar T)
    (hL : Ltriv T) {lam : ℂ} (hlam : lam.im ≠ 0) (hlam1 : 1 ≤ ‖lam‖) {w : ℂ} (hw : w ≠ 0) :
    CondIII (lam • (1 + w • T)) := by
  rw [condIII_iff]
  intro x hx xs hxs
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := hcon
  -- `λ = ρ e^{iθ}` with `θ ∉ πℤ`
  set θ := Complex.arg lam with hθdef
  have hlamθ : lam = (‖lam‖ : ℂ) * Complex.exp (θ * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I lam).symm
  have hθ : ∀ k : ℤ, θ ≠ k * Real.pi := by
    intro k hk
    apply hlam
    rw [hlamθ, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, hk, Real.sin_int_mul_pi,
      mul_zero]
  have hb : ∀ n : ℕ,
      (Complex.exp (Complex.I * n * θ) * xs (((1 + w • T) ^ n) x)).re ≤ max C 0 := by
    intro n
    have h1 := hC n
    have e : xs (((lam • (1 + w • T)) ^ n) x) = ((‖lam‖ ^ n : ℝ) : ℂ)
        * (Complex.exp (Complex.I * n * θ) * xs (((1 + w • T) ^ n) x)) := by
      rw [smul_pow, smul_apply, map_smul, smul_eq_mul, ← mul_assoc]
      congr 1
      conv_lhs => rw [hlamθ]
      rw [mul_pow, ← Complex.exp_natCast_mul, Complex.ofReal_pow]
      congr 2
      ring
    rw [e] at h1
    have h1' : ‖lam‖ ^ n * (Complex.exp (Complex.I * n * θ) * xs (((1 + w • T) ^ n) x)).re
        ≤ C := by
      rw [← Complex.re_ofReal_mul]; exact h1
    have hρn : 1 ≤ ‖lam‖ ^ n := one_le_pow₀ hlam1
    set r := (Complex.exp (Complex.I * n * θ) * xs (((1 + w • T) ^ n) x)).re
    by_cases hr : r ≤ 0
    · exact hr.trans (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  -- Lemma 4.1(a) with `Q = wT`, then Theorem B on the half-line `{t w/|w| : t ≥ 0}`
  obtain ⟨C', hC'⟩ := poisson_a ((thmB hdim hT hL).1.smul w) x xs hθ ⟨max C 0, hb⟩
  refine (thmB hdim hT hL).2 x hx xs hxs 0 (w / ‖w‖) ?_ ⟨C', fun t ht => ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hw)]
  · have := hC' (t / ‖w‖) (div_nonneg ht (norm_nonneg _))
    have e : (0 + (t : ℂ) * (w / ‖w‖)) • T = ((t / ‖w‖ : ℝ) : ℂ) • (w • T) := by
      rw [zero_add, smul_smul]
      congr 1
      push_cast
      ring
    rw [← e] at this
    exact this

/-- Corollary B1, first assertion: $`S = \lambda(I + wT)` has no non-trivial closed invariant
convex set, by Lemma 2.1(iii). -/
@[blueprint]
theorem corB1 (hdim : 2 ≤ Module.rank ℂ X) {T : X →L[ℂ] X} (hT : SA T ∨ PowStar T)
    (hL : Ltriv T) {lam : ℂ} (hlam : lam.im ≠ 0) (hlam1 : 1 ≤ ‖lam‖) {w : ℂ} (hw : w ≠ 0) :
    Ctriv (lam • (1 + w • T)) :=
  convex_basic_iii_i _ (corB1_condIII hdim hT hL hlam hlam1 hw)

/-- Corollary B1, last sentence: if $`X` is reflexive, the same holds for $`S^*`, by
Lemma 2.2(c). -/
@[blueprint]
theorem corB1_adj (hdim : 2 ≤ Module.rank ℂ X) {T : X →L[ℂ] X} (hT : SA T ∨ PowStar T)
    (hL : Ltriv T) {lam : ℂ} (hlam : lam.im ≠ 0) (hlam1 : 1 ≤ ‖lam‖) {w : ℂ} (hw : w ≠ 0)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    Ctriv (adj (lam • (1 + w • T))) :=
  necessary_c _ (corB1 hdim hT hL hlam hlam1 hw) hrefl

/-- Complex scalars. Let $`X` and $`T` be as in Theorem B, with $`X` complex. Let
$`\lambda \in \mathbb{C} \setminus \mathbb{R}` with $`|\lambda| \ge 1`, and let
$`w \in \mathbb{C} \setminus \{0\}`. Then $`S = \lambda(I + wT)` has no non-trivial closed
invariant convex set; equivalently, $`\sup_n \operatorname{Re}\langle S^n x, x^*\rangle = +\infty`
for all non-zero $`x \in X` and $`x^* \in X^*`. If $`X` is reflexive, for instance a Hilbert space,
the same holds for $`S^*`. -/
@[blueprint "cor:B1"]
theorem corollaryB1 (hdim : 2 ≤ Module.rank ℂ X) {T : X →L[ℂ] X} (hT : SA T ∨ PowStar T)
    (hL : Ltriv T) {lam : ℂ} (hlam : lam.im ≠ 0) (hlam1 : 1 ≤ ‖lam‖) {w : ℂ} (hw : w ≠ 0) :
    Ctriv (lam • (1 + w • T)) ∧ CondIII (lam • (1 + w • T)) ∧
      (Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X) →
        Ctriv (adj (lam • (1 + w • T)))) :=
  ⟨corB1 hdim hT hL hlam hlam1 hw, corB1_condIII hdim hT hL hlam hlam1 hw,
    corB1_adj hdim hT hL hlam hlam1 hw⟩

end CorB1

section CorB1Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
  [IsScalarTower ℝ ℂ H] [CompleteSpace H]

/-- Corollary B1, last sentence, for the Hilbert space adjoint $`S^*` of an operator on a complex
Hilbert space. -/
@[blueprint]
theorem corB1_adjoint (hdim : 2 ≤ Module.rank ℂ H) {T : H →L[ℂ] H} (hT : SA T ∨ PowStar T)
    (hL : Ltriv T) {lam : ℂ} (hlam : lam.im ≠ 0) (hlam1 : 1 ≤ ‖lam‖) {w : ℂ} (hw : w ≠ 0) :
    Ctriv (ContinuousLinearMap.adjoint (lam • (1 + w • T))) :=
  necessary_c_hilbert _ (corB1 hdim hT hL hlam hlam1 hw)

end CorB1Hilbert

section CorB2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Corollary B2 in the form (iii) of Lemma 2.1. -/
@[blueprint]
theorem corB2_condIII (hdim : 2 ≤ Module.rank ℝ X) {T : X →L[ℝ] X} (hT : SA T ∨ PowStar T)
    (hL : Ltriv T) {ρ : ℝ} (hρ : 1 ≤ ρ) {w : ℝ} (hw : w ≠ 0) :
    CondIII ((-ρ) • (1 + w • T)) := by
  rw [condIII_iff]
  intro x hx xs hxs
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := hcon
  have hb : ∀ n : ℕ, (-1) ^ n * xs (((1 + w • T) ^ n) x) ≤ max C 0 := by
    intro n
    have h1 := hC n
    have e : xs ((((-ρ) • (1 + w • T)) ^ n) x)
        = ρ ^ n * ((-1) ^ n * xs (((1 + w • T) ^ n) x)) := by
      rw [smul_pow, smul_apply, map_smul, smul_eq_mul, neg_pow]
      ring
    rw [e] at h1
    have h1' : ρ ^ n * ((-1) ^ n * xs (((1 + w • T) ^ n) x)) ≤ C := h1
    have hρn : 1 ≤ ρ ^ n := one_le_pow₀ hρ
    set r := (-1) ^ n * xs (((1 + w • T) ^ n) x)
    by_cases hr : r ≤ 0
    · exact hr.trans (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  -- Lemma 4.1(b) with `Q = wT`, then Theorem B on the half-line `{t w/|w| : t ≥ 0}` of `ℝ`
  obtain ⟨C', hC'⟩ := poisson_b ((thmB hdim hT hL).1.smul w) x xs ⟨max C 0, hb⟩
  refine (thmB hdim hT hL).2 x hx xs hxs 0 (w / |w|) ?_ ⟨C', fun t ht => ?_⟩
  · rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, div_self (abs_ne_zero.mpr hw)]
  · have := hC' (t / |w|) (div_nonneg ht (abs_nonneg _))
    have e : (0 + (t : ℝ) * (w / |w|)) • T = (t / |w|) • (w • T) := by
      rw [zero_add, smul_smul]
      congr 1
      ring
    rw [← e, ← Real.norm_eq_abs] at this
    exact this

/-- Real scalars. Let $`X` and $`T` be as in Theorem B, with $`X` real. For every $`\rho \ge 1`
and every $`w \in \mathbb{R} \setminus \{0\}`, the operator $`-\rho(I + wT)` has no non-trivial
closed invariant convex set. -/
@[blueprint "cor:B2"]
theorem corB2 (hdim : 2 ≤ Module.rank ℝ X) {T : X →L[ℝ] X} (hT : SA T ∨ PowStar T)
    (hL : Ltriv T) {ρ : ℝ} (hρ : 1 ≤ ρ) {w : ℝ} (hw : w ≠ 0) :
    Ctriv ((-ρ) • (1 + w • T)) :=
  convex_basic_iii_i _ (corB2_condIII hdim hT hL hρ hw)

end CorB2

/-! ### Theorem 4.10: orbit hulls on the unit circle -/

section OrbitHull

open Set
open scoped Pointwise

variable {𝕜 : Type*} [RCLike 𝕜]

/-- $`D_\lambda`, the closed convex hull of $`\{\lambda^n : n \ge 0\}` in the scalar field. -/
@[blueprint]
noncomputable def powHull (lam : 𝕜) : Set 𝕜 := closedConvexHull ℝ (range fun n : ℕ => lam ^ n)

lemma isCompact_powHull {lam : 𝕜} (hlam : ‖lam‖ ≤ 1) : IsCompact (powHull lam) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closedConvexHull
    ((Metric.isBounded_closedBall (x := (0 : 𝕜)) (r := 1)).subset ?_)
  refine closedConvexHull_min ?_ (convex_closedBall _ _) Metric.isClosed_closedBall
  rintro _ ⟨n, rfl⟩
  simpa using pow_le_one₀ (norm_nonneg _) hlam

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- $`Y_x`, the closed linear span of $`\{T^k x : k \ge 1\}`. -/
@[blueprint]
def orbitTail (T : X →L[𝕜] X) (x : X) : Submodule 𝕜 X :=
  (Submodule.span 𝕜 (range fun k : ℕ => (T ^ (k + 1)) x)).topologicalClosure

lemma isClosed_orbitTail (T : X →L[𝕜] X) (x : X) : IsClosed (orbitTail T x : Set X) :=
  Submodule.isClosed_topologicalClosure _

lemma apply_self_mem_orbitTail (T : X →L[𝕜] X) (x : X) : T x ∈ orbitTail T x :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp⟩)

lemma apply_mem_orbitTail {T : X →L[𝕜] X} {x y : X} (hy : y ∈ orbitTail T x) :
    T y ∈ orbitTail T x := by
  have hle : orbitTail T x ≤ (orbitTail T x).comap (T : X →ₗ[𝕜] X) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨k, rfl⟩
      have e : T ((T ^ (k + 1)) x) = (T ^ (k + 1 + 1)) x := by
        rw [pow_succ' T (k + 1)]; rfl
      show T ((T ^ (k + 1)) x) ∈ orbitTail T x
      rw [e]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k + 1, rfl⟩)
    · exact (isClosed_orbitTail T x).preimage T.continuous
  exact hle hy

/-- The binomial formula, in the form used in the proof of Theorem 4.10:
$`(I + wT)^n x - x \in Y_x`. -/
lemma pow_one_add_smul_apply_sub_mem (T : X →L[𝕜] X) (x : X) (w : 𝕜) (n : ℕ) :
    ((1 + w • T) ^ n) x - x ∈ orbitTail T x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ((1 + w • T) ^ (n + 1)) x - x =
        (((1 + w • T) ^ n) x - x) + w • T x + w • T (((1 + w • T) ^ n) x - x) := by
      rw [pow_succ']
      show (1 + w • T) (((1 + w • T) ^ n) x) - x = _
      simp only [add_apply, one_apply_eq_self, smul_apply, map_sub, smul_sub]
      abel
    rw [e]
    exact add_mem (add_mem ih (Submodule.smul_mem _ _ (apply_self_mem_orbitTail T x)))
      (Submodule.smul_mem _ _ (apply_mem_orbitTail ih))

/-- $`S^n x - \lambda^n x \in Y_x` for $`S = \lambda(I + wT)`. -/
lemma smul_pow_apply_sub_mem (T : X →L[𝕜] X) (x : X) (lam w : 𝕜) (n : ℕ) :
    ((lam • (1 + w • T)) ^ n) x - lam ^ n • x ∈ orbitTail T x := by
  rw [smul_pow, smul_apply, ← smul_sub]
  exact Submodule.smul_mem _ _ (pow_one_add_smul_apply_sub_mem T x w n)

variable [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

/-- The proof of Theorem 4.10 once the analytic input is known: if every $`x^*` with
$`\sup_n \operatorname{Re}\langle S^n x, x^*\rangle < \infty` vanishes at $`T^k x` for $`k \ge 1`,
then the closed convex hull of the orbit of $`x` under $`S = \lambda(I + wT)` is
$`D_\lambda x + Y_x` (Hahn--Banach separation). -/
@[blueprint]
theorem closedConvexHull_orbit_eq (T : X →L[𝕜] X) (w lam : 𝕜) (hlam : ‖lam‖ ≤ 1) (x : X)
    (hv : ∀ f : StrongDual 𝕜 X,
      (∃ M : ℝ, ∀ n : ℕ, RCLike.re (f (((lam • (1 + w • T)) ^ n) x)) ≤ M) →
        ∀ k : ℕ, 1 ≤ k → f ((T ^ k) x) = 0) :
    closedConvexHull ℝ (orbit (lam • (1 + w • T)) x) =
      (fun c : 𝕜 => c • x) '' powHull lam + (orbitTail T x : Set X) := by
  apply subset_antisymm
  · refine closedConvexHull_min ?_ ?_ ?_
    · rintro _ ⟨n, rfl⟩
      exact ⟨lam ^ n • x, ⟨lam ^ n, subset_closedConvexHull ⟨n, rfl⟩, rfl⟩, _,
        smul_pow_apply_sub_mem T x lam w n, add_sub_cancel _ _⟩
    · exact (convex_closedConvexHull.linear_image
        ((LinearMap.toSpanSingleton 𝕜 X x).restrictScalars ℝ)).add
        ((orbitTail T x).restrictScalars ℝ).convex
    · exact (isClosed_orbitTail T x).add_left_of_isCompact
        ((isCompact_powHull hlam).image (continuous_id.smul continuous_const))
  · rintro _ ⟨_, ⟨c, hc, rfl⟩, y, hy, rfl⟩
    by_contra hv'
    obtain ⟨f, u, hfu, huv⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
      convex_closedConvexHull isClosed_closedConvexHull hv'
    have hk := hv f ⟨u, fun n => (hfu _ (subset_closedConvexHull ⟨n, rfl⟩)).le⟩
    have hY : ∀ z ∈ orbitTail T x, f z = 0 := by
      have hker : orbitTail T x ≤ LinearMap.ker (f : X →ₗ[𝕜] 𝕜) := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) f.isClosed_ker
        rintro _ ⟨k, rfl⟩
        exact hk (k + 1) (by omega)
      exact fun z hz => hker hz
    have hn : ∀ n : ℕ, RCLike.re (lam ^ n * f x) < u := by
      intro n
      have h1 := hfu _ (subset_closedConvexHull ⟨n, rfl⟩)
      have h2 := hY _ (smul_pow_apply_sub_mem T x lam w n)
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
      rwa [h2] at h1
    have hlin : IsLinearMap ℝ fun c' : 𝕜 => RCLike.re (c' * f x) :=
      ⟨fun a b => by simp [add_mul], fun t a => by simp [RCLike.smul_re]⟩
    have hsub : powHull lam ⊆ {c' : 𝕜 | RCLike.re (c' * f x) ≤ u} :=
      closedConvexHull_min (by rintro _ ⟨n, rfl⟩; exact (hn n).le) (convex_halfSpace_le hlin u)
        (isClosed_le (RCLike.continuous_re.comp (continuous_id.mul continuous_const))
          continuous_const)
    have hc' : RCLike.re (c * f x) ≤ u := hsub hc
    have e : RCLike.re (f (c • x + y)) = RCLike.re (c * f x) := by
      rw [map_add, map_smul, hY y hy, add_zero, smul_eq_mul]
    linarith

end OrbitHull

section OrbitHullComplex

open Set
open scoped Pointwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The analytic step of Theorem 4.10, complex case: for $`|\lambda| = 1`,
$`\lambda \notin \mathbb{R}`, if $`\sup_n \operatorname{Re}\langle S^n x, x^*\rangle < \infty`,
then $`\langle T^k x, x^*\rangle = 0` for $`k \ge 1` (Lemma 4.1(a) with $`Q = wT`, then
Proposition 4.8 or 4.9 with $`\omega = w/|w|`). -/
@[blueprint]
theorem vanish_of_bddAbove_complex {T : X →L[ℂ] X} (hT : SA T ∨ PowStar T) {w : ℂ} (hw : w ≠ 0)
    {lam : ℂ} (hlam : lam.im ≠ 0) (hlam1 : ‖lam‖ = 1) (x : X) (xs : StrongDual ℂ X)
    (hM : ∃ M : ℝ, ∀ n : ℕ, RCLike.re (xs (((lam • (1 + w • T)) ^ n) x)) ≤ M) :
    ∀ k : ℕ, 1 ≤ k → xs ((T ^ k) x) = 0 := by
  obtain ⟨C, hC⟩ := hM
  set θ := Complex.arg lam with hθdef
  have hlamθ : lam = Complex.exp (θ * Complex.I) := by
    have := (Complex.norm_mul_exp_arg_mul_I lam).symm
    rwa [hlam1, Complex.ofReal_one, one_mul] at this
  have hθ : ∀ k : ℤ, θ ≠ k * Real.pi := by
    intro k hk
    apply hlam
    rw [hlamθ, Complex.exp_ofReal_mul_I_im, hk, Real.sin_int_mul_pi]
  have hb : ∀ n : ℕ, (Complex.exp (Complex.I * n * θ) * xs (((1 + w • T) ^ n) x)).re ≤ C := by
    intro n
    have e : xs (((lam • (1 + w • T)) ^ n) x) =
        Complex.exp (Complex.I * n * θ) * xs (((1 + w • T) ^ n) x) := by
      rw [smul_pow, smul_apply, map_smul, smul_eq_mul]
      congr 1
      conv_lhs => rw [hlamθ]
      rw [← Complex.exp_natCast_mul]
      congr 1
      ring
    have := hC n
    rwa [e] at this
  have hQ : Quasinilpotent (w • T) :=
    (hT.elim SA.quasinilpotent PowStar.quasinilpotent).smul w
  obtain ⟨C', hC'⟩ := poisson_a hQ x xs hθ ⟨C, hb⟩
  have hω : ‖w / (‖w‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hw)]
  have hF : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖xs (exp (((t : ℂ) * (w / ‖w‖)) • T) x)‖ ≤ C := by
    refine ⟨C', fun t ht => ?_⟩
    have := hC' (t / ‖w‖) (div_nonneg ht (norm_nonneg _))
    have e : ((t : ℂ) * (w / ‖w‖)) • T = ((t / ‖w‖ : ℝ) : ℂ) • (w • T) := by
      rw [smul_smul]
      congr 1
      push_cast
      ring
    rwa [e]
  exact hT.elim (fun h => prop_markov h x xs hω hF) (fun h => prop_markov_star h x xs hω hF)

variable [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]

/-- Theorem 4.10, complex case, first assertion: the closed convex hull of the orbit of $`x` under
$`S = \lambda(I + wT)` is $`D_\lambda x + Y_x`. -/
@[blueprint]
theorem orbit_hull_complex {T : X →L[ℂ] X} (hT : SA T ∨ PowStar T) {w : ℂ} (hw : w ≠ 0)
    {lam : ℂ} (hlam : lam.im ≠ 0) (hlam1 : ‖lam‖ = 1) (x : X) :
    closedConvexHull ℝ (orbit (lam • (1 + w • T)) x) =
      (fun c : ℂ => c • x) '' powHull lam + (orbitTail T x : Set X) :=
  closedConvexHull_orbit_eq T w lam hlam1.le x fun f hf =>
    vanish_of_bddAbove_complex hT hw hlam hlam1 x f hf

end OrbitHullComplex

section OrbitHullReal

open Set
open scoped Pointwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The analytic step of Theorem 4.10, real case: if
$`\sup_n \langle (-(I + wT))^n x, x^*\rangle < \infty`, then $`\langle T^k x, x^*\rangle = 0` for
$`k \ge 1` (Lemma 4.1(b) with $`Q = wT`, then Proposition 4.8 or 4.9 with $`\omega = w/|w|`). -/
@[blueprint]
theorem vanish_of_bddAbove_real {T : X →L[ℝ] X} (hT : SA T ∨ PowStar T) {w : ℝ} (hw : w ≠ 0)
    (x : X) (xs : StrongDual ℝ X)
    (hM : ∃ M : ℝ, ∀ n : ℕ, RCLike.re (xs ((((-1 : ℝ) • (1 + w • T)) ^ n) x)) ≤ M) :
    ∀ k : ℕ, 1 ≤ k → xs ((T ^ k) x) = 0 := by
  obtain ⟨C, hC⟩ := hM
  have hb : ∀ n : ℕ, (-1) ^ n * xs (((1 + w • T) ^ n) x) ≤ C := by
    intro n
    have := hC n
    rwa [smul_pow, smul_apply, map_smul, smul_eq_mul, RCLike.re_to_real]
      at this
  have hQ : Quasinilpotent (w • T) :=
    (hT.elim SA.quasinilpotent PowStar.quasinilpotent).smul w
  obtain ⟨C', hC'⟩ := poisson_b hQ x xs ⟨C, hb⟩
  have hω : ‖w / |w|‖ = 1 := by
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, div_self (abs_ne_zero.mpr hw)]
  have hF : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖xs (exp (((t : ℝ) * (w / |w|)) • T) x)‖ ≤ C := by
    refine ⟨C', fun t ht => ?_⟩
    have := hC' (t / |w|) (div_nonneg ht (abs_nonneg _))
    have e : ((t : ℝ) * (w / |w|)) • T = (t / |w|) • (w • T) := by
      rw [smul_smul]
      congr 1
      ring
    rw [e, Real.norm_eq_abs]
    exact this
  exact hT.elim (fun h => prop_markov h x xs hω hF) (fun h => prop_markov_star h x xs hω hF)

/-- Theorem 4.10, real case, first assertion: the closed convex hull of the orbit of $`x` under
$`S = -(I + wT)` is $`D_{-1} x + Y_x`. -/
@[blueprint]
theorem orbit_hull_real {T : X →L[ℝ] X} (hT : SA T ∨ PowStar T) {w : ℝ} (hw : w ≠ 0) (x : X) :
    closedConvexHull ℝ (orbit ((-1 : ℝ) • (1 + w • T)) x) =
      (fun c : ℝ => c • x) '' powHull (-1 : ℝ) + (orbitTail T x : Set X) :=
  closedConvexHull_orbit_eq T w (-1) (by simp) x fun f hf =>
    vanish_of_bddAbove_real hT hw x f hf

end OrbitHullReal

section OrbitHullNorm

open Set
open scoped Pointwise

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

lemma norm_lmul_le (B : X →L[𝕜] X) : ‖lmul 𝕜 (X →L[𝕜] X) B‖ ≤ ‖B‖ :=
  ContinuousLinearMap.opNorm_mul_apply_le 𝕜 _ B

/-- If $`T \in \mathrm{SA}(X)` with the nilpotent operators $`N_j`, then
$`L_T \in \mathrm{SA}(\mathcal{B}(X))` with the nilpotent operators $`L_{N_j}`, because
$`L_T^d = L_{T^d}` and $`\|L_B\| \le \|B\|`. -/
@[blueprint]
theorem SA.lmul {T : X →L[𝕜] X} (hT : SA T) : SA (ConvexISP.lmul 𝕜 (X →L[𝕜] X) T) := by
  obtain ⟨N, d, M, ℓ, h⟩ := hT
  refine ⟨fun j => ConvexISP.lmul 𝕜 _ (N j), d, M, ℓ,
    ⟨h.one_le_d, fun j => ?_, fun j => ?_, h.ℓ_pos, fun j => ?_, h.tendsto⟩⟩
  · rw [← map_pow, h.nilp j, map_zero]
  · exact (max_le_max (norm_lmul_le T) (norm_lmul_le (N j))).trans (h.le_M j)
  · rw [← map_sub]
    have hℓ := h.ℓ_pos j
    exact (mul_le_mul_of_nonneg_left (norm_lmul_le _) (by positivity)).trans (h.approx j)

/-- If $`T` satisfies (∗), so does $`L_T`, because $`\|L_T^d\| \le \|T^d\|`. -/
@[blueprint]
theorem PowStar.lmul {T : X →L[𝕜] X} (hT : PowStar T) :
    PowStar (ConvexISP.lmul 𝕜 (X →L[𝕜] X) T) := by
  unfold PowStar at *
  refine le_antisymm (hT ▸ liminf_le_liminf (Eventually.of_forall fun d => ?_)) bot_le
  rw [← map_pow]
  gcongr
  exact norm_lmul_le _

/-- If $`\dim X \ge 2` and $`\operatorname{Lat}(T)` is trivial, then $`Y_x = X` for every
$`x \ne 0`: $`Y_x` is a closed invariant subspace, and $`Y_x = \{0\}` would give $`Tx = 0`, so that
$`\ker T` and then $`\mathbb{F}x` would be non-trivial invariant subspaces. -/
@[blueprint]
theorem orbitTail_eq_top (hdim : 2 ≤ Module.rank 𝕜 X) {T : X →L[𝕜] X} (hL : Ltriv T) {x : X}
    (hx : x ≠ 0) : orbitTail T x = ⊤ := by
  rw [Ltriv] at hL
  have htriv : ∀ W : Submodule 𝕜 X, W ∈ Lat T → W = ⊥ ∨ W = ⊤ := fun W hW => by
    have := hL ▸ hW
    simpa using this
  have hY : orbitTail T x ∈ Lat T :=
    ⟨isClosed_orbitTail T x, by rintro _ ⟨y, hy, rfl⟩; exact apply_mem_orbitTail hy⟩
  refine (htriv _ hY).resolve_left fun hbot => ?_
  have hTx : T x = 0 := by
    have := apply_self_mem_orbitTail T x
    rw [hbot] at this
    simpa using this
  have hkerLat : LinearMap.ker (T : X →ₗ[𝕜] X) ∈ Lat T := by
    refine ⟨T.isClosed_ker, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy' : T y = 0 := hy
    show T (T y) = 0
    rw [hy', map_zero]
  have hker : LinearMap.ker (T : X →ₗ[𝕜] X) = ⊤ := by
    rcases htriv _ hkerLat with h | h
    · exfalso
      apply hx
      have : x ∈ LinearMap.ker (T : X →ₗ[𝕜] X) := hTx
      rw [h] at this
      simpa using this
    · exact h
  have hspanLat : Submodule.span 𝕜 {x} ∈ Lat T := by
    refine ⟨Submodule.isClosed_of_finiteDimensional _, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    have hy : y ∈ LinearMap.ker (T : X →ₗ[𝕜] X) := hker ▸ Submodule.mem_top
    have hy' : T y = 0 := hy
    rw [hy']
    exact Submodule.zero_mem _
  rcases htriv _ hspanLat with h | h
  · exact hx (Submodule.span_singleton_eq_bot.mp h)
  · have h1 : Module.rank 𝕜 (Submodule.span 𝕜 ({x} : Set X)) ≤ 1 :=
      (rank_span_le _).trans (by simp)
    rw [h, rank_top] at h1
    have h2 : (2 : Cardinal) ≤ 1 := hdim.trans h1
    exact absurd h2 (by norm_num)

lemma image_powHull_add_univ (lam : 𝕜) (x : X) :
    (fun c : 𝕜 => c • x) '' powHull lam + (univ : Set X) = univ :=
  eq_univ_of_forall fun v =>
    ⟨x, ⟨1, subset_closedConvexHull ⟨0, pow_zero _⟩, one_smul _ _⟩, v - x, trivial,
      add_sub_cancel _ _⟩

end OrbitHullNorm

section OrbitHullNormComplex

open Set
open scoped Pointwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  [IsScalarTower ℝ ℂ X] [CompleteSpace X]

/-- Theorem 4.10, complex case, second assertion: in the operator norm,
$`\overline{\operatorname{conv}}\{S^n\} = D_\lambda I + \overline{\operatorname{span}}\{T^k : k \ge 1\}`.
Proof: the first assertion for $`L_T` on $`\mathcal{B}(X)` and the vector $`I`. -/
@[blueprint]
theorem orbit_hull_norm_complex {T : X →L[ℂ] X} (hT : SA T ∨ PowStar T) {w : ℂ} (hw : w ≠ 0)
    {lam : ℂ} (hlam : lam.im ≠ 0) (hlam1 : ‖lam‖ = 1) :
    closedConvexHull ℝ (range fun n : ℕ => (lam • (1 + w • T)) ^ n) =
      (fun c : ℂ => c • (1 : X →L[ℂ] X)) '' powHull lam +
        ((Submodule.span ℂ (range fun k : ℕ => T ^ (k + 1))).topologicalClosure :
          Set (X →L[ℂ] X)) := by
  have hL : SA (lmul ℂ (X →L[ℂ] X) T) ∨ PowStar (lmul ℂ (X →L[ℂ] X) T) :=
    hT.imp SA.lmul PowStar.lmul
  have h := orbit_hull_complex hL hw hlam hlam1 (1 : X →L[ℂ] X)
  have e1 : lam • (1 + w • lmul ℂ (X →L[ℂ] X) T) = lmul ℂ (X →L[ℂ] X) (lam • (1 + w • T)) := by
    simp only [map_smul, map_add, map_one]
  have e2 : orbitTail (lmul ℂ (X →L[ℂ] X) T) 1 =
      (Submodule.span ℂ (range fun k : ℕ => T ^ (k + 1))).topologicalClosure := by
    simp only [orbitTail, ← map_pow, lmul_apply, mul_one]
  rw [e1, orbit_lmul_one, e2] at h
  exact h

/-- Remark after Theorem 4.10, complex case: if moreover $`\dim X \ge 2` and
$`\operatorname{Lat}(T)` is trivial, then the orbit of every non-zero vector under $`S` has a dense
convex hull. -/
@[blueprint]
theorem condII_of_orbit_hull_complex (hdim : 2 ≤ Module.rank ℂ X) {T : X →L[ℂ] X}
    (hT : SA T ∨ PowStar T) (hL : Ltriv T) {w : ℂ} (hw : w ≠ 0) {lam : ℂ} (hlam : lam.im ≠ 0)
    (hlam1 : ‖lam‖ = 1) : CondII (lam • (1 + w • T)) := by
  intro x hx
  rw [dense_iff_closure_eq, ← closedConvexHull_eq_closure_convexHull,
    orbit_hull_complex hT hw hlam hlam1 x, orbitTail_eq_top hdim hL hx, Submodule.top_coe]
  exact image_powHull_add_univ lam x

end OrbitHullNormComplex

section OrbitHullNormReal

open Set
open scoped Pointwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Theorem 4.10, real case, second assertion: in the operator norm,
$`\overline{\operatorname{conv}}\{S^n\} = D_{-1} I + \overline{\operatorname{span}}\{T^k : k \ge 1\}`
for $`S = -(I + wT)`. -/
@[blueprint]
theorem orbit_hull_norm_real {T : X →L[ℝ] X} (hT : SA T ∨ PowStar T) {w : ℝ} (hw : w ≠ 0) :
    closedConvexHull ℝ (range fun n : ℕ => ((-1 : ℝ) • (1 + w • T)) ^ n) =
      (fun c : ℝ => c • (1 : X →L[ℝ] X)) '' powHull (-1 : ℝ) +
        ((Submodule.span ℝ (range fun k : ℕ => T ^ (k + 1))).topologicalClosure :
          Set (X →L[ℝ] X)) := by
  have hL : SA (lmul ℝ (X →L[ℝ] X) T) ∨ PowStar (lmul ℝ (X →L[ℝ] X) T) :=
    hT.imp SA.lmul PowStar.lmul
  have h := orbit_hull_real hL hw (1 : X →L[ℝ] X)
  have e1 : (-1 : ℝ) • (1 + w • lmul ℝ (X →L[ℝ] X) T) =
      lmul ℝ (X →L[ℝ] X) ((-1 : ℝ) • (1 + w • T)) := by
    simp only [map_smul, map_add, map_one]
  have e2 : orbitTail (lmul ℝ (X →L[ℝ] X) T) 1 =
      (Submodule.span ℝ (range fun k : ℕ => T ^ (k + 1))).topologicalClosure := by
    simp only [orbitTail, ← map_pow, lmul_apply, mul_one]
  rw [e1, orbit_lmul_one, e2] at h
  exact h

/-- Remark after Theorem 4.10, real case: if moreover $`\dim X \ge 2` and $`\operatorname{Lat}(T)`
is trivial, then the orbit of every non-zero vector under $`-(I + wT)` has a dense convex hull. -/
@[blueprint]
theorem condII_of_orbit_hull_real (hdim : 2 ≤ Module.rank ℝ X) {T : X →L[ℝ] X}
    (hT : SA T ∨ PowStar T) (hL : Ltriv T) {w : ℝ} (hw : w ≠ 0) :
    CondII ((-1 : ℝ) • (1 + w • T)) := by
  intro x hx
  rw [dense_iff_closure_eq, ← closedConvexHull_eq_closure_convexHull,
    orbit_hull_real hT hw x, orbitTail_eq_top hdim hL hx, Submodule.top_coe]
  exact image_powHull_add_univ (-1 : ℝ) x

end OrbitHullNormReal

section PowHull

open Set

variable {𝕜 : Type*} [RCLike 𝕜]

/-- $`D_{-1} = [-1, 1]`. -/
@[blueprint]
theorem powHull_neg_one : powHull (-1 : 𝕜) = segment ℝ (-1) 1 := by
  have hr : (range fun n : ℕ => (-1 : 𝕜) ^ n) = {-1, 1} := by
    ext z
    constructor
    · rintro ⟨n, rfl⟩
      rcases neg_one_pow_eq_or 𝕜 n with h | h <;> simp [h]
    · rintro (rfl | rfl)
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
  rw [powHull, hr, closedConvexHull_eq_closure_convexHull,
    (Set.Finite.isCompact_convexHull ℝ (Set.toFinite _)).isClosed.closure_eq, convexHull_pair]

/-- If $`\lambda^m = 1` with $`m \ge 1`, then $`D_\lambda` is the convex polygon with the vertices
$`\lambda^n`, $`n < m`. -/
@[blueprint]
theorem powHull_of_pow_eq_one {lam : 𝕜} {m : ℕ} (hm : 0 < m) (h : lam ^ m = 1) :
    powHull lam = convexHull ℝ ((fun n : ℕ => lam ^ n) '' Iio m) := by
  have hr : (range fun n : ℕ => lam ^ n) = (fun n : ℕ => lam ^ n) '' Iio m := by
    ext z
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨n % m, Nat.mod_lt _ hm, ?_⟩
      show lam ^ (n % m) = lam ^ n
      conv_rhs => rw [← Nat.mod_add_div n m]
      rw [pow_add, pow_mul, h, one_pow, mul_one]
    · rintro ⟨n, -, rfl⟩
      exact ⟨n, rfl⟩
  rw [powHull, hr, closedConvexHull_eq_closure_convexHull,
    (Set.Finite.isCompact_convexHull ℝ ((Set.finite_Iio m).image _)).isClosed.closure_eq]

/-- If $`\lambda = e^{i\theta}` with $`\theta/\pi` irrational, then $`D_\lambda` is the closed unit
disc: $`\{\lambda^n : n \ge 0\}` is dense in the unit circle (an irrational rotation), and the
convex hull of the circle is the disc. -/
@[blueprint]
theorem powHull_exp_of_irrational {θ : ℝ} (hθ : Irrational (θ / Real.pi)) :
    powHull (Complex.exp (θ * Complex.I)) = Metric.closedBall 0 1 := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hθ2 : Irrational (θ / (2 * Real.pi)) := by
    have := hθ.div_natCast (m := 2) two_ne_zero
    convert this using 1
    push_cast
    ring
  have hZ : DenseRange fun n : ℤ => n • (θ : AddCircle (2 * Real.pi)) :=
    AddCircle.denseRange_zsmul_coe_iff.2 hθ2
  have hN : DenseRange fun n : ℕ => n • (θ : AddCircle (2 * Real.pi)) :=
    denseRange_zsmul_iff_nsmul.1 hZ
  have hC : DenseRange fun n : ℕ => AddCircle.homeomorphCircle' (n • (θ : AddCircle (2 * Real.pi))) :=
    AddCircle.homeomorphCircle'.surjective.denseRange.comp hN
      AddCircle.homeomorphCircle'.continuous
  have hval : ∀ n : ℕ, ((AddCircle.homeomorphCircle' (n • (θ : AddCircle (2 * Real.pi))) :
      Circle) : ℂ) = Complex.exp (θ * Complex.I) ^ n := by
    intro n
    rw [← AddCircle.coe_nsmul, AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp,
      ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hsphere : Metric.sphere (0 : ℂ) 1 ⊆ powHull (Complex.exp (θ * Complex.I)) := by
    intro z hz
    have hz' : z ∈ Submonoid.unitSphere ℂ := hz
    set c : Circle := ⟨z, hz'⟩
    have hcl : c ∈ closure (range fun n : ℕ =>
        AddCircle.homeomorphCircle' (n • (θ : AddCircle (2 * Real.pi)))) := by
      rw [hC.closure_range]; trivial
    have := image_closure_subset_closure_image (f := ((↑) : Circle → ℂ)) continuous_subtypeVal
      ⟨c, hcl, rfl⟩
    refine closure_minimal ?_ isClosed_closedConvexHull this
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact subset_closedConvexHull ⟨n, (hval n).symm⟩
  apply subset_antisymm
  · refine closedConvexHull_min ?_ (convex_closedBall _ _) Metric.isClosed_closedBall
    rintro _ ⟨n, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    rw [← Complex.exp_natCast_mul, show (n : ℂ) * (θ * Complex.I) = ((n * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  · rw [← convexHull_sphere_eq_closedBall]
    exact convexHull_min hsphere convex_closedConvexHull

end PowHull

open scoped Pointwise in
universe u in
/-- Let $`T \in \mathcal{B}(X)` belong to $`\mathrm{SA}(X)` or satisfy (∗), and let
$`w \in \mathbb{F} \setminus \{0\}`. Let $`\lambda \in \mathbb{C} \setminus \mathbb{R}` with
$`|\lambda| = 1` if $`\mathbb{F} = \mathbb{C}`, and let $`\lambda = -1` if $`\mathbb{F} = \mathbb{R}`.
Put $`S = \lambda(I + wT)` and, for $`x \in X`, let $`Y_x` be the closed linear span of
$`\{T^k x : k \ge 1\}` over $`\mathbb{F}`. Then
$$`\overline{\operatorname{conv}}\{S^n x : n \ge 0\} = D_\lambda x + Y_x \qquad (x \in X).` -/
@[blueprint "eq:hull"]
theorem orbit_hull :
    (∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
      [IsScalarTower ℝ ℂ X] [CompleteSpace X] (T : X →L[ℂ] X), SA T ∨ PowStar T →
      ∀ w : ℂ, w ≠ 0 → ∀ lam : ℂ, lam.im ≠ 0 → ‖lam‖ = 1 → ∀ x : X,
      closedConvexHull ℝ (orbit (lam • (1 + w • T)) x) =
        (fun c : ℂ => c • x) '' powHull lam + (orbitTail T x : Set X)) ∧
    ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (T : X →L[ℝ] X),
      SA T ∨ PowStar T → ∀ w : ℝ, w ≠ 0 → ∀ x : X,
      closedConvexHull ℝ (orbit ((-1 : ℝ) • (1 + w • T)) x) =
        (fun c : ℝ => c • x) '' powHull (-1 : ℝ) + (orbitTail T x : Set X) :=
  ⟨fun _ hT _ hw _ hlam hlam1 x => orbit_hull_complex hT hw hlam hlam1 x,
    fun _ hT _ hw x => orbit_hull_real hT hw x⟩

open scoped Pointwise in
universe u in
/-- Orbit hulls on the unit circle. With $`T`, $`w`, $`\lambda`, $`S` and $`Y_x` as in
\[eq:hull\], the closed convex hull of $`\{S^n x : n \ge 0\}` is $`D_\lambda x + Y_x` for every
$`x \in X`. Moreover, in the operator norm of $`\mathcal{B}(X)`,
$$`\overline{\operatorname{conv}}\{S^n : n \ge 0\} = D_\lambda I + \overline{\operatorname{span}}_\mathbb{F}\{T^k : k \ge 1\}.` -/
@[blueprint "thm:hull"]
theorem orbit_hull_theorem :
    (∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
      [IsScalarTower ℝ ℂ X] [CompleteSpace X] (T : X →L[ℂ] X), SA T ∨ PowStar T →
      ∀ w : ℂ, w ≠ 0 → ∀ lam : ℂ, lam.im ≠ 0 → ‖lam‖ = 1 →
      (∀ x : X, closedConvexHull ℝ (orbit (lam • (1 + w • T)) x) =
        (fun c : ℂ => c • x) '' powHull lam + (orbitTail T x : Set X)) ∧
      closedConvexHull ℝ (Set.range fun n : ℕ => (lam • (1 + w • T)) ^ n) =
        (fun c : ℂ => c • (1 : X →L[ℂ] X)) '' powHull lam +
          ((Submodule.span ℂ (Set.range fun k : ℕ => T ^ (k + 1))).topologicalClosure :
            Set (X →L[ℂ] X))) ∧
    ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (T : X →L[ℝ] X),
      SA T ∨ PowStar T → ∀ w : ℝ, w ≠ 0 →
      (∀ x : X, closedConvexHull ℝ (orbit ((-1 : ℝ) • (1 + w • T)) x) =
        (fun c : ℝ => c • x) '' powHull (-1 : ℝ) + (orbitTail T x : Set X)) ∧
      closedConvexHull ℝ (Set.range fun n : ℕ => ((-1 : ℝ) • (1 + w • T)) ^ n) =
        (fun c : ℝ => c • (1 : X →L[ℝ] X)) '' powHull (-1 : ℝ) +
          ((Submodule.span ℝ (Set.range fun k : ℕ => T ^ (k + 1))).topologicalClosure :
            Set (X →L[ℝ] X)) :=
  ⟨fun _ hT _ hw _ hlam hlam1 => ⟨fun x => orbit_hull_complex hT hw hlam hlam1 x,
      orbit_hull_norm_complex hT hw hlam hlam1⟩,
    fun _ hT _ hw => ⟨fun x => orbit_hull_real hT hw x, orbit_hull_norm_real hT hw⟩⟩

end ConvexISP
