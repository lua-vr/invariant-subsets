import Subset.Tower
import Subset.Poly

/-!
# Properties of the steps of a tower

Lemma 5.2 (`lem:steps`) of `overleaf/subset.tex`: `Tower.steps`. Its parts are proved separately,
each from Proposition 3.1 at the separation steps and from Proposition 4.2 at the conversion steps:

* (T1): `Tower.D_V`, `Tower.Dadj_V`, `Tower.shifts_sep`, `Tower.shifts_conv`;
* (T2): `Tower.low_diff`, with its consequences `Tower.rl_spill`, `Tower.rl_spill_adj` (5.2) and
  `Tower.rl_norm` (5.3);
* (T3): `Tower.Wp_V`, `Tower.Wm_V`, `Tower.pyth`;
* (T4): `Tower.split`, `Tower.sum_ν_le`;
* (T5): `Tower.reach`;
* (T6): `Tower.c_lt`, `Tower.conv`, `Tower.conv_adj`, `Tower.conv_norm` (a field);
* `Tower.norm_T_le`: $`\|T_n\| \le 1 + \tau_0 + \sum_{j \le n} \eta_j`; `Tower.two_mul_d_le`.

Generic tools: `aeval_comp_of_comp` (intertwining passes to polynomials), `aeval_adjoint`
($`p(A)^\dagger = \bar{p}(A^\dagger)`).
-/

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

/-! ## Generic tools -/

section Algebra

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

theorem pow_comp_of_comp (A : F →L[ℂ] F) (B : E →L[ℂ] E) (Y : E →L[ℂ] F)
    (h : A ∘L Y = Y ∘L B) (k : ℕ) : (A ^ k) ∘L Y = Y ∘L (B ^ k) := by
  induction k with
  | zero => ext; simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc, h, ← ContinuousLinearMap.comp_assoc, ih,
      ContinuousLinearMap.comp_assoc]

/-- If $`A Y = Y B`, then $`p(A) Y = Y p(B)` for every polynomial $`p`. -/
theorem aeval_comp_of_comp (A : F →L[ℂ] F) (B : E →L[ℂ] E) (Y : E →L[ℂ] F)
    (h : A ∘L Y = Y ∘L B) (p : ℂ[X]) : aeval A p ∘L Y = Y ∘L aeval B p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, pow_comp_of_comp A B Y h]

end Algebra

section Hilbert

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- $`p(A)^\dagger = \bar{p}(A^\dagger)`, where $`\bar{p}` has the conjugate coefficients. -/
theorem aeval_adjoint (A : E →L[ℂ] E) (p : ℂ[X]) :
    aeval (adjoint A) (p.map (starRingEnd ℂ)) = adjoint (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_smul,
      star_pow]
    rfl

/-- If $`A^\dagger Y = Y B^\dagger`, then $`p(A)^\dagger Y = Y p(B)^\dagger`. -/
theorem adjoint_aeval_comp_of_comp (A : E →L[ℂ] E) (B : K →L[ℂ] K) (Y : K →L[ℂ] E)
    (h : adjoint A ∘L Y = Y ∘L adjoint B) (p : ℂ[X]) :
    adjoint (aeval A p) ∘L Y = Y ∘L adjoint (aeval B p) := by
  rw [← aeval_adjoint, ← aeval_adjoint]
  exact aeval_comp_of_comp _ _ _ h _

end Hilbert

/-! ## Towers -/

namespace Tower

variable (𝔗 : Tower)

/-- $`(K_n, T_n, e_n)` is a block. -/
theorem block (n : ℕ) : IsBlock (𝔗.T n) (𝔗.e n) := by
  cases n with
  | zero =>
    refine ⟨by simp [𝔗.finrank_zero], ⟨1, by simp [𝔗.T_zero]⟩, fun v => ?_⟩
    have he : 𝔗.e 0 ≠ 0 := norm_ne_zero_iff.1 (by simp [𝔗.norm_e_zero])
    obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' _ he).1 𝔗.finrank_zero v
    exact ⟨C a, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | succ n =>
    by_cases hn : n % 3 = 2
    · rw [𝔗.e_conv n hn]; exact (𝔗.isConversion n hn).block
    · rw [𝔗.e_sep n hn]; exact (𝔗.isSeparation n hn).block

theorem d_pos (n : ℕ) : 0 < 𝔗.d n := (𝔗.block n).finrank_pos

/-- $`\deg q_n < d_n` at the conversion levels. -/
theorem q_deg (n : ℕ) (hn : n % 3 = 2) : (𝔗.q n).natDegree < finrank ℂ (𝔗.K n) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact 𝔗.natDegree_q_lt n (by omega)

theorem θ_pos (n : ℕ) : 0 < 𝔗.θ n := by
  induction n with
  | zero => rw [𝔗.θ_zero]; exact one_pos
  | succ n ih =>
    by_cases hn : n % 3 = 2
    · rwa [𝔗.θ_conv n hn]
    · rw [𝔗.θ_sep n hn]
      have := 𝔗.two_le_lam n hn
      positivity

theorem θ_le (n : ℕ) : 𝔗.θ n ≤ 1 := by
  induction n with
  | zero => exact 𝔗.θ_zero.le
  | succ n ih =>
    by_cases hn : n % 3 = 2
    · rwa [𝔗.θ_conv n hn]
    · have h := 𝔗.two_le_lam n hn
      rw [𝔗.θ_sep n hn, div_le_one (by linarith)]
      linarith

theorem ν_pos (n : ℕ) : 0 < 𝔗.ν (n + 1) := by
  have hθ := 𝔗.θ_pos n
  by_cases hn : n % 3 = 2
  · rw [𝔗.ν_conv n hn]; positivity
  · have h1 := 𝔗.two_le_lam n hn
    have h2 := 𝔗.η_pos n
    have h3 : 0 < lowB (𝔗.T n) (𝔗.τ n) := by
      linarith [le_lowB (t := 𝔗.T n) (𝔗.τ n), 𝔗.τ_pos n]
    rw [𝔗.ν_sep n hn, Sep.ω]
    positivity

/-- $`\nu_{n+1} \le 2^{-n-3} \bar\mu_n` at every step: at a conversion step by the second condition
of the budget (5.1) at the preceding step. -/
theorem ν_le (n : ℕ) : 𝔗.ν (n + 1) ≤ (1 / 2) ^ (n + 3) * reachMin 𝔗.μ n := by
  by_cases hn : n % 3 = 2
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [𝔗.ν_conv _ hn, reachMin_succ, ite_eq_right (by omega)]
    exact 𝔗.six_mul_θ_le n (by omega)
  · exact 𝔗.ν_le_of_sep n hn

theorem V_eq (n : ℕ) (hn : n % 3 ≠ 2) : 𝔗.V n = (𝔗.isSeparation n hn).V := by
  ext v
  have h := (𝔗.V_sep n hn).trans (𝔗.isSeparation n hn).toContinuousLinearMap_V.symm
  exact DFunLike.congr_fun h v

/-! ## (T1) -/

/-- (T1) $`D_{n+1} V_n = V_n T_n`. -/
theorem D_V (n : ℕ) : 𝔗.D n ∘L (𝔗.V n).toContinuousLinearMap =
    (𝔗.V n).toContinuousLinearMap ∘L 𝔗.T n := by
  by_cases hn : n % 3 = 2
  · exact (𝔗.isConversion n hn).D_J
  · rw [𝔗.V_sep n hn]; exact (𝔗.isSeparation n hn).D_V

/-- (T1) $`D_{n+1}^\dagger V_n = V_n T_n^\dagger`. -/
theorem Dadj_V (n : ℕ) : adjoint (𝔗.D n) ∘L (𝔗.V n).toContinuousLinearMap =
    (𝔗.V n).toContinuousLinearMap ∘L adjoint (𝔗.T n) := by
  by_cases hn : n % 3 = 2
  · exact (𝔗.isConversion n hn).Dadj_J
  · rw [𝔗.V_eq n hn]; exact (𝔗.isSeparation n hn).Dadj_V

/-- (T1) at a separation step: on $`K_{n+1} \ominus V_n K_n`, $`D_{n+1}` is the orthogonal sum of an
operator unitarily equivalent to $`T_n` (on the range of the isometry `Vt`) and of truncated shifts
of weight $`1` or $`\rho_n`. -/
theorem shifts_sep (n : ℕ) (hn : n % 3 ≠ 2) : ∃ Vt : 𝔗.K n →ₗᵢ[ℂ] 𝔗.K (n + 1),
    (∀ v w : 𝔗.K n, ⟪𝔗.V n v, Vt w⟫_ℂ = 0) ∧
    𝔗.D n ∘L Vt.toContinuousLinearMap = Vt.toContinuousLinearMap ∘L 𝔗.T n ∧
    adjoint (𝔗.D n) ∘L Vt.toContinuousLinearMap = Vt.toContinuousLinearMap ∘L adjoint (𝔗.T n) ∧
    ∃ (ι : Type) (len : ι → ℕ) (w : ι → ℝ), (∀ i, w i = 1 ∨ w i = 𝔗.ρ n) ∧
      IsTruncShifts (𝔗.D n)
        (LinearMap.range (𝔗.V n).toLinearMap ⊔ LinearMap.range Vt.toLinearMap) len w := by
  have hS := 𝔗.isSeparation n hn
  rw [𝔗.V_eq n hn]
  refine ⟨hS.Vt, hS.inner_V_Vt, hS.D_Vt, hS.Dadj_Vt, ?_⟩
  rw [hS.range_V_sup_range_Vt]
  exact hS.shifts

/-- (T1) at a conversion step: on $`K_{n+1} \ominus V_n K_n`, $`D_{n+1}` is an orthogonal sum of
truncated shifts of weight $`1` or $`\rho_n`, among which $`m \ge 2` have weight $`1` and length
$`d_n`. -/
theorem shifts_conv (n : ℕ) (hn : n % 3 = 2) : ∃ (ι : Type) (len : ι → ℕ) (w : ι → ℝ),
    (∀ i, w i = 1 ∨ w i = 𝔗.ρ n) ∧
    IsTruncShifts (𝔗.D n) (LinearMap.range (𝔗.V n).toLinearMap) len w ∧
    2 ≤ 𝔗.m n ∧ ∃ f : Fin (𝔗.m n) ↪ ι, ∀ i, w (f i) = 1 ∧ len (f i) = 𝔗.d n := by
  have hC := 𝔗.isConversion n hn
  refine ⟨_, _, _, ?_, hC.shifts, hC.two_le_m, ⟨Sum.inl, Sum.inl_injective⟩, fun _ => ⟨rfl, rfl⟩⟩
  rintro (i | i)
  exacts [Or.inl rfl, Or.inr rfl]

/-! ## (T2) -/

/-- (T2) $`\|p(T_{n+1}) - p(D_{n+1})\| \le \eta_{n+1} |p|_1` for $`\deg p \le d_n`. -/
theorem low_diff (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ 𝔗.d n) :
    ‖aeval (𝔗.T (n + 1)) p - aeval (𝔗.D n) p‖ ≤ 𝔗.η (n + 1) * l1 p := by
  by_cases hn : n % 3 = 2
  · exact (𝔗.isConversion n hn).low_diff p hp
  · exact (𝔗.isSeparation n hn).low_diff p hp

/-- (5.3) `eq:rl-norm`:
$`\|p(T_{n+1})\| \le \max\{\|p(T_n)\|, (1 + \tau_n)|p|_1\} + \eta_{n+1}|p|_1` for
$`\deg p \le d_n`. -/
theorem rl_norm (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ 𝔗.d n) :
    ‖aeval (𝔗.T (n + 1)) p‖ ≤
      max ‖aeval (𝔗.T n) p‖ ((1 + 𝔗.τ n) * l1 p) + 𝔗.η (n + 1) * l1 p := by
  by_cases hn : n % 3 = 2
  · exact (𝔗.isConversion n hn).low_norm p hp
  · exact (𝔗.isSeparation n hn).low_norm p hp

/-! ## (T3) -/

/-- (T3) $`W_n^+ V_n = I`. -/
theorem Wp_V (n : ℕ) :
    𝔗.Wp n ∘L (𝔗.V n).toContinuousLinearMap = ContinuousLinearMap.id ℂ (𝔗.K n) := by
  by_cases hn : n % 3 = 2
  · rw [𝔗.Wp_conv n hn]; ext v; exact adjoint_isometry_apply (𝔗.V n) v
  · rw [𝔗.Wp_sep n hn, 𝔗.V_eq n hn]; exact (𝔗.isSeparation n hn).Wp_V

/-- (T3) $`W_n^- V_n = I`. -/
theorem Wm_V (n : ℕ) :
    𝔗.Wm n ∘L (𝔗.V n).toContinuousLinearMap = ContinuousLinearMap.id ℂ (𝔗.K n) := by
  by_cases hn : n % 3 = 2
  · rw [𝔗.Wm_conv n hn]; ext v; exact adjoint_isometry_apply (𝔗.V n) v
  · rw [𝔗.Wm_sep n hn, 𝔗.V_eq n hn]; exact (𝔗.isSeparation n hn).Wm_V

/-- (T3), (5.4) `eq:bessel-ineq`. -/
theorem pyth (n : ℕ) (v : 𝔗.K (n + 1)) :
    1 / 2 * (‖𝔗.Wp n v‖ ^ 2 + ‖𝔗.Wm n v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  by_cases hn : n % 3 = 2
  · rw [𝔗.Wp_conv n hn, 𝔗.Wm_conv n hn]
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_isometry_le (𝔗.V n) v) 2
    linarith
  · rw [𝔗.Wp_sep n hn, 𝔗.Wm_sep n hn]; exact (𝔗.isSeparation n hn).pyth v

/-! ## (T4) -/

/-- (T4) Two tests at level $`n` are imitated by one test at level $`n + 1`, up to $`\nu_{n+1}`. -/
theorem split (n : ℕ) (pp : ℂ[X]) (hpp : pp ∈ 𝔗.tests n) (pm : ℂ[X]) (hpm : pm ∈ 𝔗.tests n) :
    ∃ g ∈ 𝔗.tests (n + 1),
      ‖aeval (𝔗.T (n + 1)) g - (1 / 2 : ℂ) • (adjoint (𝔗.Wp n) ∘L aeval (𝔗.T n) pp ∘L 𝔗.Wp n
          + adjoint (𝔗.Wm n) ∘L aeval (𝔗.T n) pm ∘L 𝔗.Wm n)‖ ≤ 𝔗.ν (n + 1) := by
  by_cases hn : n % 3 = 2
  · obtain ⟨g, hg, hgb, hg6⟩ := (𝔗.isConversion n hn).conv_split (𝔗.τ_pos n) (𝔗.τ_le n) (𝔗.η_pos n)
      ((𝔗.η_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))) (𝔗.θ n) (𝔗.θ_pos n) (𝔗.θ_le n)
      pp pm hpp hpm
    refine ⟨g, by rwa [tests, 𝔗.θ_conv n hn], ?_⟩
    rw [𝔗.Wp_conv n hn, 𝔗.Wm_conv n hn, ContinuousLinearMap.adjoint_adjoint, 𝔗.ν_conv n hn]
    rw [conjIso_add] at hgb
    exact hgb.trans hg6
  · have hS := 𝔗.isSeparation n hn
    obtain ⟨g, hg, hgb⟩ := hS.split (𝔗.θ n) (𝔗.θ_pos n) pp hpp pm hpm
    refine ⟨g, by rwa [tests, 𝔗.θ_sep n hn], ?_⟩
    rw [sub_sub, ← IsSeparation.half_sum_eq, ← 𝔗.ν_sep n hn] at hgb
    rw [𝔗.Wp_sep n hn, 𝔗.Wm_sep n hn]
    exact hgb

/-- (T4) $`\sum_{j \ge n_0+2} \nu_j \le \mu_{n_0+1}/4` for $`n_0 \equiv 0 \bmod 3`, for all partial
sums: $`\nu_j \le 2^{-j-2} \bar\mu_{j-1} \le 2^{-j-2} \mu_{n_0+1}`. -/
theorem sum_ν_le (n₀ : ℕ) (h0 : n₀ % 3 = 0) (N : ℕ) :
    ∑ j ∈ Finset.Ico (n₀ + 2) N, 𝔗.ν j ≤ 𝔗.μ (n₀ + 1) / 4 := by
  have hμ := 𝔗.μ_pos n₀ h0
  have h (i : ℕ) : 𝔗.ν (n₀ + 2 + i) ≤ (1 / 2) ^ i * (𝔗.μ (n₀ + 1) / 8) := by
    have h3 : (1 / 2 : ℝ) ^ (n₀ + 1 + i + 3) ≤ (1 / 2) ^ (i + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [show n₀ + 2 + i = n₀ + 1 + i + 1 by omega]
    grw [𝔗.ν_le, reachMin_le 𝔗.μ (by omega) h0, h3]
    exact le_of_eq (by ring)
  rw [Finset.sum_Ico_eq_sum_range]
  grw [Finset.sum_le_sum fun i _ => h i, ← Finset.sum_mul, sum_geometric_two_le]
  linarith

/-! ## (T5) -/

/-- (T5) Reach at the levels $`n + 1` with $`n \equiv 0 \bmod 3`. -/
theorem reach (n : ℕ) (hn : n % 3 = 0) (v w : 𝔗.K (n + 1)) (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2)
    (hmv : 1 / 2 ≤ ‖𝔗.Wm n v‖) (hpw : 1 / 2 ≤ ‖𝔗.Wp n w‖) :
    ∃ g ∈ 𝔗.tests (n + 1), 𝔗.μ (n + 1) ≤ (⟪w, aeval (𝔗.T (n + 1)) g v⟫_ℂ).re := by
  rw [𝔗.Wm_sep n (by omega)] at hmv
  rw [𝔗.Wp_sep n (by omega)] at hpw
  exact 𝔗.reach_sep n hn v w hv hw hmv hpw

/-! ## (T6) -/

/-- (T6) $`c_n < d_{n+1}`. -/
theorem c_lt (n : ℕ) (hn : n % 3 = 2) : 𝔗.c n < 𝔗.d (n + 1) := by
  have hC := 𝔗.isConversion n hn
  have h1 := hC.lt_c
  have h2 := hC.two_le_m
  rw [d, hC.finrank_E]
  exact lt_mul_of_one_lt_left (by omega) (by omega)

/-- $`d_n < c_n` at a conversion level. -/
theorem d_lt_c (n : ℕ) (hn : n % 3 = 2) : 𝔗.d n < 𝔗.c n :=
  (Nat.le_add_right _ _).trans_lt (𝔗.isConversion n hn).lt_c

/-- (T6) $`\|T_{n+1}^{c_n} V_n - V_n q_n(T_n)\| \le \eta_{n+1}`. -/
theorem conv (n : ℕ) (hn : n % 3 = 2) :
    ‖(𝔗.T (n + 1) ^ 𝔗.c n) ∘L (𝔗.V n).toContinuousLinearMap
      - (𝔗.V n).toContinuousLinearMap ∘L aeval (𝔗.T n) (𝔗.q n)‖ ≤ 𝔗.η (n + 1) :=
  (𝔗.isConversion n hn).pow_inter

/-- (T6) $`\|(T_{n+1}^\dagger)^{c_n} V_n - V_n q_n(T_n)^\dagger\| \le \eta_{n+1}`. -/
theorem conv_adj (n : ℕ) (hn : n % 3 = 2) :
    ‖(adjoint (𝔗.T (n + 1)) ^ 𝔗.c n) ∘L (𝔗.V n).toContinuousLinearMap
      - (𝔗.V n).toContinuousLinearMap ∘L adjoint (aeval (𝔗.T n) (𝔗.q n))‖ ≤ 𝔗.η (n + 1) :=
  (𝔗.isConversion n hn).pow_inter_adj

/-- $`d_{n+1} \ge 2 d_n`. -/
theorem two_mul_d_le (n : ℕ) : 2 * 𝔗.d n ≤ 𝔗.d (n + 1) := by
  by_cases hn : n % 3 = 2
  · have hC := 𝔗.isConversion n hn
    have h1 := 𝔗.d_lt_c n hn
    have h2 := hC.two_le_m
    rw [d.eq_def _ (n + 1), hC.finrank_E]
    gcongr
    omega
  · have h1 := 𝔗.P_ge n hn
    rw [d.eq_def _ (n + 1), (𝔗.isSeparation n hn).finrank_E]
    exact Nat.le_mul_of_pos_right _ (by omega)

/-! ## Consequences of (T1) and (T2) -/

/-- $`p(D_{n+1}) V_n = V_n p(T_n)`. -/
theorem aeval_D_V (n : ℕ) (p : ℂ[X]) :
    aeval (𝔗.D n) p ∘L (𝔗.V n).toContinuousLinearMap =
      (𝔗.V n).toContinuousLinearMap ∘L aeval (𝔗.T n) p :=
  aeval_comp_of_comp _ _ _ (𝔗.D_V n) p

/-- $`p(D_{n+1})^\dagger V_n = V_n p(T_n)^\dagger`. -/
theorem adjoint_aeval_D_V (n : ℕ) (p : ℂ[X]) :
    adjoint (aeval (𝔗.D n) p) ∘L (𝔗.V n).toContinuousLinearMap =
      (𝔗.V n).toContinuousLinearMap ∘L adjoint (aeval (𝔗.T n) p) :=
  adjoint_aeval_comp_of_comp _ _ _ (𝔗.Dadj_V n) p

/-- (5.2) `eq:rl-spill`, first part: $`\|p(T_{n+1}) V_n - V_n p(T_n)\| \le \eta_{n+1} |p|_1` for
$`\deg p \le d_n`. -/
theorem rl_spill (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ 𝔗.d n) :
    ‖aeval (𝔗.T (n + 1)) p ∘L (𝔗.V n).toContinuousLinearMap
      - (𝔗.V n).toContinuousLinearMap ∘L aeval (𝔗.T n) p‖ ≤ 𝔗.η (n + 1) * l1 p := by
  rw [← 𝔗.aeval_D_V n p, ← ContinuousLinearMap.sub_comp]
  grw [ContinuousLinearMap.opNorm_comp_le, (𝔗.V n).norm_toContinuousLinearMap_le, mul_one,
    𝔗.low_diff n p hp]

/-- (5.2) `eq:rl-spill`, second part:
$`\|p(T_{n+1})^\dagger V_n - V_n p(T_n)^\dagger\| \le \eta_{n+1} |p|_1`. -/
theorem rl_spill_adj (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ 𝔗.d n) :
    ‖adjoint (aeval (𝔗.T (n + 1)) p) ∘L (𝔗.V n).toContinuousLinearMap
      - (𝔗.V n).toContinuousLinearMap ∘L adjoint (aeval (𝔗.T n) p)‖ ≤ 𝔗.η (n + 1) * l1 p := by
  rw [← 𝔗.adjoint_aeval_D_V n p, ← ContinuousLinearMap.sub_comp, ← map_sub]
  grw [ContinuousLinearMap.opNorm_comp_le, (𝔗.V n).norm_toContinuousLinearMap_le, mul_one,
    LinearIsometryEquiv.norm_map, 𝔗.low_diff n p hp]

theorem ηSum_nonneg (n : ℕ) : 0 ≤ 𝔗.ηSum n :=
  Finset.sum_nonneg fun j _ => (𝔗.η_pos j).le

theorem τ_antitone {n m : ℕ} (h : n ≤ m) : 𝔗.τ m ≤ 𝔗.τ n :=
  antitone_nat_of_succ_le 𝔗.τ_anti h

/-- $`\|T_n\| \le 1 + \tau_0 + \sum_{j \le n} \eta_j` (the sum over $`1 \le j \le n`): (5.3) for
$`p(z) = z`, by induction. -/
theorem norm_T_le (n : ℕ) : ‖𝔗.T n‖ ≤ 1 + 𝔗.τ 0 + 𝔗.ηSum n := by
  induction n with
  | zero =>
    rw [𝔗.T_zero, norm_zero]
    linarith [𝔗.τ_pos 0, 𝔗.ηSum_nonneg 0]
  | succ n ih =>
    have h := 𝔗.rl_norm n X (by rw [natDegree_X]; exact 𝔗.d_pos n)
    have hl : l1 (X : ℂ[X]) = 1 := by simpa using l1_X_pow 1
    rw [aeval_X, aeval_X, hl, mul_one, mul_one] at h
    have h1 : max ‖𝔗.T n‖ (1 + 𝔗.τ n) ≤ 1 + 𝔗.τ 0 + 𝔗.ηSum n :=
      max_le ih (by linarith [𝔗.ηSum_nonneg n, 𝔗.τ_antitone n.zero_le])
    rw [ηSum, Finset.sum_range_succ, ← ηSum]
    linarith

/-- *Properties of the steps.* In a tower, the following holds for every $`n\ge0`. Let
$`\rho_n=(1+\tau_n)^{1/d_n}`.

(T1) $`V_n` is an isometry, its range reduces $`D_{n+1}`, and $`D_{n+1}V_n=V_nT_n`. On
$`K_{n+1}\ominus V_nK_n`, $`D_{n+1}` is an orthogonal sum of truncated shifts of weight $`1` or
$`\rho_n` and, at a separation step, of one further operator unitarily equivalent to $`T_n`. At a
conversion step these summands include $`m\ge2` truncated shifts of weight $`1` and length $`d_n`.

(T2) For every polynomial $`p` of degree at most $`d_n`, $`\lVert
p(T_{n+1})-p(D_{n+1})\rVert\le\eta_{n+1}\lvert p\rvert_1`. Consequently
$$`\begin{gather*} \max\bigl\{\lVert p(T_{n+1})V_n-V_np(T_n)\rVert, \lVert
p(T_{n+1})^*V_n-V_np(T_n)^*\rVert\bigr\} \le\eta_{n+1}\lvert p\rvert_1, \tag{5.2} \\ \lVert
p(T_{n+1})\rVert\le\max\{\lVert p(T_n)\rVert,(1+\tau_n)\lvert p\rvert_1\} +\eta_{n+1}\lvert
p\rvert_1 . \tag{5.3} \end{gather*}`

(T3) $`W_n^\pm V_n=I`, and
$$`\frac12(\lVert W_n^+v\rVert^2+\lVert W_n^-v\rVert^2)\le\lVert v\rVert^2 \qquad \text{for} \quad
v\in K_{n+1}. \tag{5.4}`

(T4) For all $`p_+,p_-\in\mathcal T_n` there is $`g\in\mathcal T_{n+1}` with
$$`\Bigl\lVert g(T_{n+1})-\tfrac12\sum_{\pm}(W_n^\pm)^*p_\pm(T_n)W_n^\pm \Bigr\rVert\le\nu_{n+1} .`
Moreover $`\sum_{j\ge n_0+2}\nu_j\le\mu_{n_0+1}/4` for every $`n_0\equiv0\pmod3`.

(T5) If $`n\equiv0\pmod3` and $`v,w\in K_{n+1}` satisfy $`\lVert v\rVert,\lVert w\rVert\le2` and
$`\lVert W_n^-v\rVert,\lVert W_n^+w\rVert\ge\frac12`, then there is $`g\in\mathcal T_{n+1}` with
$`\operatorname{Re}\langle g(T_{n+1})v,w\rangle\ge\mu_{n+1}`.

(T6) If $`n\equiv2\pmod3`, then $`c_n<d_{n+1}` and
$$`\begin{gather*} \max\bigl\{\lVert T_{n+1}^{c_n}V_n-V_nq_n(T_n)\rVert,
\lVert(T_{n+1}^*)^{c_n}V_n-V_nq_n(T_n)^*\rVert\bigr\}\le\eta_{n+1}, \\ \lVert
T_{n+1}^{c_n}\rVert\le\max\{1,\lVert q_n(T_n)\rVert\}+\eta_{n+1}. \end{gather*}`

Moreover $`\lVert T_n\rVert\le1+\tau_0+\sum_{j=1}^n\eta_j` and $`d_{n+1}\ge2d_n`. -/
@[blueprint "lem:steps", paper_env lemma "5.2"]
theorem steps (n : ℕ) :
    -- (T1)
    (𝔗.D n ∘L (𝔗.V n).toContinuousLinearMap = (𝔗.V n).toContinuousLinearMap ∘L 𝔗.T n ∧
      adjoint (𝔗.D n) ∘L (𝔗.V n).toContinuousLinearMap =
        (𝔗.V n).toContinuousLinearMap ∘L adjoint (𝔗.T n) ∧
      (n % 3 ≠ 2 → ∃ Vt : 𝔗.K n →ₗᵢ[ℂ] 𝔗.K (n + 1), (∀ v w, ⟪𝔗.V n v, Vt w⟫_ℂ = 0) ∧
        𝔗.D n ∘L Vt.toContinuousLinearMap = Vt.toContinuousLinearMap ∘L 𝔗.T n ∧
        adjoint (𝔗.D n) ∘L Vt.toContinuousLinearMap =
          Vt.toContinuousLinearMap ∘L adjoint (𝔗.T n) ∧
        ∃ (ι : Type) (len : ι → ℕ) (w : ι → ℝ), (∀ i, w i = 1 ∨ w i = 𝔗.ρ n) ∧
          IsTruncShifts (𝔗.D n)
            (LinearMap.range (𝔗.V n).toLinearMap ⊔ LinearMap.range Vt.toLinearMap) len w) ∧
      (n % 3 = 2 → ∃ (ι : Type) (len : ι → ℕ) (w : ι → ℝ), (∀ i, w i = 1 ∨ w i = 𝔗.ρ n) ∧
        IsTruncShifts (𝔗.D n) (LinearMap.range (𝔗.V n).toLinearMap) len w ∧
        2 ≤ 𝔗.m n ∧ ∃ f : Fin (𝔗.m n) ↪ ι, ∀ i, w (f i) = 1 ∧ len (f i) = 𝔗.d n)) ∧
    -- (T2)
    (∀ p : ℂ[X], p.natDegree ≤ 𝔗.d n →
      ‖aeval (𝔗.T (n + 1)) p - aeval (𝔗.D n) p‖ ≤ 𝔗.η (n + 1) * l1 p ∧
      max ‖aeval (𝔗.T (n + 1)) p ∘L (𝔗.V n).toContinuousLinearMap
            - (𝔗.V n).toContinuousLinearMap ∘L aeval (𝔗.T n) p‖
          ‖adjoint (aeval (𝔗.T (n + 1)) p) ∘L (𝔗.V n).toContinuousLinearMap
            - (𝔗.V n).toContinuousLinearMap ∘L adjoint (aeval (𝔗.T n) p)‖ ≤ 𝔗.η (n + 1) * l1 p ∧
      ‖aeval (𝔗.T (n + 1)) p‖ ≤
        max ‖aeval (𝔗.T n) p‖ ((1 + 𝔗.τ n) * l1 p) + 𝔗.η (n + 1) * l1 p) ∧
    -- (T3)
    (𝔗.Wp n ∘L (𝔗.V n).toContinuousLinearMap = ContinuousLinearMap.id ℂ (𝔗.K n) ∧
      𝔗.Wm n ∘L (𝔗.V n).toContinuousLinearMap = ContinuousLinearMap.id ℂ (𝔗.K n) ∧
      ∀ v, 1 / 2 * (‖𝔗.Wp n v‖ ^ 2 + ‖𝔗.Wm n v‖ ^ 2) ≤ ‖v‖ ^ 2) ∧
    -- (T4)
    ((∀ pp ∈ 𝔗.tests n, ∀ pm ∈ 𝔗.tests n, ∃ g ∈ 𝔗.tests (n + 1),
        ‖aeval (𝔗.T (n + 1)) g - (1 / 2 : ℂ) • (adjoint (𝔗.Wp n) ∘L aeval (𝔗.T n) pp ∘L 𝔗.Wp n
          + adjoint (𝔗.Wm n) ∘L aeval (𝔗.T n) pm ∘L 𝔗.Wm n)‖ ≤ 𝔗.ν (n + 1)) ∧
      ∀ n₀, n₀ % 3 = 0 → ∀ N, ∑ j ∈ Finset.Ico (n₀ + 2) N, 𝔗.ν j ≤ 𝔗.μ (n₀ + 1) / 4) ∧
    -- (T5)
    (n % 3 = 0 → ∀ v w : 𝔗.K (n + 1), ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
      1 / 2 ≤ ‖𝔗.Wm n v‖ → 1 / 2 ≤ ‖𝔗.Wp n w‖ →
      ∃ g ∈ 𝔗.tests (n + 1), 𝔗.μ (n + 1) ≤ (⟪w, aeval (𝔗.T (n + 1)) g v⟫_ℂ).re) ∧
    -- (T6)
    (n % 3 = 2 → 𝔗.c n < 𝔗.d (n + 1) ∧
      max ‖(𝔗.T (n + 1) ^ 𝔗.c n) ∘L (𝔗.V n).toContinuousLinearMap
            - (𝔗.V n).toContinuousLinearMap ∘L aeval (𝔗.T n) (𝔗.q n)‖
          ‖(adjoint (𝔗.T (n + 1)) ^ 𝔗.c n) ∘L (𝔗.V n).toContinuousLinearMap
            - (𝔗.V n).toContinuousLinearMap ∘L adjoint (aeval (𝔗.T n) (𝔗.q n))‖ ≤ 𝔗.η (n + 1) ∧
      ‖𝔗.T (n + 1) ^ 𝔗.c n‖ ≤ max 1 ‖aeval (𝔗.T n) (𝔗.q n)‖ + 𝔗.η (n + 1)) ∧
    ‖𝔗.T n‖ ≤ 1 + 𝔗.τ 0 + 𝔗.ηSum n ∧ 2 * 𝔗.d n ≤ 𝔗.d (n + 1) :=
  ⟨⟨𝔗.D_V n, 𝔗.Dadj_V n, 𝔗.shifts_sep n, 𝔗.shifts_conv n⟩,
    fun p hp => ⟨𝔗.low_diff n p hp, max_le (𝔗.rl_spill n p hp) (𝔗.rl_spill_adj n p hp),
      𝔗.rl_norm n p hp⟩,
    ⟨𝔗.Wp_V n, 𝔗.Wm_V n, 𝔗.pyth n⟩,
    ⟨𝔗.split n, 𝔗.sum_ν_le⟩,
    𝔗.reach n,
    fun hn => ⟨𝔗.c_lt n hn, max_le (𝔗.conv n hn) (𝔗.conv_adj n hn), 𝔗.conv_norm n hn⟩,
    𝔗.norm_T_le n, 𝔗.two_mul_d_le n⟩

end Tower

end Subset
