/-
Appendix A of `subset.tex`: the original towers, Theorem A.3 (`thm:old-exact`), and Proposition A.5
(`prop:single-fan`, the variant with shrinking heads).

* `IsOriginalTower 𝔗 α β` : `𝔗` is an original tower with the affine targets `q_n = α_n + β_n z`;
* `old_exact_a`, `old_exact_b`, `old_exact_b_calkin`, `old_exact_c_conv` : parts (a), (b) and the
  convergence in (c) of Theorem A.3 (the norms in (c) and part (d) are in `Subset/AppALimitC.lean`);
* `FanOut`  : the output of Proposition A.5 (the proof `single_fan` is in `Subset/AppAFan.lean`).

In (b): `old_exact_b` has `σ = σ_ess = σ_lre` (the closed unit disc; `essSpectrum`, `lreSpectrum` of
`Subset/Spectrum.lean`) and the injectivity and dense range of `T - z`, `T^* - z̄`; `old_exact_b_calkin` has
the decomposition "orthogonal direct sum of nilpotents + trace class" and `‖A‖_ess = ‖A‖` on `C^*(T)`
(by `Subset/CalkinA.lean`, `Subset/CalkinB.lean`). All of (a)–(d) for one operator on `ℓ²` is
`exists_old_exact_all` (`Subset/AppAMain.lean`).
-/

import Subset.AppA
import Subset.AppAStep
import Subset.ConvLevel
import Subset.Cyclic
import Subset.Rotations
import Subset.Transitive
import Subset.Spectrum
import Subset.CalkinA
import Subset.CalkinB

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj adj_J norm_adj_le proj)

/-- An *original tower* (`subset.tex`, Appendix A.c): a tower (in the sense of §4.b, with the general
conversion steps of Remark `rem:other-steps`) with `τ_n = 1`, whose conversion steps (`n ≡ 2 mod 3`) are
the grids of Proposition A.2 with `ϱ = 2` and standard parameters (A.5), for the affine targets
`q_n = α_n + β_n z`, where every tail of `(α_n, β_n)` is dense in `{|a| + |b| ≤ 2}`, and with
`η'_{n+1} = 2/(d_n + 1)`, `Π_{n+1} = 17` (A.4).

The step from level `n` to level `n + 1` is identified with the grid by a unitary `U`.
The separation steps enter only through the fields (T1)–(T5) of `Tower` (the paper takes those of
Proposition 3.1). -/
structure IsOriginalTower (𝔗 : Tower) (α β : ℕ → ℂ) : Prop where
  /-- `τ_n = 1` -/
  τ_eq : ∀ n, 𝔗.τ n = 1
  /-- `|α_n| + |β_n| ≤ 2` -/
  αβ_le : ∀ n, n % 3 = 2 → ‖α n‖ + ‖β n‖ ≤ 2
  /-- every tail of `(α_n, β_n)` is dense in `{|a| + |b| ≤ 2}` -/
  dense : ∀ (N : ℕ) (a b : ℂ), ‖a‖ + ‖b‖ ≤ 2 → ∀ ε : ℝ, 0 < ε →
    ∃ n, N ≤ n ∧ n % 3 = 2 ∧ ‖α n - a‖ + ‖β n - b‖ < ε
  /-- the targets are `q_n = α_n + β_n z` -/
  q_eq : ∀ n, n % 3 = 2 → 𝔗.q n = C (α n) + C (β n) * X
  /-- (A.4) `η'_{n+1} = 2/(d_n + 1)` -/
  η'_eq : ∀ n, n % 3 = 2 → 𝔗.η' (n + 1) = 2 / ((𝔗.d n : ℝ) + 1)
  /-- (A.4) `Π_{n+1} = 17` -/
  Pi_eq : ∀ n, n % 3 = 2 → 𝔗.Pi (n + 1) = 17
  /-- in each step the trace norm of `T_{n+1} − D_n` is at most `2^{-n-1}` (a summable bound) -/
  trace_le : ∀ n, traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤ (1 / 2) ^ (n + 1)
  /-- the conversion steps are the grids of Proposition A.2 with standard parameters -/
  step : ∀ n, n % 3 = 2 → ∃ (Γ γ δ B : ℝ) (m : ℕ),
    StdPar (𝔗.T n) (𝔗.e n) (𝔗.ρ n) Γ m γ (𝔗.c n) (𝔗.η (n + 1)) δ B ∧
    ∃ U : 𝔗.K (n + 1) ≃ₗᵢ[ℂ] (affGrid (𝔗.T n) (𝔗.e n) (α n) (β n) 2 (𝔗.ρ n) Γ m γ (𝔗.c n)).E,
      (∀ x, U (𝔗.T (n + 1) x) =
        (affGrid (𝔗.T n) (𝔗.e n) (α n) (β n) 2 (𝔗.ρ n) Γ m γ (𝔗.c n)).S (U x)) ∧
      (∀ x, U (𝔗.D n x) = (affGrid (𝔗.T n) (𝔗.e n) (α n) (β n) 2 (𝔗.ρ n) Γ m γ (𝔗.c n)).D (U x)) ∧
      (∀ v, U (𝔗.V n v) = (affGrid (𝔗.T n) (𝔗.e n) (α n) (β n) 2 (𝔗.ρ n) Γ m γ (𝔗.c n)).J 0 v)

variable {𝔗 : Tower} {α β : ℕ → ℂ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-! ### The convergence in Theorem A.3(c) -/

/-- If the operators `D_n` are uniformly bounded along a filter and `‖D_n ι_n‖ → 0`, then `D_n → 0`
strongly. -/
theorem tendsto_zero_of_comp_embed (hι : IsEmbed 𝔗.V ι) {F : Filter ℕ} (hF : F ≤ atTop)
    (D : ℕ → H →L[ℂ] H) (R : ℝ) (hR : ∀ᶠ n in F, ‖D n‖ ≤ R) (ε : ℕ → ℝ)
    (hε : Tendsto ε F (𝓝 0)) (hD : ∀ᶠ n in F, ‖D n ∘L (ι n).toContinuousLinearMap‖ ≤ ε n) (x : H) :
    Tendsto (fun n => D n x) F (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim0 : Tendsto (fun n => ‖x - proj (ι n) x‖) F (𝓝 0) :=
    (Hyp.proj_tendsto hι x).mono_left hF
  have hb : Tendsto (fun n => R * ‖x - proj (ι n) x‖ + ε n * ‖x‖) F (𝓝 0) := by
    simpa using (hlim0.const_mul R).add (hε.mul_const ‖x‖)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [hR, hD] with n h1 h2
  have e : D n x = D n (x - proj (ι n) x) + D n (ι n (adj (ι n) x)) := by
    rw [← map_add, proj, sub_add_cancel]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_of_opNorm_le _ h1 _) ?_)
  have h3 := ContinuousLinearMap.le_of_opNorm_le _ h2 (adj (ι n) x)
  exact h3.trans (mul_le_mul_of_nonneg_left (norm_adj_le _ x) ((norm_nonneg _).trans h2))

theorem l1_affine_le (a b : ℂ) : l1 (C a + C b * X) ≤ ‖a‖ + ‖b‖ := by
  refine (Hyp.l1_add_le _ _).trans ?_
  have h := Hyp.l1_X_pow 1
  rw [pow_one] at h
  rw [Hyp.l1_C, Hyp.l1_C_mul, h, mul_one]

omit [CompleteSpace H] in
theorem aeval_affine (T : H →L[ℂ] H) (a b : ℂ) :
    aeval T (C a + C b * X) = a • (1 : H →L[ℂ] H) + b • T := by
  simp [Algebra.algebraMap_eq_smul_one]

theorem norm_affine_op_le (T : H →L[ℂ] H) (a b : ℂ) :
    ‖a • (1 : H →L[ℂ] H) + b • T‖ ≤ ‖a‖ + ‖b‖ * ‖T‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
  · rw [norm_smul]

/-- `H` has dimension at least two. -/
theorem Tower.exists_linearIndependent' {𝔗 : Tower} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) :
    ∃ x y : H, LinearIndependent ℂ ![x, y] := by
  have hx0 : ι 0 (𝔗.e 0) ≠ 0 := by
    intro h
    have := (ι 0).norm_map (𝔗.e 0)
    rw [h, norm_zero, 𝔗.norm_e_zero] at this
    exact zero_ne_one this
  obtain ⟨y, hy0, hy⟩ := Tower.exists_orthogonal ι (ι 0 (𝔗.e 0))
  refine ⟨ι 0 (𝔗.e 0), y, LinearIndependent.pair_iff.2 fun a b hab => ?_⟩
  have h1 : ⟪y, a • ι 0 (𝔗.e 0) + b • y⟫_ℂ = 0 := by rw [hab, inner_zero_right]
  rw [inner_add_right, inner_smul_right, inner_smul_right, hy, mul_zero, zero_add] at h1
  have hb : b = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd (inner_self_eq_zero.1 h) hy0
  rw [hb, zero_smul, add_zero] at hab
  exact ⟨(smul_eq_zero.1 hab).resolve_right hx0, hb⟩

theorem Tower.lt_dim (𝔗 : Tower) (n : ℕ) : n < 𝔗.d n := by
  induction n with
  | zero => exact 𝔗.d_pos 0
  | succ n ih => have := 𝔗.d_lt n; omega

/-- `‖T^{c_n}‖ ≤ 18` at the conversion levels (by (4.7) and (A.4)). -/
theorem norm_pow_c_le (h𝔗 : IsOriginalTower 𝔗 α β) (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) :
    ∀ n, n % 3 = 2 → ‖T ^ 𝔗.c n‖ ≤ 18 := by
  intro n hn
  refine (hT.conv_level_norm hι n hn).trans ?_
  rw [h𝔗.Pi_eq n hn]
  have h1 := 𝔗.τ_le (n + 1)
  have h2 := 𝔗.ηTail_le_one (n + 1)
  have h3 : max (17 : ℝ) (1 + 𝔗.τ (n + 1)) ≤ 17 := max_le le_rfl (by linarith)
  linarith

/-- **Theorem A.3(c)** (`thm:old-exact`), the convergence: along a filter of conversion levels with
`(α_n, β_n) → (a, b)`, `T^{c_n} → aI + bT` strongly-*. (By (4.6), (4.7) and (A.4): the operators
`T^{c_n} − q_n(T)` and their adjoints are bounded and tend to `0` strongly, and `q_n(T) → aI + bT` in
norm.) -/
theorem old_exact_c_conv (h𝔗 : IsOriginalTower 𝔗 α β) (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T)
    (F : Filter ℕ) (hF : F ≤ atTop) (hconv : ∀ᶠ n in F, n % 3 = 2) (a b : ℂ)
    (hα : Tendsto α F (𝓝 a)) (hβ : Tendsto β F (𝓝 b)) :
    (∀ x, Tendsto (fun n => (T ^ 𝔗.c n) x) F (𝓝 ((a • (1 : H →L[ℂ] H) + b • T) x))) ∧
    (∀ x, Tendsto (fun n => (adjoint T ^ 𝔗.c n) x) F
      (𝓝 (adjoint (a • (1 : H →L[ℂ] H) + b • T) x))) := by
  have hmem := hconv
  have hT3 := hT.norm_le_three
  set A : H →L[ℂ] H := a • (1 : H →L[ℂ] H) + b • T with hA
  -- `q_n(T) → aI + bT` in norm
  have hqA : Tendsto (fun n => ‖aeval T (𝔗.q n) - A‖) F (𝓝 0) := by
    have hb : Tendsto (fun n => ‖α n - a‖ + ‖β n - b‖ * ‖T‖) F (𝓝 0) := by
      have h1 := tendsto_iff_norm_sub_tendsto_zero.1 hα
      have h2 := tendsto_iff_norm_sub_tendsto_zero.1 hβ
      simpa using h1.add (h2.mul_const ‖T‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hmem] with n hn
    rw [h𝔗.q_eq n hn, aeval_affine, hA]
    have e : α n • (1 : H →L[ℂ] H) + β n • T - (a • (1 : H →L[ℂ] H) + b • T) =
        (α n - a) • (1 : H →L[ℂ] H) + (β n - b) • T := by
      rw [sub_smul, sub_smul]; abel
    rw [e]
    exact norm_affine_op_le T _ _
  -- bounds
  have hpow := norm_pow_c_le h𝔗 hι hT
  have hq : ∀ n, n % 3 = 2 → ‖aeval T (𝔗.q n)‖ ≤ 8 := by
    intro n hn
    rw [h𝔗.q_eq n hn, aeval_affine]
    refine (norm_affine_op_le T _ _).trans ?_
    have h1 := h𝔗.αβ_le n hn
    have h2 := norm_nonneg (α n)
    have h3 := norm_nonneg (β n)
    nlinarith [norm_nonneg T]
  have hl1 : ∀ n, n % 3 = 2 → l1 (𝔗.q n) ≤ 2 := by
    intro n hn
    rw [h𝔗.q_eq n hn]
    exact (l1_affine_le _ _).trans (h𝔗.αβ_le n hn)
  have hη0 : Tendsto 𝔗.ηTail F (𝓝 0) := 𝔗.ηTail_tendsto.mono_left hF
  have hdn := 𝔗.lt_dim
  have hη' : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) F (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [div_eq_mul_inv] using this.const_mul 2
    exact h1.mono_left hF
  constructor
  · intro x
    have h1 := tendsto_zero_of_comp_embed hι (F := F) hF
      (fun n => T ^ 𝔗.c n - aeval T (𝔗.q n)) 26
      (hmem.mono fun n hn => (norm_sub_le _ _).trans (by
        have := hpow n hn; have := hq n hn; linarith))
      (fun n => 3 * 𝔗.ηTail n) (by simpa using hη0.const_mul 3)
      (hmem.mono fun n hn => (hT.conv_level hι n hn).trans
        (mul_le_mul_of_nonneg_right (by have := hl1 n hn; linarith) (𝔗.ηTail_nonneg n))) x
    have h2 : Tendsto (fun n => (aeval T (𝔗.q n) - A) x) F (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (aeval T (𝔗.q n) - A).le_opNorm x) ?_
      simpa using hqA.mul_const ‖x‖
    have h3 := (h1.add h2).add_const (A x)
    simp only [_root_.sub_apply, sub_add_sub_cancel, sub_add_cancel, zero_add] at h3
    exact h3
  · intro x
    have h1 := tendsto_zero_of_comp_embed hι (F := F) hF
      (fun n => adjoint T ^ 𝔗.c n - adjoint (aeval T (𝔗.q n))) 26
      (hmem.mono fun n hn => (norm_sub_le _ _).trans (by
        have h1 : ‖adjoint T ^ 𝔗.c n‖ ≤ 18 := by
          rw [← adjoint_pow, LinearIsometryEquiv.norm_map]; exact hpow n hn
        have h2 : ‖adjoint (aeval T (𝔗.q n))‖ ≤ 8 := by
          rw [LinearIsometryEquiv.norm_map]; exact hq n hn
        linarith))
      (fun n => 2 / ((n : ℝ) + 1) + 3 * 𝔗.ηTail n)
      (by simpa using hη'.add (hη0.const_mul 3))
      (hmem.mono fun n hn => (hT.conv_level_adj hι n hn).trans (by
        rw [h𝔗.η'_eq n hn]
        have h1 : (2 : ℝ) / ((𝔗.d n : ℝ) + 1) ≤ 2 / ((n : ℝ) + 1) := by
          have h2 : (n : ℝ) ≤ (𝔗.d n : ℝ) := by exact_mod_cast (hdn n).le
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        have h3 := mul_le_mul_of_nonneg_right
          (show 1 + l1 (𝔗.q n) ≤ 3 by have := hl1 n hn; linarith) (𝔗.ηTail_nonneg n)
        linarith)) x
    have h2 : Tendsto (fun n => (adjoint (aeval T (𝔗.q n)) - adjoint A) x) F
        (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun n => (adjoint (aeval T (𝔗.q n)) - adjoint A).le_opNorm x) ?_
      have e : ∀ n, ‖adjoint (aeval T (𝔗.q n)) - adjoint A‖ = ‖aeval T (𝔗.q n) - A‖ := fun n => by
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      simp only [e]
      simpa using hqA.mul_const ‖x‖
    have h3 := (h1.add h2).add_const (adjoint A x)
    simp only [_root_.sub_apply, sub_add_sub_cancel, sub_add_cancel, zero_add] at h3
    exact h3

/-- Every `aI + bT` with `|a| + |b| ≤ 2` is in the strong-* closure of the powers of `T`. -/
theorem affine_mem_strongStarClosure (h𝔗 : IsOriginalTower 𝔗 α β) (hι : IsEmbed 𝔗.V ι)
    (hT : 𝔗.IsLimitOp ι T) (a b : ℂ) (hab : ‖a‖ + ‖b‖ ≤ 2) :
    a • (1 : H →L[ℂ] H) + b • T ∈ strongStarClosure (powerSet T) := by
  have key : ∀ j : ℕ, ∃ n, j ≤ n ∧ n % 3 = 2 ∧ ‖α n - a‖ + ‖β n - b‖ < 1 / ((j : ℝ) + 1) :=
    fun j => h𝔗.dense j a b hab _ (by positivity)
  choose k hk1 hk2 hk3 using key
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono hk1 tendsto_id
  have h0 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hα : Tendsto α (map k atTop) (𝓝 a) := by
    rw [tendsto_map'_iff, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h0
    have := hk3 j
    have := norm_nonneg (β (k j) - b)
    simp only [Function.comp]
    linarith
  have hβ : Tendsto β (map k atTop) (𝓝 b) := by
    rw [tendsto_map'_iff, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h0
    have := hk3 j
    have := norm_nonneg (α (k j) - a)
    simp only [Function.comp]
    linarith
  obtain ⟨h1, h2⟩ := old_exact_c_conv h𝔗 hι hT (map k atTop) hk
    (by rw [eventually_map]; exact Eventually.of_forall hk2) a b hα hβ
  rw [mem_strongStarClosure]
  intro F ε hε
  have e1 : ∀ x ∈ F, ∀ᶠ j in atTop,
      ‖(T ^ 𝔗.c (k j)) x - (a • (1 : H →L[ℂ] H) + b • T) x‖ < ε ∧
      ‖adjoint (T ^ 𝔗.c (k j)) x - adjoint (a • (1 : H →L[ℂ] H) + b • T) x‖ < ε := by
    intro x _
    have a1 := Metric.tendsto_nhds.1 (tendsto_map'_iff.1 (h1 x)) ε hε
    have a2 := Metric.tendsto_nhds.1 (tendsto_map'_iff.1 (h2 x)) ε hε
    filter_upwards [a1, a2] with j b1 b2
    rw [adjoint_pow]
    simp only [Function.comp, dist_eq_norm] at b1 b2
    exact ⟨b1, b2⟩
  obtain ⟨j, hj⟩ := ((Filter.eventually_all_finset F).2 e1).exists
  exact ⟨T ^ 𝔗.c (k j), ⟨_, rfl⟩, hj⟩

omit [CompleteSpace H] in
/-- An operator with `‖A^n‖ ≤ R` for infinitely many `n` is not topologically mixing. -/
theorem not_isTopMixing_of_frequently (A : H →L[ℂ] H) (R : ℝ) {v : H} (hv : v ≠ 0)
    (h : ∃ᶠ n : ℕ in atTop, ‖A ^ n‖ ≤ R) : ¬ IsTopMixing A := by
  intro hmix
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set R' : ℝ := max R 0 with hR'
  have hR0 : 0 ≤ R' := le_max_right _ _
  set y : H := (((R' + 2) / ‖v‖ : ℝ) : ℂ) • v with hy
  have hyn : ‖y‖ = R' + 2 := by
    rw [hy, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hev := hmix (Metric.ball 0 1) (Metric.ball y 1) Metric.isOpen_ball ⟨0, by simp⟩
    Metric.isOpen_ball ⟨y, by simp⟩
  obtain ⟨n, hn, _, ⟨u, hu, rfl⟩, hV⟩ := (h.and_eventually hev).exists
  rw [Metric.mem_ball, dist_zero_right] at hu
  rw [Metric.mem_ball, dist_eq_norm] at hV
  have h1 : ‖(A ^ n) u‖ ≤ R' * 1 :=
    ((A ^ n).le_opNorm u).trans (mul_le_mul (hn.trans (le_max_left _ _)) hu.le (norm_nonneg _) hR0)
  have h2 := norm_sub_norm_le y ((A ^ n) u)
  rw [norm_sub_rev] at hV
  linarith

/-! ### The hypotheses of Proposition 6.1 for an original tower -/

/-- The gap of row `0` of the conversion grid, transported to the tower. -/
theorem IsOriginalTower.hasGapShift (h𝔗 : IsOriginalTower 𝔗 α β) (n : ℕ) (hn : n % 3 = 2) :
    𝔗.HasGapShift n := by
  obtain ⟨Γ, γ, δ, B, m, hstd, U, hUT, hUD, hUV⟩ := h𝔗.step n hn
  have O := affine_conversion_standard (α := α n) (β := β n) (𝔗.block n) (𝔗.η_pos n)
    ((𝔗.η_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))) (h𝔗.αβ_le n hn) hstd
  have hc := hstd.c_ge
  have hg : GapShift ((affGrid (𝔗.T n) (𝔗.e n) (α n) (β n) 2 (𝔗.ρ n) Γ m γ (𝔗.c n)).Jₗᵢ (r := 0) (Nat.succ_pos m)
      (show finrank ℂ (𝔗.K n) ≤ 𝔗.c n by omega)) (affGrid (𝔗.T n) (𝔗.e n) (α n) (β n) 2 (𝔗.ρ n) Γ m γ (𝔗.c n)).D (𝔗.ρ n)
      (𝔗.c n - finrank ℂ (𝔗.K n)) :=
    O.shifts.gapShift (by
      rintro _ ⟨v, rfl⟩
      exact ⟨𝔗.T n v, (DFunLike.congr_fun O.D_J v).symm⟩) _ (fun v => ⟨v, rfl⟩) (Sum.inr 0)
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hg
  have hD : ∀ y, 𝔗.D n (U.symm y) = U.symm ((affGrid (𝔗.T n) (𝔗.e n) (α n) (β n) 2 (𝔗.ρ n) Γ m γ (𝔗.c n)).D y) := fun y => by
    apply U.injective
    rw [hUD, U.apply_symm_apply, U.apply_symm_apply]
  have hDa : ∀ y, adjoint (𝔗.D n) (U.symm y) = U.symm (adjoint (affGrid (𝔗.T n) (𝔗.e n) (α n) (β n) 2 (𝔗.ρ n) Γ m γ (𝔗.c n)).D y) := fun y => by
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right, ← U.inner_map_map, hUD, U.apply_symm_apply,
      ← ContinuousLinearMap.adjoint_inner_right, ← U.inner_map_map x, U.apply_symm_apply]
  change GapShift _ _ _ (𝔗.c n - finrank ℂ (𝔗.K n))
  refine ⟨fun i => U.symm (g i), hg1.comp_linearIsometry U.symm.toLinearIsometry, fun i v => ?_,
    fun i => ?_, fun i => ?_⟩
  · rw [← U.inner_map_map, U.apply_symm_apply, hUV]
    exact hg2 i v
  · rw [hD, hg3]
    dsimp only
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  · rw [hDa, hg4]
    dsimp only
    split_ifs
    · rw [map_smul]
    · rw [map_zero]

/-- `c_n − d_n > d_n + 1` at the conversion levels (from the last inequality of (A.5)). -/
theorem IsOriginalTower.gap_gt (h𝔗 : IsOriginalTower 𝔗 α β) (n : ℕ) (hn : n % 3 = 2) :
    𝔗.d n + 1 < 𝔗.c n - 𝔗.d n := by
  obtain ⟨Γ, γ, δ, B, m, hstd, -⟩ := h𝔗.step n hn
  have hκ := κ_nonneg (t := 𝔗.T n) (e := 𝔗.e n)
  have hκ' := κ'_nonneg (t := 𝔗.T n) (e := 𝔗.e n)
  have hd0 : (0 : ℝ) ≤ (finrank ℂ (𝔗.K n) : ℝ) := Nat.cast_nonneg _
  have hη1 : 𝔗.η (n + 1) ≤ 1 := (𝔗.η_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hγ := hstd.γ_pos
  have hδ0 : 0 ≤ δ := le_trans (by have := hstd.γ_pos; positivity) hstd.dκγ
  have hB : (2 : ℝ) ≤ B := (le_max_left _ _).trans hstd.B_ge
  have hδ1 : δ ≤ 1 := by
    refine hstd.δ_le.trans ?_
    rw [div_le_one (by positivity)]
    nlinarith
  have hρ1 := hstd.one_lt_ρ
  have hL : (96 : ℝ) ≤ 3 * ((m : ℝ) + 1) * 4 ^ (m + 1) * (κ' (𝔗.T n) (𝔗.e n) + 1) := by
    have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hstd.one_le_m
    have h4 : (16 : ℝ) ≤ 4 ^ (m + 1) := by
      calc (16 : ℝ) = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by have := hstd.one_le_m; omega)
    have h1 : (96 : ℝ) ≤ 3 * ((m : ℝ) + 1) * 4 ^ (m + 1) := by nlinarith
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 3 * ((m : ℝ) + 1) * 4 ^ (m + 1) by positivity) hκ']
  have hP : (0 : ℝ) < 𝔗.ρ n ^ (𝔗.c n - 1) := by positivity
  have hbig : (4 : ℝ) < 𝔗.ρ n ^ (𝔗.c n - 1) := by
    have h1 := hL.trans hstd.c_big
    have h2 : δ * γ * 𝔗.ρ n ^ (𝔗.c n - 1) ≤ 1 * 𝔗.ρ n ^ (𝔗.c n - 1) :=
      mul_le_mul_of_nonneg_right (by nlinarith [hstd.γ_le]) hP.le
    linarith
  have h2d : 𝔗.ρ n ^ (2 * finrank ℂ (𝔗.K n)) ≤ 4 := by
    rw [mul_comm, pow_mul]
    have := hstd.ρ_pow
    have h0 : (0 : ℝ) ≤ 𝔗.ρ n ^ finrank ℂ (𝔗.K n) := by positivity
    nlinarith
  have hlt : 2 * finrank ℂ (𝔗.K n) < 𝔗.c n - 1 := by
    by_contra hcon
    have := pow_le_pow_right₀ hρ1.le (not_lt.1 hcon)
    linarith
  change finrank ℂ (𝔗.K n) + 1 < 𝔗.c n - finrank ℂ (𝔗.K n)
  omega

theorem IsOriginalTower.specHyp (h𝔗 : IsOriginalTower 𝔗 α β) : 𝔗.SpecHyp := by
  refine ⟨h𝔗.hasGapShift, ?_, {n | n % 3 = 2}, ?_, fun n hn => hn, 17, fun n hn => ?_⟩
  · rw [tendsto_atTop]
    intro k
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop k] with n hn hconv
    have h1 := h𝔗.gap_gt n hconv
    have h2 := 𝔗.lt_dim n
    omega
  · refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨M, hM⟩
    have := hM (show 3 * M + 2 ∈ {n | n % 3 = 2} by change _ % 3 = 2; omega)
    omega
  · exact (h𝔗.Pi_eq n hn).le

/-- **Theorem A.3(a)** (`thm:old-exact`). `‖T‖ ≤ 3`; every non-zero vector is hypercyclic for `λT` and
`λT^*`, `|λ| = 1`; the strong-* closures of `{T^n}` and of `ℂ[T]` coincide; neither `T` nor `T^*` is
topologically mixing. -/
theorem old_exact_a (h𝔗 : IsOriginalTower 𝔗 α β) (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) :
    ‖T‖ ≤ 3 ∧
    (∀ lam : ℂ, ‖lam‖ = 1 → ∀ x : H, x ≠ 0 →
      Dense (Set.range fun n : ℕ => ((lam • T) ^ n) x) ∧
      Dense (Set.range fun n : ℕ => ((lam • adjoint T) ^ n) x)) ∧
    strongStarClosure (powerSet T) = strongStarClosure (polySet T) ∧
    ¬ IsTopMixing T ∧ ¬ IsTopMixing (adjoint T) := by
  have hmem := affine_mem_strongStarClosure h𝔗 hι hT
  have hcyc := (hT.universal_cyclicity hι).2.1
  obtain ⟨heq, hd, hd'⟩ := (affine_criterion T hcyc 2 (by norm_num)).2 hmem
  have hdim := Tower.exists_linearIndependent' ι
  have hfreq : ∃ᶠ m : ℕ in atTop, ‖T ^ m‖ ≤ 18 := by
    rw [frequently_atTop]
    intro N
    have hn : (3 * N + 2) % 3 = 2 := by omega
    obtain ⟨Γ, γ, δ, B, m, hstd, -⟩ := h𝔗.step _ hn
    have h1 := hstd.c_ge
    have h2 := 𝔗.lt_dim (3 * N + 2)
    exact ⟨𝔗.c (3 * N + 2), by change _ < finrank ℂ _ at h2; omega, norm_pow_c_le h𝔗 hι hT _ hn⟩
  obtain ⟨x₀, y₀, hxy⟩ := hdim
  have hx₀ : x₀ ≠ 0 := by simpa using hxy.ne_zero 0
  refine ⟨hT.norm_le_three, fun lam hlam x hx => ⟨rotation ⟨x₀, y₀, hxy⟩ T hd lam hlam x hx,
    rotation ⟨x₀, y₀, hxy⟩ (adjoint T) hd' lam hlam x hx⟩, heq,
    not_isTopMixing_of_frequently T 18 hx₀ hfreq, not_isTopMixing_of_frequently _ 18 hx₀ ?_⟩
  refine hfreq.mono fun m hm => ?_
  rwa [← adjoint_pow, LinearIsometryEquiv.norm_map]

/-- **Theorem A.3(b)** (`thm:old-exact`), first two assertions:
`σ(T) = σ_ess(T) = σ_lre(T) = closed unit disc`, and `T − z`, `T^* − z̄` are injective with dense range
for every `z`. (By Proposition 6.1, whose hypotheses are `IsOriginalTower.specHyp`.) -/
theorem old_exact_b (h𝔗 : IsOriginalTower 𝔗 α β) (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) :
    (spectrum ℂ T = Metric.closedBall (0 : ℂ) 1 ∧ essSpectrum T = Metric.closedBall 0 1 ∧
      lreSpectrum T = Metric.closedBall 0 1) ∧
    ∀ z : ℂ, Function.Injective (T - z • (1 : H →L[ℂ] H)) ∧
      DenseRange (T - z • (1 : H →L[ℂ] H)) ∧
      Function.Injective (adjoint T - (starRingEnd ℂ z) • (1 : H →L[ℂ] H)) ∧
      DenseRange (adjoint T - (starRingEnd ℂ z) • (1 : H →L[ℂ] H)) :=
  ⟨hT.spectrum_eq hι h𝔗.specHyp, hT.injective_denseRange hι⟩

/-- **Theorem A.3(b)** (`thm:old-exact`), last two assertions: `T = B + K` with `B` an orthogonal direct
sum of nilpotent operators on finite-dimensional spaces and `K` of finite trace norm, and
`‖A‖_ess = ‖A‖` for every `A ∈ C^*(T)`. (By Proposition 7.1.) -/
theorem old_exact_b_calkin (h𝔗 : IsOriginalTower 𝔗 α β) (hι : IsEmbed 𝔗.V ι)
    (hT : 𝔗.IsLimitOp ι T) :
    (∃ B K : H →L[ℂ] H, T = B + K ∧ IsOrthSumNilpotent B ∧
      traceNormInf K ≤ ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1))) ∧
    ∀ A ∈ Cstar T, essNorm A = ‖A‖ := by
  have hsum : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨B, K, h1, -, -, h4, -, -, h7, -⟩ :=
    hT.trace_calkin_a hι (fun n => (1 / 2 : ℝ) ^ n) h𝔗.trace_le hsum
  exact ⟨⟨B, K, h1, h4, h7⟩, hT.essNorm_eq hι⟩

/-! ### Proposition A.5: the variant with shrinking heads -/

section Fan

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The output of Proposition A.5 (`prop:single-fan`) for a block `(K, t, e)` of dimension `d`, a
polynomial `f`, numbers `τ, η, ξ` and a row length `c`: a space `E` of dimension `d c`, an isometry `J`,
a block `(E, S, J e)` and an operator `D` such that `JK` reduces `D` with `D J = J t`, `‖S − D‖₁ ≤ ξ`,
(2.8)–(2.11) hold, `‖S^c J − J f(t)‖ ≤ η`, `(S^*)^c J = J f(t)^*`, and
`max{1, ‖f(t)‖} ≤ ‖S^c‖ ≤ max{1, ‖f(t)‖} + η`. -/
structure FanOut (t : K →L[ℂ] K) (e : K) (f : ℂ[X]) (τ η ξ : ℝ) (c : ℕ) where
  /-- the new space `E` -/
  E : Type
  [nacg : NormedAddCommGroup E]
  [ips : InnerProductSpace ℂ E]
  [fd : FiniteDimensional ℂ E]
  /-- the copy `J` -/
  J : K →ₗᵢ[ℂ] E
  /-- the new operator `S` -/
  S : E →L[ℂ] E
  /-- the comparison operator `D` -/
  D : E →L[ℂ] E
  /-- `dim E = d c` -/
  finrank_E : finrank ℂ E = finrank ℂ K * c
  /-- `(E, S, J e)` is a block -/
  block : IsBlock S (J e)
  /-- `D J = J t` -/
  D_J : D ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L t
  /-- `J K` reduces `D`: `D† J = J t†` -/
  Dadj_J : adjoint D ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L adjoint t
  /-- `‖S − D‖₁ ≤ ξ` -/
  traceNorm_le : traceNorm (S - D) ≤ ξ
  /-- (2.8) `eq:low-diff` -/
  low_diff : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K → ‖aeval S p - aeval D p‖ ≤ η * l1 p
  /-- (2.9) `eq:low-norm` -/
  low_norm : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p‖ ≤ max ‖aeval t p‖ ((1 + τ) * l1 p) + η * l1 p
  /-- (2.10) `eq:low-inter` -/
  low_inter : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L aeval t p‖ ≤ η * l1 p
  /-- (2.10) `eq:low-inter`, adjoints -/
  low_inter_adj : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖adjoint (aeval S p) ∘L J.toContinuousLinearMap
      - J.toContinuousLinearMap ∘L adjoint (aeval t p)‖ ≤ η * l1 p
  /-- (2.11) `eq:low-comp` with the single copy head -/
  low_comp : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p - conjIso J (aeval t p)‖ ≤ (1 + τ + η) * l1 p
  /-- `‖S^c J − J f(t)‖ ≤ η` -/
  pow_inter : ‖(S ^ c) ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L aeval t f‖ ≤ η
  /-- `(S†)^c J = J f(t)†` -/
  pow_adj : (adjoint S ^ c) ∘L J.toContinuousLinearMap =
    J.toContinuousLinearMap ∘L adjoint (aeval t f)
  /-- `max{1, ‖f(t)‖} ≤ ‖S^c‖` -/
  le_norm_pow : max 1 ‖aeval t f‖ ≤ ‖S ^ c‖
  /-- `‖S^c‖ ≤ max{1, ‖f(t)‖} + η` -/
  norm_pow_le : ‖S ^ c‖ ≤ max 1 ‖aeval t f‖ + η

end Fan

end Subset
