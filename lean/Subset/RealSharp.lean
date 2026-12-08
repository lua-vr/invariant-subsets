/-
`subset.tex`, Proposition 9.1(b): Theorem 1.2(i) (`thm:main`, sharp norms) for the limit operator `R` of a
real standard tower, with `𝒜(T)` replaced by the norm closure `𝒜_ℝ(R)` of `ℝ[R]`; adapted from
`Subset/SharpNorms.lean` (`IsStandard.rat_level`, `IsStandard.main_i`), with rational targets.
-/

import Subset.RealTransfer
import Subset.SharpNorms

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed)

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The statement of **Theorem 1.2(i)** with `𝒜(T)` replaced by the norm closure `𝒜_ℝ(T)` of `ℝ[T]`
(Proposition 9.1(b)). -/
def MainIReal (T : H →L[ℂ] H) : Prop :=
  ∀ A ∈ closure (Set.range fun p : ℝ[X] => aeval T p), ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ → ℕ, StrictMono n ∧
    (∀ x, Tendsto (fun j => (T ^ (k * n j)) x) atTop (𝓝 (A x))) ∧
    (∀ x, Tendsto (fun j => (adjoint T ^ (k * n j)) x) atTop (𝓝 (adjoint A x))) ∧
    Tendsto (fun j => ‖T ^ (k * n j)‖) atTop (𝓝 (max 1 ‖A‖))

theorem aeval_ratC_eq (T : H →L[ℂ] H) (q : ℚ[X]) :
    aeval T (ratC q) = aeval T (q.map (algebraMap ℚ ℝ)) := by
  rw [ratC, show algebraMap ℚ ℂ = (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) from
    (IsScalarTower.algebraMap_eq ℚ ℝ ℂ), ← Polynomial.map_map, aeval_map_algebraMap]

/-- Every element of `𝒜_ℝ(T)` is a norm limit of operators `q(T)`, `q ∈ ℚ[X]`. -/
theorem exists_ratC_near (T : H →L[ℂ] H) {A : H →L[ℂ] H}
    (hA : A ∈ closure (Set.range fun p : ℝ[X] => aeval T p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℚ[X], ‖aeval T (ratC a) - A‖ < ε := by
  obtain ⟨_, ⟨p, rfl⟩, hpd⟩ := Metric.mem_closure_iff.1 hA (ε / 2) (half_pos hε)
  -- approximate `p(T)` by `q(T)`, `q ∈ ℚ[X]`: the map `ℚ[X] → B(H)` has dense image in `ℝ[T]`
  have hcl : (aeval T p) ∈ closure (Set.range fun q : ℚ[X] => aeval T (ratC q)) := by
    have hcont : Continuous fun c : ℕ → ℝ =>
        ∑ i ∈ Finset.range (p.natDegree + 1), c i • (T ^ i) := by
      fun_prop
    have hdense : DenseRange fun c : ℕ → ℚ => fun i => (c i : ℝ) := by
      have : DenseRange fun (c : ℕ → ℚ) => (fun i => ((c i : ℚ) : ℝ)) :=
        DenseRange.piMap (fun _ => Rat.denseRange_cast)
      exact this
    have hp : aeval T p = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • (T ^ i) := by
      rw [aeval_eq_sum_range]
    have hmem : (fun i => p.coeff i) ∈ closure (Set.range fun c : ℕ → ℚ => fun i => (c i : ℝ)) :=
      hdense.closure_eq ▸ Set.mem_univ _
    have := map_mem_closure hcont hmem (t := Set.range fun q : ℚ[X] => aeval T (ratC q)) (by
      rintro _ ⟨c, rfl⟩
      refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i (c i), ?_⟩
      simp only [aeval_ratC_eq, Polynomial.map_sum, Polynomial.map_monomial, map_sum,
        aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Rat.smul_one_eq_cast, ← Complex.coe_smul]
      norm_cast)
    simpa only [← hp] using this
  obtain ⟨_, ⟨a, rfl⟩, had⟩ := Metric.mem_closure_iff.1 hcl (ε / 2) (half_pos hε)
  refine ⟨a, ?_⟩
  rw [dist_eq_norm] at hpd had
  have t := norm_sub_le_norm_sub_add_norm_sub (aeval T (ratC a)) (aeval T p) A
  have r1 := norm_sub_rev (aeval T p) (aeval T (ratC a))
  have r2 := norm_sub_rev A (aeval T p)
  linarith

end General

/-- Proposition 6.1's hypotheses for a real standard tower (target `0` occurs infinitely often). -/
theorem RealStdTower.specHyp {ε : ℝ} (𝔯 : RealStdTower ε) : 𝔯.𝔗.SpecHyp := by
  refine ⟨𝔯.std.gapShift, ?_, {n | n % 9 = 2 ∧ 𝔯.𝔗.q n = 0}, ?_, fun n hn => ?_, 3, ?_⟩
  · rw [tendsto_atTop]
    intro k
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop k] with n hn hconv
    have := 𝔯.std.gap_ge n hconv
    omega
  · refine Set.infinite_of_forall_exists_gt fun M => ?_
    obtain ⟨n, hn1, hn2, hn3⟩ := 𝔯.rich 0 (M + 1)
    refine ⟨n, ⟨hn2, ?_⟩, by omega⟩
    rw [𝔯.std.q_two n hn2, hn3]
    simp [ratC]
  · have := hn.1
    omega
  · rintro n ⟨hn1, hn2⟩
    rw [𝔯.std.Pi_eq n (by omega), hn2, map_zero, norm_zero, dnorm_zero]
    have h1 : 𝔯.𝔗.η (n + 1) ≤ 1 := (𝔯.𝔗.η_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h3 : max (0 : ℝ) (max 1 0 + 1 / ((n : ℝ) + 1)) ≤ 2 := by
      rw [max_eq_left (zero_le_one' ℝ)]
      exact max_le (by norm_num) (by linarith)
    linarith

/-- Proof of Theorem 1.1(i), first part: for a polynomial `q` with rational coefficients (real tower) there is an
infinite set `𝔑(q)` of conversion levels along which `𝔯.R^{c_n} → q(𝔯.R)` strongly-* and
`‖𝔯.R^{c_n}‖ → max{1, ‖q(𝔯.R)‖}`. -/
theorem RealStdTower.rat_level {ε : ℝ} (𝔯 : RealStdTower ε) (a : ℚ[X]) :
    ∃ 𝔑 : Set ℕ, 𝔑.Infinite ∧ (∀ n ∈ 𝔑, n % 3 = 2) ∧
      (∀ x, Tendsto (fun n => (𝔯.R ^ 𝔯.𝔗.c n) x) (atTop ⊓ 𝓟 𝔑) (𝓝 (aeval 𝔯.R (ratC a) x))) ∧
      (∀ x, Tendsto (fun n => (adjoint 𝔯.R ^ 𝔯.𝔗.c n) x) (atTop ⊓ 𝓟 𝔑)
        (𝓝 (adjoint (aeval 𝔯.R (ratC a)) x))) ∧
      Tendsto (fun n => ‖𝔯.R ^ 𝔯.𝔗.c n‖) (atTop ⊓ 𝓟 𝔑) (𝓝 (max 1 ‖aeval 𝔯.R (ratC a)‖)) := by
  set q := ratC a with hq
  have hS := 𝔯.specHyp
  obtain ⟨hlow, hpow⟩ := 𝔯.hR.spectral_lower 𝔯.hι hS
  set 𝔑 : Set ℕ := {n | n % 9 = 2 ∧ 𝔯.qt n = a ∧ q.natDegree < 𝔯.𝔗.d n} with h𝔑
  have hdn : ∀ n, n < 𝔯.𝔗.d n := by
    intro n
    induction n with
    | zero => exact 𝔯.𝔗.d_pos 0
    | succ n ih => have := 𝔯.𝔗.d_lt n; omega
  have hinf : 𝔑.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun M => ?_
    obtain ⟨n, hn1, hn2, hn3⟩ := 𝔯.rich a (max (M + 1) q.natDegree)
    have := hdn n
    exact ⟨n, ⟨hn2, hn3, by have := le_max_right (M + 1) q.natDegree; omega⟩,
      by have := le_max_left (M + 1) q.natDegree; omega⟩
  have hconv : ∀ n ∈ 𝔑, n % 3 = 2 := fun n hn => by have := hn.1; omega
  have hqn : ∀ n ∈ 𝔑, 𝔯.𝔗.q n = q := by
    rintro n ⟨hn1, hn2, hn3⟩
    rw [𝔯.std.q_two n hn1, hn2, if_pos hn3]
  have : NeBot (atTop ⊓ 𝓟 𝔑) :=
    frequently_mem_iff_neBot.1 (Nat.frequently_atTop_iff_infinite.2 hinf)
  have hmem : ∀ᶠ n in atTop ⊓ 𝓟 𝔑, n ∈ 𝔑 :=
    eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
  have hη0 : Tendsto (fun n => 𝔯.𝔗.η (n + 1)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (𝔯.𝔗.η_pos n).le) 𝔯.𝔗.η_le
      ((tendsto_add_atTop_iff_nat 1).2
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  have hη' : Tendsto (fun n => 𝔯.𝔗.η' (n + 1)) (atTop ⊓ 𝓟 𝔑) (𝓝 0) := by
    refine (hη0.mono_left inf_le_left).congr' ?_
    filter_upwards [hmem] with n hn
    rw [𝔯.std.η'_eq n (hconv n hn)]
  have hinv : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hPiB : ∃ R : ℝ, ∀ n ∈ 𝔑, 𝔯.𝔗.Pi (n + 1) ≤ R := by
    refine ⟨max (‖aeval 𝔯.R q‖ + l1 q) (max 1 (dnorm q) + 1) + 1, fun n hn => ?_⟩
    rw [𝔯.std.Pi_eq n (hconv n hn), hqn n hn]
    have h1 := 𝔯.hR.norm_aeval_level_le 𝔯.hι n q hn.2.2.le
    have h2 : 𝔯.𝔗.ηTail n * l1 q ≤ l1 q :=
      mul_le_of_le_one_left (l1_nonneg q) (𝔯.𝔗.ηTail_le_one n)
    have h4 : 𝔯.𝔗.η (n + 1) ≤ 1 :=
      (𝔯.𝔗.η_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))
    exact add_le_add (max_le_max (by linarith) (by linarith [hinv n])) h4
  obtain ⟨c1, c2, -⟩ := 𝔯.hR.conv_limit 𝔯.hι q 𝔑 hinf hconv hqn hη' hPiB
  refine ⟨𝔑, hinf, hconv, c1, c2, ?_⟩
  rw [tendsto_order]
  refine ⟨fun r hr => eventually_lt_norm_pow 𝔯.R hpow _ _ _ c1 r hr, fun r hr => ?_⟩
  -- the upper bound, from (4.8) `eq:taper-limitnorm`
  set M := max 1 ‖aeval 𝔯.R q‖ with hM
  set δ := (r - M) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have e1 : ∀ᶠ n in atTop, 𝔯.𝔗.ηTail n < δ := 𝔯.𝔗.ηTail_tendsto.eventually (gt_mem_nhds hδ0)
  have e2 : ∀ᶠ n in atTop, 𝔯.𝔗.ηTail n * l1 q < δ := by
    have := 𝔯.𝔗.ηTail_tendsto.mul_const (l1 q)
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds hδ0)
  have e3 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ0)
  filter_upwards [hmem, e1.filter_mono inf_le_left, e2.filter_mono inf_le_left,
    e3.filter_mono inf_le_left] with n hn h1 h2 h3
  have hb := 𝔯.hR.taper_limitnorm 𝔯.hι n (hconv n hn) _ (𝔯.std.Pi_eq n (hconv n hn))
  rw [hqn n hn] at hb
  have hτ : 𝔯.𝔗.τ (n + 1) ≤ 1 / ((n : ℝ) + 1) := by
    rw [𝔯.std.τ_eq]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [𝔯.std.ε_le, 𝔯.std.ε_pos]
  have hd := hlow q
  have h1M : 1 ≤ M := le_max_left _ _
  have hqM : ‖aeval 𝔯.R q‖ ≤ M := le_max_right _ _
  have : max (max (‖aeval 𝔯.R q‖ + 𝔯.𝔗.ηTail n * l1 q) (max 1 (dnorm q) + 1 / ((n : ℝ) + 1)))
      (1 + 𝔯.𝔗.τ (n + 1)) ≤ M + δ :=
    max_le (max_le (by linarith) (by linarith [max_le h1M (hd.trans hqM)])) (by linarith)
  have hr4 : r = M + 4 * δ := by rw [hδ]; ring
  linarith

/-- **Theorem 1.1(i)** (`thm:main`) for the limit operator `𝔯.R` of a standard tower. -/
theorem RealStdTower.main_i {ε : ℝ} (𝔯 : RealStdTower ε) : MainIReal 𝔯.R := by
  intro A hA k hk
  haveI := Tower.separableSpace_of_embed 𝔯.hι
  have : Nonempty L2C := ⟨0⟩
  set xs : ℕ → L2C := TopologicalSpace.denseSeq L2C with hxs
  have hdense : DenseRange xs := TopologicalSpace.denseRange_denseSeq L2C
  -- polynomials `q^{(j)}` with coefficients in `ℚ + iℚ` and `‖q^{(j)}(𝔯.R) − A‖ < 1/(j+1)`
  choose a ha using fun j : ℕ =>
    exists_ratC_near 𝔯.R hA (show 0 < 1 / ((j : ℝ) + 1) by positivity)
  set Q : ℕ → L2C →L[ℂ] L2C := fun j => aeval 𝔯.R (ratC (a j)) with hQ
  -- the exponents
  let Good : ℕ → ℕ → Prop := fun j e =>
    (∀ i ∈ Finset.range (j + 1), ‖(𝔯.R ^ e) (xs i) - Q j (xs i)‖ < 1 / ((j : ℝ) + 1) ∧
      ‖(adjoint 𝔯.R ^ e) (xs i) - adjoint (Q j) (xs i)‖ < 1 / ((j : ℝ) + 1)) ∧
    |‖𝔯.R ^ e‖ - max 1 ‖Q j‖| < 1 / ((j : ℝ) + 1)
  have step : ∀ j L : ℕ, ∃ m : ℕ, L < m ∧ Good j (k * m) := by
    intro j L
    obtain ⟨𝔑, hinf, hconv, c1, c2, c3⟩ := 𝔯.rat_level (a j)
    have : NeBot (atTop ⊓ 𝓟 𝔑) :=
      frequently_mem_iff_neBot.1 (Nat.frequently_atTop_iff_infinite.2 hinf)
    have hmem : ∀ᶠ n in atTop ⊓ 𝓟 𝔑, n ∈ 𝔑 :=
      eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have e1 : ∀ᶠ n in atTop ⊓ 𝓟 𝔑, ∀ i ∈ Finset.range (j + 1),
        ‖(𝔯.R ^ 𝔯.𝔗.c n) (xs i) - Q j (xs i)‖ < 1 / ((j : ℝ) + 1) ∧
        ‖(adjoint 𝔯.R ^ 𝔯.𝔗.c n) (xs i) - adjoint (Q j) (xs i)‖ < 1 / ((j : ℝ) + 1) := by
      rw [eventually_all_finset]
      intro i _
      have t1 := (tendsto_iff_norm_sub_tendsto_zero.1 (c1 (xs i))).eventually (gt_mem_nhds hpos)
      have t2 := (tendsto_iff_norm_sub_tendsto_zero.1 (c2 (xs i))).eventually (gt_mem_nhds hpos)
      filter_upwards [t1, t2] with n u v using ⟨u, v⟩
    have e2 : ∀ᶠ n in atTop ⊓ 𝓟 𝔑, |‖𝔯.R ^ 𝔯.𝔗.c n‖ - max 1 ‖Q j‖| < 1 / ((j : ℝ) + 1) := by
      have := (Metric.tendsto_nhds.1 c3) _ hpos
      simpa only [Real.dist_eq] using this
    have e3 : ∀ᶠ n in atTop ⊓ 𝓟 𝔑, max k (k * L + 1) ≤ n :=
      (eventually_ge_atTop _).filter_mono inf_le_left
    obtain ⟨n, hn, h1, h2, h3⟩ := (hmem.and (e1.and (e2.and e3))).exists
    have hkn : k ≤ n := (le_max_left _ _).trans h3
    have hkL : k * L + 1 ≤ n := (le_max_right _ _).trans h3
    have hdvd : k ∣ 𝔯.𝔗.c n :=
      (Nat.dvd_factorial (by omega) hkn).trans (𝔯.std.fac_dvd n (hconv n hn))
    obtain ⟨m, hm⟩ := hdvd
    have hcn : n ≤ 𝔯.𝔗.c n := by have := 𝔯.std.gap_ge n (hconv n hn); omega
    refine ⟨m, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      have : k * m ≤ k * L := Nat.mul_le_mul_left k hcon
      omega
    · rw [← hm]
      exact ⟨h1, h2⟩
  choose f hf using step
  obtain ⟨n, hn_zero, hn_succ⟩ : ∃ n : ℕ → ℕ, n 0 = f 0 0 ∧ ∀ j, n (j + 1) = f (j + 1) (n j) :=
    ⟨fun j => Nat.rec (f 0 0) (fun j prev => f (j + 1) prev) j, rfl, fun _ => rfl⟩
  have hmono : StrictMono n := strictMono_nat_of_lt_succ fun j => by
    rw [hn_succ]; exact (hf (j + 1) (n j)).1
  have hgood : ∀ j, Good j (k * n j) := by
    intro j
    cases j with
    | zero => rw [hn_zero]; exact (hf 0 0).2
    | succ j => rw [hn_succ]; exact (hf (j + 1) (n j)).2
  have hlim : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hQA : ∀ j, ‖Q j - A‖ < 1 / ((j : ℝ) + 1) := ha
  clear_value Q
  have hinv : ∀ j : ℕ, 1 / ((j : ℝ) + 1) ≤ 1 := fun j => by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  -- the norms
  have hnormdiff : ∀ j, |‖𝔯.R ^ (k * n j)‖ - max 1 ‖A‖| ≤ 2 * (1 / ((j : ℝ) + 1)) := by
    intro j
    have h1 := (hgood j).2
    have h2a : |‖Q j‖ - ‖A‖| ≤ ‖Q j - A‖ := abs_norm_sub_norm_le (Q j) A
    have h2b : |max 1 ‖Q j‖ - max 1 ‖A‖| ≤ |‖Q j‖ - ‖A‖| := by
      rw [max_comm 1, max_comm 1]; exact abs_max_sub_max_le_abs ‖Q j‖ ‖A‖ 1
    have h2 : |max 1 ‖Q j‖ - max 1 ‖A‖| ≤ ‖Q j - A‖ := h2b.trans h2a
    have h3 := abs_sub_le ‖𝔯.R ^ (k * n j)‖ (max 1 ‖Q j‖) (max 1 ‖A‖)
    linarith [hQA j]
  have hnorm : Tendsto (fun j => ‖𝔯.R ^ (k * n j)‖) atTop (𝓝 (max 1 ‖A‖)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun j : ℕ => 2 * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hlim.const_mul 2
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) h0
    rw [Real.dist_eq]
    exact hnormdiff j
  have hbdd : ∀ j, ‖𝔯.R ^ (k * n j)‖ ≤ max 1 ‖A‖ + 2 := fun j => by
    have := (abs_le.1 (hnormdiff j)).2
    linarith [hinv j]
  have hbdd' : ∀ j, ‖adjoint 𝔯.R ^ (k * n j)‖ ≤ max 1 ‖A‖ + 2 := fun j => by
    rw [← adjoint_pow', LinearIsometryEquiv.norm_map]; exact hbdd j
  refine ⟨n, hmono, tendsto_of_dense_bounded _ A _ hbdd xs hdense fun i => ?_,
    tendsto_of_dense_bounded _ (adjoint A) _ hbdd' xs hdense fun i => ?_, hnorm⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun j : ℕ => (1 + ‖xs i‖) * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hlim.const_mul (1 + ‖xs i‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop i] with j hj
    have h1 := ((hgood j).1 i (Finset.mem_range.2 (by omega))).1
    have h2 : ‖Q j (xs i) - A (xs i)‖ ≤ 1 / ((j : ℝ) + 1) * ‖xs i‖ :=
      (Q j - A).le_of_opNorm_le (hQA j).le (xs i)
    have := norm_sub_le_norm_sub_add_norm_sub ((𝔯.R ^ (k * n j)) (xs i)) (Q j (xs i)) (A (xs i))
    linarith
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun j : ℕ => (1 + ‖xs i‖) * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hlim.const_mul (1 + ‖xs i‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop i] with j hj
    have h1 := ((hgood j).1 i (Finset.mem_range.2 (by omega))).2
    have hadj : ‖adjoint (Q j) - adjoint A‖ ≤ 1 / ((j : ℝ) + 1) := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]; exact (hQA j).le
    have h2 : ‖adjoint (Q j) (xs i) - adjoint A (xs i)‖ ≤ 1 / ((j : ℝ) + 1) * ‖xs i‖ :=
      (adjoint (Q j) - adjoint A).le_of_opNorm_le hadj (xs i)
    have := norm_sub_le_norm_sub_add_norm_sub ((adjoint 𝔯.R ^ (k * n j)) (xs i))
      (adjoint (Q j) (xs i)) (adjoint A (xs i))
    linarith

end Subset
