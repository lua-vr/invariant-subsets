/-
§8.e of `subset.tex` (`sec:parameter-order`, one tower for all the statements) and the deductions of
Theorem 1.1(iii) and Theorem 1.2(iv),(v) (end of §8.d).

* `Tower.IsLimitOp.main_iii`       : Theorem 1.1(iii) for the limit operator of a tower with return levels;
* `Tower.IsLimitOp.structure_iv`   : Theorem 1.2(iv), given `T^{n_j} → 0` strongly-* (Theorem 1.1(i), `A = 0`);
* `Tower.IsLimitOp.structure_v`    : Theorem 1.2(v);
* `exists_returns_tower`           : §8.e restricted to the requirements of §8: there is a standard tower
  with return levels (and with target `0` at infinitely many levels `n ≡ 2 mod 9`); the full form is
  `exists_standard_returns_tower` (`Subset/ReturnsTower.lean`);
* `exists_operator_iii_iv_v`       : an operator on `ℓ²(ℕ, ℂ)` with the properties 1.1(iii), 1.2(iv),(v).
-/

import Subset.Disjoint
import Subset.Pairs
import Subset.Density
import Subset.Visits
import Subset.ReturnsTower

open Polynomial Module Filter Topology MeasureTheory
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (IsEmbed)

namespace Tower

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- **Theorem 1.1(iii)** (`thm:main`) for the limit operator `T` of a tower with return levels:
`T` and `T†` are weakly mixing, and neither is topologically mixing; there is a dense `G_δ` set `G`
such that for every `x ∈ G`, each `B ∈ {T, T†}` and all integers `1 ≤ r_1 < ⋯ < r_p` the sequence
`(B^{r_1 n} x, …, B^{r_p n} x)_{n ≥ 0}` is dense in `H^p`. -/
theorem IsLimitOp.main_iii (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (R : 𝔗.Returns) :
    WeaklyMixing T ∧ WeaklyMixing (adjoint T) ∧ ¬ IsTopMixing T ∧ ¬ IsTopMixing (adjoint T) ∧
    ∃ G : Set H, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, ∀ B : H →L[ℂ] H, B = T ∨ B = adjoint T →
      ∀ (p : ℕ) (r : Fin p → ℕ), (∀ i, 1 ≤ r i) → StrictMono r →
        Dense (Set.range fun n : ℕ => fun i : Fin p => (B ^ (r i * n)) x) := by
  obtain ⟨G, hG, hGd, hGx⟩ := hT.disjoint_powers_a hι R
  refine ⟨(hT.weaklyMixing hι R (Or.inl rfl)).1, (hT.weaklyMixing hι R (Or.inr rfl)).1,
    hT.not_topMixing hι R (Or.inl rfl), hT.not_topMixing hι R (Or.inr rfl), G, hG, hGd, ?_⟩
  intro x hx B hB p r hr1 hr
  have := hGx x hx B hB p r hr1 hr
  simpa only [DisjHC, pow_mul] using this

/-- A sequence `n_j → ∞` with `T^{n_j} → 0` strongly-* (Theorem 1.1(i) with `A = 0`), from
infinitely many conversion levels with target `0`, bounded `Π_{n+1}` and `c_n ≥ n` (in a standard
tower `c_n - d_n ≥ n`). -/
theorem IsLimitOp.exists_null_powers (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T)
    (h0 : {n | n % 3 = 2 ∧ 𝔗.q n = 0 ∧ 𝔗.η' (n + 1) = 𝔗.η (n + 1) ∧ 𝔗.Pi (n + 1) ≤ 2 ∧ n ≤ 𝔗.c n}.Infinite) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ (∀ x, Tendsto (fun j => (T ^ n j) x) atTop (𝓝 0)) ∧
      ∀ x, Tendsto (fun j => (adjoint T ^ n j) x) atTop (𝓝 0) := by
  set 𝔑 : Set ℕ :=
    {n | n % 3 = 2 ∧ 𝔗.q n = 0 ∧ 𝔗.η' (n + 1) = 𝔗.η (n + 1) ∧ 𝔗.Pi (n + 1) ≤ 2 ∧ n ≤ 𝔗.c n}
    with h𝔑
  have hη' : Tendsto (fun n => 𝔗.η' (n + 1)) (atTop ⊓ 𝓟 𝔑) (𝓝 0) := by
    have h1 : Tendsto (fun n => 𝔗.η (n + 1)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (𝔗.η_pos n).le) (fun n => 𝔗.η_le n) ?_
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    refine (h1.mono_left inf_le_left).congr' ?_
    filter_upwards [eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)] with n hn
    exact hn.2.2.1.symm
  obtain ⟨hs, hsa, -⟩ := hT.conv_limit hι 0 𝔑 h0 (fun n hn => hn.1) (fun n hn => hn.2.1) hη'
    ⟨2, fun n hn => hn.2.2.2.1⟩
  simp only [map_zero, ContinuousLinearMap.zero_apply] at hs hsa
  set φ : ℕ → ℕ := Nat.nth (· ∈ 𝔑) with hφ
  have hφm : StrictMono φ := Nat.nth_strictMono h0
  have hφ𝔑 : ∀ j, φ j ∈ 𝔑 := fun j => Nat.nth_mem_of_infinite h0 j
  have hφt : Tendsto φ atTop (atTop ⊓ 𝓟 𝔑) :=
    tendsto_inf.2 ⟨hφm.tendsto_atTop, tendsto_principal.2 (Eventually.of_forall hφ𝔑)⟩
  refine ⟨fun j => 𝔗.c (φ j), ?_, fun x => (hs x).comp hφt, fun x => (hsa x).comp hφt⟩
  exact tendsto_atTop_mono (fun j => (hφ𝔑 j).2.2.2.2) hφm.tendsto_atTop

end Tower

/-- **Theorem 1.2(iv)** (`thm:structure`) for an operator `T` on a separable Hilbert space with
`T^{n_j} → 0` strongly-* for some `n_j → ∞`: let `B ∈ {T, T†}` and let `Ω` be a ball whose closure
does not contain `0` (a closed ball `B̄(v, r)` with `r < ‖v‖`, or any subset of it). The upper Banach
density of `{n : B^n x ∈ Ω}` is zero, uniformly in `x`; and the only `B`-invariant Borel probability
measure is the point mass at `0`. -/
theorem structure_iv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (T : H →L[ℂ] H) (n : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (h0 : ∀ x, Tendsto (fun j => (T ^ n j) x) atTop (𝓝 0))
    (h0' : ∀ x, Tendsto (fun j => (adjoint T ^ n j) x) atTop (𝓝 0))
    (B : H →L[ℂ] H) (hB : B = T ∨ B = adjoint T) :
    (∀ (v : H) (r : ℝ), r < ‖v‖ → ∀ Ω ⊆ Metric.closedBall v r,
      Tendsto (supVisits B Ω) atTop (𝓝 0) ∧ ∀ x, upperBanachDensity {s | (B ^ s) x ∈ Ω} = 0) ∧
    ∀ μ : Measure H, IsProbabilityMeasure μ → (Measure.map B μ = μ ↔ μ = Measure.dirac 0) := by
  have hB0 : ∀ x, Tendsto (fun j => (adjoint B ^ n j) x) atTop (𝓝 0) := by
    rcases hB with rfl | rfl
    · exact h0'
    · simpa only [ContinuousLinearMap.adjoint_adjoint] using h0
  have hball : ∀ (v : H) (r : ℝ), r < ‖v‖ → ∀ Ω ⊆ Metric.closedBall v r,
      Tendsto (supVisits B Ω) atTop (𝓝 0) :=
    fun v r hr Ω hΩ => sparse_visits_ball B n hn hB0 v r hr Ω hΩ
  refine ⟨fun v r hr Ω hΩ => ⟨hball v r hr Ω hΩ, fun x =>
    upperBanachDensity_visits_eq_zero B Ω (hball v r hr Ω hΩ) x⟩, fun μ hμ => ⟨fun h => ?_, ?_⟩⟩
  · haveI := hμ
    exact invariant_measure_eq_dirac B (fun v r hr => hball v r hr _ subset_rfl) μ h
  · rintro rfl
    rw [Measure.map_dirac' B.measurable, map_zero]

namespace Tower

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- **Theorem 1.2(v)** (`thm:structure`) for the limit operator of a tower with return levels: there
are a dense linear subspace `𝒟` and disjoint sets `E, F ⊆ ℕ` of upper density one such that for every
non-zero `x ∈ 𝒟`: `‖T^j x‖ → 0`, `‖(T†)^j x‖ → ∞` (`j ∈ E`) and `‖T^j x‖ → ∞`, `‖(T†)^j x‖ → 0`
(`j ∈ F`). -/
theorem IsLimitOp.structure_v (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (R : 𝔗.Returns) :
    ∃ (𝒟 : Submodule ℂ H) (E F : Set ℕ), Dense (𝒟 : Set H) ∧ Disjoint E F ∧
      upperDensity E = 1 ∧ upperDensity F = 1 ∧ ∀ x ∈ 𝒟, x ≠ 0 →
        Tendsto (fun j => ‖(T ^ j) x‖) (atTop ⊓ 𝓟 E) (𝓝 0) ∧
        Tendsto (fun j => ‖(adjoint T ^ j) x‖) (atTop ⊓ 𝓟 E) atTop ∧
        Tendsto (fun j => ‖(T ^ j) x‖) (atTop ⊓ 𝓟 F) atTop ∧
        Tendsto (fun j => ‖(adjoint T ^ j) x‖) (atTop ⊓ 𝓟 F) (𝓝 0) :=
  ⟨dom ι, R.E, R.F, dense_dom hι, hT.opposite_density_sets hι R⟩

end Tower

/-- `‖0‖_𝔻 = 0` (as `dnorm_zero` of `Subset/Spectrum.lean`, which is not imported here). -/
private theorem dnorm_zero_aux' : dnorm (0 : ℂ[X]) = 0 := by
  have : (fun z : ℂ => ‖(0 : ℂ[X]).eval z‖) '' Metric.closedBall (0 : ℂ) 1 = {0} := by
    ext r
    simp only [eval_zero, norm_zero, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, by simp, h.symm⟩⟩
  rw [dnorm, this, csSup_singleton]

/-- In a standard tower whose sequence of targets is rich, the target `0` occurs at infinitely many
levels `n ≡ 2 mod 9`, and at these levels `Π_{n+1} ≤ 2` and `c_n ≥ n`: the hypothesis of
`IsLimitOp.exists_null_powers`. -/
theorem Tower.IsStandard.null_levels {𝔗 : Tower} {ε : ℝ} {qt : ℕ → ℂ[X]} (hstd : 𝔗.IsStandard ε qt)
    (hqt : IsRichSeq qt) :
    {n | n % 3 = 2 ∧ 𝔗.q n = 0 ∧ 𝔗.η' (n + 1) = 𝔗.η (n + 1) ∧ 𝔗.Pi (n + 1) ≤ 2 ∧
      n ≤ 𝔗.c n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  obtain ⟨n, hn1, hn2, hn3⟩ := hqt 0 (M + 1)
  have hq : 𝔗.q n = 0 := by
    have h0 : ratPoly 0 = 0 := by simp [ratPoly]
    rw [hstd.q_two n hn2, hn3, h0]
    exact ite_self 0
  have hconv : n % 3 = 2 := by omega
  refine ⟨n, ⟨hconv, hq, hstd.η'_eq n hconv, ?_, ?_⟩, by omega⟩
  · rw [hstd.Pi_eq n hconv, hq, map_zero, norm_zero, dnorm_zero_aux']
    have h1 : 𝔗.η (n + 1) ≤ 1 / 2 := by
      have := hstd.η_le_ε n
      have h8 : (1 / 2 : ℝ) ^ (n + 3) ≤ 1 / 2 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (by omega) |>.trans (by norm_num)
      have hε0 := hstd.ε_pos
      have hε1 := hstd.ε_le
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 3)]
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h3 : max (0 : ℝ) (max 1 0 + 1 / ((n : ℝ) + 1)) ≤ 3 / 2 := by
      rw [max_eq_left (zero_le_one' ℝ)]
      exact max_le (by norm_num) (by linarith)
    linarith
  · have := hstd.gap_ge n hconv
    omega

/-- §8.e (`sec:parameter-order`), restricted to the requirements of §8 (and §6.a): for
`ε ∈ (0, 1]` there is a tower with `τ_n = ε/(3n+3)`, `η_{n+1} ≤ ε 2^{-n-3}`, with return levels as in
§8.a, and with target `q_n = 0` (and `Π_{n+1} ≤ 2`) at infinitely many levels `n ≡ 2 mod 9`.
This is a consequence of `exists_standard_returns_tower` (`Subset/ReturnsTower.lean`), which gives
one standard tower with return levels and with all the free choices of §5.b. -/
theorem exists_returns_tower (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ 𝔗 : Tower, (∀ n : ℕ, 𝔗.τ n = ε / (3 * n + 3)) ∧
      (∀ n : ℕ, 𝔗.η (n + 1) ≤ ε * (1 / 2) ^ (n + 3)) ∧ Nonempty 𝔗.Returns ∧
      {n | n % 3 = 2 ∧ 𝔗.q n = 0 ∧ 𝔗.η' (n + 1) = 𝔗.η (n + 1) ∧ 𝔗.Pi (n + 1) ≤ 2 ∧ n ≤ 𝔗.c n}.Infinite := by
  obtain ⟨qt, hqt⟩ := exists_richSeq
  obtain ⟨𝔗, hstd, hR, -⟩ := exists_standard_returns_tower ε hε hε1 qt
    { ηb := fun _ => 1, ξb := fun _ _ => 1, ηZ := fun _ _ _ _ _ _ _ => 1
      ξZ := fun _ _ _ _ _ _ _ => 1, cdiv := fun _ => 1, cmin := fun _ _ => 0
      ηb_pos := fun _ => one_pos, ξb_pos := fun _ _ => one_pos
      ηZ_pos := fun _ _ _ _ _ _ _ => one_pos, ξZ_pos := fun _ _ _ _ _ _ _ => one_pos
      cdiv_pos := fun _ => one_pos }
  exact ⟨𝔗, hstd.τ_eq, hstd.η_le_ε, hR, hstd.null_levels hqt⟩

/-- An operator on `ℓ²(ℕ, ℂ)` with the properties of Theorem 1.1(iii) and Theorem 1.2(iv),(v)
(and `‖T‖ < 1 + ε`). -/
theorem exists_operator_iii_iv_v (ε : ℝ) (hε : 0 < ε) :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2, ‖T‖ < 1 + ε ∧
      -- 1.1(iii)
      (WeaklyMixing T ∧ WeaklyMixing (adjoint T) ∧ ¬ IsTopMixing T ∧ ¬ IsTopMixing (adjoint T) ∧
        ∃ G : Set (lp (fun _ : ℕ => ℂ) 2), IsGδ G ∧ Dense G ∧ ∀ x ∈ G,
          ∀ B : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2, B = T ∨ B = adjoint T →
          ∀ (p : ℕ) (r : Fin p → ℕ), (∀ i, 1 ≤ r i) → StrictMono r →
            Dense (Set.range fun n : ℕ => fun i : Fin p => (B ^ (r i * n)) x)) ∧
      -- 1.2(iv)
      (∀ B : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2, B = T ∨ B = adjoint T →
        (∀ (v : lp (fun _ : ℕ => ℂ) 2) (r : ℝ), r < ‖v‖ → ∀ Ω ⊆ Metric.closedBall v r,
          Tendsto (supVisits B Ω) atTop (𝓝 0) ∧
            ∀ x, upperBanachDensity {s | (B ^ s) x ∈ Ω} = 0) ∧
        ∀ (_ : MeasurableSpace (lp (fun _ : ℕ => ℂ) 2)) (_ : BorelSpace (lp (fun _ : ℕ => ℂ) 2))
          (μ : Measure (lp (fun _ : ℕ => ℂ) 2)), IsProbabilityMeasure μ →
            (Measure.map B μ = μ ↔ μ = Measure.dirac 0)) ∧
      -- 1.2(v)
      ∃ (𝒟 : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2)) (E F : Set ℕ),
        Dense (𝒟 : Set (lp (fun _ : ℕ => ℂ) 2)) ∧ Disjoint E F ∧
        upperDensity E = 1 ∧ upperDensity F = 1 ∧ ∀ x ∈ 𝒟, x ≠ 0 →
          Tendsto (fun j => ‖(T ^ j) x‖) (atTop ⊓ 𝓟 E) (𝓝 0) ∧
          Tendsto (fun j => ‖(adjoint T ^ j) x‖) (atTop ⊓ 𝓟 E) atTop ∧
          Tendsto (fun j => ‖(T ^ j) x‖) (atTop ⊓ 𝓟 F) atTop ∧
          Tendsto (fun j => ‖(adjoint T ^ j) x‖) (atTop ⊓ 𝓟 F) (𝓝 0) := by
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  obtain ⟨𝔗, hτ, hη, ⟨R⟩, hzero⟩ := exists_returns_tower ε' hε'0 (min_le_right _ _)
  obtain ⟨ι, hι⟩ := 𝔗.exists_embed
  obtain ⟨T, hT, h1, h2⟩ := 𝔗.limit_a ι hι
  haveI := Tower.secondCountable_of_embed hι
  obtain ⟨n, hn, hn0, hn0'⟩ := hT.exists_null_powers hι hzero
  refine ⟨T, ?_, hT.main_iii hι R, ?_, hT.structure_v hι R⟩
  · have hτ0 : 𝔗.τ 0 = ε' / 3 := by rw [hτ 0]; norm_num
    have hs1 : Summable fun j : ℕ => 𝔗.η (0 + 1 + j) := summable_tail 𝔗.η_nonneg' 𝔗.η_le 0
    have hs2 : Summable fun j : ℕ => ε' * (1 / 8) * (1 / 2 : ℝ) ^ j :=
      summable_geometric_two.mul_left _
    have hle : 𝔗.ηTail 0 ≤ ∑' j : ℕ, ε' * (1 / 8) * (1 / 2 : ℝ) ^ j := by
      refine hs1.tsum_le_tsum (fun j => ?_) hs2
      rw [show 0 + 1 + j = j + 1 by ring]
      refine (hη j).trans (le_of_eq ?_)
      rw [pow_add]; ring
    rw [tsum_mul_left, tsum_geometric_two] at hle
    have : ε' ≤ ε := min_le_left _ _
    linarith
  · intro B hB
    refine ⟨fun v r hr Ω hΩ => ?_, fun ms bs μ hμ => ?_⟩
    · letI : MeasurableSpace (lp (fun _ : ℕ => ℂ) 2) := borel _
      haveI : BorelSpace (lp (fun _ : ℕ => ℂ) 2) := ⟨rfl⟩
      exact (structure_iv T n hn hn0 hn0' B hB).1 v r hr Ω hΩ
    · exact (structure_iv T n hn hn0 hn0' B hB).2 μ hμ

end Subset
