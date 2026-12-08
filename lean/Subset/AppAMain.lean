/-
Appendix A of `subset.tex`: Theorem A.3 (`thm:old-exact`) as one existence statement.

* `exists_old_exact_all` : there are a sequence `(α_n, β_n)` in `{|a| + |b| ≤ 2}` every tail of which
  (along the conversion levels `n ≡ 2 mod 3`) is dense in this set, conversion exponents `c_n`, and one
  operator `T` on `ℓ²` with all the properties (a)–(d) of Theorem A.3.
-/

import Subset.AppALimitC
import Subset.AppAExists

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

local notation "ℓ²" => lp (fun _ : ℕ => ℂ) 2

/-- **Theorem A.3** (`thm:old-exact`), (a)–(d), for one operator: the limit operator `T` (on `ℓ²`) of an
original tower with the targets `α_n + β_n z` and the conversion exponents `c_n` (conversion levels:
`n ≡ 2 mod 3`). "Along conversion levels" is: along an infinite set `𝔑` of conversion levels. -/
theorem exists_old_exact_all :
    ∃ (α β : ℕ → ℂ) (c : ℕ → ℕ) (T : ℓ² →L[ℂ] ℓ²),
      -- the sequence `(α_n, β_n)`
      (∀ n, ‖α n‖ + ‖β n‖ ≤ 2) ∧
      (∀ (N : ℕ) (a b : ℂ), ‖a‖ + ‖b‖ ≤ 2 → ∀ ε : ℝ, 0 < ε →
        ∃ n, N ≤ n ∧ n % 3 = 2 ∧ ‖α n - a‖ + ‖β n - b‖ < ε) ∧
      -- the conversion exponents increase along the conversion levels
      (∀ n n', n % 3 = 2 → n' % 3 = 2 → n < n' → c n < c n') ∧
      -- (a)
      (‖T‖ ≤ 3 ∧
        (∀ lam : ℂ, ‖lam‖ = 1 → ∀ x : ℓ², x ≠ 0 →
          Dense (Set.range fun n : ℕ => ((lam • T) ^ n) x) ∧
          Dense (Set.range fun n : ℕ => ((lam • adjoint T) ^ n) x)) ∧
        strongStarClosure (powerSet T) = strongStarClosure (polySet T) ∧
        ¬ IsTopMixing T ∧ ¬ IsTopMixing (adjoint T)) ∧
      -- (b)
      ((spectrum ℂ T = Metric.closedBall (0 : ℂ) 1 ∧ essSpectrum T = Metric.closedBall 0 1 ∧
          lreSpectrum T = Metric.closedBall 0 1) ∧
        (∀ z : ℂ, Function.Injective (T - z • (1 : ℓ² →L[ℂ] ℓ²)) ∧
          DenseRange (T - z • (1 : ℓ² →L[ℂ] ℓ²)) ∧
          Function.Injective (adjoint T - (starRingEnd ℂ z) • (1 : ℓ² →L[ℂ] ℓ²)) ∧
          DenseRange (adjoint T - (starRingEnd ℂ z) • (1 : ℓ² →L[ℂ] ℓ²))) ∧
        (∃ B K : ℓ² →L[ℂ] ℓ², T = B + K ∧ IsOrthSumNilpotent B ∧
          traceNormInf K ≤ ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1))) ∧
        (∀ A ∈ Cstar T, essNorm A = ‖A‖)) ∧
      -- (c)
      (∀ (𝔑 : Set ℕ), 𝔑.Infinite → (∀ n ∈ 𝔑, n % 3 = 2) → ∀ a b : ℂ,
        Tendsto α (atTop ⊓ 𝓟 𝔑) (𝓝 a) → Tendsto β (atTop ⊓ 𝓟 𝔑) (𝓝 b) →
        (∀ x, Tendsto (fun n => (T ^ c n) x) (atTop ⊓ 𝓟 𝔑)
          (𝓝 ((a • (1 : ℓ² →L[ℂ] ℓ²) + b • T) x))) ∧
        (∀ x, Tendsto (fun n => (adjoint T ^ c n) x) (atTop ⊓ 𝓟 𝔑)
          (𝓝 (adjoint (a • (1 : ℓ² →L[ℂ] ℓ²) + b • T) x))) ∧
        Tendsto (fun n => ‖T ^ c n‖) (atTop ⊓ 𝓟 𝔑)
          (𝓝 (max ‖a • (1 : ℓ² →L[ℂ] ℓ²) + b • T‖
            (4 / Real.sqrt (1 - ((‖a‖ + ‖b‖) / 4) ^ 2))))) ∧
      -- (d)
      (max (2 * ‖T‖) (8 / Real.sqrt 3) ≤ 6 ∧
        (∀ a b : ℂ, ‖a‖ + ‖b‖ ≤ 2 → ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ j, k j % 3 = 2) ∧
          (∀ j, ‖T ^ c (k j)‖ < max (2 * ‖T‖) (8 / Real.sqrt 3)) ∧
          (∀ x, Tendsto (fun j => (T ^ c (k j)) x) atTop
            (𝓝 ((a • (1 : ℓ² →L[ℂ] ℓ²) + b • T) x))) ∧
          (∀ x, Tendsto (fun j => (adjoint T ^ c (k j)) x) atTop
            (𝓝 (adjoint (a • (1 : ℓ² →L[ℂ] ℓ²) + b • T) x)))) ∧
        (∀ 𝔑 : Set ℕ, 𝔑.Infinite → (∀ n ∈ 𝔑, n % 3 = 2) →
          (∀ x, Tendsto (fun n => (T ^ c n) x) (atTop ⊓ 𝓟 𝔑) (𝓝 ((2 : ℂ) • T x))) →
          Tendsto (fun n => ‖T ^ c n‖) (atTop ⊓ 𝓟 𝔑) (𝓝 (max (2 * ‖T‖) (8 / Real.sqrt 3))))) := by
  obtain ⟨α, β, hαβ, hdense⟩ := exists_dense_affine_seq
  obtain ⟨𝔗, h𝔗⟩ := exists_originalTower α β hαβ hdense
  obtain ⟨ι, hι⟩ := 𝔗.exists_embed
  obtain ⟨T, hT, -, -⟩ := 𝔗.limit_a ι hι
  obtain ⟨hb1, hb2⟩ := old_exact_b h𝔗 hι hT
  obtain ⟨hb3, hb4⟩ := old_exact_b_calkin h𝔗 hι hT
  exact ⟨α, β, 𝔗.c, T, hαβ, hdense, fun n n' hn hn' h => h𝔗.c_lt_c hn hn' h, old_exact_a h𝔗 hι hT, ⟨hb1, hb2, hb3, hb4⟩,
    fun 𝔑 h𝔑 hconv a b hα hβ => old_exact_c h𝔗 hι hT 𝔑 h𝔑 hconv a b hα hβ,
    old_exact_d h𝔗 hι hT⟩

end Subset
