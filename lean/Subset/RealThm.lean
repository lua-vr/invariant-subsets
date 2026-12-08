/-
`subset.tex`, Theorem 1.3(i) (`thm:real`, proof at the end of §9.b).

* `RealStdTower.thm_real_i`: Theorem 1.3(i), from Proposition 9.1(b) (`RealStdTower.main_i`) and
  `‖p(R₀)‖ = ‖p(R)‖` (`Subset/RealPart.lean`).
-/

import Subset.RealPart
import Subset.RealSharp

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

namespace RealStdTower

variable {ε : ℝ} (𝔯 : RealStdTower ε)

/-- **Theorem 1.3(i)**: for every `k ≥ 1`, every `A` in the norm closure of `ℝ[R₀]` is a strong-* limit
of powers `R₀^{k n_j}` (`n_1 < n_2 < ⋯`) with `‖R₀^{k n_j}‖ → max{1, ‖A‖}`. Proof: Theorem 1.1(i) for
`R` with `𝒜_ℝ(R)` (Proposition 9.1(b), `RealStdTower.main_i`), restricted to `H₀`, using
`‖p(R₀)‖ = ‖p(R)‖` (`norm_realPart`). -/
theorem thm_real_i : ∀ k : ℕ, 1 ≤ k → ∀ A ∈ closure (Set.range fun p : ℝ[X] => aeval 𝔯.R₀ p),
    ∃ n : ℕ → ℕ, StrictMono n ∧
      (∀ x, Tendsto (fun j => (𝔯.R₀ ^ (k * n j)) x) atTop (𝓝 (A x))) ∧
      (∀ x, Tendsto (fun j => adjoint (𝔯.R₀ ^ (k * n j)) x) atTop (𝓝 (adjoint A x))) ∧
      Tendsto (fun j => ‖𝔯.R₀ ^ (k * n j)‖) atTop (𝓝 (max 1 ‖A‖)) := by
  intro k hk A₀ hA₀
  have hR : StarComm 𝔯.R := 𝔯.R_star
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hA₀
  choose p hp using hu
  set B : ℕ → L2C →L[ℂ] L2C := fun j => aeval 𝔯.R (p j) with hBdef
  have hBre : ∀ j, realPart (B j) = u j := fun j => by
    rw [hBdef, realPart_aeval _ hR]; exact hp j
  have hdist : ∀ i j, dist (B i) (B j) = dist (u i) (u j) := by
    intro i j
    rw [dist_eq_norm, dist_eq_norm, ← hBre, ← hBre, ← realPart_sub, norm_realPart]
    rw [hBdef, ← map_sub]
    exact starComm_aeval _ hR _
  have hcau : CauchySeq B := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq δ hδ
    exact ⟨N, fun i hi j hj => by rw [hdist]; exact hN i hi j hj⟩
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hcau
  have hAmem : A ∈ closure (Set.range fun p : ℝ[X] => aeval 𝔯.R p) :=
    mem_closure_of_tendsto hA (Eventually.of_forall fun j => ⟨p j, rfl⟩)
  have hAs : StarComm A :=
    isClosed_starComm.mem_of_tendsto hA (Eventually.of_forall fun j => starComm_aeval _ hR _)
  have hAre : realPart A = A₀ := by
    refine tendsto_nhds_unique ?_ hlim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hA)
    rw [← hBre, ← realPart_sub]
    exact norm_realPart_le _
  obtain ⟨n, hn, h1, h2, h3⟩ := 𝔯.main_i A hAmem k hk
  have hpow : ∀ m, 𝔯.R₀ ^ m = realPart (𝔯.R ^ m) := fun m => (realPart_pow _ hR m).symm
  have hadjR : StarComm (adjoint 𝔯.R) := 𝔯.Radj_star
  have hpow' : ∀ m, adjoint (𝔯.R₀ ^ m) = realPart (adjoint 𝔯.R ^ m) := fun m => by
    rw [hpow, adjoint_realPart, ← adjoint_pow]
  refine ⟨n, hn, fun x => ?_, fun x => ?_, ?_⟩
  · rw [← hAre]
    simp only [hpow, realPart_apply]
    exact (reL.continuous.tendsto _).comp (h1 (ofRealL x))
  · rw [← hAre, adjoint_realPart]
    simp only [hpow', realPart_apply]
    exact (reL.continuous.tendsto _).comp (h2 (ofRealL x))
  · rw [← hAre, norm_realPart A hAs]
    simp only [hpow, norm_realPart _ (starComm_pow hR _)]
    exact h3

end RealStdTower

end Subset
