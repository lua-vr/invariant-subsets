/-
Proposition 4.1 (`prop:conversion`, polynomial conversion) of `subset.tex`, in abstract form: the
quantifier structure of the proposition, with the output bundled as `Subset.ConvOut`
(see `Subset/StepSpec.lean`).
-/

import Subset.ConvProp

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Subset

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- Proposition 4.1 (`prop:conversion`): for a block `(K, t, e)` of dimension `d`, a polynomial `q`,
`ϑ > max{1, ‖q‖_𝔻}` and `0 < τ, η ≤ 1`, with `ρ = (1 + τ)^{1/d}` and `l = max{1, deg q}`: there are
`Γ ∈ (0, 1]` and `m ≥ 2` such that for every `ξ > 0` there are `γ₀ > 0` and `Λ > 0` such that for every
`γ ∈ (0, γ₀]` and every `c > d + l` with `γ ρ^{c-1} ≥ Λ` there is an output `ConvOut t e q ϑ τ η ξ m c`.

In this abstract form the head scale `Γ` and the gap scale `γ` have no further role (they are parameters
of the grid, which `ConvOut` does not record); they are kept so that the order of the quantifiers is that
of the paper. The version for the concrete grid, `Subset.conversion_grid` (`Subset/ConvProp.lean`),
states what they are; this theorem is a corollary of it. -/
theorem exists_convOut (t : K →L[ℂ] K) (e : K) (hb : IsBlock t e) (q : ℂ[X]) (ϑ τ η : ℝ)
    (hϑ : max 1 (dnorm q) < ϑ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ Γ : ℝ, 0 < Γ ∧ Γ ≤ 1 ∧ ∃ m : ℕ, 2 ≤ m ∧ ∀ ξ : ℝ, 0 < ξ →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ Λ : ℝ, 0 < Λ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ c : ℕ, finrank ℂ K + max 1 q.natDegree < c →
          Λ ≤ γ * rho τ (finrank ℂ K) ^ (c - 1) →
          Nonempty (ConvOut t e q ϑ τ η ξ m c) := by
  obtain ⟨Γ, hΓ, hΓ1, m, hm, H⟩ := conversion_grid t e hb q ϑ τ η hϑ hτ hτ1 hη hη1
  refine ⟨Γ, hΓ, hΓ1, m, hm, fun ξ hξ => ?_⟩
  obtain ⟨γ₀, hγ₀, Λ, hΛ, H'⟩ := H ξ hξ
  refine ⟨γ₀, hγ₀, Λ, hΛ, fun γ hγ hγγ₀ c hc hcΛ => ?_⟩
  have O := H' γ hγ hγγ₀ c hc hcΛ
  have hdc : finrank ℂ K ≤ c := by omega
  exact ⟨{
    E := (convGrid t e q ϑ τ Γ m γ c).E
    J := (convGrid t e q ϑ τ Γ m γ c).Jₗᵢ (r := 0) (Nat.succ_pos m) hdc
    S := (convGrid t e q ϑ τ Γ m γ c).S
    D := (convGrid t e q ϑ τ Γ m γ c).D
    finrank_E := (convGrid t e q ϑ τ Γ m γ c).finrank_E
    block := O.block
    D_J := O.D_J
    Dadj_J := O.Dadj_J
    shifts := O.shifts
    rank_le := O.rank_le
    traceNorm_le := O.traceNorm_le
    low_diff := O.low_diff
    low_norm := O.low_norm
    low_inter := O.low_inter
    low_inter_adj := O.low_inter_adj
    low_comp := O.low_comp
    compress_pow := O.compress_pow
    pow_inter := O.pow_inter
    pow_inter_adj := O.pow_inter_adj
    norm_pow := O.norm_pow }⟩

end Subset
