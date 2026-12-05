/-
From the concrete step constructions (`AOut`, `COut`) to the per-step data of a `GTower`:
the embedding `V`, the maps `V^±`, Split, and (for the A-step) quantitative Reach by compactness.

The work is done in `Hyp.StepAux` (which depends only on the interfaces of `Hyp.StepSpec`):
`AOut.stepData`, `AOut.hasSplit`, `AOut.exists_hasReach`, `COut.stepData`, `COut.hasSplit`.
Here the parameters are chosen and the existence theorems `exists_AOut`, `exists_COut` are applied.
-/

import Hyp.AStep
import Hyp.CStep
import Hyp.StepAux

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg IsBlock Alg2)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- *Two-ended step with chosen parameters.* Let $`(K, t)` be a block of size $`d \ge 1` and
$`0 < \theta \le 1`. For all $`\eta_0, \theta_0, \gamma_0 > 0` there is a step with error
$`\eta \le \eta_0`, new class radius $`\theta' \le \min(\theta, \theta_0)`, Split from
$`\mathcal C(t, d, \theta)` to $`\mathcal C(S, Q, \theta')` with error $`\gamma \le \gamma_0`, and
Reach with some constant $`\mu > 0`. The step is the two-ended step for $`\lambda` large and
$`\eta` small. -/
@[blueprint]
theorem exists_A_step {t : K →L[ℂ] K} {d : ℕ} (hblk : IsBlock t d) (hd : 0 < d)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (η0 θ0 γ0 : ℝ) (hη0 : 0 < η0) (hθ0 : 0 < θ0) (hγ0 : 0 < γ0) :
    ∃ (X : StepData K t d) (θ' μ γ : ℝ), X.η ≤ η0 ∧ 0 < θ' ∧ θ' ≤ θ ∧ θ' ≤ θ0 ∧ 0 < μ ∧ 0 ≤ γ ∧ γ ≤ γ0 ∧
      X.HasSplit θ θ' γ ∧ X.HasReach θ' μ := by
  -- a bound `B ≥ 2` for all powers of the nilpotent `t`
  obtain ⟨B, hB2, hB⟩ := exists_pow_bound t d hblk.pow_eq_zero
  have hB0 : 0 < B := by linarith
  -- the parameters of the two-ended step: `lam` large, `ηA` small
  let lam : ℝ := 2 + 2 / θ0 + 8 * (B + 1) * (5 * B + 3) / γ0
  let ηA : ℝ := min 1 (min (η0 / 2) (γ0 / (8 * ((B + 1) * B + B))))
  have hlam2 : 2 ≤ lam := by
    have h1 : 0 ≤ 2 / θ0 := by positivity
    have h2 : 0 ≤ 8 * (B + 1) * (5 * B + 3) / γ0 := by positivity
    show 2 ≤ 2 + 2 / θ0 + 8 * (B + 1) * (5 * B + 3) / γ0
    linarith
  have hlam0 : 0 < lam := by linarith
  have hlamθ : 2 / θ0 ≤ lam := by
    have h2 : 0 ≤ 8 * (B + 1) * (5 * B + 3) / γ0 := by positivity
    show 2 / θ0 ≤ 2 + 2 / θ0 + 8 * (B + 1) * (5 * B + 3) / γ0
    linarith
  have hlamγ : 8 * (B + 1) * (5 * B + 3) / γ0 ≤ lam := by
    have h1 : 0 ≤ 2 / θ0 := by positivity
    show 8 * (B + 1) * (5 * B + 3) / γ0 ≤ 2 + 2 / θ0 + 8 * (B + 1) * (5 * B + 3) / γ0
    linarith
  have hηA0 : 0 < ηA := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hηA1 : ηA ≤ 1 := min_le_left _ _
  have hηAη : ηA ≤ η0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηAγ : ηA ≤ γ0 / (8 * ((B + 1) * B + B)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨O⟩ := exists_AOut hblk hd lam ηA (by linarith) hηA0 hηA1
  obtain ⟨μ, hμ, hreach⟩ := O.exists_hasReach hηA0 (2 * θ / lam) (by positivity)
  refine ⟨O.stepData hηA0, 2 * θ / lam, μ,
    4 * θ * ((B + 1) * ((5 * B + 3) / lam + ηA * B) + ηA * B), ?_, by positivity, ?_, ?_, hμ,
    by positivity, ?_, O.hasSplit (by linarith) hηA0 hηA1 B hB2 hB θ, hreach⟩
  · -- `X.η = 2 ηA ≤ η0`
    show 2 * ηA ≤ η0
    linarith
  · -- `θ' = 2θ/lam ≤ θ`
    rw [div_le_iff₀ hlam0]
    nlinarith
  · -- `θ' = 2θ/lam ≤ θ0`
    rw [div_le_iff₀ hlam0]
    have h1 : 2 ≤ lam * θ0 := by
      have := (div_le_iff₀ hθ0).1 hlamθ
      linarith
    nlinarith
  · -- `γ ≤ γ0`
    have h1 : 8 * (B + 1) * (5 * B + 3) ≤ lam * γ0 := (div_le_iff₀ hγ0).1 hlamγ
    have h2 : ηA * (8 * ((B + 1) * B + B)) ≤ γ0 := (le_div_iff₀ (by positivity)).1 hηAγ
    have h3 : 8 * (B + 1) * ((5 * B + 3) / lam) ≤ γ0 := by
      rw [← mul_div_assoc, div_le_iff₀ hlam0]
      linarith
    have hX0 : 0 ≤ (B + 1) * ((5 * B + 3) / lam + ηA * B) + ηA * B := by positivity
    calc 4 * θ * ((B + 1) * ((5 * B + 3) / lam + ηA * B) + ηA * B)
        ≤ 4 * 1 * ((B + 1) * ((5 * B + 3) / lam + ηA * B) + ηA * B) := by gcongr
      _ ≤ γ0 := by nlinarith

-- The hypotheses `hθ`, `hθ1` are not needed for the conversion step (Split holds for every `θ`).
set_option linter.unusedVariables false in
/-- *Conversion step with chosen parameters.* Let $`(K, t)` be a block of size $`d \ge 2`,
$`0 < \theta \le 1`, and let $`N` be a polynomial with $`N(0) = 0` and $`\deg N < d`. For every
$`\eta_0 > 0` there is a step with error $`\eta \le \eta_0`, Split from $`\mathcal C(t, d, \theta)`
to $`\mathcal C(S, Q, \theta)` with error $`6\theta`, and an exponent $`c < Q` with
$`\|S^c\| \le \|N(t)\| + 2` and $`\|S^cVv - V N(t)v\| \le \eta\|v\|`. -/
@[blueprint]
theorem exists_C_step {t : K →L[ℂ] K} {d : ℕ} (hblk : IsBlock t d) (hd : 1 < d)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (N : ℂ[X]) (hN0 : N.coeff 0 = 0) (hNd : N.natDegree < d)
    (η0 : ℝ) (hη0 : 0 < η0) :
    ∃ (X : StepData K t d) (c : ℕ), X.η ≤ η0 ∧ X.HasSplit θ θ (6 * θ) ∧ c < X.Q ∧
      ‖X.S ^ c‖ ≤ ‖aeval t N‖ + 2 ∧
      ∀ v : K, ‖(X.S ^ c) (X.V v) - X.V (aeval t N v)‖ ≤ X.η * ‖v‖ := by
  have hη : 0 < min η0 1 := lt_min hη0 one_pos
  obtain ⟨O⟩ := exists_COut hblk hd N hN0 hNd.le (min η0 1) hη (min_le_right _ _)
  exact ⟨O.stepData hη, O.c, min_le_left _ _, O.hasSplit hη (min_le_right _ _) θ, O.c_lt,
    O.norm_pow, O.conv⟩

end Hyp
