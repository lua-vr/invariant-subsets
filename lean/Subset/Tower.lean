import Subset.StepSpec

/-!
# Towers

The tower of `overleaf/subset.tex`, §5.b (`sec:schedule`), as an abstract record.

`Subset.Tower` bundles the data of §5.b together with the properties (T1)–(T6) of Lemma 5.2
(`lem:steps`), in a slightly greater generality: the conversion steps enter only through (T1)–(T4)
and (T6), with numbers `η' (n+1)` and `Pi (n+1)` ($`\Pi` is a reserved token). The towers of the
paper, where (T6) holds with `η' (n+1) = η (n+1)`, are `Subset.SharpTower`
(`Subset/SharpTower.lean`).

Choices made here (see the docstring of `Tower`):
* the base block $`(K_0, T_0, e_0) = (\mathbb C, 0, 1)` is recorded up to unitary equivalence, as
  `finrank ℂ (K 0) = 1`, `T 0 = 0`, `‖e 0‖ = 1`, and `θ 0 = 1`;
* `d n` is not a field: it is `finrank ℂ (K n)`;
* `η 0`, `ν 0`, `η' 0`, `Π 0` have no meaning (the paper only has $`\eta_{n+1}` etc.);
* the consequences (5.2) `eq:rl-spill`, (5.3) `eq:rl-norm` of (T1)+(T2) and the bound for $`\|T_n\|`
  are derived lemmas (`Subset/TowerLemmas.lean`), not fields;
* the summation bound of (T4) is stated for all finite partial sums $`\sum_{n_0+2 \le j < N} \nu_j`
  (equivalent to the bound for the series, as $`\nu_j > 0`).
-/

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

/-- A _tower_ (§5.b): blocks $`(K_n, T_n, e_n)` of dimensions $`d_n = \dim K_n`, isometries
$`V_n : K_n \to K_{n+1}`, comparison operators $`D_n` on $`K_{n+1}`, operators
$`W_n^\pm : K_{n+1} \to K_n`, a non-increasing sequence $`\tau_n \in (0, 1]`, tolerances
$`\eta_{n+1} \in (0, 2^{-n-1}]`, numbers $`\theta_n \in (0, 1]`, $`\nu_{n+1} > 0`, $`\mu_n > 0`
(meaningful for $`n \equiv 1 \bmod 3`), and at the conversion levels $`n \equiv 2 \bmod 3` targets
$`q_n` with $`\deg q_n < d_n`, row lengths $`c_n` and numbers $`\eta'_{n+1}`, $`\Pi_{n+1}`; with the
properties (T1)–(T6) of Lemma 5.2 and $`d_{n+1} \ge 2 d_n`. The tests are `𝒯_n = Tests (T n) (θ n)`
(`Tower.tests`). -/
structure Tower where
  /-- the spaces $`K_n` -/
  K : ℕ → Type
  [nacg : ∀ n, NormedAddCommGroup (K n)]
  [ips : ∀ n, InnerProductSpace ℂ (K n)]
  [fd : ∀ n, FiniteDimensional ℂ (K n)]
  /-- the operators $`T_n` -/
  T : ∀ n, K n →L[ℂ] K n
  /-- the cyclic vectors $`e_n` -/
  e : ∀ n, K n
  /-- the isometries $`V_n : K_n \to K_{n+1}` -/
  V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)
  /-- the comparison operators $`D_n` on $`K_{n+1}` -/
  D : ∀ n, K (n + 1) →L[ℂ] K (n + 1)
  /-- $`W_n^+ : K_{n+1} \to K_n` -/
  Wp : ∀ n, K (n + 1) →L[ℂ] K n
  /-- $`W_n^- : K_{n+1} \to K_n` -/
  Wm : ∀ n, K (n + 1) →L[ℂ] K n
  /-- the numbers $`\tau_n` -/
  τ : ℕ → ℝ
  /-- the tolerances $`\eta_n` ($`n \ge 1`) -/
  η : ℕ → ℝ
  /-- the coefficient bounds $`\theta_n` of the tests -/
  θ : ℕ → ℝ
  /-- the splitting errors $`\nu_n` ($`n \ge 1`) -/
  ν : ℕ → ℝ
  /-- the Reach constants $`\mu_n` (meaningful for $`n \equiv 1 \bmod 3`) -/
  μ : ℕ → ℝ
  /-- the targets $`q_n` (meaningful for $`n \equiv 2 \bmod 3`) -/
  q : ℕ → ℂ[X]
  /-- the row lengths $`c_n` (meaningful for $`n \equiv 2 \bmod 3`) -/
  c : ℕ → ℕ
  /-- the adjoint tolerances $`\eta'_n` (meaningful for $`n \equiv 0 \bmod 3`, $`n \ge 3`) -/
  η' : ℕ → ℝ
  /-- the bounds $`\Pi_n` (meaningful for $`n \equiv 0 \bmod 3`, $`n \ge 3`) -/
  Pi : ℕ → ℝ
  /-- $`(K_n, T_n, e_n)` is a block -/
  block : ∀ n, IsBlock (T n) (e n)
  /-- base: $`d_0 = 1` -/
  finrank_zero : finrank ℂ (K 0) = 1
  /-- base: $`T_0 = 0` -/
  T_zero : T 0 = 0
  /-- base: $`e_0` is a unit vector -/
  norm_e_zero : ‖e 0‖ = 1
  /-- base: $`\theta_0 = 1` -/
  θ_zero : θ 0 = 1
  /-- $`\tau_n > 0` -/
  τ_pos : ∀ n, 0 < τ n
  /-- $`\tau_n \le 1` -/
  τ_le : ∀ n, τ n ≤ 1
  /-- $`(\tau_n)` is non-increasing -/
  τ_anti : ∀ n, τ (n + 1) ≤ τ n
  /-- $`\eta_{n+1} > 0` -/
  η_pos : ∀ n, 0 < η (n + 1)
  /-- $`\eta_{n+1} \le 2^{-n-1}` -/
  η_le : ∀ n, η (n + 1) ≤ (1 / 2) ^ (n + 1)
  /-- $`\theta_n > 0` -/
  θ_pos : ∀ n, 0 < θ n
  /-- $`\theta_n \le 1` -/
  θ_le : ∀ n, θ n ≤ 1
  /-- $`\nu_{n+1} > 0` -/
  ν_pos : ∀ n, 0 < ν (n + 1)
  /-- $`\mu_n > 0` -/
  μ_pos : ∀ n, 0 < μ n
  /-- $`\deg q_n < d_n` at the conversion levels -/
  q_deg : ∀ n, n % 3 = 2 → (q n).natDegree < finrank ℂ (K n)
  /-- (T1) $`D_n V_n = V_n T_n` -/
  D_V : ∀ n, D n ∘L (V n).toContinuousLinearMap = (V n).toContinuousLinearMap ∘L T n
  /-- (T1) $`D_n^\dagger V_n = V_n T_n^\dagger` -/
  Dadj_V : ∀ n, adjoint (D n) ∘L (V n).toContinuousLinearMap =
    (V n).toContinuousLinearMap ∘L adjoint (T n)
  /-- (T1) at a separation step ($`n \equiv 0, 1 \bmod 3`): on $`K_{n+1} \ominus V_n K_n`, $`D_n` is
  the orthogonal sum of an operator unitarily equivalent to $`T_n` (on the range of an isometry
  $`\tilde V` with $`D_n \tilde V = \tilde V T_n`, $`D_n^\dagger \tilde V = \tilde V T_n^\dagger`)
  and of truncated shifts of weight $`1` or $`\rho_n = (1 + \tau_n)^{1/d_n}`. -/
  shifts_sep : ∀ n, n % 3 ≠ 2 → ∃ Vt : K n →ₗᵢ[ℂ] K (n + 1),
    (∀ v w : K n, ⟪V n v, Vt w⟫_ℂ = 0) ∧
    D n ∘L Vt.toContinuousLinearMap = Vt.toContinuousLinearMap ∘L T n ∧
    adjoint (D n) ∘L Vt.toContinuousLinearMap = Vt.toContinuousLinearMap ∘L adjoint (T n) ∧
    ∃ (ι : Type) (len : ι → ℕ) (w : ι → ℝ),
      (∀ i, w i = 1 ∨ w i = rho (τ n) (finrank ℂ (K n))) ∧
      IsTruncShifts (D n)
        (LinearMap.range (V n).toLinearMap ⊔ LinearMap.range Vt.toLinearMap) len w
  /-- (T1) at a conversion step ($`n \equiv 2 \bmod 3`): on $`K_{n+1} \ominus V_n K_n`, $`D_n` is an
  orthogonal sum of truncated shifts of weight $`1` or $`\rho_n`. -/
  shifts_conv : ∀ n, n % 3 = 2 → ∃ (ι : Type) (len : ι → ℕ) (w : ι → ℝ),
    (∀ i, w i = 1 ∨ w i = rho (τ n) (finrank ℂ (K n))) ∧
    IsTruncShifts (D n) (LinearMap.range (V n).toLinearMap) len w
  /-- (T2) $`\|p(T_{n+1}) - p(D_n)\| \le \eta_{n+1} |p|_1` for $`\deg p \le d_n` -/
  low_diff : ∀ n (p : ℂ[X]), p.natDegree ≤ finrank ℂ (K n) →
    ‖aeval (T (n + 1)) p - aeval (D n) p‖ ≤ η (n + 1) * l1 p
  /-- (T3) $`W_n^+ V_n = I` -/
  Wp_V : ∀ n, Wp n ∘L (V n).toContinuousLinearMap = ContinuousLinearMap.id ℂ (K n)
  /-- (T3) $`W_n^- V_n = I` -/
  Wm_V : ∀ n, Wm n ∘L (V n).toContinuousLinearMap = ContinuousLinearMap.id ℂ (K n)
  /-- (T3) $`\tfrac12(\|W_n^+ v\|^2 + \|W_n^- v\|^2) \le \|v\|^2` -/
  pyth : ∀ n (v : K (n + 1)), 1 / 2 * (‖Wp n v‖ ^ 2 + ‖Wm n v‖ ^ 2) ≤ ‖v‖ ^ 2
  /-- (T4) two tests at level $`n` are imitated by one test at level $`n + 1`, up to $`\nu_{n+1}` -/
  split : ∀ n, ∀ pp ∈ Tests (T n) (θ n), ∀ pm ∈ Tests (T n) (θ n),
    ∃ g ∈ Tests (T (n + 1)) (θ (n + 1)),
      ‖aeval (T (n + 1)) g - (1 / 2 : ℂ) • (adjoint (Wp n) ∘L aeval (T n) pp ∘L Wp n
          + adjoint (Wm n) ∘L aeval (T n) pm ∘L Wm n)‖ ≤ ν (n + 1)
  /-- (T4) $`\sum_{j \ge n_0+2} \nu_j \le \mu_{n_0+1}/4` for $`n_0 \equiv 0 \bmod 3` (all partial
sums) -/
  sum_ν_le : ∀ n₀, n₀ % 3 = 0 → ∀ N, ∑ j ∈ Finset.Ico (n₀ + 2) N, ν j ≤ μ (n₀ + 1) / 4
  /-- (T5) Reach at the levels $`n + 1` with $`n \equiv 0 \bmod 3` -/
  reach : ∀ n, n % 3 = 0 → ∀ v w : K (n + 1), ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
    1 / 2 ≤ ‖Wm n v‖ → 1 / 2 ≤ ‖Wp n w‖ →
    ∃ g ∈ Tests (T (n + 1)) (θ (n + 1)), μ (n + 1) ≤ (⟪w, aeval (T (n + 1)) g v⟫_ℂ).re
  /-- (T6) $`c_n < d_{n+1}` -/
  c_lt : ∀ n, n % 3 = 2 → c n < finrank ℂ (K (n + 1))
  /-- (T6) $`\|T_{n+1}^{c_n} V_n - V_n q_n(T_n)\| \le \eta_{n+1}` -/
  conv : ∀ n, n % 3 = 2 →
    ‖(T (n + 1) ^ c n) ∘L (V n).toContinuousLinearMap
      - (V n).toContinuousLinearMap ∘L aeval (T n) (q n)‖ ≤ η (n + 1)
  /-- (T6) $`\|(T_{n+1}^\dagger)^{c_n} V_n - V_n q_n(T_n)^\dagger\| \le \eta'_{n+1}` -/
  conv_adj : ∀ n, n % 3 = 2 →
    ‖(adjoint (T (n + 1)) ^ c n) ∘L (V n).toContinuousLinearMap
      - (V n).toContinuousLinearMap ∘L adjoint (aeval (T n) (q n))‖ ≤ η' (n + 1)
  /-- (T6) $`\|T_{n+1}^{c_n}\| \le \Pi_{n+1}` -/
  conv_norm : ∀ n, n % 3 = 2 → ‖T (n + 1) ^ c n‖ ≤ Pi (n + 1)
  /-- $`d_{n+1} \ge 2 d_n` -/
  two_mul_d_le : ∀ n, 2 * finrank ℂ (K n) ≤ finrank ℂ (K (n + 1))

attribute [instance] Tower.nacg Tower.ips Tower.fd

namespace Tower

variable (𝔗 : Tower)

/-- $`d_n = \dim K_n`. -/
def d (n : ℕ) : ℕ := finrank ℂ (𝔗.K n)

/-- $`\rho_n = (1 + \tau_n)^{1/d_n}`. -/
def ρ (n : ℕ) : ℝ := rho (𝔗.τ n) (𝔗.d n)

/-- The tests $`\mathcal T_n = \mathcal T_{\theta_n}(K_n, T_n)`. -/
def tests (n : ℕ) : Set ℂ[X] := Tests (𝔗.T n) (𝔗.θ n)

/-- $`\sum_{1 \le j \le n} \eta_j`. -/
def ηSum (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, 𝔗.η (j + 1)

/-- The tails $`\tilde{\eta}_n = \sum_{j > n} \eta_j` of the series of the tolerances. -/
def ηTail (n : ℕ) : ℝ := ∑' j : ℕ, 𝔗.η (n + 1 + j)

theorem d_pos (n : ℕ) : 0 < 𝔗.d n := (𝔗.block n).finrank_pos

end Tower

end Subset
