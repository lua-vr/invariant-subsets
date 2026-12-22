import Subset.Conversion
import Subset.SepLemmas

/-!
# Towers

The towers of `overleaf/subset.tex`, §5.b (`sec:schedule`). `Subset.Tower` records the choices and
the assignments of the construction, and the outputs of Propositions 3.1 and 4.2 which it uses; the
properties (T1)–(T6) of Lemma 5.2 (`lem:steps`) are proved from them in `Subset/TowerLemmas.lean`,
and towers are constructed in `Subset/TowerConstruction.lean`.

* `D n` is $`D_{n+1}`, and $`d_n` is `finrank ℂ (K n)`.
* The data of one kind of step has no meaning at the other levels: `lam`, `P`, `Jm`, `Jp` belong to
  the separation steps ($`n \not\equiv 2 \bmod 3`), `m`, `c`, `q` to the conversion steps
  ($`n \equiv 2 \bmod 3`), and $`\mu_{n+1}` to the steps $`n \equiv 0 \bmod 3`. Similarly for `η 0`,
  `ν 0` and `μ 0`.
* The base block is recorded up to unitary equivalence.
* The threshold $`P_0` of Proposition 3.1 is not recorded, only that $`P \ge d_n + 2` and that $`P`
  has the properties stated in the proposition.
-/

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

/-- $`\bar\mu_n = \min(\{1\} \cup \{\mu_{n_0+1} : 0 \le n_0 < n,\ n_0 \equiv 0 \bmod 3\})`. -/
def reachMin (μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  Finset.fold min 1 (fun n₀ => μ (n₀ + 1)) {n₀ ∈ Finset.range n | n₀ % 3 = 0}

theorem reachMin_zero (μ : ℕ → ℝ) : reachMin μ 0 = 1 := rfl

theorem reachMin_succ (μ : ℕ → ℝ) (n : ℕ) :
    reachMin μ (n + 1) = if n % 3 = 0 then min (reachMin μ n) (μ (n + 1)) else reachMin μ n := by
  rw [reachMin, Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.fold_insert (by simp), min_comm, reachMin]
  · rfl

theorem reachMin_le (μ : ℕ → ℝ) {n₀ n : ℕ} (h : n₀ < n) (h0 : n₀ % 3 = 0) :
    reachMin μ n ≤ μ (n₀ + 1) := by
  rw [reachMin, Finset.fold_min_le]
  exact Or.inr ⟨n₀, by simp [h, h0], le_rfl⟩

/-- A sequence of blocks obtained in this way, together with the accompanying data, is called a
_tower_. -/
@[blueprint "def:subset-tower" (uses := ["prop:sep-step", "prop:sharp"])]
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
  /-- the comparison operators: `D n` is $`D_{n+1}`, on $`K_{n+1}` -/
  D : ∀ n, K (n + 1) →L[ℂ] K (n + 1)
  /-- $`W_n^+ : K_{n+1} \to K_n` -/
  Wp : ∀ n, K (n + 1) →L[ℂ] K n
  /-- $`W_n^- : K_{n+1} \to K_n` -/
  Wm : ∀ n, K (n + 1) →L[ℂ] K n
  /-- the prescribed numbers $`\tau_n` -/
  τ : ℕ → ℝ
  /-- the prescribed targets $`q_n` (only for $`n \equiv 2 \bmod 3`) -/
  q : ℕ → ℂ[X]
  /-- the tolerances $`\eta_n` ($`n \ge 1`) -/
  η : ℕ → ℝ
  /-- the coefficient bounds $`\theta_n` of the tests -/
  θ : ℕ → ℝ
  /-- the splitting errors $`\nu_n` ($`n \ge 1`) -/
  ν : ℕ → ℝ
  /-- the reach constants $`\mu_{n+1}` (only for $`n \equiv 0 \bmod 3`) -/
  μ : ℕ → ℝ
  /-- the dilations $`\lambda_n` of the separation steps -/
  lam : ℕ → ℝ
  /-- the row lengths $`P` of the separation steps -/
  P : ℕ → ℕ
  /-- the isometries $`J_-` of the separation steps -/
  Jm : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)
  /-- the isometries $`J_+` of the separation steps -/
  Jp : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)
  /-- the numbers $`m` of the conversion steps -/
  m : ℕ → ℕ
  /-- the row lengths $`c_n` of the conversion steps -/
  c : ℕ → ℕ
  /-- $`\tau_n > 0` -/
  τ_pos : ∀ n, 0 < τ n
  /-- $`\tau_n \le 1` -/
  τ_le : ∀ n, τ n ≤ 1
  /-- $`(\tau_n)` is non-increasing -/
  τ_anti : ∀ n, τ (n + 1) ≤ τ n
  /-- $`(K_0, T_0, e_0) = (\mathbb C, 0, 1)` up to unitary equivalence: $`d_0 = 1` -/
  finrank_zero : finrank ℂ (K 0) = 1
  /-- $`T_0 = 0` -/
  T_zero : T 0 = 0
  /-- $`e_0` is a unit vector -/
  norm_e_zero : ‖e 0‖ = 1
  /-- $`\theta_0 = 1` -/
  θ_zero : θ 0 = 1
  /-- $`\eta_{n+1} > 0` -/
  η_pos : ∀ n, 0 < η (n + 1)
  /-- $`\eta_{n+1} \le 2^{-n-1}` -/
  η_le : ∀ n, η (n + 1) ≤ (1 / 2) ^ (n + 1)
  /-- $`\lambda_n \ge 2` -/
  two_le_lam : ∀ n, n % 3 ≠ 2 → 2 ≤ lam n
  /-- $`P \ge d_n + 2` -/
  P_ge : ∀ n, n % 3 ≠ 2 → finrank ℂ (K n) + 2 ≤ P n
  /-- separation steps: the application of Proposition 3.1 -/
  isSeparation : ∀ n, n % 3 ≠ 2 →
    IsSeparation (T n) (e n) (τ n) (η (n + 1)) (lam n) (P n) (Jm n) (Jp n) (T (n + 1)) (D n)
  /-- $`e_{n+1} = J_- e_n` -/
  e_sep : ∀ n, n % 3 ≠ 2 → e (n + 1) = Jm n (e n)
  /-- $`V_n = (J_- + J_+)/\sqrt 2` -/
  V_sep : ∀ n, n % 3 ≠ 2 → (V n).toContinuousLinearMap =
    (Real.sqrt 2 : ℂ)⁻¹ • ((Jm n).toContinuousLinearMap + (Jp n).toContinuousLinearMap)
  /-- $`W_n^+ = \sqrt 2 J_+^\dagger` -/
  Wp_sep : ∀ n, n % 3 ≠ 2 → Wp n = (Real.sqrt 2 : ℂ) • adjoint (Jp n).toContinuousLinearMap
  /-- $`W_n^- = \sqrt 2 J_-^\dagger` -/
  Wm_sep : ∀ n, n % 3 ≠ 2 → Wm n = (Real.sqrt 2 : ℂ) • adjoint (Jm n).toContinuousLinearMap
  /-- $`\theta_{n+1} = 2\theta_n/\lambda_n` -/
  θ_sep : ∀ n, n % 3 ≠ 2 → θ (n + 1) = 2 * θ n / lam n
  /-- (i), with $`B_n` = `lowB (T n) (τ n)` and $`\varpi_n` = `Sep.ω` -/
  ν_sep : ∀ n, n % 3 ≠ 2 → ν (n + 1) = 4 * θ n * ((lowB (T n) (τ n) + 1) *
    Sep.ω (lowB (T n) (τ n)) (η (n + 1)) (lam n) + η (n + 1) * lowB (T n) (τ n))
  /-- (i), the first condition of the budget (5.1) -/
  ν_le_of_sep : ∀ n, n % 3 ≠ 2 → ν (n + 1) ≤ (1 / 2) ^ (n + 3) * reachMin μ n
  /-- (i), the second condition of the budget (5.1) -/
  six_mul_θ_le : ∀ n, n % 3 = 1 → 6 * θ (n + 1) ≤ (1 / 2) ^ (n + 4) * reachMin μ n
  /-- (ii): $`\deg q_{n+1} < d_{n+1}`, the condition on the row length $`P` -/
  natDegree_q_lt : ∀ n, n % 3 = 1 → (q (n + 1)).natDegree < finrank ℂ (K (n + 1))
  /-- (iii): $`\mu_{n+1} > 0` -/
  μ_pos : ∀ n, n % 3 = 0 → 0 < μ (n + 1)
  /-- (iii): $`\mu_{n+1}` is a number $`\mu` as in Proposition 3.1(e) for
  $`\theta' = \theta_{n+1}` -/
  reach_sep : ∀ n, n % 3 = 0 → ∀ v w : K (n + 1), ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
    1 / 2 ≤ ‖(Real.sqrt 2 : ℂ) • adjoint (Jm n).toContinuousLinearMap v‖ →
    1 / 2 ≤ ‖(Real.sqrt 2 : ℂ) • adjoint (Jp n).toContinuousLinearMap w‖ →
    ∃ g ∈ Tests (T (n + 1)) (θ (n + 1)), μ (n + 1) ≤ (⟪w, aeval (T (n + 1)) g v⟫_ℂ).re
  /-- conversion steps: the application of Proposition 4.2 -/
  isConversion : ∀ n, n % 3 = 2 →
    IsConversion (T n) (e n) (q n) (τ n) (η (n + 1)) (m n) (c n) (V n) (T (n + 1)) (D n)
  /-- the upper bound of Proposition 4.2 -/
  conv_norm : ∀ n, n % 3 = 2 → ‖T (n + 1) ^ c n‖ ≤ max 1 ‖aeval (T n) (q n)‖ + η (n + 1)
  /-- $`e_{n+1} = J e_n`, where $`J = V_n` -/
  e_conv : ∀ n, n % 3 = 2 → e (n + 1) = V n (e n)
  /-- $`W_n^+ = J^\dagger` -/
  Wp_conv : ∀ n, n % 3 = 2 → Wp n = adjoint (V n).toContinuousLinearMap
  /-- $`W_n^- = J^\dagger` -/
  Wm_conv : ∀ n, n % 3 = 2 → Wm n = adjoint (V n).toContinuousLinearMap
  /-- $`\theta_{n+1} = \theta_n` -/
  θ_conv : ∀ n, n % 3 = 2 → θ (n + 1) = θ n
  /-- $`\nu_{n+1} = 6\theta_n` -/
  ν_conv : ∀ n, n % 3 = 2 → ν (n + 1) = 6 * θ n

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

end Tower

end Subset
