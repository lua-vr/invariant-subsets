/-
The generalized tower: an abstract record of what the hypercyclic construction delivers.

It differs from `IspMinimal.Tower` (the record of the reference development, `Minimal/Tower.lean`) in that
* the operators `T n` are not contractions (`‖T n‖ ≤ 3`);
* the class of admissible elements at level `n` is
  `Cls (T n) (d n) (θ n) = {q(T_n) : X² ∣ q, deg q < d_n, Σ|q_k| ≤ θ_n, ‖q(T_n)‖ ≤ 1}`;
* "T_{n+1} is close to T_n ⊗ 1" is replaced by the polynomial bounds `poly_le`, `spill`
  for polynomials of degree `< d n`;
* Reach is only available at levels `n + 1` with `n % 3 = 0`;
* the steps `n → n + 1` with `n % 3 = 2` are *conversion* steps: a power `T_{n+1}^{cexp n}` is bounded
  by `30` and acts on the embedded `K_n` almost as `ca n + cb n • T_n`.
-/
module

public import Hyp.Poly

@[expose] public section

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg)

/-- The class of admissible elements: polynomials `q` in `t`, divisible by `X²`, of degree `< d`, with
`ℓ¹` norm of the coefficients `≤ θ`, and `‖q(t)‖ ≤ 1`. -/
def Cls {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (t : E →L[ℂ] E) (d : ℕ) (θ : ℝ) :
    Set (E →L[ℂ] E) :=
  {A | ∃ q : ℂ[X], X ^ 2 ∣ q ∧ q.natDegree < d ∧ l1 q ≤ θ ∧ A = aeval t q ∧ ‖A‖ ≤ 1}

structure GTower where
  /-- the spaces `K_n` -/
  K : ℕ → Type
  [nacg : ∀ n, NormedAddCommGroup (K n)]
  [ips : ∀ n, InnerProductSpace ℂ (K n)]
  [fd : ∀ n, FiniteDimensional ℂ (K n)]
  /-- the operators `T_n` -/
  T : ∀ n, K n →L[ℂ] K n
  /-- the isometric embedding `K_n ⊂ K_{n+1}` -/
  V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)
  /-- `V⁻_{n+1} : K_{n+1} → K_n` -/
  Vm : ∀ n, K (n + 1) →L[ℂ] K n
  /-- `V⁺_{n+1} : K_{n+1} → K_n` -/
  Vp : ∀ n, K (n + 1) →L[ℂ] K n
  /-- degree bound at level `n` (the dimension of `K_n`) -/
  d : ℕ → ℕ
  /-- the (tiny) error of the step to level `n` -/
  η : ℕ → ℝ
  /-- the `ℓ¹` radius of the class at level `n` -/
  θ : ℕ → ℝ
  /-- the Reach constant at level `n` (meaningful for `n % 3 = 1`) -/
  μ : ℕ → ℝ
  /-- the Split error of the step to level `n` -/
  γ : ℕ → ℝ
  /-- conversion exponent of the step `n → n + 1` (meaningful for `n % 3 = 2`) -/
  cexp : ℕ → ℕ
  ca : ℕ → ℂ
  cb : ℕ → ℂ
  d_pos : ∀ n, 0 < d n
  d_mono : ∀ n, d n ≤ d (n + 1)
  η_pos : ∀ n, 0 < η n
  η_le : ∀ n, η n ≤ (1 / 2) ^ n
  θ_pos : ∀ n, 0 < θ n
  θ_le : ∀ n, θ n ≤ 1
  μ_pos : ∀ n, 0 < μ n
  γ_nonneg : ∀ n, 0 ≤ γ n
  norm_T : ∀ n, ‖T n‖ ≤ 3
  inter : ∀ n (v : K n), ‖T (n + 1) (V n v) - V n (T n v)‖ ≤ η (n + 1) * ‖v‖
  poly_le : ∀ n (p : ℂ[X]), p.natDegree < d n →
    ‖aeval (T (n + 1)) p‖ ≤ max ‖aeval (T n) p‖ (2 * l1 p) + η (n + 1) * l1 p
  spill : ∀ n (p : ℂ[X]), p.natDegree < d n → ∀ v : K n,
    ‖aeval (T (n + 1)) p (V n v) - V n (aeval (T n) p v)‖ ≤ η (n + 1) * l1 p * ‖v‖
  Vm_V : ∀ n (b : K n), Vm n (V n b) = b
  Vp_V : ∀ n (b : K n), Vp n (V n b) = b
  pyth : ∀ n (v : K (n + 1)), (‖Vm n v‖ ^ 2 + ‖Vp n v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  /-- Reach, at the levels `n + 1` with `n % 3 = 0` -/
  reach : ∀ n, n % 3 = 0 → ∀ v w : K (n + 1), ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vm n v‖ → 1 / 2 ≤ ‖Vp n w‖ →
    ∃ A ∈ Cls (T (n + 1)) (d (n + 1)) (θ (n + 1)), μ (n + 1) ≤ (⟪w, A v⟫_ℂ).re
  /-- Split, at every step -/
  split : ∀ n (Ap Am : K n →L[ℂ] K n), Ap ∈ Cls (T n) (d n) (θ n) → Am ∈ Cls (T n) (d n) (θ n) →
    ∃ G ∈ Cls (T (n + 1)) (d (n + 1)) (θ (n + 1)), ∀ v w : K (n + 1),
      ‖⟪w, G v⟫_ℂ - (⟪Vp n w, Ap (Vp n v)⟫_ℂ + ⟪Vm n w, Am (Vm n v)⟫_ℂ) / 2‖
        ≤ γ (n + 1) * ‖v‖ * ‖w‖
  /-- the Split errors are summable against the Reach constants of all earlier Reach levels -/
  γ_le : ∀ n k, k ≤ n → k % 3 = 1 → γ (n + 1) ≤ (1 / 2) ^ (n + 3) * μ k
  rank_lt : ∀ n, finrank ℂ (K n) < finrank ℂ (K (n + 1))
  conv_lt : ∀ n, n % 3 = 2 → cexp n < d (n + 1)
  conv_norm : ∀ n, n % 3 = 2 → ‖T (n + 1) ^ cexp n‖ ≤ 30
  conv_apx : ∀ n, n % 3 = 2 → ∀ v : K n,
    ‖(T (n + 1) ^ cexp n) (V n v) - V n (ca n • v + cb n • T n v)‖ ≤ η (n + 1) * ‖v‖
  conv_dense : ∀ a b : ℂ, ‖a‖ + ‖b‖ ≤ 2 → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ n, N ≤ n ∧ n % 3 = 2 ∧ ‖ca n - a‖ ≤ ε ∧ ‖cb n - b‖ ≤ ε

attribute [instance] GTower.nacg GTower.ips GTower.fd

end Hyp
