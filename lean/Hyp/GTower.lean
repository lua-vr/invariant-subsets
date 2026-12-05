/-
The generalized tower: an abstract record of what the hypercyclic construction delivers.

It differs from `IspMinimal.Tower` (the record of the reference development, `Minimal/Tower.lean`) in that
* the operators `T n` are not contractions (`‖T n‖ ≤ 3`);
* the class of admissible elements at level `n` is
  `Cls (T n) (d n) (θ n) = {q(T_n) : X² ∣ q, deg q < d_n, Σ|q_k| ≤ θ_n, ‖q(T_n)‖ ≤ 1}`;
* "T_{n+1} is close to T_n ⊗ 1" is replaced by the polynomial bounds `poly_le`, `spill`
  for polynomials of degree `< d n`;
* Reach is only available at levels `n + 1` with `n % 3 = 0`;
* the steps `n → n + 1` with `n % 3 = 2` are *conversion* steps: for a polynomial `N_n = cN n` with
  `N_n(0) = 0`, a power `T_{n+1}^{cexp n}` is bounded by `‖N_n(T_n)‖ + 2` and acts on the embedded `K_n`
  almost as `N_n(T_n)`; every `X q` is approximated by infinitely many `N_n`.
-/

import Hyp.Poly

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg)

/-- The class of admissible elements at a level: for an operator $`t`, an integer $`d` and
$`\theta > 0`,
$$`\mathcal C(t,d,\theta) = \bigl\{ q(t) : q \in \mathbb C[X],\ X^2 \mid q,\ \deg q < d,\
  \|q\|_1 \le \theta,\ \|q(t)\| \le 1 \bigr\},`
where $`\|q\|_1` is the sum of the moduli of the coefficients of $`q`. -/
@[blueprint (uses := ["IspMinimal.l1"])]
def Cls {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (t : E →L[ℂ] E) (d : ℕ) (θ : ℝ) :
    Set (E →L[ℂ] E) :=
  {A | ∃ q : ℂ[X], X ^ 2 ∣ q ∧ q.natDegree < d ∧ l1 q ≤ θ ∧ A = aeval t q ∧ ‖A‖ ≤ 1}

/-- A *generalized tower*: finite-dimensional complex Hilbert spaces $`K_n` with
$`\dim K_n < \dim K_{n+1}`, operators $`T_n` on $`K_n`, linear isometries
$`V_n \colon K_n \to K_{n+1}`, linear maps $`V_n^-, V_n^+ \colon K_{n+1} \to K_n`, integers
$`1 \le d_0 \le d_1 \le \cdots`, reals $`\eta_n \in (0, 2^{-n}]`, $`\theta_n \in (0,1]`,
$`\mu_n > 0`, $`\gamma_n \ge 0`, integers $`c_n` and polynomials $`N_n`. With
$`\mathcal C_n = \mathcal C(T_n, d_n, \theta_n)`, the following hold for all $`n`.
* (T1) $`\|T_n\| \le 3` and $`\|T_{n+1}V_n v - V_nT_n v\| \le \eta_{n+1}\|v\|`.
* (T2) For every polynomial $`p` with $`\deg p < d_n` and $`v \in K_n`:
  $`\|p(T_{n+1})\| \le \max(\|p(T_n)\|, 2\|p\|_1) + \eta_{n+1}\|p\|_1` and
  $`\|p(T_{n+1})V_n v - V_n p(T_n) v\| \le \eta_{n+1}\|p\|_1\|v\|`.
* (T3) $`V_n^\pm V_n = \mathrm{id}` and
  $`\tfrac12(\|V_n^-v\|^2 + \|V_n^+v\|^2) \le \|v\|^2`.
* (T4) *Reach.* If $`n \equiv 0 \pmod 3`, $`\|v\|, \|w\| \le 2`, $`\|V_n^-v\| \ge \tfrac12` and
  $`\|V_n^+w\| \ge \tfrac12`, then $`\operatorname{Re}\langle w, Av\rangle \ge \mu_{n+1}` for some
  $`A \in \mathcal C_{n+1}`.
* (T5) *Split.* For $`A^\pm \in \mathcal C_n` there is $`G \in \mathcal C_{n+1}` with
  $`|\langle w, Gv\rangle - \tfrac12(\langle V_n^+w, A^+V_n^+v\rangle + \langle V_n^-w, A^-V_n^-v\rangle)|
  \le \gamma_{n+1}\|v\|\|w\|`.
* (T6) $`\gamma_{n+1} \le 2^{-(n+3)}\mu_k` for all $`k \le n` with $`k \equiv 1 \pmod 3`.
* (T7) *Conversion.* If $`n \equiv 2 \pmod 3`: $`\deg N_n < d_n`, $`c_n < d_{n+1}`,
  $`\|T_{n+1}^{c_n}\| \le \|N_n(T_n)\| + 2` and
  $`\|T_{n+1}^{c_n}V_n v - V_n N_n(T_n)v\| \le \eta_{n+1}\|v\|`.
* (T8) For every polynomial $`q`, every $`\varepsilon > 0` and every $`M` there is
  $`n \ge M` with $`n \equiv 2 \pmod 3`, $`\deg N_n \le \deg q + 1` and
  $`\|N_n - Xq\|_1 \le \varepsilon`. -/
@[blueprint]
structure GTower where
  /-- the spaces $`K_n` -/
  K : ℕ → Type
  /-- the norm of $`K_n` -/
  [nacg : ∀ n, NormedAddCommGroup (K n)]
  /-- the inner product of $`K_n` -/
  [ips : ∀ n, InnerProductSpace ℂ (K n)]
  /-- $`K_n` is finite-dimensional -/
  [fd : ∀ n, FiniteDimensional ℂ (K n)]
  /-- the operators $`T_n` -/
  T : ∀ n, K n →L[ℂ] K n
  /-- the isometric embedding $`V_n \colon K_n \to K_{n+1}` -/
  V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)
  /-- $`V_n^- \colon K_{n+1} \to K_n` -/
  Vm : ∀ n, K (n + 1) →L[ℂ] K n
  /-- $`V_n^+ \colon K_{n+1} \to K_n` -/
  Vp : ∀ n, K (n + 1) →L[ℂ] K n
  /-- the degree bound $`d_n` at level $`n` (the dimension of $`K_n`) -/
  d : ℕ → ℕ
  /-- the error $`\eta_n` of the step to level $`n` -/
  η : ℕ → ℝ
  /-- the $`\ell^1` radius $`\theta_n` of the class at level $`n` -/
  θ : ℕ → ℝ
  /-- the Reach constant $`\mu_n` at level $`n` (meaningful for $`n \equiv 1 \pmod 3`) -/
  μ : ℕ → ℝ
  /-- the Split error $`\gamma_n` of the step to level $`n` -/
  γ : ℕ → ℝ
  /-- the conversion exponent $`c_n` of the step from $`n` to $`n + 1` (meaningful for
  $`n \equiv 2 \pmod 3`) -/
  cexp : ℕ → ℕ
  /-- the conversion target $`N_n` of the step from $`n` to $`n + 1` (meaningful for
  $`n \equiv 2 \pmod 3`) -/
  cN : ℕ → ℂ[X]
  /-- $`d_n \ge 1` -/
  d_pos : ∀ n, 0 < d n
  /-- $`d_n \le d_{n+1}` -/
  d_mono : ∀ n, d n ≤ d (n + 1)
  /-- $`\eta_n > 0` -/
  η_pos : ∀ n, 0 < η n
  /-- $`\eta_n \le 2^{-n}` -/
  η_le : ∀ n, η n ≤ (1 / 2) ^ n
  /-- $`\theta_n > 0` -/
  θ_pos : ∀ n, 0 < θ n
  /-- $`\theta_n \le 1` -/
  θ_le : ∀ n, θ n ≤ 1
  /-- $`\mu_n > 0` -/
  μ_pos : ∀ n, 0 < μ n
  /-- $`\gamma_n \ge 0` -/
  γ_nonneg : ∀ n, 0 ≤ γ n
  /-- (T1) $`\|T_n\| \le 3` -/
  norm_T : ∀ n, ‖T n‖ ≤ 3
  /-- (T1) $`V_n` nearly intertwines $`T_n` and $`T_{n+1}` -/
  inter : ∀ n (v : K n), ‖T (n + 1) (V n v) - V n (T n v)‖ ≤ η (n + 1) * ‖v‖
  /-- (T2) the norm bound for polynomials of degree less than $`d_n` -/
  poly_le : ∀ n (p : ℂ[X]), p.natDegree < d n →
    ‖aeval (T (n + 1)) p‖ ≤ max ‖aeval (T n) p‖ (2 * l1 p) + η (n + 1) * l1 p
  /-- (T2) $`V_n` nearly intertwines polynomials of degree less than $`d_n` -/
  spill : ∀ n (p : ℂ[X]), p.natDegree < d n → ∀ v : K n,
    ‖aeval (T (n + 1)) p (V n v) - V n (aeval (T n) p v)‖ ≤ η (n + 1) * l1 p * ‖v‖
  /-- (T3) $`V_n^- V_n = \mathrm{id}` -/
  Vm_V : ∀ n (b : K n), Vm n (V n b) = b
  /-- (T3) $`V_n^+ V_n = \mathrm{id}` -/
  Vp_V : ∀ n (b : K n), Vp n (V n b) = b
  /-- (T3) $`\tfrac12(\|V_n^-v\|^2 + \|V_n^+v\|^2) \le \|v\|^2` -/
  pyth : ∀ n (v : K (n + 1)), (‖Vm n v‖ ^ 2 + ‖Vp n v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  /-- (T4) Reach, at the levels $`n + 1` with $`n \equiv 0 \pmod 3` -/
  reach : ∀ n, n % 3 = 0 → ∀ v w : K (n + 1), ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vm n v‖ → 1 / 2 ≤ ‖Vp n w‖ →
    ∃ A ∈ Cls (T (n + 1)) (d (n + 1)) (θ (n + 1)), μ (n + 1) ≤ (⟪w, A v⟫_ℂ).re
  /-- (T5) Split, at every step -/
  split : ∀ n (Ap Am : K n →L[ℂ] K n), Ap ∈ Cls (T n) (d n) (θ n) → Am ∈ Cls (T n) (d n) (θ n) →
    ∃ G ∈ Cls (T (n + 1)) (d (n + 1)) (θ (n + 1)), ∀ v w : K (n + 1),
      ‖⟪w, G v⟫_ℂ - (⟪Vp n w, Ap (Vp n v)⟫_ℂ + ⟪Vm n w, Am (Vm n v)⟫_ℂ) / 2‖
        ≤ γ (n + 1) * ‖v‖ * ‖w‖
  /-- (T6) the Split errors are small against the Reach constants of all earlier Reach levels -/
  γ_le : ∀ n k, k ≤ n → k % 3 = 1 → γ (n + 1) ≤ (1 / 2) ^ (n + 3) * μ k
  /-- $`\dim K_n < \dim K_{n+1}` -/
  rank_lt : ∀ n, finrank ℂ (K n) < finrank ℂ (K (n + 1))
  /-- (T7) $`c_n < d_{n+1}` -/
  conv_lt : ∀ n, n % 3 = 2 → cexp n < d (n + 1)
  /-- (T7) $`\deg N_n < d_n` -/
  conv_deg : ∀ n, n % 3 = 2 → (cN n).natDegree < d n
  /-- (T7) $`\|T_{n+1}^{c_n}\| \le \|N_n(T_n)\| + 2` -/
  conv_norm : ∀ n, n % 3 = 2 → ‖T (n + 1) ^ cexp n‖ ≤ ‖aeval (T n) (cN n)‖ + 2
  /-- (T7) $`T_{n+1}^{c_n}` acts on $`V_n K_n` almost as $`N_n(T_n)` -/
  conv_apx : ∀ n, n % 3 = 2 → ∀ v : K n,
    ‖(T (n + 1) ^ cexp n) (V n v) - V n (aeval (T n) (cN n) v)‖ ≤ η (n + 1) * ‖v‖
  /-- (T8) every $`Xq` is approximated by the targets $`N_n` of arbitrarily late conversion steps -/
  conv_dense : ∀ q : ℂ[X], ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ n, M ≤ n ∧ n % 3 = 2 ∧
    (cN n).natDegree ≤ q.natDegree + 1 ∧ l1 (cN n - X * q) ≤ ε

attribute [instance] GTower.nacg GTower.ips GTower.fd

end Hyp
