import Subset.Defs

/-!
# Outputs of the finite-dimensional steps

Common notions of the two finite-dimensional steps of `overleaf/subset.tex`, and the record
`Subset.SepOut t e τ η lam ξ` of the output of the separation step (Proposition 3.1,
`prop:sep-step`; built in `Subset/SepStep.lean`). Proposition 3.1 in the form of the paper is
`Subset.separation` (`Subset/Separation.lean`).

Conventions.
* `J† = ContinuousLinearMap.adjoint J`; finite-dimensional spaces are complete by the scoped
  instance `Subset.completeSpaceOfFiniteDimensional`.
* "$`JK` reduces $`D` and $`DJ = Jt`" is stated as $`D J = J t` and $`D^\dagger J = J t^\dagger`
  (equivalent formulation).
* `conjIso J A = J A J†`.
* `rho τ d = (1 + τ)^{1/d}`.
* $`\operatorname{Re} \langle g(S) v, w\rangle` (paper: linear in the first variable) is
  $`\operatorname{Re}\langle w, g(S) v\rangle`.
-/

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

/-- A finite-dimensional complex normed space is complete. (Scoped: needed for adjoints.) -/
scoped instance (priority := 100) completeSpaceOfFiniteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] : CompleteSpace E :=
  FiniteDimensional.completeSpace ℂ E

/-- $`\rho = (1 + \tau)^{1/d}`. -/
def rho (τ : ℝ) (d : ℕ) : ℝ := (1 + τ) ^ ((1 : ℝ) / d)

/-- $`\max_{0 \le k < d} \|t^k\|` (equal to $`0` if $`d = 0`). -/
def maxPowNorm {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] (t : K →L[ℂ] K) (d : ℕ) : ℝ :=
  ⨆ k : Fin d, ‖t ^ (k : ℕ)‖

section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- $`J A J^\dagger` for an isometry $`J : K \to E` and an operator $`A` on $`K`. -/
def conjIso (J : K →ₗᵢ[ℂ] E) (A : K →L[ℂ] K) : E →L[ℂ] E :=
  J.toContinuousLinearMap ∘L A ∘L adjoint J.toContinuousLinearMap

theorem conjIso_apply (J : K →ₗᵢ[ℂ] E) (A : K →L[ℂ] K) (x : E) :
    conjIso J A x = J (A (adjoint J.toContinuousLinearMap x)) := rfl

theorem adjoint_isometry_apply (J : K →ₗᵢ[ℂ] E) (v : K) :
    adjoint J.toContinuousLinearMap (J v) = v := by
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact J.inner_map_map v w

theorem norm_adjoint_isometry_le (J : K →ₗᵢ[ℂ] E) (x : E) :
    ‖adjoint J.toContinuousLinearMap x‖ ≤ ‖x‖ := by
  have h1 : ‖adjoint J.toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact J.norm_toContinuousLinearMap_le
  simpa using (adjoint J.toContinuousLinearMap).le_of_opNorm_le h1 x

end

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The output of Proposition 3.1 (`prop:sep-step`, two-ended separation) for a block $`(K, t, e)`
of dimension $`d = \dim_{\mathbb C} K`, numbers $`0 < \tau, \eta \le 1`, $`\lambda \ge 2` and
$`\xi > 0`: an integer $`P \ge d + 2`, a space $`E` of dimension $`2 d P`, isometries
$`J_-, J_+ : K \to E` with orthogonal ranges, a block $`(E, S, J_- e)` and an operator $`D` on $`E`
with the properties (a)–(e). -/
structure SepOut (t : K →L[ℂ] K) (e : K) (τ η lam ξ : ℝ) where
  /-- the exponent $`P` -/
  P : ℕ
  /-- the new space $`E` -/
  E : Type
  [nacg : NormedAddCommGroup E]
  [ips : InnerProductSpace ℂ E]
  [fd : FiniteDimensional ℂ E]
  /-- the first copy $`J_-` -/
  Jm : K →ₗᵢ[ℂ] E
  /-- the second copy $`J_+` -/
  Jp : K →ₗᵢ[ℂ] E
  /-- the new operator $`S` -/
  S : E →L[ℂ] E
  /-- the comparison operator $`D` -/
  D : E →L[ℂ] E
  /-- $`P \ge d + 2` -/
  P_ge : finrank ℂ K + 2 ≤ P
  /-- $`\dim E = 2 d P` -/
  finrank_E : finrank ℂ E = 2 * finrank ℂ K * P
  /-- the ranges of $`J_-` and $`J_+` are orthogonal -/
  orth : ∀ v w : K, ⟪Jm v, Jp w⟫_ℂ = 0
  /-- $`(E, S, J_- e)` is a block -/
  block : IsBlock S (Jm e)
  /-- (a) $`D J_- = J_- t` -/
  D_Jm : D ∘L Jm.toContinuousLinearMap = Jm.toContinuousLinearMap ∘L t
  /-- (a) $`D J_+ = J_+ t` -/
  D_Jp : D ∘L Jp.toContinuousLinearMap = Jp.toContinuousLinearMap ∘L t
  /-- (a) $`J_- K` reduces $`D`: $`D^\dagger J_- = J_- t^\dagger` -/
  Dadj_Jm : adjoint D ∘L Jm.toContinuousLinearMap = Jm.toContinuousLinearMap ∘L adjoint t
  /-- (a) $`J_+ K` reduces $`D`: $`D^\dagger J_+ = J_+ t^\dagger` -/
  Dadj_Jp : adjoint D ∘L Jp.toContinuousLinearMap = Jp.toContinuousLinearMap ∘L adjoint t
  /-- (a) the index set of the truncated shifts -/
  ι : Type
  /-- (a) the lengths of the truncated shifts -/
  len : ι → ℕ
  /-- (a) the weights of the truncated shifts -/
  w : ι → ℝ
  /-- (a) each weight is $`1` or $`\rho = (1 + \tau)^{1/d}` -/
  w_eq : ∀ i, w i = 1 ∨ w i = rho τ (finrank ℂ K)
  /-- (a) on $`(J_-K \oplus J_+K)^\perp`, $`D` is an orthogonal sum of truncated shifts -/
  shifts : IsTruncShifts D
    (LinearMap.range Jm.toLinearMap ⊔ LinearMap.range Jp.toLinearMap) len w
  /-- (a) for $`1 \le k < d`, one of the summands is $`F_k` (weight $`1`, length $`k`) -/
  exists_F : ∀ k, 1 ≤ k → k < finrank ℂ K → ∃ i, w i = 1 ∧ len i = k
  /-- (b) $`\operatorname{rank} (S - D) \le 4d - 1` -/
  rank_le : finrank ℂ (LinearMap.range ((S - D : E →L[ℂ] E) : E →ₗ[ℂ] E)) ≤ 4 * finrank ℂ K - 1
  /-- (b) $`\|S - D\|_1 \le \xi` -/
  traceNorm_le : traceNorm (S - D) ≤ ξ
  /-- (b), (2.9) `eq:low-diff` -/
  low_diff : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K → ‖aeval S p - aeval D p‖ ≤ η * l1 p
  /-- (b), (2.10) `eq:low-norm` -/
  low_norm : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p‖ ≤ max ‖aeval t p‖ ((1 + τ) * l1 p) + η * l1 p
  /-- (b), (2.11) `eq:low-inter` for $`J_-` -/
  low_inter_m : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p ∘L Jm.toContinuousLinearMap - Jm.toContinuousLinearMap ∘L aeval t p‖ ≤ η * l1 p
  /-- (b), (2.11) `eq:low-inter` for $`J_+` -/
  low_inter_p : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p ∘L Jp.toContinuousLinearMap - Jp.toContinuousLinearMap ∘L aeval t p‖ ≤ η * l1 p
  /-- (b), (2.11) `eq:low-inter`, adjoints, for $`J_-` -/
  low_inter_adj_m : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖adjoint (aeval S p) ∘L Jm.toContinuousLinearMap
      - Jm.toContinuousLinearMap ∘L adjoint (aeval t p)‖ ≤ η * l1 p
  /-- (b), (2.11) `eq:low-inter`, adjoints, for $`J_+` -/
  low_inter_adj_p : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖adjoint (aeval S p) ∘L Jp.toContinuousLinearMap
      - Jp.toContinuousLinearMap ∘L adjoint (aeval t p)‖ ≤ η * l1 p
  /-- (b), (2.12) `eq:low-comp` with the two copy heads -/
  low_comp : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p - (conjIso Jm (aeval t p) + conjIso Jp (aeval t p))‖ ≤ (1 + τ + η) * l1 p
  /-- (c) $`\|S^P - \lambda (J_+ t J_+^\dagger - J_- t J_-^\dagger)\| \le 2` -/
  long_power : ‖S ^ P - (lam : ℂ) • (conjIso Jp t - conjIso Jm t)‖ ≤ 2
  /-- (d) Splitting, with $`B_0 = \max\{2, \max_{k<d} \|t^k\|\}` and
  $`\omega = (3B_0 + 2)/\lambda + \eta B_0/2`. (`g ∈ Tests S (2θ/λ)` says: $`g \in z^2\mathbb C[z]`,
  $`\deg g < \dim E = 2dP`, $`|g|_1 \le 2\theta/\lambda`, $`\|g(S)\| \le 1`.) -/
  split : ∀ θ : ℝ, 0 < θ → ∀ pp ∈ Tests t θ, ∀ pm ∈ Tests t θ,
    ∃ g ∈ Tests S (2 * θ / lam),
      ‖aeval S g - conjIso Jp (aeval t pp) - conjIso Jm (aeval t pm)‖ ≤
        4 * θ * ((max 2 (maxPowNorm t (finrank ℂ K)) + 1) *
            ((3 * max 2 (maxPowNorm t (finrank ℂ K)) + 2) / lam
              + η * max 2 (maxPowNorm t (finrank ℂ K)) / 2)
          + η * max 2 (maxPowNorm t (finrank ℂ K)))
  /-- (e) Reach -/
  reach : ∀ θ' : ℝ, 0 < θ' → ∃ μ : ℝ, 0 < μ ∧ ∀ v w : E, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
    1 / 2 ≤ ‖(Real.sqrt 2 : ℂ) • adjoint Jm.toContinuousLinearMap v‖ →
    1 / 2 ≤ ‖(Real.sqrt 2 : ℂ) • adjoint Jp.toContinuousLinearMap w‖ →
    ∃ g ∈ Tests S θ', μ ≤ (⟪w, aeval S g v⟫_ℂ).re

attribute [instance] SepOut.nacg SepOut.ips SepOut.fd

end Subset
