/-
Abstract interfaces of the two finite-dimensional steps of `subset.tex`:

* `Subset.SepOut t e τ η lam ξ`    : the output of Proposition 3.1 (`prop:sep-step`, two-ended separation);
* `Subset.ConvOut t e q ϑ τ η ξ m c`: the output of Proposition 4.1 (`prop:conversion`, polynomial
  conversion) for a given number of rows `m + 1` and a given row length `c`.

The existence statements are `Subset.exists_sepOut` (`Subset/SepStep.lean`) and `Subset.exists_convOut`
(`Subset/ConvStep.lean`).

Conventions.
* `J† = ContinuousLinearMap.adjoint J`; finite-dimensional spaces are complete by the scoped instance
  `Subset.completeSpaceOfFiniteDimensional`.
* "`JK` reduces `D` and `DJ = Jt`" is stated as `D J = J t` and `D† J = J t†` (equivalent formulation).
* `conjIso J A = J A J†`.
* `rho τ d = (1 + τ)^{1/d}`.
* `Re ⟨g(S) v, w⟩` (paper: linear in the first variable) is `(⟪w, g(S) v⟫_ℂ).re`.
-/

import Subset.Defs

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

/-- `ρ = (1 + τ)^{1/d}`. -/
def rho (τ : ℝ) (d : ℕ) : ℝ := (1 + τ) ^ ((1 : ℝ) / d)

/-- `max_{0 ≤ k < d} ‖t^k‖` (equal to `0` if `d = 0`). -/
def maxPowNorm {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] (t : K →L[ℂ] K) (d : ℕ) : ℝ :=
  ⨆ k : Fin d, ‖t ^ (k : ℕ)‖

section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `J A J†` for an isometry `J : K → E` and an operator `A` on `K`. -/
def conjIso (J : K →ₗᵢ[ℂ] E) (A : K →L[ℂ] K) : E →L[ℂ] E :=
  J.toContinuousLinearMap ∘L A ∘L adjoint J.toContinuousLinearMap

theorem conjIso_apply (J : K →ₗᵢ[ℂ] E) (A : K →L[ℂ] K) (x : E) :
    conjIso J A x = J (A (adjoint J.toContinuousLinearMap x)) := rfl

end

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The output of Proposition 3.1 (`prop:sep-step`, two-ended separation) for a block `(K, t, e)` of
dimension `d = finrank ℂ K`, numbers `0 < τ, η ≤ 1`, `λ ≥ 2` and `ξ > 0`: an integer `P ≥ d + 2`, a space
`E` of dimension `2 d P`, isometries `J₋, J₊ : K → E` with orthogonal ranges, a block `(E, S, J₋ e)` and an
operator `D` on `E` with the properties (a)–(e). The derived statements of (a) about
`V = (J₋ + J₊)/√2` and `Ṽ = (J₊ − J₋)/√2` are the lemmas `SepOut.D_V`, … below. -/
structure SepOut (t : K →L[ℂ] K) (e : K) (τ η lam ξ : ℝ) where
  /-- the exponent `P` -/
  P : ℕ
  /-- the new space `E` -/
  E : Type
  [nacg : NormedAddCommGroup E]
  [ips : InnerProductSpace ℂ E]
  [fd : FiniteDimensional ℂ E]
  /-- the first copy `J₋` -/
  Jm : K →ₗᵢ[ℂ] E
  /-- the second copy `J₊` -/
  Jp : K →ₗᵢ[ℂ] E
  /-- the new operator `S` -/
  S : E →L[ℂ] E
  /-- the comparison operator `D` -/
  D : E →L[ℂ] E
  /-- `P ≥ d + 2` -/
  P_ge : finrank ℂ K + 2 ≤ P
  /-- `dim E = 2 d P` -/
  finrank_E : finrank ℂ E = 2 * finrank ℂ K * P
  /-- the ranges of `J₋` and `J₊` are orthogonal -/
  orth : ∀ v w : K, ⟪Jm v, Jp w⟫_ℂ = 0
  /-- `(E, S, J₋ e)` is a block -/
  block : IsBlock S (Jm e)
  /-- (a) `D J₋ = J₋ t` -/
  D_Jm : D ∘L Jm.toContinuousLinearMap = Jm.toContinuousLinearMap ∘L t
  /-- (a) `D J₊ = J₊ t` -/
  D_Jp : D ∘L Jp.toContinuousLinearMap = Jp.toContinuousLinearMap ∘L t
  /-- (a) `J₋ K` reduces `D`: `D† J₋ = J₋ t†` -/
  Dadj_Jm : adjoint D ∘L Jm.toContinuousLinearMap = Jm.toContinuousLinearMap ∘L adjoint t
  /-- (a) `J₊ K` reduces `D`: `D† J₊ = J₊ t†` -/
  Dadj_Jp : adjoint D ∘L Jp.toContinuousLinearMap = Jp.toContinuousLinearMap ∘L adjoint t
  /-- (a) the index set of the truncated shifts -/
  ι : Type
  /-- (a) the lengths of the truncated shifts -/
  len : ι → ℕ
  /-- (a) the weights of the truncated shifts -/
  w : ι → ℝ
  /-- (a) each weight is `1` or `ρ = (1 + τ)^{1/d}` -/
  w_eq : ∀ i, w i = 1 ∨ w i = rho τ (finrank ℂ K)
  /-- (a) on `(J₋K ⊕ J₊K)ᗮ`, `D` is an orthogonal sum of truncated shifts -/
  shifts : IsTruncShifts D
    (LinearMap.range Jm.toLinearMap ⊔ LinearMap.range Jp.toLinearMap) len w
  /-- (a) for `1 ≤ k < d`, one of the summands is `F_k` (weight `1`, length `k`) -/
  exists_F : ∀ k, 1 ≤ k → k < finrank ℂ K → ∃ i, w i = 1 ∧ len i = k
  /-- (b) `rank (S − D) ≤ 4d − 1` -/
  rank_le : finrank ℂ (LinearMap.range ((S - D : E →L[ℂ] E) : E →ₗ[ℂ] E)) ≤ 4 * finrank ℂ K - 1
  /-- (b) `‖S − D‖₁ ≤ ξ` -/
  traceNorm_le : traceNorm (S - D) ≤ ξ
  /-- (b), (2.8) `eq:low-diff` -/
  low_diff : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K → ‖aeval S p - aeval D p‖ ≤ η * l1 p
  /-- (b), (2.9) `eq:low-norm` -/
  low_norm : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p‖ ≤ max ‖aeval t p‖ ((1 + τ) * l1 p) + η * l1 p
  /-- (b), (2.10) `eq:low-inter` for `J₋` -/
  low_inter_m : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p ∘L Jm.toContinuousLinearMap - Jm.toContinuousLinearMap ∘L aeval t p‖ ≤ η * l1 p
  /-- (b), (2.10) `eq:low-inter` for `J₊` -/
  low_inter_p : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p ∘L Jp.toContinuousLinearMap - Jp.toContinuousLinearMap ∘L aeval t p‖ ≤ η * l1 p
  /-- (b), (2.10) `eq:low-inter`, adjoints, for `J₋` -/
  low_inter_adj_m : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖adjoint (aeval S p) ∘L Jm.toContinuousLinearMap
      - Jm.toContinuousLinearMap ∘L adjoint (aeval t p)‖ ≤ η * l1 p
  /-- (b), (2.10) `eq:low-inter`, adjoints, for `J₊` -/
  low_inter_adj_p : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖adjoint (aeval S p) ∘L Jp.toContinuousLinearMap
      - Jp.toContinuousLinearMap ∘L adjoint (aeval t p)‖ ≤ η * l1 p
  /-- (b), (2.11) `eq:low-comp` with the two copy heads -/
  low_comp : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p - (conjIso Jm (aeval t p) + conjIso Jp (aeval t p))‖ ≤ (1 + τ + η) * l1 p
  /-- (c) `‖S^P − λ (J₊ t J₊† − J₋ t J₋†)‖ ≤ 2` -/
  long_power : ‖S ^ P - (lam : ℂ) • (conjIso Jp t - conjIso Jm t)‖ ≤ 2
  /-- (d) Splitting, with `B₀ = max{2, max_{k<d} ‖t^k‖}` and `ω = (3B₀ + 2)/λ + η B₀/2`.
  (`g ∈ Tests S (2θ/λ)` says: `g ∈ z²ℂ[z]`, `deg g < dim E = 2dP`, `|g|₁ ≤ 2θ/λ`, `‖g(S)‖ ≤ 1`.) -/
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

/-- The output of Proposition 4.1 (`prop:conversion`, polynomial conversion) for a block `(K, t, e)` of
dimension `d`, a polynomial `q`, numbers `ϑ, τ, η, ξ`, an integer `m` (there are `m + 1` rows) and a row
length `c`: a space `E` of dimension `(m + 1) c`, an isometry `J : K → E`, a block `(E, S, J e)` and an
operator `D` on `E` with the properties (a)–(d). -/
structure ConvOut (t : K →L[ℂ] K) (e : K) (q : ℂ[X]) (ϑ τ η ξ : ℝ) (m c : ℕ) where
  /-- the new space `E` -/
  E : Type
  [nacg : NormedAddCommGroup E]
  [ips : InnerProductSpace ℂ E]
  [fd : FiniteDimensional ℂ E]
  /-- the copy `J` -/
  J : K →ₗᵢ[ℂ] E
  /-- the new operator `S` -/
  S : E →L[ℂ] E
  /-- the comparison operator `D` -/
  D : E →L[ℂ] E
  /-- `dim E = (m + 1) c` -/
  finrank_E : finrank ℂ E = (m + 1) * c
  /-- `(E, S, J e)` is a block -/
  block : IsBlock S (J e)
  /-- (a) `D J = J t` -/
  D_J : D ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L t
  /-- (a) `J K` reduces `D`: `D† J = J t†` -/
  Dadj_J : adjoint D ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L adjoint t
  /-- (a) on `(JK)ᗮ`, `D` is an orthogonal sum of `m` truncated shifts of weight `1` and length `d` and
  of `m + 1` truncated shifts of weight `ρ` and length `c − d` -/
  shifts : IsTruncShifts D (LinearMap.range J.toLinearMap) (ι := Fin m ⊕ Fin (m + 1))
    (Sum.elim (fun _ => finrank ℂ K) (fun _ => c - finrank ℂ K))
    (Sum.elim (fun _ => 1) (fun _ => rho τ (finrank ℂ K)))
  /-- (b) `rank (S − D) ≤ 2m + 1` -/
  rank_le : finrank ℂ (LinearMap.range ((S - D : E →L[ℂ] E) : E →ₗ[ℂ] E)) ≤ 2 * m + 1
  /-- (b) `‖S − D‖₁ ≤ ξ` -/
  traceNorm_le : traceNorm (S - D) ≤ ξ
  /-- (b), (2.8) `eq:low-diff` -/
  low_diff : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K → ‖aeval S p - aeval D p‖ ≤ η * l1 p
  /-- (b), (2.9) `eq:low-norm` -/
  low_norm : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p‖ ≤ max ‖aeval t p‖ ((1 + τ) * l1 p) + η * l1 p
  /-- (b), (2.10) `eq:low-inter` -/
  low_inter : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L aeval t p‖ ≤ η * l1 p
  /-- (b), (2.10) `eq:low-inter`, adjoints -/
  low_inter_adj : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖adjoint (aeval S p) ∘L J.toContinuousLinearMap
      - J.toContinuousLinearMap ∘L adjoint (aeval t p)‖ ≤ η * l1 p
  /-- (b), (2.11) `eq:low-comp` with the single copy head -/
  low_comp : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p - conjIso J (aeval t p)‖ ≤ (1 + τ + η) * l1 p
  /-- (c) `J† S^c J = q(t)` -/
  compress_pow : adjoint J.toContinuousLinearMap ∘L (S ^ c) ∘L J.toContinuousLinearMap = aeval t q
  /-- (c) `‖S^c J − J q(t)‖ ≤ η` -/
  pow_inter : ‖(S ^ c) ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L aeval t q‖ ≤ η
  /-- (c) `‖(S†)^c J − J q(t)†‖ ≤ η` -/
  pow_inter_adj : ‖(adjoint S ^ c) ∘L J.toContinuousLinearMap
      - J.toContinuousLinearMap ∘L adjoint (aeval t q)‖ ≤ η
  /-- (d) `‖S^c‖ ≤ max{‖q(t)‖, ϑ} + η` -/
  norm_pow : ‖S ^ c‖ ≤ max ‖aeval t q‖ ϑ + η

attribute [instance] ConvOut.nacg ConvOut.ips ConvOut.fd

/-! ### The isometries `V = (J₋ + J₊)/√2` and `Ṽ = (J₊ − J₋)/√2` of Proposition 3.1(a) -/

namespace SepOut

variable {t : K →L[ℂ] K} {e : K} {τ η lam ξ : ℝ} (X : SepOut t e τ η lam ξ)

private theorem norm_comb (s : ℂ) (hs : ‖s‖ = 1) (v : K) :
    ‖((Real.sqrt 2 : ℂ)⁻¹) • (X.Jp v + s • X.Jm v)‖ = ‖v‖ := by
  have h0 : ⟪X.Jp v, s • X.Jm v⟫_ℂ = 0 := by
    rw [inner_smul_right, ← inner_conj_symm, X.orth, map_zero, mul_zero]
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [norm_smul, hs, one_mul, LinearIsometry.norm_map, LinearIsometry.norm_map] at h1
  have h2 : ‖X.Jp v + s • X.Jm v‖ = Real.sqrt 2 * ‖v‖ := by
    rw [← Real.sqrt_mul_self (norm_nonneg (X.Jp v + s • X.Jm v)), h1, ← two_mul,
      Real.sqrt_mul (by norm_num), Real.sqrt_mul_self (norm_nonneg v)]
  have h3 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h3.le, h2]
  field_simp

/-- `V = (J₋ + J₊)/√2`. -/
def V : K →ₗᵢ[ℂ] X.E where
  toLinearMap := ((Real.sqrt 2 : ℂ)⁻¹) • (X.Jp.toLinearMap + X.Jm.toLinearMap)
  norm_map' v := by
    simpa using X.norm_comb 1 (by simp) v

/-- `Ṽ = (J₊ − J₋)/√2`. -/
def Vt : K →ₗᵢ[ℂ] X.E where
  toLinearMap := ((Real.sqrt 2 : ℂ)⁻¹) • (X.Jp.toLinearMap + (-1 : ℂ) • X.Jm.toLinearMap)
  norm_map' v := by
    simpa using X.norm_comb (-1) (by simp) v

theorem V_apply (v : K) : X.V v = ((Real.sqrt 2 : ℂ)⁻¹) • (X.Jp v + X.Jm v) := rfl

theorem Vt_apply (v : K) : X.Vt v = ((Real.sqrt 2 : ℂ)⁻¹) • (X.Jp v + (-1 : ℂ) • X.Jm v) := rfl

/-- Proposition 3.1(a): `D V = V t`. -/
theorem D_V : X.D ∘L X.V.toContinuousLinearMap = X.V.toContinuousLinearMap ∘L t := by
  ext v
  have h1 := DFunLike.congr_fun X.D_Jm v
  have h2 := DFunLike.congr_fun X.D_Jp v
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h1 h2 ⊢
  simp only [V_apply, map_smul, map_add, h1, h2]

/-- Proposition 3.1(a): `D† V = V t†`. -/
theorem Dadj_V :
    adjoint X.D ∘L X.V.toContinuousLinearMap = X.V.toContinuousLinearMap ∘L adjoint t := by
  ext v
  have h1 := DFunLike.congr_fun X.Dadj_Jm v
  have h2 := DFunLike.congr_fun X.Dadj_Jp v
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h1 h2 ⊢
  simp only [V_apply, map_smul, map_add, h1, h2]

/-- Proposition 3.1(a): `D Ṽ = Ṽ t`. -/
theorem D_Vt : X.D ∘L X.Vt.toContinuousLinearMap = X.Vt.toContinuousLinearMap ∘L t := by
  ext v
  have h1 := DFunLike.congr_fun X.D_Jm v
  have h2 := DFunLike.congr_fun X.D_Jp v
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h1 h2 ⊢
  simp only [Vt_apply, map_smul, map_add, h1, h2]

/-- Proposition 3.1(a): `D† Ṽ = Ṽ t†`. -/
theorem Dadj_Vt :
    adjoint X.D ∘L X.Vt.toContinuousLinearMap = X.Vt.toContinuousLinearMap ∘L adjoint t := by
  ext v
  have h1 := DFunLike.congr_fun X.Dadj_Jm v
  have h2 := DFunLike.congr_fun X.Dadj_Jp v
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h1 h2 ⊢
  simp only [Vt_apply, map_smul, map_add, h1, h2]

/-- The ranges of `V` and `Ṽ` are orthogonal. -/
theorem inner_V_Vt (v w : K) : ⟪X.V v, X.Vt w⟫_ℂ = 0 := by
  have h1 : ⟪X.Jp v, X.Jm w⟫_ℂ = 0 := by rw [← inner_conj_symm, X.orth, map_zero]
  have h3 : ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2)⁻¹ : ℝ) := by push_cast; rfl
  rw [V_apply, Vt_apply, h3, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_add_right, inner_smul_right, inner_smul_right, X.orth, h1, LinearIsometry.inner_map_map,
    LinearIsometry.inner_map_map]
  ring

end SepOut

end Subset
