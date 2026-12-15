import Subset.SepStep
import Blueprint.PaperEnv
import VersoBlueprint

/-!
# The separation step

Proposition 3.1 (`prop:sep-step`, two-ended separation) of `overleaf/subset.tex` in the form of the
paper: `IsSeparation` collects parts (a)–(e), and `separation` is the proposition. The proof is the
one of `Subset/SepStep.lean` (Steps 1–5), with the constant
$`B = \max\{1 + \tau, \max_{k<d} \|t^k\|\}` of Lemma 2.2 in part (d).
-/

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

/-- Parts (a)–(e) of Proposition 3.1 (`prop:sep-step`) for a block $`(K, t, e)`, numbers
$`\tau, \eta, \lambda`, an integer $`P`, isometries $`J_-, J_+ : K \to E`, a block $`(E, S, J_-e)`
and an operator $`D` on $`E`. In (d), $`B = \max\{1 + \tau, \max_{k<d} \|t^k\|\}` (`lowB t τ`) and
$`\varpi = (3B + 2)/\lambda + \eta B/2` ({name}`Sep.ω`); the membership `g ∈ Tests S θ'` says
$`g \in z^2\mathbb C[z]`, $`\deg g < \dim E = 2dP`, $`|g|_1 \le \theta'` and $`\|g(S)\| \le 1`. -/
structure IsSeparation (t : K →L[ℂ] K) (e : K) (τ η lam : ℝ) (P : ℕ)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (Jm Jp : K →ₗᵢ[ℂ] E) (S D : E →L[ℂ] E) : Prop where
  /-- $`\dim E = 2dP` -/
  finrank_E : finrank ℂ E = 2 * d * P
  /-- the ranges of $`J_-` and $`J_+` are orthogonal -/
  orth : ∀ v w : K, ⟪Jm v, Jp w⟫_ℂ = 0
  /-- $`(E, S, J_-e)` is a block -/
  block : IsBlock S (Jm e)
  /-- (a) $`D J_- = J_- t` -/
  D_Jm : D ∘L Jm.toContinuousLinearMap = Jm.toContinuousLinearMap ∘L t
  /-- (a) $`D J_+ = J_+ t` -/
  D_Jp : D ∘L Jp.toContinuousLinearMap = Jp.toContinuousLinearMap ∘L t
  /-- (a) $`J_-K` reduces $`D` -/
  Dadj_Jm : adjoint D ∘L Jm.toContinuousLinearMap = Jm.toContinuousLinearMap ∘L adjoint t
  /-- (a) $`J_+K` reduces $`D` -/
  Dadj_Jp : adjoint D ∘L Jp.toContinuousLinearMap = Jp.toContinuousLinearMap ∘L adjoint t
  /-- (a) on $`(J_-K \oplus J_+K)^\perp`, $`D` is an orthogonal sum of truncated shifts of weight $`1`
  or $`\rho = (1 + \tau)^{1/d}` -/
  shifts : ∃ (ι : Type) (len : ι → ℕ) (w : ι → ℝ), (∀ i, w i = 1 ∨ w i = rho τ d) ∧
    IsTruncShifts D (LinearMap.range Jm.toLinearMap ⊔ LinearMap.range Jp.toLinearMap) len w
  /-- (a) $`V = (J_- + J_+)/\sqrt 2` satisfies $`D V = V t` -/
  D_V : D ∘L ((Real.sqrt 2 : ℂ)⁻¹ • (Jm.toContinuousLinearMap + Jp.toContinuousLinearMap)) =
    ((Real.sqrt 2 : ℂ)⁻¹ • (Jm.toContinuousLinearMap + Jp.toContinuousLinearMap)) ∘L t
  /-- (b) $`\|S - D\| \le \eta` -/
  norm_sub_le : ‖S - D‖ ≤ η
  /-- (b), (2.9) `eq:low-diff` -/
  low_diff : ∀ p : ℂ[X], p.natDegree ≤ d → ‖aeval S p - aeval D p‖ ≤ η * l1 p
  /-- (b), (2.10) `eq:low-norm` -/
  low_norm : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval S p‖ ≤ max ‖aeval t p‖ ((1 + τ) * l1 p) + η * l1 p
  /-- (b), (2.11) `eq:low-inter` for $`J_-` -/
  low_inter_m : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval S p ∘L Jm.toContinuousLinearMap - Jm.toContinuousLinearMap ∘L aeval t p‖ ≤ η * l1 p
  /-- (b), (2.11) `eq:low-inter` for $`J_+` -/
  low_inter_p : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval S p ∘L Jp.toContinuousLinearMap - Jp.toContinuousLinearMap ∘L aeval t p‖ ≤ η * l1 p
  /-- (b), (2.11) `eq:low-inter`, adjoints, for $`J_-` -/
  low_inter_adj_m : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖adjoint (aeval S p) ∘L Jm.toContinuousLinearMap
      - Jm.toContinuousLinearMap ∘L adjoint (aeval t p)‖ ≤ η * l1 p
  /-- (b), (2.11) `eq:low-inter`, adjoints, for $`J_+` -/
  low_inter_adj_p : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖adjoint (aeval S p) ∘L Jp.toContinuousLinearMap
      - Jp.toContinuousLinearMap ∘L adjoint (aeval t p)‖ ≤ η * l1 p
  /-- (b), (2.12) `eq:low-comp` with the two copy heads -/
  low_comp : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval S p - (conjIso Jm (aeval t p) + conjIso Jp (aeval t p))‖ ≤ (1 + τ + η) * l1 p
  /-- (c) $`\|S^P - \lambda (J_+ t J_+^\dagger - J_- t J_-^\dagger)\| \le 2` -/
  long_power : ‖S ^ P - (lam : ℂ) • (conjIso Jp t - conjIso Jm t)‖ ≤ 2
  /-- (d) splitting -/
  split : ∀ θ : ℝ, 0 < θ → ∀ pp ∈ Tests t θ, ∀ pm ∈ Tests t θ,
    ∃ g ∈ Tests S (2 * θ / lam),
      ‖aeval S g - conjIso Jp (aeval t pp) - conjIso Jm (aeval t pm)‖ ≤
        4 * θ * ((lowB t τ + 1) * Sep.ω (lowB t τ) η lam + η * lowB t τ)
  /-- (e) reach -/
  reach : ∀ θ' : ℝ, 0 < θ' → ∃ μ : ℝ, 0 < μ ∧ ∀ v w : E, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
    1 / 2 ≤ ‖(Real.sqrt 2 : ℂ) • adjoint Jm.toContinuousLinearMap v‖ →
    1 / 2 ≤ ‖(Real.sqrt 2 : ℂ) • adjoint Jp.toContinuousLinearMap w‖ →
    ∃ g ∈ Tests S θ', μ ≤ (⟪w, aeval S g v⟫_ℂ).re

variable {t : K →L[ℂ] K} {e : K} {τ lam u : ℝ} {P : ℕ}

/-- Steps 1–5 of the proof of Proposition 3.1: the separation grid satisfies (a)–(e) if
$`M_0 \le u^6 \rho^{P-1}`, $`2(d + 1)B^2(4d - 1)C_1u \le \eta` and $`C_2u \le 1`. -/
theorem SepParams.isSeparation (h : SepParams t e τ lam u P) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hP : sepM₀ t e lam ≤ u ^ 6 * rho τ d ^ (P - 1))
    (hη : 2 * ((d : ℝ) + 1) * lowB t τ ^ 2 * ((4 * (d : ℝ) - 1) * sepC₁ t e τ lam * u) ≤ η)
    (hC₂ : sepC₂ t e lam * u ≤ 1) :
    IsSeparation t e τ η lam P ((sepGrid t e τ lam u P).Jₗᵢ h.zero_lt_rstar h.d_le_c)
      ((sepGrid t e τ lam u P).Jₗᵢ h.d_lt_rstar h.d_le_c) (sepGrid t e τ lam u P).S
      (sepGrid t e τ lam u P).D := by
  have hG := h.valid
  have hL := h.low hP hη hη1
  have hS := h.splitHyp hη0 hη1 hP hη hC₂ (h.block.norm_pow_le_lowB (by linarith [h.τ_pos]))
    (le_max_left _ _)
  -- the record `SepOut` of the same grid, for its derived statements
  let O := h.sepOut hη0 hη1 hP le_rfl hη hC₂
  exact
  { finrank_E := (sepGrid t e τ lam u P).finrank_E
    orth := hS.orth
    block := O.block
    D_Jm := hS.D_Jm
    D_Jp := hS.D_Jp
    Dadj_Jm := O.Dadj_Jm
    Dadj_Jp := O.Dadj_Jp
    shifts := ⟨O.ι, O.len, O.w, O.w_eq, O.shifts⟩
    D_V := by
      ext v
      have h1 := DFunLike.congr_fun hS.D_Jm v
      have h2 := DFunLike.congr_fun hS.D_Jp v
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
        at h1 h2 ⊢
      simp only [smul_apply, add_apply,
        LinearIsometry.coe_toContinuousLinearMap, map_smul, map_add, h1, h2]
    norm_sub_le := hS.S_sub_D
    low_diff := O.low_diff
    low_norm := O.low_norm
    low_inter_m := O.low_inter_m
    low_inter_p := O.low_inter_p
    low_inter_adj_m := O.low_inter_adj_m
    low_inter_adj_p := O.low_inter_adj_p
    low_comp := O.low_comp
    long_power := O.long_power
    split := fun θ _ pp hpp pm hpm => hS.split h.d_pos θ pp hpp pm hpm
    reach := O.reach }

/-- *Two-ended separation.* Let $`(K,t,e)` be a block of dimension $`d\ge1`, and let $`0<\tau,\eta\le1`
and $`\lambda\ge2`. There is an integer $`P_0\ge d+2` with the following property. For every integer
$`P\ge P_0` there are a Hilbert space $`E` of dimension $`2dP`, isometries $`J_-,J_+\colon K\to E`
with orthogonal ranges, a block $`(E,S,J_-e)` and an operator $`D` on $`E` such that the following
hold.

(a) _Comparison._ The subspaces $`J_\pm K` reduce $`D`, and $`DJ_\pm=J_\pm t`. On $`(J_-K\oplus
J_+K)^\perp`, $`D` is an orthogonal sum of truncated shifts of weight $`1` or
$`\rho=(1+\tau)^{1/d}`. The isometry $`V=(J_-+J_+)/\sqrt2` satisfies $`DV=Vt`.

(b) _Low powers._ $`\lVert S-D\rVert\le\eta`, and the estimates (2.9)–(2.12) hold for every
polynomial $`p` of degree at most $`d`, with the two copy heads $`J_-K` and $`J_+K`.

(c) _A long power._ $`\lVert S^P-\lambda(J_+tJ_+^*-J_-tJ_-^*)\rVert\le2`.

(d) _Splitting._ Put $`B=\max\{1+\tau,\max_{0\le k<d}\lVert t^k\rVert\}` and
$`\varpi=(3B+2)/\lambda+\eta B/2`. Let $`\theta>0`, and let $`p_\pm\in z^2\mathbb C[z]` be
polynomials of degree less than $`d` with $`\lvert p_\pm\rvert_1\le\theta` and $`\lVert
p_\pm(t)\rVert\le1`. There is $`g\in z^2\mathbb C[z]` of degree less than $`2dP` with $`\lvert
g\rvert_1\le2\theta/\lambda`, $`\lVert g(S)\rVert\le1` and
$$`\lVert g(S)-J_+p_+(t)J_+^*-J_-p_-(t)J_-^*\rVert \le4\theta\bigl[(B+1)\varpi+\eta B\bigr].`

(e) _Reach._ For every $`\theta'>0` there is $`\mu>0` with the following property. If $`v,w\in E`
satisfy $`\lVert v\rVert,\lVert w\rVert\le2` and
$`\lVert\sqrt2J_-^*v\rVert,\lVert\sqrt2J_+^*w\rVert\ge\frac12`, then there is $`g\in z^2\mathbb
C[z]` of degree less than $`2dP` with $`\lvert g\rvert_1\le\theta'`, $`\lVert g(S)\rVert\le1` and
$`\operatorname{Re}\langle g(S)v,w\rangle\ge\mu`.

The zero polynomial is allowed wherever a degree bound occurs. The bounds in (b)–(d) do not depend
on $`P`, whereas the number $`\mu` in (e) depends on $`P` (and on the block and on $`\theta'`). -/
@[blueprint "prop:sep-step", paper_env proposition "3.1"]
theorem separation (t : K →L[ℂ] K) (e : K) (hb : IsBlock t e) {τ η lam : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) (hlam : 2 ≤ lam) :
    ∃ P₀ : ℕ, d + 2 ≤ P₀ ∧ ∀ P : ℕ, P₀ ≤ P →
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
        (_ : FiniteDimensional ℂ E) (Jm Jp : K →ₗᵢ[ℂ] E) (S D : E →L[ℂ] E),
        IsSeparation t e τ η lam P Jm Jp S D := by
  -- Step 2: `u`, then `P₀` with `M₀ ≤ u⁶ ρ^{P₀−1}`
  obtain ⟨u, P₀, h, hP, -, h2, h3⟩ := exists_sepParams t e hb τ η lam η hτ hτ1 hη hlam hη
  refine ⟨P₀, h.P_ge, fun P hP₀ => ?_⟩
  have h' : SepParams t e τ lam u P := { h with P_ge := h.P_ge.trans hP₀ }
  have hP' : sepM₀ t e lam ≤ u ^ 6 * rho τ d ^ (P - 1) :=
    hP.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_lt_rho hτ hb.finrank_pos).le (by omega)) (by positivity))
  exact ⟨_, _, _, _, _, _, _, _, h'.isSeparation hη hη1 hP' h2 h3⟩

/-- Proposition 3.1 together with the record {name}`SepOut` of the same grid, which carries the
derived maps $`V = (J_- + J_+)/\sqrt 2`, $`W^\pm = \sqrt 2 J_\pm^\dagger` of a separation step of
the tower (`SepLemmas.lean`). -/
theorem exists_sepOut_isSeparation (t : K →L[ℂ] K) (e : K) (hb : IsBlock t e) {τ η lam : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) (hlam : 2 ≤ lam) :
    ∃ P₀ : ℕ, d + 2 ≤ P₀ ∧ ∀ P : ℕ, P₀ ≤ P →
      ∃ O : SepOut t e τ η lam η, O.P = P ∧ IsSeparation t e τ η lam P O.Jm O.Jp O.S O.D := by
  obtain ⟨u, P₀, h, hP, h1, h2, h3⟩ := exists_sepParams t e hb τ η lam η hτ hτ1 hη hlam hη
  refine ⟨P₀, h.P_ge, fun P hP₀ => ?_⟩
  have h' : SepParams t e τ lam u P := { h with P_ge := h.P_ge.trans hP₀ }
  have hP' : sepM₀ t e lam ≤ u ^ 6 * rho τ d ^ (P - 1) :=
    hP.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_lt_rho hτ hb.finrank_pos).le (by omega)) (by positivity))
  exact ⟨h'.sepOut hη hη1 hP' h1 h2 h3, rfl, h'.isSeparation hη hη1 hP' h2 h3⟩

end Subset
