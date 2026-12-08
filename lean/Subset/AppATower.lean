/-
Appendix A of `subset.tex`: existence of original towers, first part (the steps).

* `exists_stdPar`     : standard parameters (A.5) exist for every block and every `η > 0`;
* `conv_split_of`     : Lemma 4.2 (`lem:conv-split`) from (2.11) alone (the proof of
  `ConvOut.conv_split`, which uses only this property of the step);
* `Original.OLink`    : one step of an original tower;
* `Original.exists_next_sep`, `Original.exists_next_conv` : the two kinds of steps.
-/

import Subset.AppAStep
import Subset.TowerFree

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- Standard parameters (A.5) exist: for a block `(K, t, e)`, `1 < ρ` with `ρ^d ≤ 2` and `η > 0` there are
`Γ, γ, δ, B, m` such that (A.5) holds for all sufficiently large `c`. -/
theorem exists_stdPar {t : K →L[ℂ] K} {e : K} (hb : IsBlock t e) {ρ η : ℝ} (hρ : 1 < ρ)
    (hρd : ρ ^ finrank ℂ K ≤ 2) (hη : 0 < η) :
    ∃ (Γ γ δ B : ℝ) (m c₀ : ℕ), ∀ c, c₀ ≤ c → StdPar t e ρ Γ m γ c η δ B := by
  have hd : 0 < finrank ℂ K := hb.finrank_pos
  have hd1 : (1 : ℝ) ≤ (finrank ℂ K : ℝ) := by exact_mod_cast hd
  have hκ := κ_nonneg (t := t) (e := e)
  have hκ' := κ'_nonneg (t := t) (e := e)
  set B : ℝ := max 2 (maxPowNorm t (finrank ℂ K)) with hB
  have hB2 : (2 : ℝ) ≤ B := le_max_left _ _
  set δ : ℝ := η / (2 * ((finrank ℂ K : ℝ) + 1) * B ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  set k : ℝ := κ t e + 1 with hk
  have hk0 : 0 < k := by linarith
  set Γ : ℝ := min 1 (η / (2 * k)) with hΓ
  have hΓ0 : 0 < Γ := lt_min one_pos (by positivity)
  have hΓk : k * Γ ≤ η / 2 := by
    have h1 : Γ ≤ η / (2 * k) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set γ : ℝ := min (min (1 / 4) (η / (8 * k)))
    (min (Γ / 2) (min (δ / (6 * (finrank ℂ K : ℝ) * k)) (Γ * δ / 48))) with hγ
  have hγ0 : 0 < γ := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hγ1 : γ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hγ2 : 8 * k * γ ≤ η := by
    have h1 : γ ≤ η / (8 * k) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hγ3 : 2 * γ ≤ Γ := by
    have h1 : γ ≤ Γ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hγ4 : 6 * (finrank ℂ K : ℝ) * k * γ ≤ δ := by
    have h1 : γ ≤ δ / (6 * (finrank ℂ K : ℝ) * k) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hγ5 : 48 * γ ≤ Γ * δ := by
    have h1 : γ ≤ Γ * δ / 48 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (4 * ((finrank ℂ K : ℝ) + 1) * (κ' t e + 1) / Γ) (one_lt_two (α := ℝ))
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt
    (3 * (((n + 1 : ℕ) : ℝ) + 1) * 4 ^ (n + 1 + 1) * (κ' t e + 1) / (δ * γ)) hρ
  refine ⟨Γ, γ, δ, B, n + 1, max (j + 1) (finrank ℂ K + 2), fun c hc => ?_⟩
  have hc1 : j + 1 ≤ c := (le_max_left _ _).trans hc
  have hc2 : finrank ℂ K + 2 ≤ c := (le_max_right _ _).trans hc
  refine ⟨hρ, hρd, le_rfl, le_rfl, hΓ0, min_le_left _ _, ?_, hγ0, hγ1, ?_, hγ3, ?_, hγ5,
    Nat.succ_le_succ (Nat.zero_le n), ?_, hc2, ?_⟩
  · nlinarith
  · nlinarith
  · have : 6 * (finrank ℂ K : ℝ) * κ t e * γ ≤ 6 * (finrank ℂ K : ℝ) * k * γ := by
      have : (0 : ℝ) ≤ 6 * (finrank ℂ K : ℝ) * γ := by positivity
      nlinarith
    linarith
  · rw [div_lt_iff₀ hΓ0] at hn
    have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ n)
    nlinarith
  · rw [div_lt_iff₀ (by positivity)] at hj
    have h1 : ρ ^ j ≤ ρ ^ (c - 1) := pow_le_pow_right₀ hρ.le (by omega)
    have h2 : (0 : ℝ) < δ * γ := by positivity
    nlinarith

/-- Lemma 4.2 (`lem:conv-split`) from (2.11) alone: if `‖p(S) − J p(t) J†‖ ≤ (1 + τ + η)|p|₁` for
`deg p ≤ d`, then for `p₊, p₋ ∈ 𝒯_θ(K, t)` there is `g ∈ 𝒯_θ(E, S)` with
`‖g(S) − ½ J (p₊(t) + p₋(t)) J†‖ ≤ 2(1 + τ + η) θ ≤ 6θ`. (The proof of `ConvOut.conv_split`.) -/
theorem conv_split_of {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {t : K →L[ℂ] K} (S : E →L[ℂ] E) (J : K →ₗᵢ[ℂ] E) {τ η : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hcomp : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
      ‖aeval S p - conjIso J (aeval t p)‖ ≤ (1 + τ + η) * l1 p)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (pp pm : ℂ[X]) (hpp : pp ∈ Tests t θ) (hpm : pm ∈ Tests t θ) :
    ∃ g ∈ Tests S θ,
      ‖aeval S g - (1 / 2 : ℂ) • conjIso J (aeval t pp + aeval t pm)‖ ≤ 2 * (1 + τ + η) * θ ∧
      2 * (1 + τ + η) * θ ≤ 6 * θ := by
  have hκ : 2 * (1 + τ + η) * θ ≤ 6 * θ := by nlinarith
  obtain ⟨hpp2, hppd, hppl, hppn⟩ := hpp
  obtain ⟨hpm2, hpmd, hpml, hpmn⟩ := hpm
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  -- p = (p₊ + p₋)/2
  set p : ℂ[X] := C (1 / 2 : ℂ) * (pp + pm) with hp
  have hpd : p.natDegree < finrank ℂ K :=
    (natDegree_C_mul_le _ _).trans_lt ((natDegree_add_le _ _).trans_lt (max_lt hppd hpmd))
  have hpl : l1 p ≤ θ := by
    rw [hp, Hyp.l1_C_mul, hhalf]
    have := Hyp.l1_add_le pp pm
    linarith
  have hpt : aeval t p = (1 / 2 : ℂ) • (aeval t pp + aeval t pm) := by
    rw [hp, map_mul, aeval_C, map_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hptn : ‖aeval t p‖ ≤ 1 := by
    rw [hpt, norm_smul, hhalf]
    have := norm_add_le (aeval t pp) (aeval t pm)
    linarith
  have hp2 : X ^ 2 ∣ p := Dvd.dvd.mul_left (dvd_add hpp2 hpm2) _
  have hκ0 : 0 ≤ 1 + τ + η := by linarith
  have hcomp : ‖aeval S p - conjIso J (aeval t p)‖ ≤ (1 + τ + η) * θ :=
    (hcomp p hpd.le).trans (mul_le_mul_of_nonneg_left hpl hκ0)
  have hpS : ‖aeval S p‖ ≤ 1 + (1 + τ + η) * θ := by
    have h1 := norm_le_norm_add_norm_sub' (aeval S p) (conjIso J (aeval t p))
    have h2 := (norm_conjIso_le J (aeval t p)).trans hptn
    linarith
  -- g = p / max{1, ‖p(S)‖}
  set M := max 1 ‖aeval S p‖ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hMinv : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hMinv0 : 0 < M⁻¹ := inv_pos.2 hM0
  have hnc : ‖((M⁻¹ : ℝ) : ℂ)‖ = M⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hMinv0.le]
  set g : ℂ[X] := C ((M⁻¹ : ℝ) : ℂ) * p with hg
  have hgS : aeval S g = ((M⁻¹ : ℝ) : ℂ) • aeval S p := by
    rw [hg, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hfin : finrank ℂ K ≤ finrank ℂ E :=
    LinearMap.finrank_le_finrank_of_injective (f := J.toLinearMap) J.injective
  have hpSM : ‖aeval S p‖ ≤ M := le_max_right _ _
  have hgmem : g ∈ Tests S θ := by
    refine ⟨Dvd.dvd.mul_left hp2 _, ?_, ?_, ?_⟩
    · exact ((natDegree_C_mul_le _ _).trans_lt hpd).trans_le hfin
    · rw [hg, Hyp.l1_C_mul, hnc]
      have := l1_nonneg p
      nlinarith
    · rw [hgS, norm_smul, hnc]
      calc M⁻¹ * ‖aeval S p‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hpSM hMinv0.le
        _ = 1 := inv_mul_cancel₀ hM0.ne'
  have hdiff : ‖aeval S g - aeval S p‖ ≤ (1 + τ + η) * θ := by
    have e : aeval S g - aeval S p = (((M⁻¹ : ℝ) : ℂ) - 1) • aeval S p := by
      rw [hgS, sub_smul, one_smul]
    have hn : ‖((M⁻¹ : ℝ) : ℂ) - 1‖ = 1 - M⁻¹ := by
      have : ((M⁻¹ : ℝ) : ℂ) - 1 = ((M⁻¹ - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    rw [e, norm_smul, hn]
    have h1 : (1 - M⁻¹) * ‖aeval S p‖ ≤ (1 - M⁻¹) * M :=
      mul_le_mul_of_nonneg_left hpSM (by linarith)
    have h2 : (1 - M⁻¹) * M = M - 1 := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hM0.ne']
    have h3 : M ≤ 1 + (1 + τ + η) * θ := max_le (by nlinarith) hpS
    linarith
  refine ⟨g, hgmem, ?_, hκ⟩
  rw [← conjIso_smul, ← hpt]
  have := norm_sub_le_norm_sub_add_norm_sub (aeval S g) (aeval S p)
    (conjIso J (aeval t p))
  linarith

/-- `‖D‖ ≤ max{‖t‖, 1 + τ}` for the comparison operator of a separation step (the proof of
`Tower.norm_aeval_D_le` for `p = z`). -/
theorem norm_D_le_of_shifts_sep {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {t : K →L[ℂ] K} {D : E →L[ℂ] E} (V Vt : K →ₗᵢ[ℂ] E) {τ : ℝ}
    (hτ : 0 ≤ τ) (hd : 0 < finrank ℂ K)
    (hDV : D ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L t)
    (hDadjV : adjoint D ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L adjoint t)
    (horth : ∀ v w : K, ⟪V v, Vt w⟫_ℂ = 0)
    (hDVt : D ∘L Vt.toContinuousLinearMap = Vt.toContinuousLinearMap ∘L t)
    (hDadjVt : adjoint D ∘L Vt.toContinuousLinearMap = Vt.toContinuousLinearMap ∘L adjoint t)
    {ι : Type} {len : ι → ℕ} {w : ι → ℝ} (hw : ∀ i, w i = 1 ∨ w i = rho τ (finrank ℂ K))
    (hsh : IsTruncShifts D (LinearMap.range V.toLinearMap ⊔ LinearMap.range Vt.toLinearMap) len w) :
    ‖D‖ ≤ max ‖t‖ (1 + τ) := by
  have hX : (X : ℂ[X]).natDegree ≤ finrank ℂ K := by rw [natDegree_X]; exact hd
  have hl : l1 (X : ℂ[X]) = 1 := by simpa using Hyp.l1_X_pow 1
  have hB := fun z hz => hsh.norm_aeval_apply_le hτ hd hw X hX z hz
  have h1 := bound_peel _ _ _ hDVt hDadjVt X (LinearMap.range V.toLinearMap)
    (by
      rintro v _ ⟨u, rfl⟩
      rw [← inner_conj_symm]
      exact (congrArg (starRingEnd ℂ) (horth u v)).trans (map_zero _)) _ hB
  rw [← bot_sup_eq (a := LinearMap.range V.toLinearMap)] at h1
  have h2 := bound_peel _ _ _ hDV hDadjV X ⊥
    (fun v m hm => by rw [(Submodule.mem_bot ℂ).1 hm, inner_zero_right]) _ h1
  refine ContinuousLinearMap.opNorm_le_bound _
    ((norm_nonneg _).trans (le_max_left _ _)) fun z => ?_
  have h3 := h2 z (by rw [Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top)
  rw [aeval_X, aeval_X, hl, mul_one] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact max_le (max_le (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)

namespace Original

open Construction (Level)

variable (α β : ℕ → ℂ)

/-- One step of an original tower from level `n` to level `n + 1`: (T1)–(T5) as in
`Construction.Link` with `τ_n = 1`; at a conversion level the target `q_n = α_n + β_n z` with
`‖(T_{n+1}†)^{c_n} V_n − V_n q_n(T_n)†‖ ≤ 2/(d_n + 1)` and `‖T_{n+1}^{c_n}‖ ≤ 2 max{‖T_n‖, 2} + 11`,
and the identification of the step with the grid of Proposition A.2 with standard parameters;
moreover `‖T_{n+1}‖ ≤ max{‖T_n‖, 2} + η_{n+1}` and `‖T_{n+1} − D_n‖₁ ≤ 2^{-n-1}`. -/
structure OLink (n : ℕ) (a : Level n) (b : Level (n + 1)) where
  V : a.K →ₗᵢ[ℂ] b.K
  D : b.K →L[ℂ] b.K
  Wp : b.K →L[ℂ] a.K
  Wm : b.K →L[ℂ] a.K
  η : ℝ
  ν : ℝ
  μ : ℝ
  c : ℕ
  η_pos : 0 < η
  η_le : η ≤ (1 / 2) ^ (n + 1)
  ν_pos : 0 < ν
  μ_pos : 0 < μ
  ν_le : ν ≤ (1 / 2) ^ (n + 3) * a.μbar
  μbar_le : b.μbar ≤ a.μbar
  μbar_le_μ : n % 3 = 0 → b.μbar ≤ μ
  D_V : D ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L a.t
  Dadj_V : adjoint D ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L adjoint a.t
  shifts_sep : n % 3 ≠ 2 → ∃ Vt : a.K →ₗᵢ[ℂ] b.K,
    (∀ v w : a.K, ⟪V v, Vt w⟫_ℂ = 0) ∧
    D ∘L Vt.toContinuousLinearMap = Vt.toContinuousLinearMap ∘L a.t ∧
    adjoint D ∘L Vt.toContinuousLinearMap = Vt.toContinuousLinearMap ∘L adjoint a.t ∧
    ∃ (ι : Type) (len : ι → ℕ) (w : ι → ℝ),
      (∀ i, w i = 1 ∨ w i = rho 1 (finrank ℂ a.K)) ∧
      IsTruncShifts D (LinearMap.range V.toLinearMap ⊔ LinearMap.range Vt.toLinearMap) len w
  shifts_conv : n % 3 = 2 → ∃ (ι : Type) (len : ι → ℕ) (w : ι → ℝ),
    (∀ i, w i = 1 ∨ w i = rho 1 (finrank ℂ a.K)) ∧
    IsTruncShifts D (LinearMap.range V.toLinearMap) len w
  low_diff : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ a.K → ‖aeval b.t p - aeval D p‖ ≤ η * l1 p
  Wp_V : Wp ∘L V.toContinuousLinearMap = ContinuousLinearMap.id ℂ a.K
  Wm_V : Wm ∘L V.toContinuousLinearMap = ContinuousLinearMap.id ℂ a.K
  pyth : ∀ v : b.K, 1 / 2 * (‖Wp v‖ ^ 2 + ‖Wm v‖ ^ 2) ≤ ‖v‖ ^ 2
  split : ∀ pp ∈ Tests a.t a.θ, ∀ pm ∈ Tests a.t a.θ, ∃ g ∈ Tests b.t b.θ,
    ‖aeval b.t g - (1 / 2 : ℂ) • (adjoint Wp ∘L aeval a.t pp ∘L Wp
        + adjoint Wm ∘L aeval a.t pm ∘L Wm)‖ ≤ ν
  reach : n % 3 = 0 → ∀ v w : b.K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Wm v‖ → 1 / 2 ≤ ‖Wp w‖ →
    ∃ g ∈ Tests b.t b.θ, μ ≤ (⟪w, aeval b.t g v⟫_ℂ).re
  c_lt : n % 3 = 2 → c < finrank ℂ b.K
  conv : n % 3 = 2 →
    ‖(b.t ^ c) ∘L V.toContinuousLinearMap
      - V.toContinuousLinearMap ∘L aeval a.t (C (α n) + C (β n) * X)‖ ≤ η
  conv_adj : n % 3 = 2 →
    ‖(adjoint b.t ^ c) ∘L V.toContinuousLinearMap
      - V.toContinuousLinearMap ∘L adjoint (aeval a.t (C (α n) + C (β n) * X))‖
      ≤ 2 / ((finrank ℂ a.K : ℝ) + 1)
  conv_norm : n % 3 = 2 → ‖b.t ^ c‖ ≤ 2 * max ‖a.t‖ 2 + 11
  two_mul : 2 * finrank ℂ a.K ≤ finrank ℂ b.K
  norm_le : ‖b.t‖ ≤ max ‖a.t‖ 2 + η
  trace_le : traceNorm (b.t - D) ≤ (1 / 2) ^ (n + 1)
  step : n % 3 = 2 → ∃ (Γ γ δ B : ℝ) (m : ℕ),
    StdPar a.t a.e (rho 1 (finrank ℂ a.K)) Γ m γ c η δ B ∧
    ∃ U : b.K ≃ₗᵢ[ℂ] (affGrid a.t a.e (α n) (β n) 2 (rho 1 (finrank ℂ a.K)) Γ m γ c).E,
      (∀ x, U (b.t x) =
        (affGrid a.t a.e (α n) (β n) 2 (rho 1 (finrank ℂ a.K)) Γ m γ c).S (U x)) ∧
      (∀ x, U (D x) = (affGrid a.t a.e (α n) (β n) 2 (rho 1 (finrank ℂ a.K)) Γ m γ c).D (U x)) ∧
      (∀ v, U (V v) = (affGrid a.t a.e (α n) (β n) 2 (rho 1 (finrank ℂ a.K)) Γ m γ c).J 0 v)

/-- A separation step of an original tower: the step of `Construction.exists_next_sep'` (Proposition
3.1) with `τ = 1` and `‖T_{n+1} − D_n‖₁ ≤ 2^{-n-1}`. -/
theorem exists_next_sep {n : ℕ} (a : Level n) (hn : n % 3 ≠ 2) :
    Nonempty (Σ b : Level (n + 1), OLink α β n a b) := by
  let F : Construction.Free :=
    { ηb := fun _ => 1, ξb := fun n _ => (1 / 2) ^ (n + 1), ηZ := fun _ _ _ _ _ _ _ => 1
      ξZ := fun _ _ _ _ _ _ _ => 1, cdiv := fun _ => 1, cmin := fun _ _ => 0
      ηb_pos := fun _ => one_pos, ξb_pos := fun _ _ => by positivity
      ηZ_pos := fun _ _ _ _ _ _ _ => one_pos, ξZ_pos := fun _ _ _ _ _ _ _ => one_pos
      cdiv_pos := fun _ => one_pos }
  let xa : Construction.XLevel n :=
    { lev := a, A := 0, ηacc := fun _ => 1, ξacc := fun _ => 1, ηacc_pos := fun _ => one_pos
      ξacc_pos := fun _ => one_pos }
  obtain ⟨⟨b, Y⟩⟩ := Construction.exists_next_sep' (τ := fun _ => 1) (tgt := fun _ _ => 0)
    (ϑ := fun _ _ => 0) F xa hn one_pos le_rfl
  refine ⟨⟨b.lev,
    { V := Y.L.V, D := Y.L.D, Wp := Y.L.Wp, Wm := Y.L.Wm, η := Y.L.η, ν := Y.L.ν, μ := Y.L.μ
      c := Y.L.c
      η_pos := Y.L.η_pos
      η_le := Y.L.η_le
      ν_pos := Y.L.ν_pos
      μ_pos := Y.L.μ_pos
      ν_le := Y.L.ν_le
      μbar_le := Y.L.μbar_le
      μbar_le_μ := Y.L.μbar_le_μ
      D_V := Y.L.D_V
      Dadj_V := Y.L.Dadj_V
      shifts_sep := Y.L.shifts_sep
      shifts_conv := fun h => absurd h hn
      low_diff := Y.L.low_diff
      Wp_V := Y.L.Wp_V
      Wm_V := Y.L.Wm_V
      pyth := Y.L.pyth
      split := Y.L.split
      reach := Y.L.reach
      c_lt := fun h => absurd h hn
      conv := fun h => absurd h hn
      conv_adj := fun h => absurd h hn
      conv_norm := fun h => absurd h hn
      two_mul := Y.L.two_mul
      norm_le := ?_
      trace_le := Y.ex.trace
      step := fun h => absurd h hn }⟩⟩
  obtain ⟨Vt, horth, hDVt, hDadjVt, ι, len, w, hw, hsh⟩ := Y.L.shifts_sep hn
  have h1 := norm_D_le_of_shifts_sep Y.L.V Vt zero_le_one a.block.finrank_pos Y.L.D_V Y.L.Dadj_V
    horth hDVt hDadjVt hw hsh
  have h2 := Y.L.low_diff X (by rw [natDegree_X]; exact a.block.finrank_pos)
  have hl : l1 (X : ℂ[X]) = 1 := by simpa using Hyp.l1_X_pow 1
  rw [aeval_X, aeval_X, hl, mul_one] at h2
  have h3 := norm_le_norm_add_norm_sub' b.lev.t Y.L.D
  have h4 : max ‖a.t‖ ((1 : ℝ) + 1) = max ‖a.t‖ 2 := by norm_num
  change ‖b.lev.t‖ ≤ max ‖a.t‖ 2 + Y.L.η
  rw [h4] at h1
  change ‖Y.L.D‖ ≤ max ‖a.t‖ 2 at h1
  linarith

/-- A conversion step of an original tower: the grid of Proposition A.2 with standard parameters
(A.5), for `η_{n+1} = 2^{-n-1}` and the target `α_n + β_n z`. -/
theorem exists_next_conv {n : ℕ} (a : Level n) (hn : n % 3 = 2) (hαβ : ‖α n‖ + ‖β n‖ ≤ 2) :
    Nonempty (Σ b : Level (n + 1), OLink α β n a b) := by
  classical
  have hd0 := a.block.finrank_pos
  have hη0 : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  have hη1 : ((1 / 2 : ℝ)) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hρ := Construction.one_lt_rho (τ₀ := 1) one_pos hd0
  have hρd : rho 1 (finrank ℂ a.K) ^ finrank ℂ a.K ≤ 2 := by
    rw [rho_pow_self zero_le_one hd0]; norm_num
  obtain ⟨Γ, γ, δ, B, m, c, h⟩ := exists_stdPar a.block hρ hρd hη0
  have hstd := h c le_rfl
  have O := affine_conversion_standard (α := α n) (β := β n) a.block hη0 hη1 hαβ hstd
  have hc := hstd.c_ge
  let G := affGrid a.t a.e (α n) (β n) 2 (rho 1 (finrank ℂ a.K)) Γ m γ c
  let J : a.K →ₗᵢ[ℂ] G.E := G.Jₗᵢ (r := 0) (Nat.succ_pos m) (show finrank ℂ a.K ≤ c by omega)
  let b : Level (n + 1) :=
    { K := G.E, t := G.S, e := G.J 0 a.e, θ := a.θ, μbar := a.μbar
      block := O.block
      θ_pos := a.θ_pos
      θ_le := a.θ_le
      μbar_pos := a.μbar_pos
      θ_small := fun h' => by omega }
  have hl : l1 (X : ℂ[X]) = 1 := by simpa using Hyp.l1_X_pow 1
  refine ⟨⟨b,
    { V := J, D := G.D, Wp := adjoint J.toContinuousLinearMap
      Wm := adjoint J.toContinuousLinearMap, η := (1 / 2) ^ (n + 1), ν := 6 * a.θ, μ := 1, c := c
      η_pos := hη0
      η_le := le_rfl
      ν_pos := by have := a.θ_pos; positivity
      μ_pos := one_pos
      ν_le := a.θ_small hn
      μbar_le := le_rfl
      μbar_le_μ := fun h' => by omega
      D_V := O.D_J
      Dadj_V := O.Dadj_J
      shifts_sep := fun h' => absurd hn h'
      shifts_conv := fun _ => ⟨_, _, _, ?_, O.shifts⟩
      low_diff := O.low_diff
      Wp_V := ?_
      Wm_V := ?_
      pyth := ?_
      split := ?_
      reach := fun h' => by omega
      c_lt := fun _ => O.c_lt
      conv := fun _ => O.pow_inter
      conv_adj := fun _ => O.pow_inter_adj
      conv_norm := fun _ => O.norm_pow
      two_mul := ?_
      norm_le := ?_
      trace_le := ?_
      step := fun _ => ⟨Γ, γ, δ, B, m, hstd, LinearIsometryEquiv.refl ℂ _, fun _ => rfl,
        fun _ => rfl, fun _ => rfl⟩ }⟩⟩
  · rintro (i | i)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · ext v
    exact adjoint_isometry_apply J v
  · ext v
    exact adjoint_isometry_apply J v
  · intro v
    have h1 := norm_adjoint_isometry_le J v
    have h2 := norm_nonneg (adjoint J.toContinuousLinearMap v)
    nlinarith
  · intro pp hpp pm hpm
    obtain ⟨g, hg, hgb, hg6⟩ := conv_split_of (t := a.t) G.S J one_pos le_rfl hη0 hη1 O.low_comp
      a.θ a.θ_pos a.θ_le pp pm hpp hpm
    refine ⟨g, hg, ?_⟩
    rw [ContinuousLinearMap.adjoint_adjoint]
    rw [conjIso_add] at hgb
    exact hgb.trans hg6
  · change 2 * finrank ℂ a.K ≤ finrank ℂ G.E
    have h1 : finrank ℂ G.E = (m + 1) * c := G.finrank_E
    have h2 := hstd.one_le_m
    rw [h1]
    nlinarith
  · have h1 := O.low_norm X (by rw [natDegree_X]; exact hd0)
    rw [aeval_X, aeval_X, hl, mul_one, mul_one] at h1
    have h4 : ((1 : ℝ) + 1) = 2 := by norm_num
    rw [h4] at h1
    exact h1
  · refine O.traceNorm_le.trans (hstd.δ_le.trans ?_)
    have hB : (2 : ℝ) ≤ B := (le_max_left _ _).trans hstd.B_ge
    refine div_le_self hη0.le ?_
    have : (0 : ℝ) ≤ (finrank ℂ a.K : ℝ) := Nat.cast_nonneg _
    nlinarith

end Original

end Subset
