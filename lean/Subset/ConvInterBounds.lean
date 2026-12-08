/-
§4 of `subset.tex`: Lemma 4.3 (`lem:intermediate`), part 2: the numbers `a`, `a'` and the two-sided
bounds (4.10) `eq:window-bounds`.

`windowA t e` and `windowA' t e` are the numbers `a` and `a'`, defined as the infima (`sInf`) over the
unit sphere of `K` of `(Σ_i |ℓ_i(v)|²)^{1/2}` and `(Σ_i |⟨v, t^i e⟩|²)^{1/2}`; they are minima, and
positive (`windowA_pos`, `windowA'_pos`).
-/

import Subset.ConvInter

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

set_option linter.unusedSectionVars false

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

/-! ### Infima over the unit sphere -/

theorem sInf_sphere_mul_le (f : K → ℝ) (hf0 : ∀ v, 0 ≤ f v)
    (hhom : ∀ (a : ℝ) (v : K), 0 ≤ a → f ((a : ℂ) • v) = a * f v) (v : K) :
    sInf (f '' Metric.sphere (0 : K) 1) * ‖v‖ ≤ f v := by
  by_cases hv : v = 0
  · rw [hv, norm_zero, mul_zero]
    exact hf0 0
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ Metric.sphere (0 : K) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
    have h1 : sInf (f '' Metric.sphere (0 : K) 1) ≤ f (((‖v‖⁻¹ : ℝ) : ℂ) • v) :=
      csInf_le ⟨0, by rintro _ ⟨w, -, rfl⟩; exact hf0 w⟩ ⟨_, hu, rfl⟩
    rw [hhom _ _ (inv_pos.2 hn).le, inv_mul_eq_div, le_div_iff₀ hn] at h1
    exact h1

theorem sInf_sphere_pos (hK : 0 < d) (f : K → ℝ) (hcont : Continuous f)
    (hpos : ∀ v : K, v ≠ 0 → 0 < f v) : 0 < sInf (f '' Metric.sphere (0 : K) 1) := by
  have : Nontrivial K := Module.finrank_pos_iff.1 hK
  have hc : IsCompact (f '' Metric.sphere (0 : K) 1) := (isCompact_sphere 0 1).image hcont
  have hne : (f '' Metric.sphere (0 : K) 1).Nonempty :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).image f
  obtain ⟨v, hv, hfv⟩ := hc.sInf_mem hne
  rw [← hfv]
  refine hpos v fun h => ?_
  rw [h, mem_sphere_zero_iff_norm, norm_zero] at hv
  exact zero_ne_one hv

theorem sqrt_sum_sq_hom {ι : Type*} (s : Finset ι) (x : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ i ∈ s, (a * x i) ^ 2) = a * Real.sqrt (∑ i ∈ s, x i ^ 2) := by
  simp only [mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

variable (t : K →L[ℂ] K) (e : K)

/-- The number `a = min_{‖v‖=1} (Σ_{i<d} |ℓ_i(v)|²)^{1/2}` of Lemma 4.3. -/
def windowA : ℝ :=
  sInf ((fun v : K => Real.sqrt (∑ i : Fin d, ‖coord t e i v‖ ^ 2)) '' Metric.sphere (0 : K) 1)

/-- The number `a' = min_{‖v‖=1} (Σ_{i<d} |⟨v, t^i e⟩|²)^{1/2}` of Lemma 4.3. -/
def windowA' : ℝ :=
  sInf ((fun v : K => Real.sqrt (∑ i : Fin d, ‖⟪(t ^ (i : ℕ)) e, v⟫_ℂ‖ ^ 2)) ''
    Metric.sphere (0 : K) 1)

variable {t e}

theorem windowA_mul_le (v : K) :
    windowA t e * ‖v‖ ≤ Real.sqrt (∑ i : Fin d, ‖coord t e i v‖ ^ 2) := by
  refine sInf_sphere_mul_le _ (fun _ => Real.sqrt_nonneg _) (fun a w ha => ?_) v
  rw [← sqrt_sum_sq_hom _ _ ha]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]

theorem windowA'_mul_le (v : K) :
    windowA' t e * ‖v‖ ≤ Real.sqrt (∑ i : Fin d, ‖⟪(t ^ (i : ℕ)) e, v⟫_ℂ‖ ^ 2) := by
  refine sInf_sphere_mul_le _ (fun _ => Real.sqrt_nonneg _) (fun a w ha => ?_) v
  rw [← sqrt_sum_sq_hom _ _ ha]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]

/-- `a > 0`. -/
theorem windowA_pos (hb : IsBlock t e) : 0 < windowA t e := by
  refine sInf_sphere_pos hb.finrank_pos _ (by fun_prop) fun v hv => ?_
  refine Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h => hv ?_)
  have h1 : ∀ i : Fin d, coord t e i v = 0 := fun i => by
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h.symm i
      (Finset.mem_univ i)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  rw [← hb.sum_coord v]
  exact Finset.sum_eq_zero fun i _ => by rw [h1 i, zero_smul]

/-- `a' > 0`. -/
theorem windowA'_pos (hb : IsBlock t e) : 0 < windowA' t e := by
  refine sInf_sphere_pos hb.finrank_pos _ (by fun_prop) fun v hv => ?_
  refine Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h => hv ?_)
  have h1 : ∀ i : Fin d, ⟪(t ^ (i : ℕ)) e, v⟫_ℂ = 0 := fun i => by
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h.symm i
      (Finset.mem_univ i)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  have h3 : ⟪∑ i : Fin d, coord t e i v • (t ^ (i : ℕ)) e, v⟫_ℂ = 0 := by
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, h1 i, mul_zero]
  rw [hb.sum_coord v] at h3
  exact inner_self_eq_zero.1 h3

/-! ### Orthogonal sums in a row -/

theorem Grid.norm_sq_sum_smul_φ (G : Grid t e) {s : ℕ} (hs : s < G.rstar) {n : ℕ} (pos : Fin n → ℕ)
    (hinj : Function.Injective pos) (hlt : ∀ i, pos i < G.c) (cf : Fin n → ℂ) :
    ‖∑ i : Fin n, cf i • G.φ s (pos i)‖ ^ 2 = ∑ i : Fin n, ‖cf i‖ ^ 2 := by
  rw [Hyp.norm_sq_sum_of_orth]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul, G.norm_φ hs (hlt i), mul_one]
  · intro i _ i' _ hii
    rw [inner_smul_left, inner_smul_right, G.inner_φ_φ,
      ite_eq_right (fun h => hii (hinj h.2.1)), mul_zero, mul_zero]

variable {ϑ τ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊₁" => convGrid t e (1 : ℂ[X]) ϑ τ Γ m γ c

/-- **(4.10)** (`eq:window-bounds`), first upper bound: `‖S^j J v‖ ≤ (1 + τ) κ γ ρ^j ‖v‖`. -/
theorem window_forward_le (P : ConvPar t e (1 : ℂ[X]) ϑ τ Γ m γ c) {j : ℕ} (hj : d ≤ j)
    (hjc : j ≤ c - d) (v : K) :
    ‖((𝔊₁).S ^ j) ((𝔊₁).J 0 v)‖ ≤ (1 + τ) * κ t e * (γ * rho τ d ^ j) * ‖v‖ := by
  have hgap : 0 < γ * rho τ d ^ j := mul_pos P.γ_pos (pow_pos P.ρ_pos _)
  rw [window_forward P hj hjc, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgap]
  have h1 : ‖∑ i : Fin d, (((rho τ d ^ (i : ℕ) : ℝ) : ℂ) * coord t e i v) • (𝔊₁).φ 0 (j + i)‖ ≤
      (1 + τ) * (κ t e * ‖v‖) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun i _ => ?_)
      (le_of_eq_of_le (Finset.mul_sum _ _ _).symm
        (mul_le_mul_of_nonneg_left (sum_norm_coord_le v) (by have := P.τ_pos; linarith)))
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos P.ρ_pos _)]
    have h2 : rho τ d ^ (i : ℕ) ≤ 1 + τ := by
      rw [← rho_pow P.τ_pos P.d_pos]
      exact pow_le_pow_right₀ P.one_le_ρ i.2.le
    calc rho τ d ^ (i : ℕ) * ‖coord t e i v‖ * ‖(𝔊₁).φ 0 (j + i)‖
        ≤ (1 + τ) * ‖coord t e i v‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) ((𝔊₁).norm_φ_le _ _)
            (norm_nonneg _) (mul_nonneg (by have := P.τ_pos; linarith) (norm_nonneg _))
      _ = (1 + τ) * ‖coord t e i v‖ := mul_one _
  calc γ * rho τ d ^ j * ‖∑ i : Fin d,
        (((rho τ d ^ (i : ℕ) : ℝ) : ℂ) * coord t e i v) • (𝔊₁).φ 0 (j + i)‖
      ≤ γ * rho τ d ^ j * ((1 + τ) * (κ t e * ‖v‖)) := mul_le_mul_of_nonneg_left h1 hgap.le
    _ = (1 + τ) * κ t e * (γ * rho τ d ^ j) * ‖v‖ := by ring

/-- **(4.10)** (`eq:window-bounds`), first lower bound: `a γ ρ^j ‖v‖ ≤ ‖S^j J v‖`. -/
theorem le_window_forward (P : ConvPar t e (1 : ℂ[X]) ϑ τ Γ m γ c) {j : ℕ} (hj : d ≤ j)
    (hjc : j ≤ c - d) (v : K) :
    windowA t e * (γ * rho τ d ^ j) * ‖v‖ ≤ ‖((𝔊₁).S ^ j) ((𝔊₁).J 0 v)‖ := by
  have hc := P.lt_c
  have hgap : 0 < γ * rho τ d ^ j := mul_pos P.γ_pos (pow_pos P.ρ_pos _)
  rw [window_forward P hj hjc, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgap]
  have h1 : ‖∑ i : Fin d, (((rho τ d ^ (i : ℕ) : ℝ) : ℂ) * coord t e i v) • (𝔊₁).φ 0 (j + i)‖ ^ 2 =
      ∑ i : Fin d, ‖((rho τ d ^ (i : ℕ) : ℝ) : ℂ) * coord t e i v‖ ^ 2 :=
    (𝔊₁).norm_sq_sum_smul_φ (Nat.succ_pos m) (fun i : Fin d => j + (i : ℕ))
      (fun i i' h => Fin.ext (Nat.add_left_cancel h))
      (fun i => by show j + (i : ℕ) < c; have := i.2; omega) _
  have h2 : Real.sqrt (∑ i : Fin d, ‖coord t e i v‖ ^ 2) ≤
      ‖∑ i : Fin d, (((rho τ d ^ (i : ℕ) : ℝ) : ℂ) * coord t e i v) • (𝔊₁).φ 0 (j + i)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (∑ i : Fin d,
      (((rho τ d ^ (i : ℕ) : ℝ) : ℂ) * coord t e i v) • (𝔊₁).φ 0 (j + i))), h1]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos P.ρ_pos _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ P.one_le_ρ)) 2
  calc windowA t e * (γ * rho τ d ^ j) * ‖v‖ = γ * rho τ d ^ j * (windowA t e * ‖v‖) := by ring
    _ ≤ γ * rho τ d ^ j * ‖∑ i : Fin d,
        (((rho τ d ^ (i : ℕ) : ℝ) : ℂ) * coord t e i v) • (𝔊₁).φ 0 (j + i)‖ :=
      mul_le_mul_of_nonneg_left ((windowA_mul_le v).trans h2) hgap.le

/-- **(4.10)** (`eq:window-bounds`), second upper bound:
`‖(S^*)^j J v‖ ≤ m κ' ‖v‖/(γ ρ^{c-j})`. -/
theorem window_adjoint_le (P : ConvPar t e (1 : ℂ[X]) ϑ τ Γ m γ c) {j : ℕ} (hj : d ≤ j)
    (hjc : j ≤ c - d) (v : K) :
    ‖(adjoint (𝔊₁).S ^ j) ((𝔊₁).J 0 v)‖ ≤ m * κ' t e * ‖v‖ / (γ * rho τ d ^ (c - j)) := by
  have hm := P.two_le_m
  have hgap : 0 < γ * rho τ d ^ (c - j) := mul_pos P.γ_pos (pow_pos P.ρ_pos _)
  rw [window_adjoint_apply P hj hjc]
  have h1 : ∀ s ∈ Finset.range m, ‖∑ i : Fin d,
      (((convπ m (s + 1) / (γ * rho τ d ^ (c - j + i)) : ℝ) : ℂ) * ⟪(t ^ (i : ℕ)) e, v⟫_ℂ) •
        (𝔊₁).φ s (c - j + i)‖ ≤ κ' t e * ‖v‖ / (γ * rho τ d ^ (c - j)) := by
    intro s hs
    have hs' : s + 1 ≤ m := Finset.mem_range.1 hs
    refine (norm_sum_le _ _).trans ?_
    rw [κ', Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have hgi : 0 < γ * rho τ d ^ (c - j + i) := mul_pos P.γ_pos (pow_pos P.ρ_pos _)
    have hπ0 := convπ_nonneg hm hs'
    have hπ1 := convπ_le_one hm hs'
    have h2 : convπ m (s + 1) / (γ * rho τ d ^ (c - j + i)) ≤ 1 / (γ * rho τ d ^ (c - j)) :=
      div_le_div₀ zero_le_one hπ1 hgap (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ P.one_le_ρ (Nat.le_add_right _ _)) P.γ_pos.le)
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hπ0 hgi.le)]
    calc convπ m (s + 1) / (γ * rho τ d ^ (c - j + i)) * ‖⟪(t ^ (i : ℕ)) e, v⟫_ℂ‖ *
          ‖(𝔊₁).φ s (c - j + i)‖
        ≤ 1 / (γ * rho τ d ^ (c - j)) * (‖(t ^ (i : ℕ)) e‖ * ‖v‖) * 1 :=
          mul_le_mul (mul_le_mul h2 (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity))
            ((𝔊₁).norm_φ_le _ _) (norm_nonneg _) (by positivity)
      _ = ‖(t ^ (i : ℕ)) e‖ * ‖v‖ / (γ * rho τ d ^ (c - j)) := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h1).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- **(4.10)** (`eq:window-bounds`), second lower bound:
`a' ‖v‖/(γ ρ^{c-j+d}) ≤ ‖(S^*)^j J v‖`. -/
theorem le_window_adjoint (P : ConvPar t e (1 : ℂ[X]) ϑ τ Γ m γ c) {j : ℕ} (hj : d ≤ j)
    (hjc : j ≤ c - d) (v : K) :
    windowA' t e * ‖v‖ / (γ * rho τ d ^ (c - j + d)) ≤ ‖(adjoint (𝔊₁).S ^ j) ((𝔊₁).J 0 v)‖ := by
  have hm := P.two_le_m
  have hc := P.lt_c
  have hgap : 0 < γ * rho τ d ^ (c - j + d) := mul_pos P.γ_pos (pow_pos P.ρ_pos _)
  rw [window_adjoint_apply P hj hjc]
  set Y : ℕ → (𝔊₁).E := fun s => ∑ i : Fin d,
      (((convπ m (s + 1) / (γ * rho τ d ^ (c - j + i)) : ℝ) : ℂ) * ⟪(t ^ (i : ℕ)) e, v⟫_ℂ) •
        (𝔊₁).φ s (c - j + i) with hY
  have hsq : ‖∑ s ∈ Finset.range m, Y s‖ ^ 2 = ∑ s ∈ Finset.range m, ‖Y s‖ ^ 2 := by
    refine Hyp.norm_sq_sum_of_orth _ _ fun s _ s' _ hss => ?_
    rw [hY]
    simp only [sum_inner, inner_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun i' _ => ?_
    rw [inner_smul_left, inner_smul_right, (𝔊₁).inner_φ_φ, ite_eq_right (fun h => hss h.1),
      mul_zero, mul_zero]
  have h0 : ‖Y 0‖ ^ 2 ≤ ‖∑ s ∈ Finset.range m, Y s‖ ^ 2 := by
    rw [hsq]
    exact Finset.single_le_sum (f := fun s => ‖Y s‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.2 (by omega))
  have h0' : ‖Y 0‖ ≤ ‖∑ s ∈ Finset.range m, Y s‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h0
  have hY0 : ‖Y 0‖ ^ 2 = ∑ i : Fin d,
      ‖((convπ m (0 + 1) / (γ * rho τ d ^ (c - j + i)) : ℝ) : ℂ) * ⟪(t ^ (i : ℕ)) e, v⟫_ℂ‖ ^ 2 :=
    (𝔊₁).norm_sq_sum_smul_φ (Nat.succ_pos m) (fun i : Fin d => c - j + (i : ℕ))
      (fun i i' h => Fin.ext (Nat.add_left_cancel h))
      (fun i => by show c - j + (i : ℕ) < c; have := i.2; omega) _
  have h1 : (1 / (γ * rho τ d ^ (c - j + d))) *
      Real.sqrt (∑ i : Fin d, ‖⟪(t ^ (i : ℕ)) e, v⟫_ℂ‖ ^ 2) ≤ ‖Y 0‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (Y 0)), hY0,
      ← sqrt_sum_sq_hom _ _ (by positivity : 0 ≤ 1 / (γ * rho τ d ^ (c - j + d)))]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have hgi : 0 < γ * rho τ d ^ (c - j + i) := mul_pos P.γ_pos (pow_pos P.ρ_pos _)
    rw [zero_add, convπ_one hm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos hgi)]
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) 2
    exact div_le_div_of_nonneg_left zero_le_one hgi (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ P.one_le_ρ (by have := i.2; omega)) P.γ_pos.le)
  refine le_trans ?_ (h1.trans h0')
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_left (windowA'_mul_le v) (by positivity)

/-- **Lemma 4.3** (`lem:intermediate`), the bounds (4.10) `eq:window-bounds`: for `q = 1`,
`d ≤ j ≤ c - d` and all `v ∈ K`,
`a γ ρ^j ‖v‖ ≤ ‖S^j J v‖ ≤ (1 + τ) κ γ ρ^j ‖v‖` and
`a' ‖v‖/(γ ρ^{c-j+d}) ≤ ‖(S^*)^j J v‖ ≤ m κ' ‖v‖/(γ ρ^{c-j})`, with `a, a' > 0`. -/
theorem window_bounds (P : ConvPar t e (1 : ℂ[X]) ϑ τ Γ m γ c) {j : ℕ} (hj : d ≤ j)
    (hjc : j ≤ c - d) (v : K) :
    0 < windowA t e ∧ 0 < windowA' t e ∧
    windowA t e * (γ * rho τ d ^ j) * ‖v‖ ≤ ‖((𝔊₁).S ^ j) ((𝔊₁).J 0 v)‖ ∧
    ‖((𝔊₁).S ^ j) ((𝔊₁).J 0 v)‖ ≤ (1 + τ) * κ t e * (γ * rho τ d ^ j) * ‖v‖ ∧
    windowA' t e * ‖v‖ / (γ * rho τ d ^ (c - j + d)) ≤ ‖(adjoint (𝔊₁).S ^ j) ((𝔊₁).J 0 v)‖ ∧
    ‖(adjoint (𝔊₁).S ^ j) ((𝔊₁).J 0 v)‖ ≤ m * κ' t e * ‖v‖ / (γ * rho τ d ^ (c - j)) :=
  ⟨windowA_pos P.block, windowA'_pos P.block, le_window_forward P hj hjc v,
    window_forward_le P hj hjc v, le_window_adjoint P hj hjc v, window_adjoint_le P hj hjc v⟩

end Subset
