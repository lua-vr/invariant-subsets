import Subset.Grid

/-!
# Row grids: the comparison operator and low powers

§2 "Row grids" of `overleaf/subset.tex`, part 2 (§2.c): the comparison operator $`D`, the boundary
sum $`\beta`, the estimate (2.7) for $`S - D` (rank and trace norm), and Lemma 2.2 (low powers).

* {name (full := Subset.Grid.D)}`Grid.D` (defined in `Subset/Grid.lean`): $`J_r t J_r^*` on each
  copy head, the truncated shift of weight $`1` on each recursion head and of weight $`\rho` on each
  gap. `Grid.D_J`, `Grid.Ja_D`: $`D J_r = J_r t`, $`J_r^* D = t J_r^*`. (The description of $`D` off
  the copy heads as an orthogonal sum of truncated shifts is in `Subset/GridShifts.lean`.)
* `Grid.β`: the boundary sum (eq:boundary-sum).
* `Grid.S_sub_D_eq`: $`S - D` is a sum of $`2 r_* - 1` rank-one operators;
  `Grid.finrank_range_S_sub_D_le`, `Grid.norm_S_sub_D_le_traceNorm`, `Grid.traceNorm_S_sub_D_le`,
  bundled in `Grid.eq_rank`: (2.7).
* `Grid.Low τ δ η`: the hypotheses of Lemma 2.2; `Grid.Low.low_diff`, `low_norm`, `low_inter`,
  `low_inter_adjoint`, `low_comp`, `norm_S_le`, bundled in `Grid.Low.low_power`: Lemma 2.2.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)
section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

/-- The vector representing the top coordinate functional: `⟪topVec t e, v⟫ = ℓ_{d-1}(v)`. -/
def topVec (t : K →L[ℂ] K) (e : K) : K :=
  haveI : CompleteSpace K := FiniteDimensional.complete ℂ K
  (InnerProductSpace.toDual ℂ K).symm (coord t e (d - 1))

theorem inner_topVec (t : K →L[ℂ] K) (e : K) (v : K) :
    ⟪topVec t e, v⟫_ℂ = coord t e (d - 1) v := by
  haveI : CompleteSpace K := FiniteDimensional.complete ℂ K
  exact InnerProductSpace.toDual_symm_apply

theorem norm_topVec (t : K →L[ℂ] K) (e : K) : ‖topVec t e‖ = ‖coord t e (d - 1)‖ := by
  haveI : CompleteSpace K := FiniteDimensional.complete ℂ K
  exact LinearIsometryEquiv.norm_map _ _

namespace Grid

variable {t : K →L[ℂ] K} {e : K} (G : Grid t e)

/-! ## The main part $`D` -/

/-- The table of $`D` on a copy row. -/
theorem tabD_copy {r : Fin G.rstar} {s : ℝ} (hk : G.head r = .copy s) (i : Fin G.c) :
    G.tabD (r, i) = if h : (i : ℕ) < d then G.J r (t (G.u r ⟨i, h⟩)) else G.gapD r i := by
  simp only [tabD, hk]

/-- The table of $`D` on a recur row. -/
theorem tabD_recur {r : Fin G.rstar} {n : ℕ} {a : ℂ[X]} {Γ : ℝ} (hk : G.head r = .recur n a Γ)
    (i : Fin G.c) : G.tabD (r, i) = G.tabDf (r, i) := by
  simp only [tabD, hk]

/-- The table of {name}`Df` on a copy row. -/
theorem tabDf_copy {r : Fin G.rstar} {s : ℝ} (hk : G.head r = .copy s) (i : Fin G.c) :
    G.tabDf (r, i) = if (i : ℕ) < d then 0 else G.gapD r i := by
  simp only [Grid.tabDf, hk]

/-- The table of {name}`Df` on a recur row. -/
theorem tabDf_recur {r : Fin G.rstar} {n : ℕ} {a : ℂ[X]} {Γ : ℝ} (hk : G.head r = .recur n a Γ)
    (i : Fin G.c) :
    G.tabDf (r, i) = if (i : ℕ) + 1 < n then G.φ r ((i : ℕ) + 1)
      else if (i : ℕ) + 1 = n then 0 else G.gapD r i := by
  simp only [Grid.tabDf, hk]

/-- `gapD r i = ρ • φ r (i+1)` (also at the row end, where `φ r (i+1) = 0`). -/
theorem gapD_eq (r i : ℕ) : G.gapD r i = (G.ρ : ℂ) • G.φ r (i + 1) := by
  unfold Grid.gapD
  split_ifs with h
  · rfl
  · rw [G.φ_eq_zero (fun h' => h h'.2), smul_zero]

/-- $`D` on the standard basis vectors of a copy head. -/
theorem D_φ_copy (hG : G.Valid) {r : ℕ} (hr : r < G.rstar) {s : ℝ} (hk : G.head r = .copy s) {i : ℕ}
    (hi : i < d) : G.D (G.φ r i) = G.J r (t (G.u r ⟨i, hi⟩)) := by
  have hi' : i < G.c := by have := hG.c_ge; omega
  rw [G.φ_of_lt hr hi', D, tab_single, G.tabD_copy (r := ⟨r, hr⟩) hk ⟨i, hi'⟩, dite_eq_left hi]

theorem D_J (hG : G.Valid) {r : ℕ} (hr : r ∈ G.copies) (v : K) :
    G.D (G.J r v) = G.J r (t v) := by
  obtain ⟨hrR, s, hk⟩ := G.mem_copies.1 hr
  have h1 : ∀ i : Fin d, G.D (G.φ r i) = G.J r (t (G.u r i)) := fun i =>
    G.D_φ_copy hG hrR hk i.2
  calc G.D (G.J r v) = ∑ i : Fin d, ⟪G.u r i, v⟫_ℂ • G.J r (t (G.u r i)) := by
        rw [J_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h1]
    _ = G.J r (t (∑ i : Fin d, ⟪G.u r i, v⟫_ℂ • G.u r i)) := by
        simp only [map_sum, map_smul]
    _ = G.J r (t v) := by rw [(G.u r).sum_repr' v]

/-- On every copy row $`r`, $`p(D)\,\iota_r v = \iota_r\, p(t) v`. -/
theorem aeval_D_J (hG : G.Valid) {r : ℕ} (hr : r ∈ G.copies) (p : ℂ[X]) (v : K) :
    aeval (G.D) p (G.J r v) = G.J r (aeval t p v) :=
  aeval_intertwine (G.D) t (G.J r) (fun w => G.D_J hG hr w) p v

/-- Every value of the table of {name}`Df` is a multiple `c • φ r (i+1)` with
$`0 \le c \le \rho`. -/
theorem tabDf_eq_smul (hρ : 1 ≤ G.ρ) (p : Fin G.rstar × Fin G.c) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ G.ρ ∧ G.tabDf p = (c : ℂ) • G.φ p.1 ((p.2 : ℕ) + 1) := by
  obtain ⟨r, i⟩ := p
  have h0 : (0 : ℝ) ≤ G.ρ := by linarith
  cases hk : G.head r with
  | copy s =>
    rw [G.tabDf_copy hk]
    split_ifs with h
    · exact ⟨0, le_rfl, h0, by simp⟩
    · exact ⟨G.ρ, h0, le_rfl, G.gapD_eq _ _⟩
  | recur n a Γ =>
    rw [G.tabDf_recur hk]
    split_ifs with h h'
    · exact ⟨1, zero_le_one, hρ, by simp⟩
    · exact ⟨0, le_rfl, h0, by simp⟩
    · exact ⟨G.ρ, h0, le_rfl, G.gapD_eq _ _⟩

theorem norm_Df_le (hG : G.Valid) : ‖G.Df‖ ≤ G.ρ := by
  have h0 : (0 : ℝ) ≤ G.ρ := by linarith [hG.ρ_ge]
  refine norm_tab_le_of_orth (G.tabDf) G.ρ h0 (fun p => ?_) (fun p q hpq => ?_)
  · obtain ⟨c, hc0, hc, h⟩ := G.tabDf_eq_smul hG.ρ_ge p
    rw [h, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0]
    calc c * ‖G.φ p.1 ((p.2 : ℕ) + 1)‖ ≤ c * 1 :=
          mul_le_mul_of_nonneg_left (G.norm_φ_le _ _) hc0
      _ ≤ G.ρ := by linarith
  · obtain ⟨c, -, -, h⟩ := G.tabDf_eq_smul hG.ρ_ge p
    obtain ⟨c', -, -, h'⟩ := G.tabDf_eq_smul hG.ρ_ge q
    rw [h, h', inner_smul_left, inner_smul_right, G.inner_φ_φ, ite_eq_right, mul_zero, mul_zero]
    rintro ⟨h1, h2, -⟩
    exact hpq (Prod.ext (Fin.ext h1) (Fin.ext (by omega)))

/-- The coordinates at the copy heads of a vector orthogonal to all copies vanish. -/
theorem coord_eq_zero_of_Ja {x : G.E} (hx : ∀ r ∈ G.copies, G.Ja r x = 0)
    {r : Fin G.rstar} {s : ℝ} (hk : G.head r = .copy s) {i : Fin G.c} (hi : (i : ℕ) < d) :
    x (r, i) = 0 := by
  have hr : (r : ℕ) ∈ G.copies := G.mem_copies.2 ⟨r.2, s, hk⟩
  have h1 : ⟪G.φ r i, x⟫_ℂ = x (r, i) := G.inner_φ_left r.2 i.2 x
  have h2 : G.φ r i = G.J r (G.u r ⟨i, hi⟩) := (G.J_u r ⟨i, hi⟩).symm
  rw [← h1, h2, inner_J_left, hx r hr, inner_zero_right]

/-- On the vectors orthogonal to all copies, $`D` coincides with its flat part {name}`Df`. -/
theorem D_eq_Df_of_Ja {x : G.E} (hx : ∀ r ∈ G.copies, G.Ja r x = 0) :
    G.D x = G.Df x := by
  rw [D, Grid.Df, tab_apply, tab_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨r, i⟩ := p
  cases hk : G.head r with
  | copy s =>
    rw [G.tabD_copy hk, G.tabDf_copy hk]
    by_cases hi : (i : ℕ) < d
    · rw [G.coord_eq_zero_of_Ja hx hk hi, zero_smul, zero_smul]
    · rw [dite_eq_right hi, ite_eq_right hi]
  | recur n a Γ =>
    rw [G.tabD_recur hk]

/-- The values of the table of {name}`Df` are orthogonal to all copies. -/
theorem Ja_tabDf {r : ℕ} (hr : r ∈ G.copies) (p : Fin G.rstar × Fin G.c) :
    G.Ja r (G.tabDf p) = 0 := by
  obtain ⟨hrR, s, hk⟩ := G.mem_copies.1 hr
  obtain ⟨r', i⟩ := p
  cases hk' : G.head r' with
  | copy s' =>
    rw [G.tabDf_copy hk']
    split_ifs with hi
    · exact map_zero _
    · have hdi : d ≤ (i : ℕ) + 1 := by omega
      rw [G.gapD_eq, map_smul, G.Ja_φ_eq_zero (Or.inr hdi), smul_zero]
  | recur n a Γ =>
    have hne : r ≠ (r' : ℕ) := by
      intro h
      rw [h, hk'] at hk
      cases hk
    rw [G.tabDf_recur hk']
    split_ifs with h1 h2
    · exact G.Ja_φ_eq_zero (Or.inl hne)
    · exact map_zero _
    · rw [G.gapD_eq, map_smul, G.Ja_φ_eq_zero (Or.inl hne), smul_zero]

/-- The range of {name}`Df` is orthogonal to all copies. -/
theorem Ja_Df_eq_zero {r : ℕ} (hr : r ∈ G.copies) (x : G.E) : G.Ja r (G.Df x) = 0 := by
  rw [Grid.Df, tab_apply, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul, G.Ja_tabDf hr, smul_zero]

/-- On the vectors orthogonal to all copies, $`p(D) = p(Df)`, and $`p(Df)` preserves this
subspace. -/
theorem aeval_D_eq_aeval_Df (p : ℂ[X]) {x : G.E} (hx : ∀ r ∈ G.copies, G.Ja r x = 0) :
    aeval (G.D) p x = aeval (G.Df) p x ∧
      ∀ r ∈ G.copies, G.Ja r (aeval (G.Df) p x) = 0 := by
  let M : Submodule ℂ G.E :=
    { carrier := {y | ∀ r ∈ G.copies, G.Ja r y = 0}
      add_mem' := fun {y z} hy hz r hr => by rw [map_add, hy r hr, hz r hr, add_zero]
      zero_mem' := fun r _ => map_zero _
      smul_mem' := fun c y hy r hr => by rw [map_smul, hy r hr, smul_zero] }
  have hM : ∀ y ∈ M, G.D y = G.Df y ∧ G.Df y ∈ M := fun y hy =>
    ⟨G.D_eq_Df_of_Ja hy, fun r hr => G.Ja_Df_eq_zero hr y⟩
  exact aeval_eq_on (G.D) (G.Df) M hM p x hx

/-- The table of $`S - D` on a copy row. -/
theorem tabS_sub_tabD_copy (r : Fin G.rstar) (i : Fin G.c) {s : ℝ} (hk : G.head r = .copy s) :
    G.tabS (r, i) - G.tabD (r, i) =
      if h : (i : ℕ) < d then (coord t e (d - 1) (G.u r ⟨i, h⟩) / (s : ℂ)) • G.g r d
      else G.gapS r i - G.gapD r i := by
  simp only [tabS, tabD, hk]
  split_ifs with h
  · rw [add_sub_cancel_left]
  · rfl

/-- The table of $`S - D` on a recur row. -/
theorem tabS_sub_tabD_recur (r : Fin G.rstar) (i : Fin G.c) {n : ℕ} {a : ℂ[X]} {Γ : ℝ}
    (hk : G.head r = .recur n a Γ) :
    G.tabS (r, i) - G.tabD (r, i) =
      if (i : ℕ) + 1 < n then 0
      else if (i : ℕ) + 1 = n then
        (Γ : ℂ)⁻¹ • G.recEnd r n a
      else G.gapS r i - G.gapD r i := by
  simp only [tabS, tabD, Grid.tabDf, hk]
  split_ifs with h1 h2
  · rw [sub_self]
  · rw [sub_zero]
  · rfl

/-! ## Polynomials of $`D` -/

theorem norm_J_le_one (r : ℕ) : ‖G.J r‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact G.norm_J_le r v

/-- $`J_r^* D = t J_r^*` on a copy head. -/
theorem Ja_D (hG : G.Valid) {r : ℕ} (hr : r ∈ G.copies) (x : G.E) :
    G.Ja r (G.D x) = t (G.Ja r x) := by
  obtain ⟨hrR, s, hk⟩ := G.mem_copies.1 hr
  have hc := hG.c_ge
  have key : G.Ja r ∘L G.D = t ∘L G.Ja r := by
    refine ext_single _ _ fun p => ?_
    obtain ⟨r', i⟩ := p
    have hφ : EuclideanSpace.single (r', i) (1 : ℂ) = G.φ r' i := (G.φ_of_lt r'.2 i.2).symm
    show G.Ja r (G.D (EuclideanSpace.single (r', i) (1 : ℂ))) =
      t (G.Ja r (EuclideanSpace.single (r', i) (1 : ℂ)))
    rw [D, tab_single, hφ]
    rcases hk' : G.head r' with s' | ⟨n, a, Γ⟩
    · rw [G.tabD_copy hk']
      by_cases hi : (i : ℕ) < d
      · rw [dite_eq_left hi]
        by_cases hrr : r = r'
        · subst hrr
          rw [G.Ja_J hrR (by omega), G.Ja_φ hrR hi (by omega)]
        · rw [G.Ja_J_of_ne hrr, G.Ja_φ_eq_zero (Or.inl hrr), map_zero]
      · rw [dite_eq_right hi, G.gapD_eq, map_smul, G.Ja_φ_eq_zero (Or.inr (by omega)), smul_zero,
          G.Ja_φ_eq_zero (Or.inr (not_lt.1 hi)), map_zero]
    · have hne : r ≠ (r' : ℕ) := by
        intro h
        rw [h, hk'] at hk
        cases hk
      rw [G.tabD_recur hk', G.Ja_tabDf hr, G.Ja_φ_eq_zero (Or.inl hne), map_zero]
  exact congrArg (fun A : G.E →L[ℂ] K => A x) key

/-- $`J_r^* p(D) = p(t) J_r^*` on a copy head. -/
theorem Ja_aeval_D (hG : G.Valid) {r : ℕ} (hr : r ∈ G.copies) (p : ℂ[X]) (x : G.E) :
    G.Ja r (aeval G.D p x) = aeval t p (G.Ja r x) :=
  (aeval_intertwine t G.D (G.Ja r) (fun w => (G.Ja_D hG hr w).symm) p x).symm

/-- On a copy head, $`p(D)^* J_r = J_r p(t)^*`. -/
theorem adjoint_aeval_D_comp_J [CompleteSpace K] (hG : G.Valid) {r : ℕ} (hr : r ∈ G.copies)
    (p : ℂ[X]) :
    ContinuousLinearMap.adjoint (aeval G.D p) ∘L G.J r =
      G.J r ∘L ContinuousLinearMap.adjoint (aeval t p) := by
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun x => ?_
  show ⟪ContinuousLinearMap.adjoint (aeval G.D p) (G.J r v), x⟫_ℂ =
    ⟪G.J r (ContinuousLinearMap.adjoint (aeval t p) v), x⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, G.inner_J_left, G.Ja_aeval_D hG hr, G.inner_J_left,
    ContinuousLinearMap.adjoint_inner_left]

/-- Off the copy heads, $`\|D^k\| \le \rho^k \le 1 + \tau` for $`k \le d`; hence
$`\|p(D)\| \le (1 + \tau) |p|_1` there for every polynomial $`p` of degree at most $`d` (proof of
Lemma 2.2). -/
theorem norm_aeval_Df_le (hG : G.Valid) {τ : ℝ} (hρ : G.ρ ^ d ≤ 1 + τ) (p : ℂ[X])
    (hp : p.natDegree ≤ d) : ‖aeval (G.Df) p‖ ≤ (1 + τ) * l1 p := by
  have hρ0 : (0 : ℝ) ≤ G.ρ := by linarith [hG.ρ_ge]
  have hpow : ∀ k, ‖G.Df ^ k‖ ≤ G.ρ ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih (G.norm_Df_le hG) (norm_nonneg _)
        (pow_nonneg hρ0 k))
  have h2 : ∀ k, k < d + 1 → ‖G.Df ^ k‖ ≤ 1 + τ := fun k hk =>
    (hpow k).trans ((pow_le_pow_right₀ hG.ρ_ge (by omega)).trans hρ)
  have := norm_aeval_le_of_pow_le (G.Df) (1 + τ) (d + 1) h2 p (by omega)
  linarith

/-- $`\|p(D)\| \le \max\{\|p(t)\|, (1 + \tau) |p|_1\}` for every polynomial $`p` of degree at most
$`d`. -/
theorem norm_aeval_D_le (hG : G.Valid) {τ : ℝ} (hρ : G.ρ ^ d ≤ 1 + τ) (p : ℂ[X])
    (hp : p.natDegree ≤ d) : ‖aeval (G.D) p‖ ≤ max ‖aeval t p‖ ((1 + τ) * l1 p) := by
  have hd : d ≤ G.c := by have := hG.c_ge; omega
  exact norm_le_of_blocks G.copies (fun j => G.J j) (fun j => G.Ja j)
    (fun j _ x v => G.inner_J_left j v x)
    (fun j hj v => G.Ja_J (G.mem_copies.1 hj).1 hd v)
    (fun j _ k _ hjk v => G.Ja_J_of_ne hjk v)
    (aeval (G.D) p) (aeval t p) (aeval (G.Df) p) _
    (fun j hj v => G.aeval_D_J hG hj p v)
    (fun x hx => G.aeval_D_eq_aeval_Df p hx)
    (le_max_left _ _) ((G.norm_aeval_Df_le hG hρ p hp).trans (le_max_right _ _))

/-- $`\|p(D) x - \sum_{\text{copy heads}} J_r p(t) J_r^* x\| \le (1 + \tau) |p|_1 \|x\|`. -/
theorem norm_aeval_D_sub_le (hG : G.Valid) {τ : ℝ} (hρ : G.ρ ^ d ≤ 1 + τ) (p : ℂ[X])
    (hp : p.natDegree ≤ d) (x : G.E) :
    ‖aeval (G.D) p x - ∑ r ∈ G.copies, G.J r (aeval t p (G.Ja r x))‖ ≤ (1 + τ) * l1 p * ‖x‖ := by
  have hd : d ≤ G.c := by have := hG.c_ge; omega
  have h := norm_sub_blocks_le G.copies (fun j => G.J j) (fun j => G.Ja j)
    (fun j _ x v => G.inner_J_left j v x)
    (fun j hj v => G.Ja_J (G.mem_copies.1 hj).1 hd v)
    (fun j _ k _ hjk v => G.Ja_J_of_ne hjk v)
    (aeval (G.D) p) (aeval t p) (aeval (G.Df) p)
    (fun j hj v => G.aeval_D_J hG hj p v)
    (fun x hx => G.aeval_D_eq_aeval_Df p hx) x
  exact h.trans (mul_le_mul_of_nonneg_right (G.norm_aeval_Df_le hG hρ p hp) (norm_nonneg _))

/-! ## The boundary sum and the rank-one decomposition of $`S - D` -/

/-- The term of the boundary sum for the head of row $`r`: $`\|\ell_{d-1}\| \gamma_r \rho^d / s_r`
for a copy head, $`(1/\Gamma_r) \|g_{r,n_r} - \sum_j a_{r,j} h_{r-1,n_r+j}\|` for a recursion
head. -/
def βhead (r : ℕ) : ℝ :=
  match G.head r with
  | .copy s => ‖coord t e (d - 1)‖ * (G.γ r * G.ρ ^ d) / s
  | .recur n a Γ => 1 / Γ * ‖G.g r n - psum G.l a (fun j => G.h (r - 1) (n + j))‖

/-- Hence
$$`\operatorname{rank}(S-D)\le2r_*-1,\qquad\lVert S-D\rVert\le\beta, \tag{2.7}`
where the rank bound is independent of the row length $`c` and the _boundary sum_ $`\beta` is the
sum of the norms of these rank-one maps:
$$`\beta=\sum_{\text{copy heads}}\frac{\lVert\xi_{d-1}\rVert\,\gamma_r\rho^d}{s_r} +\sum_{\text{recursion
heads}}\frac{1}{\Gamma_r} \Bigl\lVert g_{r,n_r}-\sum_{j=0}^{\ell}a_{r,j}h_{r-1,n_r+j}\Bigr\rVert +\sum_{r<r_*-1}\frac{\lVert
h_{r+1,0}\rVert}{\gamma_r\rho^{c-1}} . \tag{2.8}` -/
@[blueprint "def:boundary-sum"]
def β : ℝ :=
  ∑ r ∈ Finset.range G.rstar, G.βhead r +
    ∑ r ∈ Finset.range (G.rstar - 1), ‖G.h (r + 1) 0‖ / (G.γ r * G.ρ ^ (G.c - 1))

theorem βhead_copy {r : ℕ} {s : ℝ} (hk : G.head r = .copy s) :
    G.βhead r = ‖coord t e (d - 1)‖ * (G.γ r * G.ρ ^ d) / s := by
  simp only [βhead, hk]

theorem βhead_recur {r n : ℕ} {a : ℂ[X]} {Γ : ℝ} (hk : G.head r = .recur n a Γ) :
    G.βhead r = 1 / Γ * ‖G.g r n - psum G.l a (fun j => G.h (r - 1) (n + j))‖ := by
  simp only [βhead, hk]

/-- The index set of the rank-one summands of $`S - D`: `inl r` ($`r < r_*`) for the head of row
$`r`, `inr r` ($`r < r_* - 1`) for the end of row $`r`. -/
def bidx : Finset (ℕ ⊕ ℕ) := (Finset.range G.rstar).disjSum (Finset.range (G.rstar - 1))

/-- The range vectors of the rank-one summands of $`S - D`. -/
def bu : ℕ ⊕ ℕ → G.E
  | .inl r =>
      match G.head r with
      | .copy s => (s : ℂ)⁻¹ • G.g r d
      | .recur n a Γ => (Γ : ℂ)⁻¹ • G.recEnd r n a
  | .inr r => ((G.γ r * G.ρ ^ (G.c - 1) : ℝ) : ℂ)⁻¹ • G.h (r + 1) 0

/-- The vectors defining the functionals of the rank-one summands of $`S - D`. -/
def bv : ℕ ⊕ ℕ → G.E
  | .inl r =>
      match G.head r with
      | .copy _ => G.J r (topVec t e)
      | .recur n _ _ => G.φ r (n - 1)
  | .inr r => G.φ r (G.c - 1)

theorem gapS_sub_gapD {r i : ℕ} (hi : i < G.c) :
    G.gapS r i - G.gapD r i =
      if i + 1 = G.c then ((G.γ r * G.ρ ^ (G.c - 1) : ℝ) : ℂ)⁻¹ • G.h (r + 1) 0 else 0 := by
  unfold gapS gapD
  by_cases h : i + 1 < G.c
  · rw [ite_eq_left h, ite_eq_left h, sub_self, ite_eq_right (by omega)]
  · have hi' : i = G.c - 1 := by omega
    rw [ite_eq_right h, ite_eq_right h, sub_zero, ite_eq_left (by omega), hi']

theorem rankOne_inr_φ {r' r i : ℕ} (hr : r < G.rstar) (hi : i < G.c) :
    rankOne (G.bu (.inr r')) (G.bv (.inr r')) (G.φ r i) =
      if r' = r ∧ i + 1 = G.c then ((G.γ r * G.ρ ^ (G.c - 1) : ℝ) : ℂ)⁻¹ • G.h (r + 1) 0
      else 0 := by
  rw [rankOne_apply]
  show ⟪G.φ r' (G.c - 1), G.φ r i⟫_ℂ • _ = _
  rw [G.inner_φ_φ]
  by_cases h : r' = r ∧ i + 1 = G.c
  · obtain ⟨rfl, h2⟩ := h
    rw [ite_eq_left ⟨rfl, by omega, hr, by omega⟩, ite_eq_left ⟨rfl, h2⟩, one_smul]
    rfl
  · rw [ite_eq_right (fun h' => h ⟨h'.1, by omega⟩), ite_eq_right h, zero_smul]

theorem sum_inr_φ {r i : ℕ} (hr : r < G.rstar) (hi : i < G.c) :
    ∑ r' ∈ Finset.range (G.rstar - 1), rankOne (G.bu (.inr r')) (G.bv (.inr r')) (G.φ r i) =
      if i + 1 = G.c then ((G.γ r * G.ρ ^ (G.c - 1) : ℝ) : ℂ)⁻¹ • G.h (r + 1) 0 else 0 := by
  simp only [G.rankOne_inr_φ hr hi]
  by_cases h : i + 1 = G.c
  · rw [ite_eq_left h]
    by_cases hr' : r < G.rstar - 1
    · rw [Finset.sum_eq_single r]
      · rw [ite_eq_left ⟨rfl, h⟩]
      · intro b _ hb
        rw [ite_eq_right (fun h' => hb h'.1)]
      · intro h'
        exact absurd (Finset.mem_range.2 hr') h'
    · rw [G.h_of_le (by omega : G.rstar ≤ r + 1), smul_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [ite_eq_right]
      rintro ⟨rfl, -⟩
      exact hr' (Finset.mem_range.1 hb)
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right (fun h' => h h'.2)

theorem rankOne_inl_φ_of_ne {r' r i : ℕ} (h : r' ≠ r) :
    rankOne (G.bu (.inl r')) (G.bv (.inl r')) (G.φ r i) = 0 := by
  rw [rankOne_apply]
  have h0 : ⟪G.bv (.inl r'), G.φ r i⟫_ℂ = 0 := by
    rcases hk : G.head r' with s | ⟨n, a, Γ⟩
    · have e1 : G.bv (.inl r') = G.J r' (topVec t e) := by simp only [bv, hk]
      rw [e1, G.inner_J_left, G.Ja_φ_eq_zero (Or.inl h), inner_zero_right]
    · have e1 : G.bv (.inl r') = G.φ r' (n - 1) := by simp only [bv, hk]
      rw [e1, G.inner_φ_φ, ite_eq_right (fun h' => h h'.1)]
  rw [h0, zero_smul]

/-- $`S - D` on a coordinate vector: the head term plus the row-end term. -/
theorem tabS_sub_tabD_eq (hG : G.Valid) (r : Fin G.rstar) (i : Fin G.c) :
    G.tabS (r, i) - G.tabD (r, i) =
      rankOne (G.bu (.inl r)) (G.bv (.inl r)) (G.φ r i) +
        (if (i : ℕ) + 1 = G.c then ((G.γ r * G.ρ ^ (G.c - 1) : ℝ) : ℂ)⁻¹ • G.h ((r : ℕ) + 1) 0
          else 0) := by
  have hc := hG.c_ge
  have hi := i.2
  rw [rankOne_apply]
  rcases hk : G.head r with s | ⟨n, a, Γ⟩
  · have e1 : G.bv (.inl r) = G.J r (topVec t e) := by simp only [bv, hk]
    have e2 : G.bu (.inl r) = (s : ℂ)⁻¹ • G.g r d := by simp only [bu, hk]
    rw [G.tabS_sub_tabD_copy r i hk, e1, e2, G.inner_J_left]
    by_cases h : (i : ℕ) < d
    · rw [dite_eq_left h, G.Ja_φ r.2 h (by omega), inner_topVec, ite_eq_right (by omega), add_zero,
        smul_smul, div_eq_mul_inv]
    · rw [dite_eq_right h, G.Ja_φ_eq_zero (Or.inr (not_lt.1 h)), inner_zero_right, zero_smul,
        zero_add, G.gapS_sub_gapD i.2]
  · have hn1 := (hG.recur_ok _ _ _ _ hk).1
    have hn2 := (hG.recur_ok _ _ _ _ hk).2.1
    have e1 : G.bv (.inl r) = G.φ r (n - 1) := by simp only [bv, hk]
    have e2 : G.bu (.inl r) = (Γ : ℂ)⁻¹ • G.recEnd r n a := by simp only [bu, hk]
    rw [G.tabS_sub_tabD_recur r i hk, e1, e2, G.inner_φ_φ]
    by_cases h1 : (i : ℕ) + 1 < n
    · rw [ite_eq_left h1, ite_eq_right (by omega), zero_smul, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right h1]
      by_cases h2 : (i : ℕ) + 1 = n
      · rw [ite_eq_left h2, ite_eq_left ⟨rfl, by omega, r.2, by omega⟩, one_smul,
          ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right h2, ite_eq_right (by omega), zero_smul, zero_add, G.gapS_sub_gapD i.2]

/-- $`S - D` is the sum of the rank-one maps listed after the definition of $`D` in §2.c: one for
each head (the last coordinate of a recursion head; the functional $`\ell_{d-1} \circ J_r^*` on a
copy head) and one for the last coordinate of each row but the last. -/
theorem S_sub_D_eq (hG : G.Valid) : G.S - G.D = ∑ x ∈ G.bidx, rankOne (G.bu x) (G.bv x) := by
  refine ext_single _ _ fun p => ?_
  obtain ⟨r, i⟩ := p
  have hφ : EuclideanSpace.single (r, i) (1 : ℂ) = G.φ r i := (G.φ_of_lt r.2 i.2).symm
  rw [_root_.sub_apply, S, D, tab_single, tab_single, G.tabS_sub_tabD_eq hG r i, hφ, bidx,
    _root_.sum_apply, Finset.sum_disjSum, G.sum_inr_φ r.2 i.2]
  congr 1
  rw [Finset.sum_eq_single (r : ℕ)]
  · intro b _ hb
    exact G.rankOne_inl_φ_of_ne hb
  · intro h
    exact absurd (Finset.mem_range.2 r.2) h

theorem card_bidx (hG : G.Valid) : G.bidx.card = 2 * G.rstar - 1 := by
  have := hG.rstar_pos
  rw [bidx, Finset.card_disjSum, Finset.card_range, Finset.card_range]
  omega

theorem norm_g_le (hG : G.Valid) (r i : ℕ) : ‖G.g r i‖ ≤ G.γ r * G.ρ ^ i := by
  rw [Grid.g, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hG.gap_pos r i).le]
  exact mul_le_of_le_one_right (hG.gap_pos r i).le (G.norm_φ_le r i)

/-- (2.7), first part (`eq:rank`): $`\operatorname{rank} (S - D) \le 2 r_* - 1`. -/
theorem finrank_range_S_sub_D_le (hG : G.Valid) :
    finrank ℂ (LinearMap.range ((G.S - G.D : G.E →L[ℂ] G.E) : G.E →ₗ[ℂ] G.E)) ≤ 2 * G.rstar - 1 := by
  rw [← G.card_bidx hG]
  exact finrank_range_le_of_eq_sum _ _ _ _ (G.S_sub_D_eq hG)

/-- (2.7), second part (`eq:rank`): $`\|S - D\| \le \|S - D\|_1`. -/
theorem norm_S_sub_D_le_traceNorm (hG : G.Valid) : ‖G.S - G.D‖ ≤ traceNorm (G.S - G.D) :=
  norm_le_traceNorm _ _ _ _ (G.S_sub_D_eq hG)

/-- (2.7), third part (`eq:rank`): $`\|S - D\|_1 \le \beta`. -/
theorem traceNorm_S_sub_D_le (hG : G.Valid) : traceNorm (G.S - G.D) ≤ G.β := by
  refine (traceNorm_le_of_eq_sum _ _ _ _ (G.S_sub_D_eq hG)).trans ?_
  rw [bidx, Finset.sum_disjSum, β]
  refine add_le_add (Finset.sum_le_sum fun r _ => ?_) (Finset.sum_le_sum fun r _ => ?_)
  · rcases hk : G.head r with s | ⟨n, a, Γ⟩
    · have hs := hG.copy_pos r s hk
      have e1 : G.bv (.inl r) = G.J r (topVec t e) := by simp only [bv, hk]
      have e2 : G.bu (.inl r) = (s : ℂ)⁻¹ • G.g r d := by simp only [bu, hk]
      have h1 := G.norm_g_le hG r d
      have h2 : ‖G.J r (topVec t e)‖ ≤ ‖coord t e (d - 1)‖ :=
        (G.norm_J_le r _).trans (norm_topVec t e).le
      have hs' : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
      rw [G.βhead_copy hk, e1, e2, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hs.le]
      calc s⁻¹ * ‖G.g r d‖ * ‖G.J r (topVec t e)‖
          ≤ s⁻¹ * (G.γ r * G.ρ ^ d) * ‖coord t e (d - 1)‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hs') h2 (norm_nonneg _)
              (mul_nonneg hs' (hG.gap_pos r _).le)
        _ = ‖coord t e (d - 1)‖ * (G.γ r * G.ρ ^ d) / s := by
            rw [div_eq_mul_inv]
            ring
    · have hΓ := (hG.recur_ok _ _ _ _ hk).2.2.2
      have e1 : G.bv (.inl r) = G.φ r (n - 1) := by simp only [bv, hk]
      have e2 : G.bu (.inl r) = (Γ : ℂ)⁻¹ • G.recEnd r n a := by simp only [bu, hk]
      rw [G.βhead_recur hk, e1, e2, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hΓ.le, one_div]
      exact mul_le_of_le_one_right (mul_nonneg (inv_nonneg.2 hΓ.le) (norm_nonneg _))
        (G.norm_φ_le r _)
  · have hpos := hG.gap_pos r (G.c - 1)
    show ‖((G.γ r * G.ρ ^ (G.c - 1) : ℝ) : ℂ)⁻¹ • G.h (r + 1) 0‖ * ‖G.φ r (G.c - 1)‖ ≤ _
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_eq_inv_mul]
    exact mul_le_of_le_one_right (mul_nonneg (inv_nonneg.2 hpos.le) (norm_nonneg _))
      (G.norm_φ_le r _)

/-- *Equation (2.7)* (`eq:rank`): $`\operatorname{rank} (S - D) \le 2 r_* - 1` and
$`\|S - D\| \le \|S - D\|_1 \le \beta`. -/
theorem eq_rank (hG : G.Valid) :
    finrank ℂ (LinearMap.range ((G.S - G.D : G.E →L[ℂ] G.E) : G.E →ₗ[ℂ] G.E)) ≤ 2 * G.rstar - 1 ∧
      ‖G.S - G.D‖ ≤ traceNorm (G.S - G.D) ∧ traceNorm (G.S - G.D) ≤ G.β :=
  ⟨G.finrank_range_S_sub_D_le hG, G.norm_S_sub_D_le_traceNorm hG, G.traceNorm_S_sub_D_le hG⟩

/-! ## Lemma 2.2: low powers -/

/-- The hypotheses of Lemma 2.2 (`lem:low-power`): the grid is valid, $`0 < \tau \le 1`,
$`\rho^d \le 1 + \tau`, $`\beta \le \delta` and $`2 (d + 1) B^2 \delta \le \eta \le 1`, where
$`B = \max\{1 + \tau, \max_{0 \le k < d} \|t^k\|\}` (`lowB t τ`). -/
structure Low (τ δ η : ℝ) : Prop where
  /-- the grid satisfies the conditions of §2.b -/
  valid : G.Valid
  /-- $`0 < \tau` -/
  τ_pos : 0 < τ
  /-- $`\tau \le 1` -/
  τ_le : τ ≤ 1
  /-- $`\rho^d \le 1 + \tau` -/
  ρ_pow : G.ρ ^ d ≤ 1 + τ
  /-- $`\beta \le \delta` -/
  β_le : G.β ≤ δ
  /-- $`2 (d + 1) B^2 \delta \le \eta` -/
  δ_le : 2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2 * δ ≤ η
  /-- $`\eta \le 1` -/
  η_le : η ≤ 1

namespace Low

variable {G} {τ δ η : ℝ}

theorem B_ge (h : G.Low τ δ η) : 1 ≤ lowB t τ := by
  have h1 := le_lowB (t := t) τ
  have h2 := h.τ_pos
  linarith

/-- $`\|S - D\| \le \delta`, by (2.7). -/
theorem norm_S_sub_D_le (h : G.Low τ δ η) : ‖G.S - G.D‖ ≤ δ :=
  (G.norm_S_sub_D_le_traceNorm h.valid).trans ((G.traceNorm_S_sub_D_le h.valid).trans h.β_le)

theorem δ_nonneg (h : G.Low τ δ η) : 0 ≤ δ := (norm_nonneg _).trans h.norm_S_sub_D_le

theorem η_nonneg (h : G.Low τ δ η) : 0 ≤ η := by
  have h1 := h.δ_nonneg
  have h2 : (0 : ℝ) ≤ ((d : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : 0 ≤ 2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2 * δ := by positivity
  exact h3.trans h.δ_le

/-- Proof of Lemma 2.2: $`\|D^k\| \le B` for $`0 \le k \le d`. -/
theorem norm_D_pow_le (h : G.Low τ δ η) (i : ℕ) (hi : i < d + 1) : ‖G.D ^ i‖ ≤ lowB t τ := by
  have h1 := G.norm_aeval_D_le h.valid h.ρ_pow (X ^ i) (by rw [natDegree_X_pow]; omega)
  simp only [map_pow, aeval_X, l1_X_pow, mul_one] at h1
  exact h1.trans (max_le (h.valid.block.norm_pow_le_lowB (by linarith [h.τ_pos]) i) (le_lowB τ))

/-- *Lemma 2.2, (2.9)* (`eq:low-diff`): $`\|p(S) - p(D)\| \le \eta |p|_1` for $`\deg p \le d`. The
proof is the paper's: $`\|D^k\| \le B`, then $`\|S^k\| \le 2B` by induction via the telescoping
identity ({name}`norm_aeval_add_sub_le`). -/
theorem low_diff (h : G.Low τ δ η) (p : ℂ[X]) (hp : p.natDegree ≤ d) :
    ‖aeval G.S p - aeval G.D p‖ ≤ η * l1 p := by
  have hB := h.B_ge
  have hd : (0 : ℝ) ≤ ((d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hR := h.norm_S_sub_D_le
  have hδ := h.δ_le
  have hη := h.η_le
  have hB0 : 0 ≤ lowB t τ := by linarith
  have hc : 0 ≤ 2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2 := by positivity
  have hR' : 2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2 * ‖G.S - G.D‖ ≤ η :=
    (mul_le_mul_of_nonneg_left hR hc).trans hδ
  have hR1 : 2 * ((d + 1 : ℕ) : ℝ) * lowB t τ * ‖G.S - G.D‖ ≤ 1 := by
    push_cast
    have hx : 0 ≤ 2 * (((d : ℕ) : ℝ) + 1) * lowB t τ * ‖G.S - G.D‖ := by positivity
    have h2 : 2 * (((d : ℕ) : ℝ) + 1) * lowB t τ * ‖G.S - G.D‖ ≤
        2 * (((d : ℕ) : ℝ) + 1) * lowB t τ * ‖G.S - G.D‖ * lowB t τ := le_mul_of_one_le_right hx hB
    have h3 : 2 * (((d : ℕ) : ℝ) + 1) * lowB t τ * ‖G.S - G.D‖ * lowB t τ =
        2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2 * ‖G.S - G.D‖ := by ring
    linarith
  have key := norm_aeval_add_sub_le G.D (G.S - G.D) (d + 1) (lowB t τ) hB
    (fun i hi => h.norm_D_pow_le i hi) hR1 p (by omega)
  rw [add_sub_cancel] at key
  push_cast at key
  exact key.trans (mul_le_mul_of_nonneg_right hR' (l1_nonneg p))

/-- *Lemma 2.2, (2.10)* (`eq:low-norm`):
$`\|p(S)\| \le \max\{\|p(t)\|, (1 + \tau) |p|_1\} + \eta |p|_1`. -/
theorem low_norm (h : G.Low τ δ η) (p : ℂ[X]) (hp : p.natDegree ≤ d) :
    ‖aeval G.S p‖ ≤ max ‖aeval t p‖ ((1 + τ) * l1 p) + η * l1 p := by
  have h1 := G.norm_aeval_D_le h.valid h.ρ_pow p hp
  have h2 := h.low_diff p hp
  calc ‖aeval G.S p‖ = ‖aeval G.D p + (aeval G.S p - aeval G.D p)‖ := by rw [add_sub_cancel]
    _ ≤ ‖aeval G.D p‖ + ‖aeval G.S p - aeval G.D p‖ := norm_add_le _ _
    _ ≤ max ‖aeval t p‖ ((1 + τ) * l1 p) + η * l1 p := add_le_add h1 h2

/-- *Lemma 2.2, (2.11), first part* (`eq:low-inter`): $`\|p(S) J_r - J_r p(t)\| \le \eta |p|_1` for
each copy head. -/
theorem low_inter (h : G.Low τ δ η) (p : ℂ[X]) (hp : p.natDegree ≤ d) {r : ℕ}
    (hr : r ∈ G.copies) : ‖aeval G.S p ∘L G.J r - G.J r ∘L aeval t p‖ ≤ η * l1 p := by
  have e : aeval G.S p ∘L G.J r - G.J r ∘L aeval t p = (aeval G.S p - aeval G.D p) ∘L G.J r := by
    refine ContinuousLinearMap.ext fun v => ?_
    show aeval G.S p (G.J r v) - G.J r (aeval t p v) =
      aeval G.S p (G.J r v) - aeval G.D p (G.J r v)
    rw [G.aeval_D_J h.valid hr p v]
  rw [e]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖aeval G.S p - aeval G.D p‖ * ‖G.J r‖ ≤ η * l1 p * 1 :=
        mul_le_mul (h.low_diff p hp) (G.norm_J_le_one r) (norm_nonneg _)
          (mul_nonneg h.η_nonneg (l1_nonneg p))
    _ = η * l1 p := mul_one _

/-- *Lemma 2.2, (2.11), second part* (`eq:low-inter`): $`\|p(S)^* J_r - J_r p(t)^*\| \le \eta |p|_1`
for each copy head. -/
theorem low_inter_adjoint [CompleteSpace K] (h : G.Low τ δ η) (p : ℂ[X]) (hp : p.natDegree ≤ d)
    {r : ℕ} (hr : r ∈ G.copies) :
    ‖ContinuousLinearMap.adjoint (aeval G.S p) ∘L G.J r -
      G.J r ∘L ContinuousLinearMap.adjoint (aeval t p)‖ ≤ η * l1 p := by
  have e : ContinuousLinearMap.adjoint (aeval G.S p) ∘L G.J r -
      G.J r ∘L ContinuousLinearMap.adjoint (aeval t p) =
      ContinuousLinearMap.adjoint (aeval G.S p - aeval G.D p) ∘L G.J r := by
    rw [← G.adjoint_aeval_D_comp_J h.valid hr p, map_sub, ContinuousLinearMap.sub_comp]
  rw [e]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  calc ‖aeval G.S p - aeval G.D p‖ * ‖G.J r‖ ≤ η * l1 p * 1 :=
        mul_le_mul (h.low_diff p hp) (G.norm_J_le_one r) (norm_nonneg _)
          (mul_nonneg h.η_nonneg (l1_nonneg p))
    _ = η * l1 p := mul_one _

/-- (2.12), pointwise form:
$`\|p(S) x - \sum_{\text{copy heads}} J_r p(t) J_r^* x\| \le (1 + \tau + \eta) |p|_1 \|x\|`. -/
theorem low_comp_apply (h : G.Low τ δ η) (p : ℂ[X]) (hp : p.natDegree ≤ d) (x : G.E) :
    ‖aeval G.S p x - ∑ r ∈ G.copies, G.J r (aeval t p (G.Ja r x))‖ ≤ (1 + τ + η) * l1 p * ‖x‖ := by
  have h1 := G.norm_aeval_D_sub_le h.valid h.ρ_pow p hp x
  have h2 : ‖(aeval G.S p - aeval G.D p) x‖ ≤ η * l1 p * ‖x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (h.low_diff p hp) (norm_nonneg _))
  have e : aeval G.S p x - ∑ r ∈ G.copies, G.J r (aeval t p (G.Ja r x)) =
      (aeval G.S p - aeval G.D p) x +
        (aeval G.D p x - ∑ r ∈ G.copies, G.J r (aeval t p (G.Ja r x))) := by
    rw [_root_.sub_apply]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h3 : (1 + τ + η) * l1 p * ‖x‖ = η * l1 p * ‖x‖ + (1 + τ) * l1 p * ‖x‖ := by ring
  rw [h3]
  exact add_le_add h2 h1

/-- *Lemma 2.2, (2.12)* (`eq:low-comp`):
$`\|p(S) - \sum_{\text{copy heads}} J_r p(t) J_r^*\| \le (1 + \tau + \eta) |p|_1`. -/
theorem low_comp [CompleteSpace K] (h : G.Low τ δ η) (p : ℂ[X]) (hp : p.natDegree ≤ d) :
    ‖aeval G.S p - ∑ r ∈ G.copies, G.J r ∘L aeval t p ∘L ContinuousLinearMap.adjoint (G.J r)‖ ≤
      (1 + τ + η) * l1 p := by
  have hτ := h.τ_pos
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by linarith [h.η_nonneg]) (l1_nonneg p)) fun x => ?_
  have e : (aeval G.S p -
      ∑ r ∈ G.copies, G.J r ∘L aeval t p ∘L ContinuousLinearMap.adjoint (G.J r)) x =
      aeval G.S p x - ∑ r ∈ G.copies, G.J r (aeval t p (G.Ja r x)) := by
    rw [_root_.sub_apply, _root_.sum_apply]
    simp only [G.adjoint_J, ContinuousLinearMap.comp_apply]
  rw [e]
  exact h.low_comp_apply p hp x

/-- *Lemma 2.2, last assertion*: $`\|S\| \le \max\{\|t\|, 1 + \tau\} + \eta` ((2.10) for
$`p(z) = z`). -/
theorem norm_S_le (h : G.Low τ δ η) : ‖G.S‖ ≤ max ‖t‖ (1 + τ) + η := by
  have h1 := h.low_norm X (by rw [natDegree_X]; exact h.valid.d_pos)
  have hl : l1 (X : ℂ[X]) = 1 := by simpa using l1_X_pow 1
  rwa [aeval_X, aeval_X, hl, mul_one, mul_one] at h1

/-- *Low powers.* Let $`0<\tau\le1` and suppose that $`\rho^d\le1+\tau`. Put $`B=\max\{1+\tau,\max_{0\le
k<d}\lVert t^k\rVert\}`, and suppose that $`\beta\le\delta`, where $`2(d+1)B^2\delta\le\eta\le1`.
Then for every polynomial $`p` of degree at most $`d` and each copy head $`J_rK`,
$$`\begin{align*} \lVert p(S)-p(D)\rVert&\le\eta\lvert p\rvert_1, \tag{2.9} \\ \lVert
p(S)\rVert&\le\max\{\lVert p(t)\rVert,(1+\tau)\lvert p\rvert_1\}+\eta\lvert p\rvert_1, \tag{2.10} \\
\max\bigl\{\lVert p(S)J_r-J_rp(t)\rVert,\, \lVert p(S)^*J_r-J_rp(t)^*\rVert\bigr\} &\le\eta\lvert
p\rvert_1, \tag{2.11} \\ \Bigl\lVert p(S)-\sum_{\text{copy heads}}J_rp(t)J_r^*\Bigr\rVert
&\le(1+\tau+\eta)\lvert p\rvert_1. \tag{2.12} \end{align*}`
In particular $`\lVert S\rVert\le\max\{\lVert t\rVert,1+\tau\}+\eta`. -/
@[blueprint "lem:low-power", paper_env lemma "2.2"]
theorem low_power [CompleteSpace K] (h : G.Low τ δ η) :
    (∀ p : ℂ[X], p.natDegree ≤ d →
      ‖aeval G.S p - aeval G.D p‖ ≤ η * l1 p ∧
      ‖aeval G.S p‖ ≤ max ‖aeval t p‖ ((1 + τ) * l1 p) + η * l1 p ∧
      (∀ r ∈ G.copies,
        ‖aeval G.S p ∘L G.J r - G.J r ∘L aeval t p‖ ≤ η * l1 p ∧
        ‖ContinuousLinearMap.adjoint (aeval G.S p) ∘L G.J r -
          G.J r ∘L ContinuousLinearMap.adjoint (aeval t p)‖ ≤ η * l1 p) ∧
      ‖aeval G.S p - ∑ r ∈ G.copies, G.J r ∘L aeval t p ∘L ContinuousLinearMap.adjoint (G.J r)‖ ≤
        (1 + τ + η) * l1 p) ∧
    ‖G.S‖ ≤ max ‖t‖ (1 + τ) + η :=
  ⟨fun p hp => ⟨h.low_diff p hp, h.low_norm p hp,
    fun _ hr => ⟨h.low_inter p hp hr, h.low_inter_adjoint p hp hr⟩, h.low_comp p hp⟩, h.norm_S_le⟩

end Low

end Grid

end

end Subset
