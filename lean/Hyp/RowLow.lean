/-
Row systems, part 2: the main part `D` of `S` (`t` on the copies, a weighted shift elsewhere), the size of
`S − D`, and the control of low-degree polynomials of `S` by the perturbation lemma.
-/

import Hyp.RowSys

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg IsBlock Alg2)

section Sys

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {d : ℕ}
variable (b : Blk t d) (P : Rows)

/-! ### The main part `D` -/

/-- The table of `D` on a copy row. -/
theorem tabD_copy {r : Fin P.R} {sc : ℝ} (hk : P.kind r = .copy sc) (i : Fin P.per) :
    tabD b P (r, i) = if h : (i : ℕ) < d then ι b P r (t (b.u ⟨i, h⟩)) else P.gapD r i := by
  simp only [tabD, hk]

/-- The table of `D` on a shade row. -/
theorem tabD_shade {r : Fin P.R} {n : ℕ} {a c : ℂ} {Γ : ℝ} (hk : P.kind r = .shade n a c Γ)
    (i : Fin P.per) : tabD b P (r, i) = P.tabDf d (r, i) := by
  simp only [tabD, hk]

/-- The table of `Df` on a copy row. -/
theorem Rows.tabDf_copy {r : Fin P.R} {sc : ℝ} (hk : P.kind r = .copy sc) (i : Fin P.per) :
    P.tabDf d (r, i) = if (i : ℕ) < d then 0 else P.gapD r i := by
  simp only [Rows.tabDf, hk]

/-- The table of `Df` on a shade row. -/
theorem Rows.tabDf_shade {r : Fin P.R} {n : ℕ} {a c : ℂ} {Γ : ℝ} (hk : P.kind r = .shade n a c Γ)
    (i : Fin P.per) :
    P.tabDf d (r, i) = if (i : ℕ) + 1 < n then P.φ r ((i : ℕ) + 1)
      else if (i : ℕ) + 1 = n then 0 else P.gapD r i := by
  simp only [Rows.tabDf, hk]

/-- `gapD r i = ρ • φ r (i+1)` (also at the row end, where `φ r (i+1) = 0`). -/
theorem Rows.gapD_eq (r i : ℕ) : P.gapD r i = (P.ρ : ℂ) • P.φ r (i + 1) := by
  unfold Rows.gapD
  split_ifs with h
  · rfl
  · rw [P.φ_eq_zero (fun h' => h h'.2), smul_zero]

/-- `D` on the standard basis vectors of a copy head. -/
theorem D_φ_copy (hP : P.Valid d) {r : ℕ} (hr : r < P.R) {sc : ℝ} (hk : P.kind r = .copy sc) {i : ℕ}
    (hi : i < d) : D b P (P.φ r i) = ι b P r (t (b.u ⟨i, hi⟩)) := by
  have hi' : i < P.per := by have := hP.per_ge; omega
  rw [P.φ_of_lt hr hi', D, tab_single, tabD_copy b P (r := ⟨r, hr⟩) hk ⟨i, hi'⟩, dite_eq_left hi]

theorem D_ι (hP : P.Valid d) {r : ℕ} (hr : r ∈ P.copies) (v : K) :
    D b P (ι b P r v) = ι b P r (t v) := by
  obtain ⟨hrR, sc, hk⟩ := P.mem_copies.1 hr
  have h1 : ∀ i : Fin d, D b P (P.φ r i) = ι b P r (t (b.u i)) := fun i =>
    D_φ_copy b P hP hrR hk i.2
  calc D b P (ι b P r v) = ∑ i : Fin d, ⟪b.u i, v⟫_ℂ • ι b P r (t (b.u i)) := by
        rw [ι_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h1]
    _ = ι b P r (t (∑ i : Fin d, ⟪b.u i, v⟫_ℂ • b.u i)) := by
        simp only [map_sum, map_smul]
    _ = ι b P r (t v) := by rw [b.u.sum_repr' v]

/-- On every copy row $`r`, $`p(D)\,\iota_r v = \iota_r\, p(t) v`. -/
@[blueprint]
theorem aeval_D_ι (hP : P.Valid d) {r : ℕ} (hr : r ∈ P.copies) (p : ℂ[X]) (v : K) :
    aeval (D b P) p (ι b P r v) = ι b P r (aeval t p v) :=
  aeval_intertwine (D b P) t (ι b P r) (fun w => D_ι b P hP hr w) p v

/-- Every value of the table of `Df` is a multiple `c • φ r (i+1)` with `0 ≤ c ≤ ρ`. -/
theorem Rows.tabDf_eq_smul (hρ : 1 ≤ P.ρ) (p : Fin P.R × Fin P.per) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ P.ρ ∧ P.tabDf d p = (c : ℂ) • P.φ p.1 ((p.2 : ℕ) + 1) := by
  obtain ⟨r, i⟩ := p
  have h0 : (0 : ℝ) ≤ P.ρ := by linarith
  cases hk : P.kind r with
  | copy sc =>
    rw [P.tabDf_copy hk]
    split_ifs with h
    · exact ⟨0, le_rfl, h0, by simp⟩
    · exact ⟨P.ρ, h0, le_rfl, P.gapD_eq _ _⟩
  | shade n a c Γ =>
    rw [P.tabDf_shade hk]
    split_ifs with h h'
    · exact ⟨1, zero_le_one, hρ, by simp⟩
    · exact ⟨0, le_rfl, h0, by simp⟩
    · exact ⟨P.ρ, h0, le_rfl, P.gapD_eq _ _⟩

theorem norm_Df_le (hP : P.Valid d) : ‖P.Df d‖ ≤ P.ρ := by
  have h0 : (0 : ℝ) ≤ P.ρ := by linarith [hP.ρ_ge]
  refine norm_tab_le_of_orth (P.tabDf d) P.ρ h0 (fun p => ?_) (fun p q hpq => ?_)
  · obtain ⟨c, hc0, hc, h⟩ := P.tabDf_eq_smul (d := d) hP.ρ_ge p
    rw [h, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0]
    calc c * ‖P.φ p.1 ((p.2 : ℕ) + 1)‖ ≤ c * 1 :=
          mul_le_mul_of_nonneg_left (P.norm_φ_le _ _) hc0
      _ ≤ P.ρ := by linarith
  · obtain ⟨c, -, -, h⟩ := P.tabDf_eq_smul (d := d) hP.ρ_ge p
    obtain ⟨c', -, -, h'⟩ := P.tabDf_eq_smul (d := d) hP.ρ_ge q
    rw [h, h', inner_smul_left, inner_smul_right, P.inner_φ_φ, ite_eq_right, mul_zero, mul_zero]
    rintro ⟨h1, h2, -⟩
    exact hpq (Prod.ext (Fin.ext h1) (Fin.ext (by omega)))

/-- The coordinates at the copy heads of a vector orthogonal to all copies vanish. -/
theorem coord_eq_zero_of_ιa {x : P.E} (hx : ∀ r ∈ P.copies, ιa b P r x = 0)
    {r : Fin P.R} {sc : ℝ} (hk : P.kind r = .copy sc) {i : Fin P.per} (hi : (i : ℕ) < d) :
    x (r, i) = 0 := by
  have hr : (r : ℕ) ∈ P.copies := P.mem_copies.2 ⟨r.2, sc, hk⟩
  have h1 : ⟪P.φ r i, x⟫_ℂ = x (r, i) := P.inner_φ_left r.2 i.2 x
  have h2 : P.φ r i = ι b P r (b.u ⟨i, hi⟩) := (ι_u b P r ⟨i, hi⟩).symm
  rw [← h1, h2, inner_ι_left, hx r hr, inner_zero_right]

/-- On the vectors orthogonal to all copies, `D` coincides with its flat part `Df`. -/
theorem D_eq_Df_of_ιa {x : P.E} (hx : ∀ r ∈ P.copies, ιa b P r x = 0) :
    D b P x = P.Df d x := by
  rw [D, Rows.Df, tab_apply, tab_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨r, i⟩ := p
  cases hk : P.kind r with
  | copy sc =>
    rw [tabD_copy b P hk, P.tabDf_copy hk]
    by_cases hi : (i : ℕ) < d
    · rw [coord_eq_zero_of_ιa b P hx hk hi, zero_smul, zero_smul]
    · rw [dite_eq_right hi, ite_eq_right hi]
  | shade n a c Γ =>
    rw [tabD_shade b P hk]

/-- The values of the table of `Df` are orthogonal to all copies. -/
theorem ιa_tabDf {r : ℕ} (hr : r ∈ P.copies) (p : Fin P.R × Fin P.per) :
    ιa b P r (P.tabDf d p) = 0 := by
  obtain ⟨hrR, sc, hk⟩ := P.mem_copies.1 hr
  obtain ⟨r', i⟩ := p
  cases hk' : P.kind r' with
  | copy sc' =>
    rw [P.tabDf_copy hk']
    split_ifs with hi
    · exact map_zero _
    · have hdi : d ≤ (i : ℕ) + 1 := by omega
      rw [P.gapD_eq, map_smul, ιa_φ_eq_zero b P (Or.inr hdi), smul_zero]
  | shade n a c Γ =>
    have hne : r ≠ (r' : ℕ) := by
      intro h
      rw [h, hk'] at hk
      cases hk
    rw [P.tabDf_shade hk']
    split_ifs with h1 h2
    · exact ιa_φ_eq_zero b P (Or.inl hne)
    · exact map_zero _
    · rw [P.gapD_eq, map_smul, ιa_φ_eq_zero b P (Or.inl hne), smul_zero]

/-- The range of `Df` is orthogonal to all copies. -/
theorem ιa_Df_eq_zero {r : ℕ} (hr : r ∈ P.copies) (x : P.E) : ιa b P r (P.Df d x) = 0 := by
  rw [Rows.Df, tab_apply, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul, ιa_tabDf b P hr, smul_zero]

/-- On the vectors orthogonal to all copies, `p(D) = p(Df)`, and `p(Df)` preserves this subspace. -/
theorem aeval_D_eq_aeval_Df (p : ℂ[X]) {x : P.E} (hx : ∀ r ∈ P.copies, ιa b P r x = 0) :
    aeval (D b P) p x = aeval (P.Df d) p x ∧
      ∀ r ∈ P.copies, ιa b P r (aeval (P.Df d) p x) = 0 := by
  let M : Submodule ℂ P.E :=
    { carrier := {y | ∀ r ∈ P.copies, ιa b P r y = 0}
      add_mem' := fun {y z} hy hz r hr => by rw [map_add, hy r hr, hz r hr, add_zero]
      zero_mem' := fun r _ => map_zero _
      smul_mem' := fun c y hy r hr => by rw [map_smul, hy r hr, smul_zero] }
  have hM : ∀ y ∈ M, D b P y = P.Df d y ∧ P.Df d y ∈ M := fun y hy =>
    ⟨D_eq_Df_of_ιa b P hy, fun r hr => ιa_Df_eq_zero b P hr y⟩
  exact aeval_eq_on (D b P) (P.Df d) M hM p x hx

/-- If $`\rho^d \le 2`, then on the orthogonal complement of the copies
$`\|p(D)\| \le 2\|p\|_1` for every polynomial $`p` of degree at most $`d`: there $`D` is a weighted
shift with weights in $`[1, \rho]`, so $`\|D^k\| \le \rho^k \le 2` for $`k \le d`. -/
@[blueprint]
theorem norm_aeval_Df_le (hP : P.Valid d) (hρ : P.ρ ^ d ≤ 2) (p : ℂ[X]) (hp : p.natDegree ≤ d) :
    ‖aeval (P.Df d) p‖ ≤ 2 * l1 p := by
  have hρ0 : (0 : ℝ) ≤ P.ρ := by linarith [hP.ρ_ge]
  have hpow : ∀ k, ‖P.Df d ^ k‖ ≤ P.ρ ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih (norm_Df_le P hP) (norm_nonneg _)
        (pow_nonneg hρ0 k))
  have h2 : ∀ k, k < d + 1 → ‖P.Df d ^ k‖ ≤ 2 := fun k hk =>
    (hpow k).trans ((pow_le_pow_right₀ hP.ρ_ge (by omega)).trans hρ)
  have := norm_aeval_le_of_pow_le (P.Df d) 2 (d + 1) h2 p (by omega)
  linarith

/-- If $`\rho^d \le 2`, then $`\|p(D)\| \le \max(\|p(t)\|, 2\|p\|_1)` for every polynomial $`p` of degree
at most $`d`. -/
@[blueprint]
theorem norm_aeval_D_le (hP : P.Valid d) (hρ : P.ρ ^ d ≤ 2) (p : ℂ[X]) (hp : p.natDegree ≤ d) :
    ‖aeval (D b P) p‖ ≤ max ‖aeval t p‖ (2 * l1 p) := by
  have hd : d ≤ P.per := by have := hP.per_ge; omega
  exact norm_le_of_blocks P.copies (fun j => ι b P j) (fun j => ιa b P j)
    (fun j _ x v => inner_ι_left b P j v x)
    (fun j hj v => ιa_ι b P (P.mem_copies.1 hj).1 hd v)
    (fun j _ k _ hjk v => ιa_ι_of_ne b P hjk v)
    (aeval (D b P) p) (aeval t p) (aeval (P.Df d) p) _
    (fun j hj v => aeval_D_ι b P hP hj p v)
    (fun x hx => aeval_D_eq_aeval_Df b P p hx)
    (le_max_left _ _) ((norm_aeval_Df_le P hP hρ p hp).trans (le_max_right _ _))

/-- If $`\rho^d \le 2`, then off the copies $`p(D)` is bounded by $`2\|p\|_1`:
$$`\Bigl\|p(D)x - \sum_{r\ \mathrm{copy}} \iota_r\, p(t)\, \iota_r^* x\Bigr\| \le 2\|p\|_1\|x\|.` -/
@[blueprint]
theorem norm_aeval_D_sub_le (hP : P.Valid d) (hρ : P.ρ ^ d ≤ 2) (p : ℂ[X]) (hp : p.natDegree ≤ d)
    (x : P.E) :
    ‖aeval (D b P) p x - ∑ r ∈ P.copies, ι b P r (aeval t p (ιa b P r x))‖ ≤ 2 * l1 p * ‖x‖ := by
  have hd : d ≤ P.per := by have := hP.per_ge; omega
  have h := norm_sub_blocks_le P.copies (fun j => ι b P j) (fun j => ιa b P j)
    (fun j _ x v => inner_ι_left b P j v x)
    (fun j hj v => ιa_ι b P (P.mem_copies.1 hj).1 hd v)
    (fun j _ k _ hjk v => ιa_ι_of_ne b P hjk v)
    (aeval (D b P) p) (aeval t p) (aeval (P.Df d) p)
    (fun j hj v => aeval_D_ι b P hP hj p v)
    (fun x hx => aeval_D_eq_aeval_Df b P p hx) x
  exact h.trans (mul_le_mul_of_nonneg_right (norm_aeval_Df_le P hP hρ p hp) (norm_nonneg _))

/-- The size $`\mathrm{err}_r` of the couplings of row $`r`, that is, of $`S - D` on the standard basis
vectors of row $`r`: the end of the row, of size $`\|h_{r+1,0}\| / (\varepsilon_r\rho^{\pi-1})`,
plus the end of the head, of size $`\sum_i |\tau(u_i)|\,\varepsilon_r\rho^d/\sigma` for a copy row
and $`\|\varepsilon_r\rho^n\varphi_{r,n} - a\,h_{r-1,n} - c\,h_{r-1,n+1}\|/\Gamma` for a shade row. -/
@[blueprint]
def rerr (r : ℕ) : ℝ :=
  ‖hh b P (r + 1) 0‖ / (P.ε r * P.ρ ^ (P.per - 1)) +
    match P.kind r with
    | .copy sc => (∑ i : Fin d, ‖b.top (b.u i)‖) * (P.ε r * P.ρ ^ d) / sc
    | .shade n a c Γ =>
        if n = 0 then 0
        else ‖P.gapv r n - a • hh b P (r - 1) n - c • hh b P (r - 1) (n + 1)‖ / Γ

/-- A sum of indicators of the single position `i + 1 = n` is at most the value. -/
theorem sum_fin_ite_succ_eq_le (m n : ℕ) (V : ℝ) (hV : 0 ≤ V) :
    ∑ i : Fin m, (if (i : ℕ) + 1 = n then V else 0) ≤ V := by
  by_cases h : 0 < n ∧ n - 1 < m
  · rw [Finset.sum_eq_single (⟨n - 1, h.2⟩ : Fin m)]
    · rw [ite_eq_left (show n - 1 + 1 = n by omega)]
    · intro i _ hi
      rw [ite_eq_right]
      intro h'
      apply hi
      apply Fin.ext
      show (i : ℕ) = n - 1
      omega
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [Finset.sum_eq_zero]
    · exact hV
    · intro i _
      rw [ite_eq_right]
      have := i.2
      omega

/-- A sum over `Fin m` of a function supported on the first `d ≤ m` positions. -/
theorem sum_fin_dite_lt_eq (m d : ℕ) (hd : d ≤ m) (F : Fin d → ℝ) :
    ∑ i : Fin m, (if h : (i : ℕ) < d then F ⟨i, h⟩ else 0) = ∑ j : Fin d, F j := by
  have h1 : ∑ i : Fin m, (if h : (i : ℕ) < d then F ⟨i, h⟩ else 0) =
      ∑ i ∈ Finset.range m, (if h : i < d then F ⟨i, h⟩ else 0) :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => if h : i < d then F ⟨i, h⟩ else 0) m
  have h2 : ∑ j : Fin d, F j = ∑ i ∈ Finset.range d, (if h : i < d then F ⟨i, h⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => if h : i < d then F ⟨i, h⟩ else 0) d]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dite_eq_left j.2]
  rw [h1, h2]
  symm
  refine Finset.sum_subset (Finset.range_mono hd) fun i _ hi => ?_
  rw [Finset.mem_range] at hi
  rw [dite_eq_right hi]

/-- At a gap position, `S − D` vanishes except at the row end. -/
theorem norm_gapS_sub_gapD_le (hP : P.Valid d) (r : ℕ) {i : ℕ} (hi : i < P.per) :
    ‖gapS b P r i - P.gapD r i‖ ≤
      if i + 1 = P.per then ‖hh b P (r + 1) 0‖ / (P.ε r * P.ρ ^ (P.per - 1)) else 0 := by
  unfold gapS Rows.gapD
  by_cases h : i + 1 < P.per
  · rw [ite_eq_left h, ite_eq_left h, sub_self, norm_zero, ite_eq_right (by omega)]
  · have hi' : i = P.per - 1 := by omega
    have hpos : 0 < P.ε r * P.ρ ^ i :=
      mul_pos (hP.ε_pos r) (pow_pos (lt_of_lt_of_le one_pos hP.ρ_ge) _)
    rw [ite_eq_right h, ite_eq_right h, sub_zero, ite_eq_left (by omega), norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hpos.le, inv_mul_eq_div, ← hi']

/-- The table of `S − D` on a copy row. -/
theorem tabS_sub_tabD_copy (r : Fin P.R) (i : Fin P.per) {sc : ℝ} (hk : P.kind r = .copy sc) :
    tabS b P (r, i) - tabD b P (r, i) =
      if h : (i : ℕ) < d then (b.top (b.u ⟨i, h⟩) / (sc : ℂ)) • P.gapv r d
      else gapS b P r i - P.gapD r i := by
  simp only [tabS, tabD, hk]
  split_ifs with h
  · rw [add_sub_cancel_left]
  · rfl

/-- The table of `S − D` on a shade row. -/
theorem tabS_sub_tabD_shade (r : Fin P.R) (i : Fin P.per) {n : ℕ} {a c : ℂ} {Γ : ℝ}
    (hk : P.kind r = .shade n a c Γ) :
    tabS b P (r, i) - tabD b P (r, i) =
      if (i : ℕ) + 1 < n then 0
      else if (i : ℕ) + 1 = n then
        (Γ : ℂ)⁻¹ • (P.gapv r n - a • hh b P (r - 1) n - c • hh b P (r - 1) (n + 1))
      else gapS b P r i - P.gapD r i := by
  simp only [tabS, tabD, Rows.tabDf, hk]
  split_ifs with h1 h2
  · rw [sub_self]
  · rw [sub_zero]
  · rfl

theorem rerr_rowend_nonneg (hP : P.Valid d) (r : ℕ) :
    0 ≤ ‖hh b P (r + 1) 0‖ / (P.ε r * P.ρ ^ (P.per - 1)) :=
  div_nonneg (norm_nonneg _)
    (mul_nonneg (hP.ε_pos r).le (pow_nonneg (le_trans zero_le_one hP.ρ_ge) _))

theorem norm_tabS_sub_tabD_copy_le (hP : P.Valid d) (r : Fin P.R) (i : Fin P.per) {sc : ℝ}
    (hk : P.kind r = .copy sc) :
    ‖tabS b P (r, i) - tabD b P (r, i)‖ ≤
      (if (i : ℕ) + 1 = P.per then ‖hh b P ((r : ℕ) + 1) 0‖ / (P.ε r * P.ρ ^ (P.per - 1)) else 0) +
        (if h : (i : ℕ) < d then ‖b.top (b.u ⟨i, h⟩)‖ * (P.ε r * P.ρ ^ d) / sc else 0) := by
  have hsc : 0 < sc := hP.copy_pos r sc hk
  have hε : 0 < P.ε r * P.ρ ^ d :=
    mul_pos (hP.ε_pos r) (pow_pos (lt_of_lt_of_le one_pos hP.ρ_ge) _)
  have hE : 0 ≤ (if (i : ℕ) + 1 = P.per then
      ‖hh b P ((r : ℕ) + 1) 0‖ / (P.ε r * P.ρ ^ (P.per - 1)) else 0) := by
    split_ifs
    · exact rerr_rowend_nonneg b P hP r
    · exact le_refl _
  rw [tabS_sub_tabD_copy b P r i hk]
  by_cases h : (i : ℕ) < d
  · rw [dite_eq_left h, dite_eq_left h, norm_smul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hsc.le]
    have hg : ‖P.gapv r d‖ ≤ P.ε r * P.ρ ^ d := by
      rw [Rows.gapv, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact mul_le_of_le_one_right hε.le (P.norm_φ_le r d)
    have h3 : ‖b.top (b.u ⟨i, h⟩)‖ / sc * ‖P.gapv r d‖ ≤
        ‖b.top (b.u ⟨i, h⟩)‖ * (P.ε r * P.ρ ^ d) / sc := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg (norm_nonneg _)) hsc.le
    linarith
  · rw [dite_eq_right h, dite_eq_right h, add_zero]
    exact norm_gapS_sub_gapD_le b P hP r i.2

theorem norm_tabS_sub_tabD_shade_le (hP : P.Valid d) (r : Fin P.R) (i : Fin P.per) {n : ℕ}
    {a c : ℂ} {Γ : ℝ} (hk : P.kind r = .shade n a c Γ) :
    ‖tabS b P (r, i) - tabD b P (r, i)‖ ≤
      (if (i : ℕ) + 1 = P.per then ‖hh b P ((r : ℕ) + 1) 0‖ / (P.ε r * P.ρ ^ (P.per - 1)) else 0) +
        (if (i : ℕ) + 1 = n then
          ‖P.gapv r n - a • hh b P ((r : ℕ) - 1) n - c • hh b P ((r : ℕ) - 1) (n + 1)‖ / Γ
        else 0) := by
  have hΓ : 0 < Γ := (hP.shade_ok r n a c Γ hk).2
  have hE : 0 ≤ (if (i : ℕ) + 1 = P.per then
      ‖hh b P ((r : ℕ) + 1) 0‖ / (P.ε r * P.ρ ^ (P.per - 1)) else 0) := by
    split_ifs
    · exact rerr_rowend_nonneg b P hP r
    · exact le_refl _
  rw [tabS_sub_tabD_shade b P r i hk]
  by_cases h1 : (i : ℕ) + 1 < n
  · rw [ite_eq_left h1, norm_zero, ite_eq_right (show ¬((i : ℕ) + 1 = n) by omega), add_zero]
    exact hE
  · rw [ite_eq_right h1]
    by_cases h2 : (i : ℕ) + 1 = n
    · rw [ite_eq_left h2, ite_eq_left h2, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hΓ.le, inv_mul_eq_div]
      linarith
    · rw [ite_eq_right h2, ite_eq_right h2, add_zero]
      exact norm_gapS_sub_gapD_le b P hP r i.2

/-- The row sums of the table of `S − D` are bounded by `rerr`. -/
theorem rowsum_tabS_sub_tabD_le (hP : P.Valid d) (r : Fin P.R) :
    ∑ i : Fin P.per, ‖tabS b P (r, i) - tabD b P (r, i)‖ ≤ rerr b P r := by
  have hE := sum_fin_ite_succ_eq_le P.per P.per _ (rerr_rowend_nonneg b P hP r)
  cases hk : P.kind r with
  | copy sc =>
    have hrerr : rerr b P r = ‖hh b P ((r : ℕ) + 1) 0‖ / (P.ε r * P.ρ ^ (P.per - 1)) +
        (∑ i : Fin d, ‖b.top (b.u i)‖) * (P.ε r * P.ρ ^ d) / sc := by
      simp only [rerr, hk]
    have hsum : ∑ j : Fin d, ‖b.top (b.u j)‖ * (P.ε r * P.ρ ^ d) / sc =
        (∑ j : Fin d, ‖b.top (b.u j)‖) * (P.ε r * P.ρ ^ d) / sc := by
      rw [Finset.sum_mul, Finset.sum_div]
    rw [hrerr]
    refine (Finset.sum_le_sum fun i _ => norm_tabS_sub_tabD_copy_le b P hP r i hk).trans ?_
    rw [Finset.sum_add_distrib,
      sum_fin_dite_lt_eq P.per d (by have := hP.per_ge; omega)
        (fun j => ‖b.top (b.u j)‖ * (P.ε r * P.ρ ^ d) / sc), hsum]
    linarith
  | shade n a c Γ =>
    have hΓ : 0 < Γ := (hP.shade_ok r n a c Γ hk).2
    have hrerr : rerr b P r = ‖hh b P ((r : ℕ) + 1) 0‖ / (P.ε r * P.ρ ^ (P.per - 1)) +
        (if n = 0 then 0
          else
            ‖P.gapv r n - a • hh b P ((r : ℕ) - 1) n - c • hh b P ((r : ℕ) - 1) (n + 1)‖ / Γ) := by
      simp only [rerr, hk]
    have hV : 0 ≤
        ‖P.gapv r n - a • hh b P ((r : ℕ) - 1) n - c • hh b P ((r : ℕ) - 1) (n + 1)‖ / Γ :=
      div_nonneg (norm_nonneg _) hΓ.le
    have h2 : ∑ i : Fin P.per, (if (i : ℕ) + 1 = n then
          ‖P.gapv r n - a • hh b P ((r : ℕ) - 1) n - c • hh b P ((r : ℕ) - 1) (n + 1)‖ / Γ
        else 0) ≤
        (if n = 0 then 0
          else
            ‖P.gapv r n - a • hh b P ((r : ℕ) - 1) n - c • hh b P ((r : ℕ) - 1) (n + 1)‖ / Γ) := by
      by_cases hn : n = 0
      · rw [ite_eq_left hn]
        exact le_of_eq (Finset.sum_eq_zero fun i _ => ite_eq_right (by omega))
      · rw [ite_eq_right hn]
        exact sum_fin_ite_succ_eq_le P.per n _ hV
    rw [hrerr]
    refine (Finset.sum_le_sum fun i _ => norm_tabS_sub_tabD_shade_le b P hP r i hk).trans ?_
    rw [Finset.sum_add_distrib]
    linarith

/-- $`\|S - D\| \le \sum_{r<R} \mathrm{err}_r`. -/
@[blueprint]
theorem norm_S_sub_D_le (hP : P.Valid d) :
    ‖S b P - D b P‖ ≤ ∑ r ∈ Finset.range P.R, rerr b P r := by
  have h1 : S b P - D b P = tab (fun p => tabS b P p - tabD b P p) := by
    refine ext_single _ _ fun p => ?_
    rw [_root_.sub_apply, S, D, tab_single, tab_single, tab_single]
  rw [h1]
  refine (norm_tab_le_sum _).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_range (fun r => rerr b P r)]
  exact Finset.sum_le_sum fun r _ => rowsum_tabS_sub_tabD_le b P hP r

/-- The hypotheses under which low-degree polynomials of $`S` are controlled: the row system is valid,
$`\rho^d \le 2`, $`B \ge 2` bounds all powers of $`t`, $`0 < \eta \le 1`, and
$$`\sum_{r<R} \mathrm{err}_r \le \frac{\eta}{2(d+1)B^2}.` -/
@[blueprint]
structure Small (B η : ℝ) : Prop where
  /-- the row system is valid -/
  valid : P.Valid d
  /-- $`\rho^d \le 2` -/
  ρ_pow : P.ρ ^ d ≤ 2
  /-- $`B \ge 2` -/
  B_ge : 2 ≤ B
  /-- $`\|t^k\| \le B` for all $`k` -/
  B_pow : ∀ k, ‖t ^ k‖ ≤ B
  /-- $`\eta > 0` -/
  η_pos : 0 < η
  /-- $`\eta \le 1` -/
  η_le : η ≤ 1
  /-- the total size of the couplings is at most $`\eta / (2(d+1)B^2)` -/
  rerr_le : ∑ r ∈ Finset.range P.R, rerr b P r ≤ η / (2 * (d + 1) * B ^ 2)

variable {b P}

theorem Small.norm_S_sub_D {B η : ℝ} (h : Small b P B η) : ‖S b P - D b P‖ ≤ η := by
  have hB := h.B_ge
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hB2 : (4 : ℝ) ≤ B ^ 2 := by nlinarith
  have hd1 : (1 : ℝ) ≤ d + 1 := by linarith
  have hc : (1 : ℝ) ≤ 2 * (d + 1) * B ^ 2 := by
    nlinarith [mul_le_mul hd1 hB2 (by norm_num) (by linarith)]
  exact (norm_S_sub_D_le b P h.valid).trans (h.rerr_le.trans (div_le_self h.η_pos.le hc))

/-- The powers `D^i`, `i ≤ d`, of the main part are bounded by `B`. -/
theorem Small.norm_D_pow_le {B η : ℝ} (h : Small b P B η) (i : ℕ) (hi : i < d + 1) :
    ‖D b P ^ i‖ ≤ B := by
  have h1 := norm_aeval_D_le b P h.valid h.ρ_pow (X ^ i) (by rw [natDegree_X_pow]; omega)
  simp only [map_pow, aeval_X, l1_X_pow, mul_one] at h1
  exact h1.trans (max_le (h.B_pow i) h.B_ge)

/-- `2 (d+1) B² ‖S − D‖ ≤ η`. -/
theorem Small.mul_norm_S_sub_D_le {B η : ℝ} (h : Small b P B η) :
    2 * ((d : ℝ) + 1) * B ^ 2 * ‖S b P - D b P‖ ≤ η := by
  have hB := h.B_ge
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hB0 : (0 : ℝ) < B := by linarith
  have hc : (0 : ℝ) < 2 * ((d : ℝ) + 1) * B ^ 2 := by positivity
  have hR : ‖S b P - D b P‖ ≤ η / (2 * ((d : ℝ) + 1) * B ^ 2) :=
    (norm_S_sub_D_le b P h.valid).trans h.rerr_le
  rw [le_div_iff₀ hc] at hR
  linarith

theorem Small.aeval_sub {B η : ℝ} (h : Small b P B η) (p : ℂ[X]) (hp : p.natDegree ≤ d) :
    ‖aeval (S b P) p - aeval (D b P) p‖ ≤ η * l1 p := by
  have hB := h.B_ge
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hB0 : (0 : ℝ) < B := by linarith
  have hR' := h.mul_norm_S_sub_D_le
  have hR1 : 2 * ((d + 1 : ℕ) : ℝ) * B * ‖S b P - D b P‖ ≤ 1 := by
    push_cast
    have hx : 0 ≤ 2 * ((d : ℝ) + 1) * B * ‖S b P - D b P‖ := by positivity
    have h2 : 2 * ((d : ℝ) + 1) * B * ‖S b P - D b P‖ ≤
        2 * ((d : ℝ) + 1) * B * ‖S b P - D b P‖ * B := le_mul_of_one_le_right hx (by linarith)
    have h3 : 2 * ((d : ℝ) + 1) * B * ‖S b P - D b P‖ * B =
        2 * ((d : ℝ) + 1) * B ^ 2 * ‖S b P - D b P‖ := by ring
    linarith [h.η_le]
  have key := norm_aeval_add_sub_le (D b P) (S b P - D b P) (d + 1) B (by linarith)
    (fun i hi => h.norm_D_pow_le i hi) hR1 p (by omega)
  rw [add_sub_cancel] at key
  push_cast at key
  exact key.trans (mul_le_mul_of_nonneg_right hR' (l1_nonneg p))

/-- $`\|S\| \le \max(\|t\|, 2) + \eta`. -/
@[blueprint]
theorem Small.norm_S {B η : ℝ} (h : Small b P B η) : ‖S b P‖ ≤ max ‖t‖ 2 + η := by
  have h1 := norm_aeval_D_le b P h.valid h.ρ_pow X (by rw [natDegree_X]; exact h.valid.d_pos)
  have hl : l1 (X : ℂ[X]) = 1 := by simpa using l1_X_pow 1
  rw [aeval_X, aeval_X, hl, mul_one] at h1
  have h2 := h.norm_S_sub_D
  calc ‖S b P‖ = ‖D b P + (S b P - D b P)‖ := by rw [add_sub_cancel]
    _ ≤ ‖D b P‖ + ‖S b P - D b P‖ := norm_add_le _ _
    _ ≤ max ‖t‖ 2 + η := add_le_add h1 h2

/-- For every polynomial $`p` of degree at most $`d`,
$`\|p(S)\| \le \max(\|p(t)\|, 2\|p\|_1) + \eta\|p\|_1`. This follows from
{name}`norm_aeval_D_le` and the perturbation lemma {name}`norm_aeval_add_sub_le` with $`n = d + 1`
and $`R = S - D`. -/
@[blueprint]
theorem Small.poly_le {B η : ℝ} (h : Small b P B η) (p : ℂ[X]) (hp : p.natDegree ≤ d) :
    ‖aeval (S b P) p‖ ≤ max ‖aeval t p‖ (2 * l1 p) + η * l1 p := by
  have h1 := norm_aeval_D_le b P h.valid h.ρ_pow p hp
  have h2 := h.aeval_sub p hp
  calc ‖aeval (S b P) p‖ = ‖aeval (D b P) p + (aeval (S b P) p - aeval (D b P) p)‖ := by
        rw [add_sub_cancel]
    _ ≤ ‖aeval (D b P) p‖ + ‖aeval (S b P) p - aeval (D b P) p‖ := norm_add_le _ _
    _ ≤ max ‖aeval t p‖ (2 * l1 p) + η * l1 p := add_le_add h1 h2

/-- For every polynomial $`p` of degree at most $`d`, every copy row $`r` and $`v \in K`,
$`\|p(S)\iota_r v - \iota_r\, p(t) v\| \le \eta\|p\|_1\|v\|`. -/
@[blueprint]
theorem Small.spill {B η : ℝ} (h : Small b P B η) (p : ℂ[X]) (hp : p.natDegree ≤ d) {r : ℕ}
    (hr : r ∈ P.copies) (v : K) :
    ‖aeval (S b P) p (ι b P r v) - ι b P r (aeval t p v)‖ ≤ η * l1 p * ‖v‖ := by
  rw [← aeval_D_ι b P h.valid hr p v, ← _root_.sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  exact mul_le_mul (h.aeval_sub p hp) (norm_ι_le b P r v) (norm_nonneg _)
    (mul_nonneg h.η_pos.le (l1_nonneg p))

/-- On every copy row $`r`, $`\|S\iota_r v - \iota_r(tv)\| \le \eta\|v\|`. -/
@[blueprint]
theorem Small.inter {B η : ℝ} (h : Small b P B η) {r : ℕ} (hr : r ∈ P.copies) (v : K) :
    ‖S b P (ι b P r v) - ι b P r (t v)‖ ≤ η * ‖v‖ := by
  rw [← D_ι b P h.valid hr v, ← _root_.sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  exact mul_le_mul h.norm_S_sub_D (norm_ι_le b P r v) (norm_nonneg _) h.η_pos.le

/-- For every polynomial $`p` of degree at most $`d` and $`x \in E`,
$$`\Bigl\|p(S)x - \sum_{r\ \mathrm{copy}} \iota_r\, p(t)\, \iota_r^* x\Bigr\| \le (2 + \eta)\|p\|_1\|x\|.` -/
@[blueprint]
theorem Small.off_copies {B η : ℝ} (h : Small b P B η) (p : ℂ[X]) (hp : p.natDegree ≤ d) (x : P.E) :
    ‖aeval (S b P) p x - ∑ r ∈ P.copies, ι b P r (aeval t p (ιa b P r x))‖ ≤ (2 + η) * l1 p * ‖x‖ := by
  have h1 := norm_aeval_D_sub_le b P h.valid h.ρ_pow p hp x
  have h2 : ‖(aeval (S b P) p - aeval (D b P) p) x‖ ≤ η * l1 p * ‖x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (h.aeval_sub p hp) (norm_nonneg _))
  have e : aeval (S b P) p x - ∑ r ∈ P.copies, ι b P r (aeval t p (ιa b P r x)) =
      (aeval (S b P) p - aeval (D b P) p) x +
        (aeval (D b P) p x - ∑ r ∈ P.copies, ι b P r (aeval t p (ιa b P r x))) := by
    rw [_root_.sub_apply]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h3 : (2 + η) * l1 p * ‖x‖ = η * l1 p * ‖x‖ + 2 * l1 p * ‖x‖ := by ring
  rw [h3]
  exact add_le_add h2 h1

end Sys

end Hyp
