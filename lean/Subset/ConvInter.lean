/-
§4 of `subset.tex`: Lemma 4.3 (`lem:intermediate`, intermediate powers for the identity target), part 1:
the identities (4.8) `eq:window-forward` and (4.9) `eq:window-adjoint` for the tapered grid with `q = 1`
and `d ≤ j ≤ c - d`.
-/

import Subset.ConvProp

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

set_option linter.unusedSectionVars false

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)
open Hyp (tab tab_apply tab_single eq_tab ext_single)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

theorem psum_one {E : Type*} [AddCommGroup E] [Module ℂ E] (l : ℕ) (f : ℕ → E) :
    psum l (1 : ℂ[X]) f = f 0 := by
  rw [psum, Finset.sum_eq_single 0]
  · rw [coeff_one, ite_eq_left rfl, one_smul]
  · intro j _ hj
    rw [coeff_one, ite_eq_right hj, zero_smul]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos l)) h

/-- `π_s = w_1 ⋯ w_s`. -/
def convπ (m s : ℕ) : ℝ := ∏ k ∈ Finset.range s, convW m (k + 1)

theorem convπ_zero (m : ℕ) : convπ m 0 = 1 := Finset.prod_range_zero _

theorem convπ_succ (m s : ℕ) : convπ m (s + 1) = convπ m s * convW m (s + 1) :=
  Finset.prod_range_succ _ _

theorem convπ_one {m : ℕ} (hm : 2 ≤ m) : convπ m 1 = 1 := by
  rw [convπ_succ, convπ_zero, one_mul, convW_one hm]

theorem convπ_last {m : ℕ} (hm : 1 ≤ m) : convπ m (m + 1) = 0 := by
  refine Finset.prod_eq_zero (i := m - 1) (Finset.mem_range.2 (by omega)) ?_
  rw [Nat.sub_add_cancel hm, convW_self]

/-- `π_s ∈ [0, 1]` for `s ≤ m`. -/
theorem convπ_nonneg {m s : ℕ} (hm : 2 ≤ m) (hs : s ≤ m) : 0 ≤ convπ m s :=
  Finset.prod_nonneg fun k hk => convW_nonneg hm (by have := Finset.mem_range.1 hk; omega)

theorem convπ_le_one {m s : ℕ} (hm : 2 ≤ m) (hs : s ≤ m) : convπ m s ≤ 1 :=
  Finset.prod_le_one₀ (fun k hk => convW_nonneg hm (by have := Finset.mem_range.1 hk; omega))
    fun k _ => convW_le_one hm (Nat.succ_pos k)

namespace Grid

variable {t : K →L[ℂ] K} {e : K} (G : Grid t e)

/-- `S^k h_{r,i} = h_{r+1,i+k-c}` if `c ≤ i + k < 2c`. -/
theorem S_pow_h_wrap (hG : G.Valid) (r : ℕ) {i k : ℕ} (hi : i < G.c) (hik : G.c ≤ i + k)
    (hk : i + k < 2 * G.c) : (G.S ^ k) (G.h r i) = G.h (r + 1) (i + k - G.c) := by
  rw [← G.ch_mul_add r hi, G.S_pow_ch hG, ← G.ch_mul_add (r + 1) (by omega : i + k - G.c < G.c)]
  congr 1
  rw [add_mul, one_mul]
  omega

end Grid

variable {t : K →L[ℂ] K} {e : K} {ϑ τ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊₁" => convGrid t e (1 : ℂ[X]) ϑ τ Γ m γ c

/-- For `q = 1`, (4.1) reads `h_{s,i} = w_s h_{s-1,i} + G_s φ_{s,i}`. -/
theorem convGrid_one_h_succ {s : ℕ} (hs : s + 1 ≤ m) {i : ℕ} (hi : i < d) :
    (𝔊₁).h (s + 1) i = (convW m (s + 1) : ℂ) • (𝔊₁).h s i
      + (convG Γ ϑ (s + 1) : ℂ) • (𝔊₁).φ (s + 1) i := by
  rw [convGrid_h_succ hs hi, psum_one, add_zero]

/-- `J^* h_{s,i} = π_s t^i e` for `i < d` (also for `s = m + 1`, where both sides vanish). -/
theorem Ja_convGrid_one_h (P : ConvPar t e (1 : ℂ[X]) ϑ τ Γ m γ c) {s : ℕ} (hs : s ≤ m + 1) {i : ℕ}
    (hi : i < d) : (𝔊₁).Ja 0 ((𝔊₁).h s i) = (convπ m s : ℂ) • (t ^ i) e := by
  have hc := P.lt_c
  have hm := P.two_le_m
  induction s with
  | zero =>
    rw [convGrid_h_zero hi, (𝔊₁).Ja_J (Nat.succ_pos m) (show d ≤ c by omega), convπ_zero,
      Complex.ofReal_one, one_smul]
  | succ s ih =>
    by_cases hsm : s + 1 ≤ m
    · rw [convGrid_one_h_succ hsm hi, map_add, map_smul, map_smul, ih (by omega),
        (𝔊₁).Ja_φ_eq_zero (Or.inl (Nat.succ_ne_zero s).symm), smul_zero, add_zero, smul_smul,
        convπ_succ, Complex.ofReal_mul, mul_comm]
    · have hsm' : s = m := by omega
      rw [(𝔊₁).h_of_le (show m + 1 ≤ s + 1 by omega), map_zero, hsm', convπ_last (by omega),
        Complex.ofReal_zero, zero_smul]

/-- `J^*` vanishes on the chain vectors in the gaps. -/
theorem Ja_convGrid_h_gap {q : ℂ[X]} (s : ℕ) {i : ℕ} (hi : d ≤ i) :
    (convGrid t e q ϑ τ Γ m γ c).Ja 0 ((convGrid t e q ϑ τ Γ m γ c).h s i) = 0 := by
  by_cases hs : s ≤ m
  · rw [convGrid_h_gap hs hi, map_smul, Grid.Ja_φ_eq_zero _ (Or.inr hi), smul_zero]
  · rw [Grid.h_of_le _ (show m + 1 ≤ s by omega), map_zero]

/-- **Eq. (4.8)** (`eq:window-forward`): for `q = 1` and `d ≤ j ≤ c - d`,
`S^j J v = γ ρ^j Σ_{i<d} ρ^i ℓ_i(v) φ_{0,j+i}`. -/
theorem window_forward (P : ConvPar t e (1 : ℂ[X]) ϑ τ Γ m γ c) {j : ℕ} (hj : d ≤ j)
    (hjc : j ≤ c - d) (v : K) :
    ((𝔊₁).S ^ j) ((𝔊₁).J 0 v) = ((γ * rho τ d ^ j : ℝ) : ℂ) •
      ∑ i : Fin d, (((rho τ d ^ (i : ℕ) : ℝ) : ℂ) * coord t e i v) • (𝔊₁).φ 0 (j + i) := by
  have hc := P.lt_c
  rw [(𝔊₁).J_eq_sum_h P.valid (Nat.succ_pos m) convGrid_head_zero, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.2
  have h1 : ((𝔊₁).S ^ j) ((𝔊₁).h 0 i) = (𝔊₁).h 0 (i + j) :=
    (𝔊₁).S_pow_h P.valid 0 (show (i : ℕ) + j < c by omega)
  rw [map_smul, h1, convGrid_h_gap (Nat.zero_le m) (show d ≤ (i : ℕ) + j by omega), smul_smul,
    smul_smul, add_comm (i : ℕ) j]
  congr 1
  push_cast
  ring

variable (t e ϑ τ Γ m γ c) in
/-- The operator on the right-hand side of (4.9), with the sum over `s < n`
(for `n = m + 1` the last term vanishes, as `π_{m+1} = 0`). -/
def windowR (j n : ℕ) : (𝔊₁).E →L[ℂ] K :=
  ∑ s ∈ Finset.range n, ∑ i : Fin d,
    ((convπ m (s + 1) / (γ * rho τ d ^ (c - j + i)) : ℝ) : ℂ) •
      (innerSL ℂ ((𝔊₁).φ s (c - j + i))).smulRight ((t ^ (i : ℕ)) e)

theorem windowR_apply (j n : ℕ) (x : (𝔊₁).E) :
    windowR t e ϑ τ Γ m γ c j n x = ∑ s ∈ Finset.range n, ∑ i : Fin d,
      ((convπ m (s + 1) / (γ * rho τ d ^ (c - j + i)) : ℝ) : ℂ) •
        (⟪(𝔊₁).φ s (c - j + i), x⟫_ℂ • (t ^ (i : ℕ)) e) := by
  simp only [windowR, _root_.sum_apply, _root_.smul_apply]
  rfl

theorem windowR_succ (P : ConvPar t e (1 : ℂ[X]) ϑ τ Γ m γ c) (j : ℕ) :
    windowR t e ϑ τ Γ m γ c j (m + 1) = windowR t e ϑ τ Γ m γ c j m := by
  have hm := P.two_le_m
  rw [windowR, Finset.sum_range_succ, ← windowR, add_eq_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [convπ_last (by omega), zero_div, Complex.ofReal_zero, zero_smul]

/-- The value of the right-hand side of (4.9) at a coordinate. -/
theorem windowR_φ (P : ConvPar t e (1 : ℂ[X]) ϑ τ Γ m γ c) {j : ℕ} (hj : d ≤ j) (hjc : j ≤ c - d)
    {r i' : ℕ} (hr : r ≤ m) (hi' : i' < c) :
    windowR t e ϑ τ Γ m γ c j (m + 1) ((𝔊₁).φ r i') =
      if c ≤ i' + j ∧ i' + j - c < d then
        ((convπ m (r + 1) / (γ * rho τ d ^ i') : ℝ) : ℂ) • (t ^ (i' + j - c)) e
      else 0 := by
  have hc := P.lt_c
  rw [windowR_apply]
  by_cases hcase : c ≤ i' + j ∧ i' + j - c < d
  · rw [ite_eq_left hcase, Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single (⟨i' + j - c, hcase.2⟩ : Fin d)]
      · have e1 : c - j + (i' + j - c) = i' := by omega
        show ((convπ m (r + 1) / (γ * rho τ d ^ (c - j + (i' + j - c))) : ℝ) : ℂ) •
          (⟪(𝔊₁).φ r (c - j + (i' + j - c)), (𝔊₁).φ r i'⟫_ℂ • (t ^ (i' + j - c)) e) = _
        rw [e1, (𝔊₁).inner_φ_φ, ite_eq_left ⟨rfl, rfl, Nat.lt_succ_of_le hr, hi'⟩, one_smul]
      · intro b _ hb
        rw [(𝔊₁).inner_φ_φ, ite_eq_right, zero_smul, smul_zero]
        rintro ⟨-, h2, -⟩
        exact hb (Fin.ext (show (b : ℕ) = i' + j - c by omega))
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro s _ hs
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [(𝔊₁).inner_φ_φ, ite_eq_right (fun h => hs h.1), zero_smul, smul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hr)) h
  · rw [ite_eq_right hcase]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => ?_
    rw [(𝔊₁).inner_φ_φ, ite_eq_right, zero_smul, smul_zero]
    rintro ⟨-, h2, -⟩
    have := i.2
    exact hcase ⟨by omega, by omega⟩

/-- The value of `J^* S^j` at a coordinate. -/
theorem Ja_Sj_φ (P : ConvPar t e (1 : ℂ[X]) ϑ τ Γ m γ c) {j : ℕ} (hj : d ≤ j) (hjc : j ≤ c - d)
    {r i' : ℕ} (hr : r ≤ m) (hi' : i' < c) :
    (𝔊₁).Ja 0 (((𝔊₁).S ^ j) ((𝔊₁).φ r i')) =
      if c ≤ i' + j ∧ i' + j - c < d then
        ((convπ m (r + 1) / (γ * rho τ d ^ i') : ℝ) : ℂ) • (t ^ (i' + j - c)) e
      else 0 := by
  have hc := P.lt_c
  have hG := P.valid
  have hrr : r < (𝔊₁).rstar := Nat.lt_succ_of_le hr
  by_cases hid : d ≤ i'
  · -- gap
    have h1 : (𝔊₁).φ r i' = ((γ * rho τ d ^ i' : ℝ) : ℂ)⁻¹ • (𝔊₁).h r i' :=
      (𝔊₁).φ_eq_gap hG hrr (by rw [convGrid_n]; exact hid)
    rw [h1, map_smul, map_smul]
    by_cases hw : c ≤ i' + j
    · have h2 : ((𝔊₁).S ^ j) ((𝔊₁).h r i') = (𝔊₁).h (r + 1) (i' + j - c) :=
        (𝔊₁).S_pow_h_wrap hG r hi' hw (show i' + j < 2 * c by omega)
      rw [h2]
      by_cases hk : i' + j - c < d
      · rw [ite_eq_left ⟨hw, hk⟩, Ja_convGrid_one_h P (by omega) hk, smul_smul]
        congr 1
        push_cast
        rw [div_eq_inv_mul]
      · rw [ite_eq_right (fun h => hk h.2), Ja_convGrid_h_gap _ (not_lt.1 hk), smul_zero]
    · have h2 : ((𝔊₁).S ^ j) ((𝔊₁).h r i') = (𝔊₁).h r (i' + j) :=
        (𝔊₁).S_pow_h hG r (show i' + j < c by omega)
      rw [h2, ite_eq_right (fun h => hw h.1), Ja_convGrid_h_gap _ (by omega), smul_zero]
  · -- heads
    rw [ite_eq_right (fun h => by omega)]
    have hi : i' < d := not_le.1 hid
    have hS : ∀ s, ((𝔊₁).S ^ j) ((𝔊₁).h s i') = (𝔊₁).h s (i' + j) := fun s =>
      (𝔊₁).S_pow_h hG s (show i' + j < c by omega)
    cases r with
    | zero =>
      have h1 := (𝔊₁).J_u 0 ⟨i', hi⟩
      rw [← h1, (𝔊₁).J_eq_sum_h hG (Nat.succ_pos m) convGrid_head_zero, map_sum, map_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hl := l.2
      have h2 : ((𝔊₁).S ^ j) ((𝔊₁).h 0 l) = (𝔊₁).h 0 (l + j) :=
        (𝔊₁).S_pow_h hG 0 (show (l : ℕ) + j < c by omega)
      rw [map_smul, map_smul, h2, Ja_convGrid_h_gap _ (by omega), smul_zero]
    | succ s =>
      have h1 : (𝔊₁).φ (s + 1) i' = (convG Γ ϑ (s + 1) : ℂ)⁻¹ • ((𝔊₁).h (s + 1) i' -
          psum (convL 1) (C (convW m (s + 1) : ℂ) * 1) (fun k => (𝔊₁).h s (i' + k))) :=
        (𝔊₁).φ_eq_recur hG hrr (convGrid_head_succ s) hi
      have hg : ∀ s, (𝔊₁).Ja 0 ((𝔊₁).h s (i' + j)) = 0 := fun s =>
        Ja_convGrid_h_gap s (by omega)
      rw [h1, psum_C_mul, psum_one, add_zero]
      simp only [map_smul, map_sub, hS, hg, smul_zero, sub_zero]

/-- **Eq. (4.9)** (`eq:window-adjoint`): for `q = 1` and `d ≤ j ≤ c - d`,
`J^* S^j = Σ_{s=0}^{m-1} Σ_{i<d} (π_{s+1}/(γ ρ^{c-j+i})) ⟨·, φ_{s,c-j+i}⟩ t^i e`. -/
theorem window_adjoint (P : ConvPar t e (1 : ℂ[X]) ϑ τ Γ m γ c) {j : ℕ} (hj : d ≤ j)
    (hjc : j ≤ c - d) :
    adjoint ((𝔊₁).J 0) ∘L ((𝔊₁).S ^ j) =
      ∑ s ∈ Finset.range m, ∑ i : Fin d,
        ((convπ m (s + 1) / (γ * rho τ d ^ (c - j + i)) : ℝ) : ℂ) •
          (innerSL ℂ ((𝔊₁).φ s (c - j + i))).smulRight ((t ^ (i : ℕ)) e) := by
  have h : adjoint ((𝔊₁).J 0) ∘L ((𝔊₁).S ^ j) = windowR t e ϑ τ Γ m γ c j m := by
    rw [← windowR_succ P, (𝔊₁).adjoint_J 0]
    refine ext_single _ _ fun p => ?_
    have hφ : EuclideanSpace.single p (1 : ℂ) = (𝔊₁).φ p.1 p.2 := ((𝔊₁).φ_of_lt p.1.2 p.2.2).symm
    rw [hφ, ContinuousLinearMap.comp_apply,
      Ja_Sj_φ P hj hjc (Nat.lt_succ_iff.1 p.1.2) p.2.2,
      windowR_φ P hj hjc (Nat.lt_succ_iff.1 p.1.2) p.2.2]
  exact h

/-- The adjoint form of (4.9):
`(S^*)^j J v = Σ_{s<m} Σ_{i<d} (π_{s+1}/(γ ρ^{c-j+i})) ⟨v, t^i e⟩ φ_{s,c-j+i}`
(the paper's `⟨v, t^i e⟩`, linear in `v`, is `⟪t^i e, v⟫_ℂ`). -/
theorem window_adjoint_apply (P : ConvPar t e (1 : ℂ[X]) ϑ τ Γ m γ c) {j : ℕ} (hj : d ≤ j)
    (hjc : j ≤ c - d) (v : K) :
    (adjoint (𝔊₁).S ^ j) ((𝔊₁).J 0 v) = ∑ s ∈ Finset.range m, ∑ i : Fin d,
      (((convπ m (s + 1) / (γ * rho τ d ^ (c - j + i)) : ℝ) : ℂ) * ⟪(t ^ (i : ℕ)) e, v⟫_ℂ) •
        (𝔊₁).φ s (c - j + i) := by
  have h1 : adjoint ((𝔊₁).S ^ j) = adjoint (𝔊₁).S ^ j := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
  have h2 := window_adjoint P hj hjc
  rw [(𝔊₁).adjoint_J 0] at h2
  have h3 : ∀ x, (𝔊₁).Ja 0 (((𝔊₁).S ^ j) x) = windowR t e ϑ τ Γ m γ c j m x := fun x =>
    DFunLike.congr_fun h2 x
  refine ext_inner_right ℂ fun x => ?_
  rw [← h1, ContinuousLinearMap.adjoint_inner_left, (𝔊₁).inner_J_left, h3, windowR_apply, inner_sum,
    sum_inner]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, inner_smul_right, inner_smul_left, map_mul, Complex.conj_ofReal,
    inner_conj_symm]
  ring

end Subset
