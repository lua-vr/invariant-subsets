/-
Appendix A of `subset.tex`, proof of Theorem A.3(c), "The lower bound in (c)": the test vectors
`v_d = d^{-1/2}(1, z̄, …, z̄^{d-1})` in the heads of the rows of the grid of Proposition A.2, the
components of `S^c v_d` (row `m`) in the heads of the rows `m - j`, and the norm of an operator of the
form `(4 Y₀  Ξ)`.

* `sq_norm_ge_of_column` : `‖T‖² ≥ 16 + Σ_j |⟨f_j, T f_0⟩|²` if `T f_{j+1} = 4 f_j`;
* `norm_inner_affHead_Sc` : the component of `S^c v_d` in the direction of `v_d` in row `m - j` is
  `-(G_{m-j}/G_m) ⟨v_d, Q^{j+1} v_d⟩`;
* `norm_inner_circV_pow_sub_le` : `|⟨v_d, Q^j v_d⟩ - q(z)^j| ≤ j ϱ^j / √d`.
-/

import Subset.AppASharpU

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)
open Hyp (tab tab_apply tab_single eq_tab ext_single)

section abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem norm_sq_sum_orth (f : ℕ → E) (k : ℕ) (hn : ∀ i < k, ‖f i‖ = 1)
    (ho : ∀ i < k, ∀ j < k, i ≠ j → ⟪f i, f j⟫_ℂ = 0) (a : ℕ → ℂ) :
    ‖∑ j ∈ Finset.range k, a j • f j‖ ^ 2 = ∑ j ∈ Finset.range k, ‖a j‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      ← ih (fun i hi => hn i (by omega)) (fun i hi j hj => ho i (by omega) j (by omega))]
    have h0 : ⟪∑ j ∈ Finset.range k, a j • f j, a k • f k⟫_ℂ = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [inner_smul_left, inner_smul_right, ho j (by omega) k (by omega) (by omega), mul_zero,
        mul_zero]
    rw [@norm_add_sq ℂ, h0, norm_smul, hn k (by omega), mul_one]
    simp

/-- The norm of an operator of the form `(4 Y₀  Ξ)`: if `f_0, …, f_k` are orthonormal and
`T f_{j+1} = 4 f_j` for `j < k`, then `‖T‖² ≥ 16 + Σ_{j<k} |⟨f_j, T f_0⟩|²`. -/
theorem sq_norm_ge_of_column (T : E →L[ℂ] E) (f : ℕ → E) (k : ℕ) (hn : ∀ i ≤ k, ‖f i‖ = 1)
    (ho : ∀ i ≤ k, ∀ j ≤ k, i ≠ j → ⟪f i, f j⟫_ℂ = 0)
    (hT : ∀ j < k, T (f (j + 1)) = (4 : ℂ) • f j) (h4 : 4 ≤ ‖T‖) :
    16 + ∑ j ∈ Finset.range k, ‖⟪f j, T (f 0)⟫_ℂ‖ ^ 2 ≤ ‖T‖ ^ 2 := by
  set ξ : ℕ → ℂ := fun j => ⟪f j, T (f 0)⟫_ℂ with hξ
  set W : ℝ := ∑ j ∈ Finset.range k, ‖ξ j‖ ^ 2 with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => by positivity
  rcases hW0.eq_or_lt with hW1 | hWpos
  · rw [← hW1, add_zero]; nlinarith
  set w : E := ∑ j ∈ Finset.range k, ξ j • f j with hw
  set x1 : E := ∑ j ∈ Finset.range k, ξ j • f (j + 1) with hx1
  have hww : ‖w‖ ^ 2 = W :=
    norm_sq_sum_orth f k (fun i hi => hn i (by omega))
      (fun i hi j hj => ho i (by omega) j (by omega)) ξ
  have hxx : ‖x1‖ ^ 2 = W :=
    norm_sq_sum_orth (fun j => f (j + 1)) k (fun i hi => hn _ (by omega))
      (fun i hi j hj hij => ho _ (by omega) _ (by omega) (by omega)) ξ
  have hTx1 : T x1 = (4 : ℂ) • w := by
    rw [hx1, map_sum, hw, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_smul, hT j (Finset.mem_range.1 hj), smul_comm]
  have hwT : ⟪w, T (f 0)⟫_ℂ = (W : ℂ) := by
    rw [hw, sum_inner, hW, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, Complex.ofReal_pow]
    exact Complex.conj_mul' (ξ j)
  have hw_w : ⟪w, w⟫_ℂ = (W : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, ← hww]
    norm_cast
  have h0x : ⟪f 0, x1⟫_ℂ = 0 := by
    rw [hx1, inner_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [inner_smul_right, ho 0 (Nat.zero_le k) (j + 1) (by omega) (by omega), mul_zero]
  set x : E := (W : ℂ) • f 0 + (4 : ℂ) • x1 with hx
  have hxn : ‖x‖ ^ 2 = W ^ 2 + 16 * W := by
    have ha : ‖(W : ℂ) • f 0‖ = W := by
      rw [norm_smul, hn 0 (Nat.zero_le k), mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hWpos]
    have hb : ‖(4 : ℂ) • x1‖ ^ 2 = 16 * W := by
      rw [norm_smul, mul_pow, hxx]; norm_num
    have hab : ⟪(W : ℂ) • f 0, (4 : ℂ) • x1⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, h0x, mul_zero, mul_zero]
    rw [hx, @norm_add_sq ℂ, hab, ha, hb]
    simp
  have hin : ⟪w, T x⟫_ℂ = ((W ^ 2 + 16 * W : ℝ) : ℂ) := by
    rw [hx, map_add, map_smul, map_smul, hTx1, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, hwT, hw_w]
    push_cast
    ring
  have hpos : 0 < W ^ 2 + 16 * W := by positivity
  have hcs : W ^ 2 + 16 * W ≤ ‖w‖ * (‖T‖ * ‖x‖) := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) w (T x)
    rw [hin, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg _))
  have hsq : (W ^ 2 + 16 * W) * (W ^ 2 + 16 * W) ≤ W * ‖T‖ ^ 2 * (W ^ 2 + 16 * W) := by
    calc (W ^ 2 + 16 * W) * (W ^ 2 + 16 * W) = (W ^ 2 + 16 * W) ^ 2 := by ring
      _ ≤ (‖w‖ * (‖T‖ * ‖x‖)) ^ 2 := pow_le_pow_left₀ hpos.le hcs 2
      _ = W * ‖T‖ ^ 2 * (W ^ 2 + 16 * W) := by rw [mul_pow, mul_pow, hww, hxn]; ring
  have h1 : W * (W + 16) ≤ W * ‖T‖ ^ 2 := by
    have := le_of_mul_le_mul_right hsq hpos
    linarith
  have h2 := le_of_mul_le_mul_left h1 hWpos
  linarith

end abstract

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K
local notation "hh" => d + 1

variable {t : K →L[ℂ] K} {e : K} {α β : ℂ} {ϱ ρ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊" => affGrid t e α β ϱ ρ Γ m γ c

variable (K) in
/-- The coordinates of `v_d = d^{-1/2}(1, z̄, …, z̄^{d-1})`. -/
def circA (z : ℂ) (i : ℕ) : ℂ := ((Real.sqrt ((d : ℕ) : ℝ))⁻¹ : ℝ) * (conj z) ^ i

variable (K) in
/-- The vector `v_d`, in `ℂ^{d+1}` (last coordinate `0`). -/
def circV (z : ℂ) : EuclideanSpace ℂ (Fin hh) := ∑ i ∈ Finset.range d, circA K z i • stdv hh i

variable (t e α β ϱ ρ Γ m γ c) in
/-- The vector `v_d` in the head of row `s`. -/
def affHead (s : ℕ) (z : ℂ) : (𝔊).E := ∑ i ∈ Finset.range d, circA K z i • (𝔊).φ s i

local notation "𝔳" => affHead t e α β ϱ ρ Γ m γ c

theorem conj_circA_succ (z : ℂ) (i : ℕ) : conj (circA K z (i + 1)) = z * conj (circA K z i) := by
  simp only [circA, map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal, pow_succ]
  ring

theorem norm_circA {z : ℂ} (hz : ‖z‖ = 1) (i : ℕ) :
    ‖circA K z i‖ = (Real.sqrt ((d : ℕ) : ℝ))⁻¹ := by
  rw [circA, norm_mul, norm_pow, RCLike.norm_conj, hz, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem sum_circA {z : ℂ} (hz : ‖z‖ = 1) (hd : 0 < d) :
    ∑ i ∈ Finset.range d, circA K z i * conj (circA K z i) = 1 := by
  have h1 : ∀ i ∈ Finset.range d, circA K z i * conj (circA K z i) = (((d : ℕ) : ℝ)⁻¹ : ℝ) := by
    intro i _
    rw [mul_comm, Complex.conj_mul', norm_circA hz, ← Complex.ofReal_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hd.ne')]

theorem inner_circV_stdv (z : ℂ) (i : ℕ) :
    ⟪circV K z, stdv hh i⟫_ℂ = if i < d then conj (circA K z i) else 0 := by
  rw [circV, sum_inner]
  by_cases hi : i < d
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_stdv, ite_eq_left ⟨rfl, by omega⟩, mul_one]
    · intro j _ hji
      rw [inner_smul_left, inner_stdv, ite_eq_right (fun h => hji h.1), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 hi) h
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [inner_smul_left, inner_stdv, ite_eq_right (fun h : j = i ∧ j < hh => hi (h.1 ▸ Finset.mem_range.1 hj)), mul_zero]

theorem norm_circV {z : ℂ} (hz : ‖z‖ = 1) (hd : 0 < d) : ‖circV K z‖ = 1 := by
  have h1 : ⟪circV K z, circV K z⟫_ℂ = 1 := by
    conv_lhs => arg 3; rw [circV]
    rw [inner_sum, ← sum_circA (K := K) hz hd]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_smul_right, inner_circV_stdv, ite_eq_left (Finset.mem_range.1 hi)]
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖circV K z‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    push_cast
    exact h1
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h2, one_pow])

theorem inner_affHead_φ {r : ℕ} (hr : r ≤ m) (hdc : d ≤ c) (z : ℂ) (s i : ℕ) :
    ⟪𝔳 r z, (𝔊).φ s i⟫_ℂ = if r = s ∧ i < d then conj (circA K z i) else 0 := by
  rw [affHead, sum_inner]
  by_cases h : r = s ∧ i < d
  · obtain ⟨rfl, hi⟩ := h
    rw [ite_eq_left ⟨rfl, hi⟩, Finset.sum_eq_single i]
    · rw [inner_smul_left, (𝔊).inner_φ_φ,
        ite_eq_left ⟨rfl, rfl, Nat.lt_succ_of_le hr, lt_of_lt_of_le hi hdc⟩, mul_one]
    · intro j _ hji
      rw [inner_smul_left, (𝔊).inner_φ_φ, ite_eq_right (fun h => hji h.2.1), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 hi) h
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [inner_smul_left, (𝔊).inner_φ_φ,
      ite_eq_right (fun h' : r = s ∧ j = i ∧ r < (𝔊).rstar ∧ j < (𝔊).c =>
        h ⟨h'.1, h'.2.1 ▸ Finset.mem_range.1 hj⟩), mul_zero]

theorem inner_affHead_ne {r s : ℕ} (hr : r ≤ m) (hdc : d ≤ c) (z : ℂ) (hrs : r ≠ s) :
    ⟪𝔳 r z, 𝔳 s z⟫_ℂ = 0 := by
  conv_lhs => arg 3; rw [affHead]
  rw [inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_smul_right, inner_affHead_φ hr hdc, ite_eq_right (fun h => hrs h.1), mul_zero]

theorem norm_affHead {r : ℕ} (hr : r ≤ m) (hdc : d ≤ c) {z : ℂ} (hz : ‖z‖ = 1) (hd : 0 < d) :
    ‖𝔳 r z‖ = 1 := by
  have h1 : ⟪𝔳 r z, 𝔳 r z⟫_ℂ = 1 := by
    conv_lhs => arg 3; rw [affHead]
    rw [inner_sum, ← sum_circA (K := K) hz hd]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_smul_right, inner_affHead_φ hr hdc, ite_eq_left ⟨rfl, Finset.mem_range.1 hi⟩]
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖𝔳 r z‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    push_cast
    exact h1
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h2, one_pow])

/-- `S^c` is `ϑ` times the row shift on the heads of the rows `1 ≤ s < m`. -/
theorem affGrid_Sc_affHead (P : AffPar t e α β ϱ ρ Γ m γ c) {s : ℕ} (hs1 : 1 ≤ s) (hs : s < m)
    (z : ℂ) : ((𝔊).S ^ c) (𝔳 s z) = ((2 * ϱ : ℝ) : ℂ) • 𝔳 (s + 1) z := by
  unfold affHead
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, affGrid_Sc_head P hs1 hs (Finset.mem_range.1 hi), smul_comm]

/-- On the head of row `m`, `S^c = -G_m⁻¹ Υ_m Q` in the head coordinates. -/
theorem affGrid_Sc_affHead_last (P : AffPar t e α β ϱ ρ Γ m γ c) (z : ℂ) :
    ((𝔊).S ^ c) (𝔳 m z) =
      -((convG Γ (2 * ϱ) m : ℂ)⁻¹ • (𝔊).Υ hh m (affQ K α β (circV K z))) := by
  unfold affHead circV
  rw [map_sum, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [map_smul, map_smul, map_smul, affGrid_Sc_last P hi', affQ_stdv hi', map_add, map_smul,
    map_smul, (𝔊).Υ_stdv _ (by omega), (𝔊).Υ_stdv _ (by omega), smul_neg]
  congr 1
  exact smul_comm _ _ _

theorem inner_affHead_Δ {r : ℕ} (hr : r ≤ m) (hdc : d ≤ c) (z : ℂ) (s : ℕ)
    (y : EuclideanSpace ℂ (Fin hh)) :
    ⟪𝔳 r z, affΔ t e α β ϱ ρ Γ m γ c s y⟫_ℂ =
      if r = s then (convG Γ (2 * ϱ) s : ℂ) * ⟪circV K z, y⟫_ℂ else 0 := by
  have key : innerSL ℂ (𝔳 r z) ∘L affΔ t e α β ϱ ρ Γ m γ c s =
      (if r = s then (convG Γ (2 * ϱ) s : ℂ) else 0) • innerSL ℂ (circV K z) := by
    refine ext_single _ _ fun i => ?_
    show ⟪𝔳 r z, affΔ t e α β ϱ ρ Γ m γ c s _⟫_ℂ =
      (if r = s then (convG Γ (2 * ϱ) s : ℂ) else 0) * ⟪circV K z, _⟫_ℂ
    rw [affΔ, tab_single, ← stdv_of_lt i.2, inner_smul_right, inner_affHead_φ hr hdc,
      inner_circV_stdv]
    by_cases h1 : r = s <;> by_cases h2 : (i : ℕ) < d <;> simp [h1, h2]
  have h := DFunLike.congr_fun key y
  change ⟪𝔳 r z, affΔ t e α β ϱ ρ Γ m γ c s y⟫_ℂ =
    (if r = s then (convG Γ (2 * ϱ) s : ℂ) else 0) * ⟪circV K z, y⟫_ℂ at h
  rw [h]
  split_ifs <;> simp

theorem inner_affHead_Υ_lt {r s : ℕ} (hs : s ≤ m) (hr : s < r) (z : ℂ)
    (y : EuclideanSpace ℂ (Fin hh)) : ⟪𝔳 r z, (𝔊).Υ hh s y⟫_ℂ = 0 := by
  rw [affHead, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_smul_left, inner_eq_zero_symm.1 (inner_affΥ_φ hs hr i y), mul_zero]

/-- The component of `Υ_{r+j} y` in the head of row `r` (cf. (A.7) `eq:Us-rec`):
`⟨v_r, Υ_{r+j} y⟩ = G_r ⟨v, Q^j y⟩`. -/
theorem inner_affHead_Υ (hdc : d ≤ c) (z : ℂ) (r j : ℕ) (hr1 : 1 ≤ r) (hrj : r + j ≤ m)
    (y : EuclideanSpace ℂ (Fin hh)) :
    ⟪𝔳 r z, (𝔊).Υ hh (r + j) y⟫_ℂ =
      (convG Γ (2 * ϱ) r : ℂ) * ⟪circV K z, (affQ K α β ^ j) y⟫_ℂ := by
  induction j generalizing y with
  | zero =>
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_zero, affΥ_succ (by omega), _root_.add_apply, ContinuousLinearMap.comp_apply,
      inner_add_right, inner_affHead_Υ_lt (by omega) (Nat.lt_succ_self r'), zero_add,
      inner_affHead_Δ (by omega) hdc, ite_eq_left rfl, pow_zero]
    rfl
  | succ j ih =>
    rw [← add_assoc, affΥ_succ (by omega), _root_.add_apply, ContinuousLinearMap.comp_apply,
      inner_add_right, ih (by omega), inner_affHead_Δ (by omega) hdc, ite_eq_right (by omega), add_zero,
      pow_succ]
    rfl

/-- The component of `S^c v` (`v` in the head of row `m`) along `v` in the head of row `m - j`. -/
theorem norm_inner_affHead_Sc (P : AffPar t e α β ϱ ρ Γ m γ c) (z : ℂ) (j : ℕ) (hj : j + 1 ≤ m) :
    ‖⟪𝔳 (m - j) z, ((𝔊).S ^ c) (𝔳 m z)⟫_ℂ‖ =
      convG Γ (2 * ϱ) (m - j) / convG Γ (2 * ϱ) m *
        ‖⟪circV K z, (affQ K α β ^ (j + 1)) (circV K z)⟫_ℂ‖ := by
  have hdc : d ≤ c := by have := P.c_ge; omega
  have h := inner_affHead_Υ (t := t) (e := e) (α := α) (β := β) (ϱ := ϱ) (ρ := ρ) (Γ := Γ) (m := m) (γ := γ) hdc z
    (m - j) j (by omega) (by omega) (affQ K α β (circV K z))
  rw [Nat.sub_add_cancel (by omega : j ≤ m)] at h
  rw [affGrid_Sc_affHead_last P, inner_neg_right, norm_neg, inner_smul_right, h, norm_mul, norm_mul,
    norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (P.G_pos _).le,
    Real.norm_of_nonneg (P.G_pos _).le, div_eq_inv_mul, mul_assoc, pow_succ]
  rfl

/-- `v` is an approximate left eigenvector of `Q`:
`⟨v, Q y⟩ = q(z) ⟨v, y⟩ - β z conj(a_{d-1}) y_{d-1}`. -/
theorem inner_circV_affQ (hd : 0 < d) (z : ℂ) (y : EuclideanSpace ℂ (Fin hh)) :
    ⟪circV K z, affQ K α β y⟫_ℂ = (α + β * z) * ⟪circV K z, y⟫_ℂ
      - β * z * conj (circA K z (d - 1)) * ⟪stdv hh (d - 1), y⟫_ℂ := by
  have key : innerSL ℂ (circV K z) ∘L affQ K α β = (α + β * z) • innerSL ℂ (circV K z)
      - (β * z * conj (circA K z (d - 1))) • innerSL ℂ (stdv hh (d - 1)) := by
    refine ext_single _ _ fun i => ?_
    show ⟪circV K z, affQ K α β _⟫_ℂ = (α + β * z) * ⟪circV K z, _⟫_ℂ
      - (β * z * conj (circA K z (d - 1))) * ⟪stdv hh (d - 1), _⟫_ℂ
    rw [← stdv_of_lt i.2, inner_circV_stdv, inner_stdv]
    by_cases hi : (i : ℕ) < d
    · rw [affQ_stdv hi, inner_add_right, inner_smul_right, inner_smul_right, inner_circV_stdv,
        inner_circV_stdv, ite_eq_left hi]
      by_cases hi1 : (i : ℕ) + 1 < d
      · rw [ite_eq_left hi1, ite_eq_right (fun h => absurd h.1 (by omega)), conj_circA_succ]
        ring
      · have hid : d - 1 = (i : ℕ) := by omega
        rw [ite_eq_right hi1, ite_eq_left ⟨hid, by omega⟩, hid]
        ring
    · have hid : (i : ℕ) = d := by have := i.2; omega
      rw [ite_eq_right hi, hid, affQ_stdv_last, inner_zero_right, ite_eq_right (fun h => absurd h.1 (by omega))]
      ring
  have h := DFunLike.congr_fun key y
  exact h

/-- `|⟨v, Q^j v⟩ - q(z)^j| ≤ j ϱ^j / √d`. -/
theorem norm_inner_circV_pow_sub_le (hαβ : ‖α‖ + ‖β‖ ≤ ϱ) {z : ℂ} (hz : ‖z‖ = 1) (hd : 0 < d)
    (j : ℕ) :
    ‖⟪circV K z, (affQ K α β ^ j) (circV K z)⟫_ℂ - (α + β * z) ^ j‖ ≤
      (j : ℝ) * ϱ ^ j / Real.sqrt ((d : ℕ) : ℝ) := by
  have hϱ0 : 0 ≤ ϱ := le_trans (add_nonneg (norm_nonneg _) (norm_nonneg _)) hαβ
  have hβ : ‖β‖ ≤ ϱ := by have := norm_nonneg α; linarith
  have hq : ‖α + β * z‖ ≤ ϱ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hz, mul_one]
    exact hαβ
  have hsd : 0 < Real.sqrt ((d : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  induction j with
  | zero =>
    have h1 : ⟪circV K z, circV K z⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_circV hz hd]; norm_num
    rw [pow_zero, pow_zero]
    show ‖⟪circV K z, circV K z⟫_ℂ - 1‖ ≤ _
    rw [h1, sub_self, norm_zero]
    simp
  | succ j ih =>
    set y := (affQ K α β ^ j) (circV K z) with hy
    have hyn : ‖y‖ ≤ ϱ ^ j := by
      have h1 := (affQ K α β ^ j).le_opNorm (circV K z)
      rw [norm_circV hz hd, mul_one] at h1
      exact h1.trans ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _)
        (norm_affQ_le hαβ) _))
    have e1 : (affQ K α β ^ (j + 1)) (circV K z) = affQ K α β y := by
      rw [pow_succ']; rfl
    rw [e1, inner_circV_affQ hd]
    have e2 : (α + β * z) * ⟪circV K z, y⟫_ℂ
        - β * z * conj (circA K z (d - 1)) * ⟪stdv hh (d - 1), y⟫_ℂ - (α + β * z) ^ (j + 1) =
        (α + β * z) * (⟪circV K z, y⟫_ℂ - (α + β * z) ^ j)
          - β * z * conj (circA K z (d - 1)) * ⟪stdv hh (d - 1), y⟫_ℂ := by ring
    rw [e2]
    refine (norm_sub_le _ _).trans ?_
    have h3 : ‖⟪stdv hh (d - 1), y⟫_ℂ‖ ≤ ϱ ^ j := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_stdv (by omega), one_mul]
      exact hyn
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hz, mul_one, RCLike.norm_conj, norm_circA hz]
    have h4 : ‖α + β * z‖ * ‖⟪circV K z, y⟫_ℂ - (α + β * z) ^ j‖ ≤
        ϱ * ((j : ℝ) * ϱ ^ j / Real.sqrt ((d : ℕ) : ℝ)) :=
      mul_le_mul hq ih (norm_nonneg _) hϱ0
    have h5 : ‖β‖ * (Real.sqrt ((d : ℕ) : ℝ))⁻¹ * ‖⟪stdv hh (d - 1), y⟫_ℂ‖ ≤
        ϱ * (Real.sqrt ((d : ℕ) : ℝ))⁻¹ * ϱ ^ j :=
      mul_le_mul (mul_le_mul_of_nonneg_right hβ (inv_nonneg.2 hsd.le)) h3 (norm_nonneg _)
        (mul_nonneg hϱ0 (inv_nonneg.2 hsd.le))
    refine (add_le_add h4 h5).trans (le_of_eq ?_)
    push_cast
    field_simp
    ring

end Subset
