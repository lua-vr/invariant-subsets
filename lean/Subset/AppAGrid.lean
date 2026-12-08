/-
Appendix A of `subset.tex`, Proposition A.2 (`prop:reis-cstep`, affine conversion): the grid of the
proof ("affine rows without taper").

`affGrid t e α β ϱ ρ Γ m γ c` is the grid of §2.b with `m + 1` rows of length `c`, `l = 1`, growth factor
`ρ`; row `0` has a copy head with scale `1`; the rows `s = 1, …, m` have recursion heads of length `d`
with the polynomial `α + β z` and the head scales `G_s = Γ ϑ^{s-1}`, `ϑ = 2ϱ`; all gap scales are `γ`.
(In the first part of Proposition A.2, `ρ = (1 + τ)^{1/d}`; in the "standard parameters", `ϱ = 2` and
`1 < ρ ≤ 2^{1/d}`.)

This file: the grid, the chain formulas, part (a) of the proposition (`affGrid_shifts`), and the row
shift `S^c` on the coordinates.
-/

import Subset.ConvBoundary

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

/-- The grid of the proof of Proposition A.2 (`prop:reis-cstep`); `ϑ = 2ϱ`, `G_s = Γ ϑ^{s-1}`. -/
def affGrid (t : K →L[ℂ] K) (e : K) (α β : ℂ) (ϱ ρ Γ : ℝ) (m : ℕ) (γ : ℝ) (c : ℕ) : Grid t e where
  rstar := m + 1
  l := 1
  c := c
  ρ := ρ
  head := fun s => match s with
    | 0 => .copy 1
    | s + 1 => .recur d (C α + C β * X) (convG Γ (2 * ϱ) (s + 1))
  γ := fun _ => γ
  u := fun _ => stdOrthonormalBasis ℂ K

/-- The standing assumptions on the parameters of the affine grid: `(K, t, e)` is a block,
`|α| + |β| ≤ ϱ`, `1 ≤ ϱ`, `1 < ρ`, `0 < Γ`, `m ≥ 1`, `γ > 0`, `c ≥ d + 2`. -/
structure AffPar (t : K →L[ℂ] K) (e : K) (α β : ℂ) (ϱ ρ Γ : ℝ) (m : ℕ) (γ : ℝ) (c : ℕ) : Prop where
  block : IsBlock t e
  αβ_le : ‖α‖ + ‖β‖ ≤ ϱ
  one_le_ϱ : 1 ≤ ϱ
  one_lt_ρ : 1 < ρ
  Γ_pos : 0 < Γ
  one_le_m : 1 ≤ m
  γ_pos : 0 < γ
  c_ge : d + 2 ≤ c

theorem psum_one_affine {E : Type*} [AddCommGroup E] [Module ℂ E] (α β : ℂ) (f : ℕ → E) :
    psum 1 (C α + C β * X) f = α • f 0 + β • f 1 := by
  simp [psum, Finset.sum_range_succ, coeff_C, coeff_X]

section

variable {t : K →L[ℂ] K} {e : K} {α β : ℂ} {ϱ ρ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊" => affGrid t e α β ϱ ρ Γ m γ c

theorem affGrid_head_zero : (𝔊).head 0 = .copy 1 := rfl

theorem affGrid_head_succ (s : ℕ) :
    (𝔊).head (s + 1) = .recur d (C α + C β * X) (convG Γ (2 * ϱ) (s + 1)) := rfl

theorem affGrid_n (r : ℕ) : (𝔊).n r = d := by
  cases r with
  | zero => exact (𝔊).n_copy affGrid_head_zero
  | succ s => exact (𝔊).n_recur (affGrid_head_succ s)

namespace AffPar

variable (P : AffPar t e α β ϱ ρ Γ m γ c)
include P

theorem d_pos : 0 < d := P.block.finrank_pos

theorem ϱ_pos : 0 < ϱ := lt_of_lt_of_le zero_lt_one P.one_le_ϱ

theorem ϑ_pos : 0 < 2 * ϱ := by have := P.ϱ_pos; linarith

theorem one_lt_ϑ : 1 < 2 * ϱ := by have := P.one_le_ϱ; linarith

theorem ρ_pos : 0 < ρ := lt_trans zero_lt_one P.one_lt_ρ

theorem G_pos (s : ℕ) : 0 < convG Γ (2 * ϱ) s := convG_pos P.Γ_pos P.ϑ_pos s

theorem norm_α_le : ‖α‖ ≤ ϱ := by have := P.αβ_le; have := norm_nonneg β; linarith

theorem norm_β_le : ‖β‖ ≤ ϱ := by have := P.αβ_le; have := norm_nonneg α; linarith

theorem valid : (𝔊).Valid where
  block := P.block
  rstar_pos := Nat.succ_pos m
  l_pos := le_rfl
  c_ge := P.c_ge
  one_lt_ρ := P.one_lt_ρ
  row0 := ⟨1, rfl⟩
  copy_pos := fun r s hk => by
    cases r with
    | zero => rw [affGrid_head_zero] at hk; cases hk; exact one_pos
    | succ r => rw [affGrid_head_succ] at hk; cases hk
  recur_ok := fun r n a Γ' hk => by
    cases r with
    | zero => rw [affGrid_head_zero] at hk; cases hk
    | succ r =>
      rw [affGrid_head_succ] at hk
      cases hk
      refine ⟨P.d_pos, le_rfl, ?_, P.G_pos _⟩
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_C]; exact Nat.zero_le _
      · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  γ_pos := fun _ => P.γ_pos

end AffPar

theorem affGrid_copies : (𝔊).copies = {0} := by
  ext r
  rw [Grid.mem_copies, Finset.mem_singleton]
  constructor
  · rintro ⟨-, s, hk⟩
    cases r with
    | zero => rfl
    | succ r => rw [affGrid_head_succ] at hk; cases hk
  · rintro rfl
    exact ⟨Nat.succ_pos m, 1, rfl⟩

/-- Row `0`: `h_{0,i} = J t^i e` for `i < d`. -/
theorem affGrid_h_zero {i : ℕ} (hi : i < d) : (𝔊).h 0 i = (𝔊).J 0 ((t ^ i) e) := by
  rw [(𝔊).h_copy (Nat.succ_pos m) affGrid_head_zero hi, Complex.ofReal_one, one_smul]

/-- Rows `1 ≤ s ≤ m`: `h_{s,i} = α h_{s-1,i} + β h_{s-1,i+1} + G_s φ_{s,i}` for `i < d`. -/
theorem affGrid_h_succ {s : ℕ} (hs : s + 1 ≤ m) {i : ℕ} (hi : i < d) :
    (𝔊).h (s + 1) i = α • (𝔊).h s i + β • (𝔊).h s (i + 1)
      + (convG Γ (2 * ϱ) (s + 1) : ℂ) • (𝔊).φ (s + 1) i := by
  rw [(𝔊).h_recur (show s + 1 < (𝔊).rstar from Nat.succ_lt_succ hs) (affGrid_head_succ s) hi]
  show psum 1 (C α + C β * X) (fun k => (𝔊).h s (i + k)) + _ = _
  rw [psum_one_affine]
  rfl

/-- Gaps: `h_{s,i} = γ ρ^i φ_{s,i}` for `d ≤ i` (and `s ≤ m`). -/
theorem affGrid_h_gap {s : ℕ} (hs : s ≤ m) {i : ℕ} (hi : d ≤ i) :
    (𝔊).h s i = ((γ * ρ ^ i : ℝ) : ℂ) • (𝔊).φ s i := by
  rw [(𝔊).h_gap (show s < (𝔊).rstar from Nat.lt_succ_of_le hs) (by rw [affGrid_n]; exact hi)]
  rfl

/-- The rows beyond the grid vanish: `h_{m+1,i} = 0`. -/
theorem affGrid_h_last (i : ℕ) : (𝔊).h (m + 1) i = 0 := (𝔊).h_of_le le_rfl i

theorem affGrid_φ_last (i : ℕ) : (𝔊).φ (m + 1) i = 0 :=
  (𝔊).φ_eq_zero (fun h => absurd h.1 (lt_irrefl _))

/-! ### The row shift on the coordinates -/

/-- On the gaps, `S^c φ_{s,i} = φ_{s+1,i}` (and `0` for `s = m`). -/
theorem affGrid_Sc_gap (P : AffPar t e α β ϱ ρ Γ m γ c) {r i : ℕ} (hr : r ≤ m) (hi : d ≤ i)
    (hic : i < c) : ((𝔊).S ^ c) ((𝔊).φ r i) = (𝔊).φ (r + 1) i := by
  have h1 : ((𝔊).S ^ c) ((𝔊).φ r i) = ((γ * ρ ^ i : ℝ) : ℂ)⁻¹ • (𝔊).h (r + 1) i :=
    (𝔊).Sc_φ_gap P.valid (Nat.lt_succ_of_le hr) (by rw [affGrid_n]; exact hi) hic
  have hne : ((γ * ρ ^ i : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_pos P.γ_pos (pow_pos P.ρ_pos _)).ne'
  rw [h1]
  rcases Nat.lt_or_ge r m with hrm | hrm
  · rw [affGrid_h_gap hrm hi, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · have hrm' : r = m := le_antisymm hr hrm
    rw [hrm', affGrid_h_last, smul_zero, affGrid_φ_last]

/-- On the head of a row `s ≥ 1`:
`S^c φ_{s,i} = G_s⁻¹ (h_{s+1,i} - α h_{s,i} - β h_{s,i+1})`. -/
theorem affGrid_Sc_recur (P : AffPar t e α β ϱ ρ Γ m γ c) {s : ℕ} (hs : s + 1 ≤ m) {i : ℕ}
    (hi : i < d) :
    ((𝔊).S ^ c) ((𝔊).φ (s + 1) i) = (convG Γ (2 * ϱ) (s + 1) : ℂ)⁻¹ •
      ((𝔊).h (s + 1 + 1) i - (α • (𝔊).h (s + 1) i + β • (𝔊).h (s + 1) (i + 1))) := by
  have h1 : ((𝔊).S ^ c) ((𝔊).φ (s + 1) i) = (convG Γ (2 * ϱ) (s + 1) : ℂ)⁻¹ •
      ((𝔊).h (s + 1 + 1) i - psum 1 (C α + C β * X) (fun k => (𝔊).h (s + 1) (i + k))) :=
    (𝔊).Sc_φ_recur P.valid (show s + 1 < m + 1 by omega) (affGrid_head_succ s) hi
  rw [h1, psum_one_affine]
  rfl

/-- On the heads of the rows `1 ≤ s < m`, `S^c φ_{s,i} = ϑ φ_{s+1,i}` exactly. -/
theorem affGrid_Sc_head (P : AffPar t e α β ϱ ρ Γ m γ c) {s : ℕ} (hs1 : 1 ≤ s) (hs : s < m)
    {i : ℕ} (hi : i < d) :
    ((𝔊).S ^ c) ((𝔊).φ s i) = ((2 * ϱ : ℝ) : ℂ) • (𝔊).φ (s + 1) i := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hG := P.G_pos (s' + 1)
  have hGne : (convG Γ (2 * ϱ) (s' + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hG.ne'
  rw [affGrid_Sc_recur P (by omega) hi, affGrid_h_succ (s := s' + 1) (by omega) hi,
    add_sub_cancel_left, smul_smul, convG_succ Γ (2 * ϱ) (Nat.succ_pos s')]
  congr 1
  push_cast
  field_simp

/-- On the head of the last row, `S^c φ_{m,i} = -(α h_{m,i} + β h_{m,i+1})/G_m`. -/
theorem affGrid_Sc_last (P : AffPar t e α β ϱ ρ Γ m γ c) {i : ℕ} (hi : i < d) :
    ((𝔊).S ^ c) ((𝔊).φ m i) =
      -((convG Γ (2 * ϱ) m : ℂ)⁻¹ • (α • (𝔊).h m i + β • (𝔊).h m (i + 1))) := by
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by have := P.one_le_m; omega⟩
  rw [affGrid_Sc_recur P le_rfl hi, affGrid_h_last, zero_sub, smul_neg]

/-- On the old head: `S^c J t^i e - J q(t) t^i e = Γ φ_{1,i}`, plus `β γ ρ^d φ_{0,d}` if `i = d - 1`. -/
theorem affGrid_Sc_old (P : AffPar t e α β ϱ ρ Γ m γ c) {i : ℕ} (hi : i < d) :
    ((𝔊).S ^ c) ((𝔊).J 0 ((t ^ i) e)) - (𝔊).J 0 (aeval t (C α + C β * X) ((t ^ i) e)) =
      (Γ : ℂ) • (𝔊).φ 1 i +
        (if i + 1 < d then 0 else β • ((γ * ρ ^ d : ℝ) : ℂ) • (𝔊).φ 0 d) := by
  have hm := P.one_le_m
  have h1 : ((𝔊).S ^ c) ((𝔊).J 0 ((t ^ i) e)) = ((1 : ℝ) : ℂ)⁻¹ • (𝔊).h (0 + 1) i :=
    (𝔊).Sc_J_pow P.valid (Nat.succ_pos m) affGrid_head_zero hi
  have h2 : aeval t (C α + C β * X) ((t ^ i) e) = α • (t ^ i) e + β • (t ^ (i + 1)) e := by
    simp [Algebra.algebraMap_eq_smul_one, pow_succ']
  rw [h1, h2, affGrid_h_succ (by omega) hi, convG_one, Complex.ofReal_one, inv_one, one_smul,
    map_add, map_smul, map_smul, affGrid_h_zero hi]
  by_cases hi1 : i + 1 < d
  · rw [ite_eq_left hi1, affGrid_h_zero hi1]
    abel
  · have hid : i + 1 = d := by omega
    rw [ite_eq_right hi1, hid, affGrid_h_gap (Nat.zero_le m) le_rfl, P.block.pow_finrank]
    simp only [_root_.zero_apply, map_zero, smul_zero]
    abel

end

end Subset
