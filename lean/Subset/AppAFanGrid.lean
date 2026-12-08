/-
Appendix A of `subset.tex`, Proposition A.5 (`prop:single-fan`), part 1: the grid of the proof.

For a block `(K, t, e)` of dimension `d ≥ 2` and a polynomial `f` of degree at most `d` with `f(0) = 0`,
`fanGrid t e f ρ u c` is the grid of §2 with `d` rows of length `c > 2d`, with `l = d`; row `0` has a
copy head with scale `1`, row `r` (`1 ≤ r < d`) has a recursion head of length `d - r` with the
polynomial `f` and the head scale `u`, and all gap scales are `u²`.

This file contains the chain of this grid and the action of `S^c` on the coordinates
(Lemma 2.1(b) for this grid). The estimates are in `Subset/AppAFanPow.lean`.
-/

import Subset.GridShifts

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

set_option linter.unusedSectionVars false

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)
open Hyp (tab tab_apply tab_single eq_tab ext_single)

/-- If `a(0) = 0`, the term `j = 0` of `psum` does not matter. -/
theorem psum_congr_of_coeff_zero {E : Type*} [AddCommGroup E] [Module ℂ E] (l : ℕ) {a : ℂ[X]}
    (ha : a.coeff 0 = 0) {F F' : ℕ → E} (h : ∀ j, 1 ≤ j → j ≤ l → F j = F' j) :
    psum l a F = psum l a F' := by
  refine Finset.sum_congr rfl fun j hj => ?_
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · rw [ha, zero_smul, zero_smul]
  · rw [h j h0 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

/-- `f(t) v = Σ_{k ≤ l} f_k t^k v` if `deg f ≤ l`. -/
theorem aeval_apply_eq_psum (t : K →L[ℂ] K) {f : ℂ[X]} {l : ℕ} (hf : f.natDegree ≤ l) (v : K) :
    aeval t f v = psum l f (fun k => (t ^ k) v) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hf), _root_.sum_apply, psum]
  rfl

/-- The grid of the proof of Proposition A.5 (`prop:single-fan`): `d` rows, `l = d`, a copy head with
scale `1` in row `0`, recursion heads of length `d - r` with polynomial `f` and scale `u` in the rows
`1 ≤ r < d`, gap scales `u²`. (The head length of row `r + 1` is written `d - (r + 2) + 1`, which is
`d - (r + 1)` for `r + 1 < d`.) -/
def fanGrid (t : K →L[ℂ] K) (e : K) (f : ℂ[X]) (ρ u : ℝ) (c : ℕ) : Grid t e where
  rstar := d
  l := d
  c := c
  ρ := ρ
  head := fun r => match r with
    | 0 => .copy 1
    | r + 1 => .recur (d - (r + 2) + 1) f u
  γ := fun _ => u ^ 2
  u := fun _ => stdOrthonormalBasis ℂ K

/-- The standing assumptions on the parameters of the grid of Proposition A.5: `(K, t, e)` is a block
of dimension `d ≥ 2`, `deg f ≤ d`, `f(0) = 0`, `ρ > 1`, `ρ^{2d} ≤ 2`, `0 < u ≤ 1`, `c > 2d`. -/
structure FanPar (t : K →L[ℂ] K) (e : K) (f : ℂ[X]) (ρ u : ℝ) (c : ℕ) : Prop where
  block : IsBlock t e
  two_le : 2 ≤ d
  deg_le : f.natDegree ≤ d
  coeff_zero : f.coeff 0 = 0
  one_lt_ρ : 1 < ρ
  ρ_pow : ρ ^ (2 * d) ≤ 2
  u_pos : 0 < u
  u_le : u ≤ 1
  c_ge : 2 * d + 1 ≤ c

section

variable {t : K →L[ℂ] K} {e : K} {f : ℂ[X]} {ρ u : ℝ} {c : ℕ}

local notation "𝔊" => fanGrid t e f ρ u c

theorem fan_head_zero : (𝔊).head 0 = .copy 1 := rfl

theorem fan_head_succ (r : ℕ) : (𝔊).head (r + 1) = .recur (d - (r + 2) + 1) f u := rfl

theorem fan_n_zero : (𝔊).n 0 = d := (𝔊).n_copy fan_head_zero

theorem fan_n_succ (r : ℕ) : (𝔊).n (r + 1) = d - (r + 2) + 1 := (𝔊).n_recur (fan_head_succ r)

/-- The gap vectors outside the copy head are orthogonal to `J K`. -/
theorem fan_Ja_g {r i : ℕ} (h : 0 ≠ r ∨ d ≤ i) : (𝔊).Ja 0 ((𝔊).g r i) = 0 := by
  rw [Grid.g, map_smul, (𝔊).Ja_φ_eq_zero h, smul_zero]

theorem fan_copies (hd : 0 < d) : (𝔊).copies = {0} := by
  ext r
  rw [Grid.mem_copies, Finset.mem_singleton]
  constructor
  · rintro ⟨-, s, hk⟩
    cases r with
    | zero => rfl
    | succ r => rw [fan_head_succ] at hk; cases hk
  · rintro rfl
    exact ⟨hd, 1, rfl⟩

namespace FanPar

variable (P : FanPar t e f ρ u c)
include P

theorem d_pos : 0 < d := P.block.finrank_pos

theorem ρ_pos : 0 < ρ := lt_trans zero_lt_one P.one_lt_ρ

theorem u_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 P.u_pos.ne'

theorem d_lt_c : d < c := by have := P.c_ge; omega

theorem valid : (𝔊).Valid where
  block := P.block
  rstar_pos := P.d_pos
  l_pos := P.d_pos
  c_ge := by
    have := P.c_ge
    show d + d + 1 ≤ c
    omega
  one_lt_ρ := P.one_lt_ρ
  row0 := ⟨1, rfl⟩
  copy_pos := fun r s hk => by
    cases r with
    | zero => rw [fan_head_zero] at hk; cases hk; exact one_pos
    | succ r => rw [fan_head_succ] at hk; cases hk
  recur_ok := fun r n a Γ' hk => by
    cases r with
    | zero => rw [fan_head_zero] at hk; cases hk
    | succ r =>
      rw [fan_head_succ] at hk
      cases hk
      have := P.two_le
      exact ⟨by omega, by omega, P.deg_le, P.u_pos⟩
  γ_pos := fun _ => pow_pos P.u_pos 2

theorem ρ_pow_le {i : ℕ} (hi : i ≤ 2 * d) : ρ ^ i ≤ 2 :=
  (pow_le_pow_right₀ P.one_lt_ρ.le hi).trans P.ρ_pow

/-- Every gap vector in a column `≤ 2d` has norm at most `2u²`. -/
theorem norm_g_le (r : ℕ) {i : ℕ} (hi : i ≤ 2 * d) : ‖(𝔊).g r i‖ ≤ 2 * u ^ 2 := by
  have h : ‖(𝔊).g r i‖ ≤ u ^ 2 * ρ ^ i := (𝔊).norm_g_le P.valid r i
  have h2 : u ^ 2 * ρ ^ i ≤ u ^ 2 * 2 := mul_le_mul_of_nonneg_left (P.ρ_pow_le hi) (sq_nonneg u)
  linarith

/-! ### The chain -/

/-- Row `0`: `h_{0,i} = J t^i e` for `i < d`. -/
theorem h_zero {i : ℕ} (hi : i < d) : (𝔊).h 0 i = (𝔊).J 0 ((t ^ i) e) := by
  rw [(𝔊).h_copy P.d_pos fan_head_zero hi, Complex.ofReal_one, one_smul]

/-- The gap of row `r` consists of the columns `i ≥ d - r` (for `r = 0`: `i ≥ d`). The statement
also holds for the rows `r ≥ d`, where both sides vanish. -/
theorem h_gap (r : ℕ) {i : ℕ} (hi : d ≤ i + r) : (𝔊).h r i = (𝔊).g r i := by
  cases r with
  | zero => exact (𝔊).h_gap P.d_pos (by rw [fan_n_zero]; exact hi)
  | succ r =>
    by_cases hr : r + 1 < d
    · exact (𝔊).h_gap hr (by rw [fan_n_succ]; omega)
    · rw [(𝔊).h_of_le (not_lt.1 hr), Grid.g, (𝔊).φ_eq_zero (fun h => hr h.1), smul_zero]

/-- The head of row `r + 1`: `h_{r+1,i} = Σ_k f_k h_{r,i+k} + u φ_{r+1,i}` for `i < d - (r + 1)`. -/
theorem h_head {r i : ℕ} (hi : i + (r + 1) < d) :
    (𝔊).h (r + 1) i = psum d f (fun k => (𝔊).h r (i + k)) + (u : ℂ) • (𝔊).φ (r + 1) i :=
  (𝔊).h_recur (show r + 1 < d by omega) (fan_head_succ r) (show i < d - (r + 2) + 1 by omega)

/-! ### `S^c` on the coordinates (Lemma 2.1(b)) -/

/-- On the gaps, `S^c φ_{r,i} = φ_{r+1,i}` (which is `0` in the last row): the heads become shorter. -/
theorem Sc_gap {r i : ℕ} (hr : r < d) (hi : d ≤ i + r) (hi' : i < c) :
    ((𝔊).S ^ c) ((𝔊).φ r i) = (𝔊).φ (r + 1) i := by
  have hn : (𝔊).n r ≤ i := by
    cases r with
    | zero => rw [fan_n_zero]; omega
    | succ r => rw [fan_n_succ]; omega
  have h1 : ((𝔊).S ^ c) ((𝔊).φ r i) = ((u ^ 2 * ρ ^ i : ℝ) : ℂ)⁻¹ • (𝔊).h (r + 1) i :=
    (𝔊).Sc_φ_gap P.valid hr hn hi'
  have h2 : (𝔊).g (r + 1) i = ((u ^ 2 * ρ ^ i : ℝ) : ℂ) • (𝔊).φ (r + 1) i := rfl
  have hne : ((u ^ 2 * ρ ^ i : ℝ) : ℂ) ≠ 0 := P.valid.gap_ne 0 i
  rw [h1, P.h_gap (r + 1) (by omega), h2, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Lemma 2.1(b) on the head of a row `r + 1 ≥ 1`. -/
theorem Sc_recur {r i : ℕ} (hi : i + (r + 1) < d) :
    ((𝔊).S ^ c) ((𝔊).φ (r + 1) i) =
      (u : ℂ)⁻¹ • ((𝔊).h (r + 2) i - psum d f (fun k => (𝔊).h (r + 1) (i + k))) :=
  (𝔊).Sc_φ_recur P.valid (show r + 1 < d by omega) (fan_head_succ r)
    (show i < d - (r + 2) + 1 by omega)

/-- On the head of a row `r + 1 ≥ 1`, except its last coordinate, `S^c φ_{r+1,i} = φ_{r+2,i}`. -/
theorem Sc_head {r i : ℕ} (hi : i + (r + 2) < d) :
    ((𝔊).S ^ c) ((𝔊).φ (r + 1) i) = (𝔊).φ (r + 2) i := by
  rw [P.Sc_recur (by omega), P.h_head (r := r + 1) (by omega), add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ P.u_ne, one_smul]

/-- At the last coordinate `i = d - r - 2` of the head of a row `r + 1 ≥ 1`, all the vectors in
Lemma 2.1(b) are gap vectors (or zero), because `f(0) = 0`. -/
theorem Sc_end {r i : ℕ} (hi : i + (r + 2) = d) :
    ((𝔊).S ^ c) ((𝔊).φ (r + 1) i) =
      (u : ℂ)⁻¹ • ((𝔊).g (r + 2) i - psum d f (fun k => (𝔊).g (r + 1) (i + k))) := by
  rw [P.Sc_recur (by omega), P.h_gap (r + 2) (by omega)]
  congr 2
  exact psum_congr_of_coeff_zero d P.coeff_zero fun k hk _ => P.h_gap (r + 1) (by omega)

/-- On the copy head, `S^c J t^i e = h_{1,i}`. -/
theorem Sc_copy {i : ℕ} (hi : i < d) : ((𝔊).S ^ c) ((𝔊).J 0 ((t ^ i) e)) = (𝔊).h 1 i := by
  have h1 : ((𝔊).S ^ c) ((𝔊).J 0 ((t ^ i) e)) = ((1 : ℝ) : ℂ)⁻¹ • (𝔊).h (0 + 1) i :=
    (𝔊).Sc_J_pow P.valid P.d_pos fan_head_zero hi
  rw [h1, Complex.ofReal_one, inv_one, one_smul]

/-- `J f(t) t^i e = Σ_k f_k J t^{i+k} e`. -/
theorem J_aeval_pow (i : ℕ) :
    (𝔊).J 0 (aeval t f ((t ^ i) e)) = psum d f (fun k => (𝔊).J 0 ((t ^ (i + k)) e)) := by
  rw [aeval_apply_eq_psum t P.deg_le, map_psum]
  refine psum_congr d f fun k _ => ?_
  rw [add_comm i k, pow_add]
  rfl

/-- The difference `w_j = h_{0,j} - J t^j e`: it is zero for `j < d` and the gap vector `g_{0,j}` for
`j ≥ d`. -/
theorem w_eq (j : ℕ) :
    (𝔊).h 0 j - (𝔊).J 0 ((t ^ j) e) = if j < d then 0 else (𝔊).g 0 j := by
  split_ifs with hj
  · rw [P.h_zero hj, sub_self]
  · rw [P.h_gap 0 (by omega), pow_eq_zero_of_le (not_lt.1 hj) P.block.pow_finrank,
      _root_.zero_apply, map_zero, sub_zero]

theorem norm_w_le {j : ℕ} (hj : j ≤ 2 * d) : ‖(𝔊).h 0 j - (𝔊).J 0 ((t ^ j) e)‖ ≤ 2 * u ^ 2 := by
  rw [P.w_eq]
  split_ifs
  · rw [norm_zero]; positivity
  · exact P.norm_g_le 0 hj

theorem Ja_w (j : ℕ) : (𝔊).Ja 0 ((𝔊).h 0 j - (𝔊).J 0 ((t ^ j) e)) = 0 := by
  rw [P.w_eq]
  split_ifs with hj
  · rw [map_zero]
  · exact fan_Ja_g (Or.inr (not_lt.1 hj))

/-- The error on the copy head: for `i < d - 1`,
`S^c J t^i e - J f(t) t^i e = Σ_k f_k w_{i+k} + u φ_{1,i}`. -/
theorem Sc_copy_sub {i : ℕ} (hi : i + 1 < d) :
    ((𝔊).S ^ c) ((𝔊).J 0 ((t ^ i) e)) - (𝔊).J 0 (aeval t f ((t ^ i) e)) =
      psum d f (fun k => (𝔊).h 0 (i + k) - (𝔊).J 0 ((t ^ (i + k)) e)) + (u : ℂ) • (𝔊).φ 1 i := by
  rw [P.Sc_copy (by omega), P.h_head (r := 0) hi, P.J_aeval_pow, psum_sub]
  abel

/-- The error on the copy head for `i = d - 1`: `S^c J t^{d-1} e = g_{1,d-1}` and
`J f(t) t^{d-1} e = 0`. -/
theorem Sc_copy_sub_last {i : ℕ} (hi : i + 1 = d) :
    ((𝔊).S ^ c) ((𝔊).J 0 ((t ^ i) e)) - (𝔊).J 0 (aeval t f ((t ^ i) e)) = (𝔊).g 1 i := by
  have h0 : psum d f (fun k => (𝔊).J 0 ((t ^ (i + k)) e)) = psum d f (fun _ => (0 : (𝔊).E)) :=
    psum_congr_of_coeff_zero d P.coeff_zero fun k hk _ => by
      rw [pow_eq_zero_of_le (by omega) P.block.pow_finrank, _root_.zero_apply, map_zero]
  rw [P.Sc_copy (by omega), P.h_gap 1 (by omega), P.J_aeval_pow, h0, psum_zero, sub_zero]

end FanPar

end

end Subset
