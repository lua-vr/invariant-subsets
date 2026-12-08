/-
Appendix A of `subset.tex`, Proposition A.5 (`prop:single-fan`), part 2: the estimates for the grid
`fanGrid` of `Subset/AppAFanGrid.lean`. Let `C = 2 (1 + |f|₁)`.

* `FanPar.norm_Sc_J_sub_le`: `‖S^c J − J f(t)‖ ≤ κ (u + C u²)`;
* `FanPar.Ja_Sc`: `J^* S^c = f(t) J^*`, and `FanPar.adjoint_pow_comp_J`: `(S^*)^c J = J f(t)^*`;
* `FanPar.Sc_eq`: `S^c = S^c J J^* + Y + Z`, where `Y` is the partial isometry of the proof
  (`fanY`) and `Z` (`fanZ`) is the part of `S^c` at the last coordinates of the recursion heads;
* `FanPar.norm_main_le`: `‖J f(t) J^* + Y‖ ≤ max{1, ‖f(t)‖}`;
* `FanPar.norm_Sc_le`, `FanPar.one_le_norm_Sc`, `FanPar.norm_aeval_le_norm_Sc`: the bounds for `‖S^c‖`;
* `FanPar.β_le`: the boundary sum.
-/

import Subset.AppAFanGrid

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

set_option linter.unusedSectionVars false

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)
open Hyp (tab tab_apply tab_single eq_tab ext_single norm_tab_le_of_orth norm_tab_le_sum)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

variable {t : K →L[ℂ] K} {e : K} {f : ℂ[X]} {ρ u : ℝ} {c : ℕ}

local notation "𝔊" => fanGrid t e f ρ u c

/-! ### The operators `Y` and `Z` -/

variable (t e f ρ u c) in
/-- The partial isometry `Y` of the proof of Proposition A.5: `φ_{r,i} ↦ φ_{r+1,i}` at the coordinates
where `S^c φ_{r,i} = φ_{r+1,i}` (all coordinates except the copy head and the last coordinate
`i = d - r - 1` of the head of each row `r ≥ 1`), and the other coordinates to `0`. -/
def fanY : (𝔊).E →L[ℂ] (𝔊).E :=
  tab fun p : Fin (𝔊).rstar × Fin (𝔊).c =>
    if ((p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < d) ∨ (0 < (p.1 : ℕ) ∧ (p.2 : ℕ) + 1 + p.1 = d) then 0
    else (𝔊).φ (p.1 + 1) p.2

variable (t e f ρ u c) in
/-- The part of `S^c` at the last coordinate `i = d - r - 1` of the head of each row `r ≥ 1`. -/
def fanZ : (𝔊).E →L[ℂ] (𝔊).E :=
  tab fun p : Fin (𝔊).rstar × Fin (𝔊).c =>
    if 0 < (p.1 : ℕ) ∧ (p.2 : ℕ) + 1 + p.1 = d then ((𝔊).S ^ c) ((𝔊).φ p.1 p.2) else 0

theorem fanY_φ {r i : ℕ} (hr : r < d) (hi : i < c) :
    fanY t e f ρ u c ((𝔊).φ r i) =
      if (r = 0 ∧ i < d) ∨ (0 < r ∧ i + 1 + r = d) then 0 else (𝔊).φ (r + 1) i := by
  have h : (𝔊).φ r i = EuclideanSpace.single (⟨r, hr⟩, ⟨i, hi⟩) (1 : ℂ) := (𝔊).φ_of_lt hr hi
  rw [h, fanY, tab_single]

theorem fanZ_φ {r i : ℕ} (hr : r < d) (hi : i < c) :
    fanZ t e f ρ u c ((𝔊).φ r i) =
      if 0 < r ∧ i + 1 + r = d then ((𝔊).S ^ c) ((𝔊).φ r i) else 0 := by
  have h : (𝔊).φ r i = EuclideanSpace.single (⟨r, hr⟩, ⟨i, hi⟩) (1 : ℂ) := (𝔊).φ_of_lt hr hi
  conv_lhs => rw [h, fanZ, tab_single]

/-- The range of `Y` is orthogonal to `J K`. -/
theorem Ja_fanY (x : (𝔊).E) : (𝔊).Ja 0 (fanY t e f ρ u c x) = 0 := by
  rw [fanY, tab_apply, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul]
  split_ifs
  · rw [map_zero, smul_zero]
  · rw [(𝔊).Ja_φ_eq_zero (Or.inl (Nat.succ_ne_zero _).symm), smul_zero]

/-- `Y` vanishes on `J K`. -/
theorem fanY_J (hd : 0 < d) (hdc : d < c) (v : K) : fanY t e f ρ u c ((𝔊).J 0 v) = 0 := by
  rw [Grid.J_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, fanY_φ hd (lt_trans i.2 hdc), ite_eq_left (Or.inl ⟨rfl, i.2⟩), smul_zero]

/-- `Y` is a partial isometry; here only `‖Y‖ ≤ 1` is needed. -/
theorem norm_fanY_le : ‖fanY t e f ρ u c‖ ≤ 1 := by
  refine norm_tab_le_of_orth _ 1 zero_le_one (fun p => ?_) (fun p q hpq => ?_)
  · beta_reduce
    split_ifs
    · rw [norm_zero]; exact zero_le_one
    · exact (𝔊).norm_φ_le _ _
  · beta_reduce
    by_cases hp : ((p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < d) ∨ (0 < (p.1 : ℕ) ∧ (p.2 : ℕ) + 1 + p.1 = d)
    · rw [ite_eq_left hp, inner_zero_left]
    · by_cases hq : ((q.1 : ℕ) = 0 ∧ (q.2 : ℕ) < d) ∨ (0 < (q.1 : ℕ) ∧ (q.2 : ℕ) + 1 + q.1 = d)
      · rw [ite_eq_left hq, inner_zero_right]
      · rw [ite_eq_right hp, ite_eq_right hq, (𝔊).inner_φ_φ, ite_eq_right]
        rintro ⟨h1, h2, -⟩
        exact hpq (Prod.ext (Fin.ext (by omega)) (Fin.ext h2))

theorem norm_Ja_le_one : ‖(𝔊).Ja 0‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (𝔊).norm_Ja_le 0 x

namespace FanPar

variable (P : FanPar t e f ρ u c)
include P

/-! ### The last coordinate of a recursion head -/

/-- At the last coordinate of the head of a row `r + 1 ≥ 1`, the image under `S^c` has norm at most
`C u`. -/
theorem norm_Sc_end_le {r i : ℕ} (hi : i + (r + 2) = d) :
    ‖((𝔊).S ^ c) ((𝔊).φ (r + 1) i)‖ ≤ 2 * (1 + l1 f) * u := by
  have hu := P.u_pos
  have h1 : ‖(𝔊).g (r + 2) i‖ ≤ 2 * u ^ 2 := P.norm_g_le _ (by omega)
  have h2 : ‖psum d f (fun k => (𝔊).g (r + 1) (i + k))‖ ≤ l1 f * (2 * u ^ 2) :=
    norm_psum_le d f _ fun k hk => P.norm_g_le _ (by omega)
  have h3 := norm_sub_le ((𝔊).g (r + 2) i) (psum d f (fun k => (𝔊).g (r + 1) (i + k)))
  rw [P.Sc_end hi, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu.le,
    inv_mul_le_iff₀ hu]
  nlinarith

/-- ... and lies in `(J K)^⊥`. -/
theorem Ja_Sc_end {r i : ℕ} (hi : i + (r + 2) = d) :
    (𝔊).Ja 0 (((𝔊).S ^ c) ((𝔊).φ (r + 1) i)) = 0 := by
  have h0 : (fun k => (𝔊).Ja 0 ((𝔊).g (r + 1) (i + k))) = fun _ => (0 : K) :=
    funext fun k => fan_Ja_g (Or.inl (Nat.succ_ne_zero r).symm)
  rw [P.Sc_end hi, map_smul, map_sub, fan_Ja_g (Or.inl (Nat.succ_ne_zero (r + 1)).symm), map_psum,
    h0, psum_zero, sub_zero, smul_zero]

theorem Ja_fanZ (x : (𝔊).E) : (𝔊).Ja 0 (fanZ t e f ρ u c x) = 0 := by
  rw [fanZ, tab_apply, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul]
  split_ifs with h
  · obtain ⟨r', hr'⟩ : ∃ r', (p.1 : ℕ) = r' + 1 := ⟨(p.1 : ℕ) - 1, by omega⟩
    rw [hr', P.Ja_Sc_end (by omega), smul_zero]
  · rw [map_zero, smul_zero]

theorem norm_fanZ_le : ‖fanZ t e f ρ u c‖ ≤ d * (2 * (1 + l1 f) * u) := by
  have hC : 0 ≤ 2 * (1 + l1 f) * u := by
    have := l1_nonneg f
    have := P.u_pos
    positivity
  refine (norm_tab_le_sum _).trans ?_
  rw [Fintype.sum_prod_type]
  calc ∑ r : Fin d, ∑ i : Fin c, ‖if 0 < (r : ℕ) ∧ (i : ℕ) + 1 + r = d then
          ((𝔊).S ^ c) ((𝔊).φ r i) else 0‖
      ≤ ∑ r : Fin d, 2 * (1 + l1 f) * u := Finset.sum_le_sum fun r _ => by
        calc ∑ i : Fin c, ‖if 0 < (r : ℕ) ∧ (i : ℕ) + 1 + r = d then
                ((𝔊).S ^ c) ((𝔊).φ r i) else 0‖
            ≤ ∑ i : Fin c, if (i : ℕ) = d - 1 - r then 2 * (1 + l1 f) * u else 0 :=
              Finset.sum_le_sum fun i _ => by
                by_cases h : 0 < (r : ℕ) ∧ (i : ℕ) + 1 + r = d
                · obtain ⟨r', hr'⟩ : ∃ r', (r : ℕ) = r' + 1 := ⟨(r : ℕ) - 1, by omega⟩
                  rw [ite_eq_left h, ite_eq_left (by omega), hr']
                  exact P.norm_Sc_end_le (by omega)
                · rw [ite_eq_right h, norm_zero]
                  split_ifs
                  · exact hC
                  · exact le_rfl
          _ ≤ 2 * (1 + l1 f) * u := by
              rw [Fin.sum_univ_eq_sum_range
                (fun i => if i = d - 1 - r then 2 * (1 + l1 f) * u else 0) c, Finset.sum_ite_eq']
              split_ifs
              · exact le_rfl
              · exact hC
    _ = d * (2 * (1 + l1 f) * u) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### The copy head -/

/-- On the copy head, `S^c J t^i e` differs from `J f(t) t^i e` by a vector of norm at most
`u + C u²`. -/
theorem norm_Sc_copy_sub_le {i : ℕ} (hi : i < d) :
    ‖((𝔊).S ^ c) ((𝔊).J 0 ((t ^ i) e)) - (𝔊).J 0 (aeval t f ((t ^ i) e))‖ ≤
      u + 2 * (1 + l1 f) * u ^ 2 := by
  have hu := P.u_pos
  have hl := l1_nonneg f
  have hlu : 0 ≤ l1 f * u ^ 2 := by positivity
  by_cases hi1 : i + 1 < d
  · rw [P.Sc_copy_sub hi1]
    have h1 : ‖psum d f (fun k => (𝔊).h 0 (i + k) - (𝔊).J 0 ((t ^ (i + k)) e))‖ ≤
        l1 f * (2 * u ^ 2) := norm_psum_le d f _ fun k hk => P.norm_w_le (by omega)
    have h2 : ‖(u : ℂ) • (𝔊).φ 1 i‖ ≤ u := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hu.le]
      exact (mul_le_mul_of_nonneg_left ((𝔊).norm_φ_le _ _) hu.le).trans (by rw [mul_one])
    have h3 := norm_add_le (psum d f (fun k => (𝔊).h 0 (i + k) - (𝔊).J 0 ((t ^ (i + k)) e)))
      ((u : ℂ) • (𝔊).φ 1 i)
    nlinarith [sq_nonneg u]
  · rw [P.Sc_copy_sub_last (by omega)]
    have h1 := P.norm_g_le 1 (i := i) (by omega)
    nlinarith [sq_nonneg u]

/-- ... which is orthogonal to `J K`. -/
theorem Ja_Sc_copy_sub {i : ℕ} (hi : i < d) :
    (𝔊).Ja 0 (((𝔊).S ^ c) ((𝔊).J 0 ((t ^ i) e)) - (𝔊).J 0 (aeval t f ((t ^ i) e))) = 0 := by
  by_cases hi1 : i + 1 < d
  · have h0 : (fun k => (𝔊).Ja 0 ((𝔊).h 0 (i + k) - (𝔊).J 0 ((t ^ (i + k)) e))) =
        fun _ => (0 : K) := funext fun k => P.Ja_w _
    rw [P.Sc_copy_sub hi1, map_add, map_psum, h0, psum_zero, map_smul,
      (𝔊).Ja_φ_eq_zero (Or.inl zero_ne_one), smul_zero, add_zero]
  · rw [P.Sc_copy_sub_last (by omega)]
    exact fan_Ja_g (Or.inl zero_ne_one)

/-- `‖S^c J − J f(t)‖ ≤ κ (u + C u²)`. -/
theorem norm_Sc_J_sub_le :
    ‖((𝔊).S ^ c) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L aeval t f‖ ≤ κ t e * (u + 2 * (1 + l1 f) * u ^ 2) := by
  refine P.block.norm_le_κ_mul _ _ fun i hi => ?_
  rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact P.norm_Sc_copy_sub_le hi

theorem Ja_Sc_J_sub (v : K) :
    (𝔊).Ja 0 (((𝔊).S ^ c) ((𝔊).J 0 v) - (𝔊).J 0 (aeval t f v)) = 0 := by
  have h0 : ‖(𝔊).Ja 0 ∘L (((𝔊).S ^ c) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L aeval t f)‖ ≤ κ t e * 0 := by
    refine P.block.norm_le_κ_mul _ _ fun i hi => ?_
    rw [ContinuousLinearMap.comp_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, P.Ja_Sc_copy_sub hi, norm_zero]
  rw [mul_zero] at h0
  exact DFunLike.congr_fun (norm_le_zero_iff.1 h0) v

theorem Ja_J (v : K) : (𝔊).Ja 0 ((𝔊).J 0 v) = v := (𝔊).Ja_J P.d_pos P.d_lt_c.le v

/-- The compression of `S^c` to `J K` is `f(t)`: `J^* S^c J = f(t)`. -/
theorem compress (v : K) : (𝔊).Ja 0 (((𝔊).S ^ c) ((𝔊).J 0 v)) = aeval t f v := by
  have h := P.Ja_Sc_J_sub v
  rw [map_sub, P.Ja_J] at h
  exact sub_eq_zero.1 h

/-! ### The decomposition of `S^c` -/

/-- `S^c = S^c J J^* + Y + Z`. -/
theorem Sc_eq :
    (𝔊).S ^ c = ((𝔊).S ^ c) ∘L (𝔊).J 0 ∘L (𝔊).Ja 0 + fanY t e f ρ u c + fanZ t e f ρ u c := by
  refine ext_single _ _ fun p => ?_
  obtain ⟨⟨r, hr⟩, ⟨i, hi⟩⟩ := p
  have hr' : r < d := hr
  have hi' : i < c := hi
  have hφ : EuclideanSpace.single ((⟨r, hr⟩, ⟨i, hi⟩) : Fin (𝔊).rstar × Fin (𝔊).c) (1 : ℂ) =
      (𝔊).φ r i := ((𝔊).φ_of_lt hr hi).symm
  rw [hφ, _root_.add_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, fanY_φ hr' hi', fanZ_φ hr' hi']
  by_cases h1 : r = 0 ∧ i < d
  · obtain ⟨rfl, hid⟩ := h1
    rw [ite_eq_left (Or.inl ⟨rfl, hid⟩), ite_eq_right (by omega), (𝔊).Ja_φ hr hid P.d_lt_c.le,
      (𝔊).J_u, add_zero, add_zero]
  · have hJa : (𝔊).Ja 0 ((𝔊).φ r i) = 0 := (𝔊).Ja_φ_eq_zero (by omega)
    rw [hJa, map_zero, map_zero, zero_add]
    by_cases h2 : 0 < r ∧ i + 1 + r = d
    · rw [ite_eq_left (Or.inr h2), ite_eq_left h2, zero_add]
    · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right h2, add_zero]
      cases r with
      | zero => exact P.Sc_gap hr' (by omega) hi'
      | succ r =>
        by_cases h3 : i + (r + 2) < d
        · exact P.Sc_head h3
        · exact P.Sc_gap hr' (by omega) hi'

/-- `J^* S^c = f(t) J^*`. -/
theorem Ja_Sc : (𝔊).Ja 0 ∘L ((𝔊).S ^ c) = aeval t f ∘L (𝔊).Ja 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : (𝔊).Ja 0 (((𝔊).S ^ c) x) = (𝔊).Ja 0 (((𝔊).S ^ c) ((𝔊).J 0 ((𝔊).Ja 0 x))) := by
    conv_lhs => rw [P.Sc_eq]
    rw [_root_.add_apply, _root_.add_apply, map_add, map_add, Ja_fanY, P.Ja_fanZ, add_zero,
      add_zero]
    rfl
  exact h1.trans (P.compress _)

/-- `(S^*)^c J = J f(t)^*`. -/
theorem adjoint_pow_comp_J :
    (adjoint (𝔊).S ^ c) ∘L (𝔊).J 0 = (𝔊).J 0 ∘L adjoint (aeval t f) := by
  have h2 := congrArg adjoint P.Ja_Sc
  have hJa : adjoint ((𝔊).Ja 0) = (𝔊).J 0 := by
    rw [← (𝔊).adjoint_J 0, ContinuousLinearMap.adjoint_adjoint]
  have hpow : adjoint ((𝔊).S ^ c) = adjoint (𝔊).S ^ c := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hJa, hpow] at h2
  exact h2

/-! ### The norm of `S^c` -/

/-- `‖J f(t) J^* + Y‖ ≤ max{1, ‖f(t)‖}`: the two terms have orthogonal domains and orthogonal
ranges. -/
theorem norm_main_le :
    ‖(𝔊).J 0 ∘L aeval t f ∘L (𝔊).Ja 0 + fanY t e f ρ u c‖ ≤ max 1 ‖aeval t f‖ := by
  have hm1 : 1 ≤ max 1 ‖aeval t f‖ := le_max_left _ _
  have hmf : ‖aeval t f‖ ≤ max 1 ‖aeval t f‖ := le_max_right _ _
  generalize max 1 ‖aeval t f‖ = m at hm1 hmf ⊢
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
  obtain ⟨v, hv⟩ : ∃ v, (𝔊).Ja 0 x = v := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, x - (𝔊).J 0 v = y := ⟨_, rfl⟩
  have hJay : (𝔊).Ja 0 y = 0 := by rw [← hy, map_sub, P.Ja_J, hv, sub_self]
  have hYx : fanY t e f ρ u c x = fanY t e f ρ u c y := by
    rw [← hy, map_sub, fanY_J P.d_pos P.d_lt_c, sub_zero]
  have hx : x = (𝔊).J 0 v + y := by rw [← hy]; abel
  have hnx : ‖x‖ * ‖x‖ = ‖v‖ * ‖v‖ + ‖y‖ * ‖y‖ := by
    have h0 : ⟪(𝔊).J 0 v, y⟫_ℂ = 0 := by rw [(𝔊).inner_J_left, hJay, inner_zero_right]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ((𝔊).J 0 v) y h0
    rwa [← hx, (𝔊).norm_J P.d_pos P.d_lt_c.le] at h
  have hM : ‖(𝔊).J 0 (aeval t f v) + fanY t e f ρ u c y‖ * ‖(𝔊).J 0 (aeval t f v) +
      fanY t e f ρ u c y‖ = ‖(𝔊).J 0 (aeval t f v)‖ * ‖(𝔊).J 0 (aeval t f v)‖ +
        ‖fanY t e f ρ u c y‖ * ‖fanY t e f ρ u c y‖ := by
    have h0 : ⟪(𝔊).J 0 (aeval t f v), fanY t e f ρ u c y⟫_ℂ = 0 := by
      rw [(𝔊).inner_J_left, Ja_fanY, inner_zero_right]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  have h1 : ‖(𝔊).J 0 (aeval t f v)‖ ≤ m * ‖v‖ :=
    ((𝔊).norm_J_le 0 _).trans (((aeval t f).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hmf (norm_nonneg _)))
  have h2 : ‖fanY t e f ρ u c y‖ ≤ m * ‖y‖ :=
    ((fanY t e f ρ u c).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (norm_fanY_le.trans hm1) (norm_nonneg _))
  have e1 : ((𝔊).J 0 ∘L aeval t f ∘L (𝔊).Ja 0 + fanY t e f ρ u c) x =
      (𝔊).J 0 (aeval t f v) + fanY t e f ρ u c y := by
    rw [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv, hYx]
  rw [e1]
  have h3 : ‖(𝔊).J 0 (aeval t f v) + fanY t e f ρ u c y‖ ^ 2 ≤ (m * ‖x‖) ^ 2 := by
    have h4 := mul_self_le_mul_self (norm_nonneg _) h1
    have h5 := mul_self_le_mul_self (norm_nonneg _) h2
    have h6 : m * ‖x‖ * (m * ‖x‖) = m * ‖v‖ * (m * ‖v‖) + m * ‖y‖ * (m * ‖y‖) := by
      linear_combination (m * m) * hnx
    rw [sq, sq, hM, h6]
    exact add_le_add h4 h5
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h3

/-- `‖S^c‖ ≤ max{1, ‖f(t)‖} + κ (u + C u²) + d C u`. -/
theorem norm_Sc_le :
    ‖(𝔊).S ^ c‖ ≤ max 1 ‖aeval t f‖ +
      (κ t e * (u + 2 * (1 + l1 f) * u ^ 2) + d * (2 * (1 + l1 f) * u)) := by
  have hdec : (𝔊).S ^ c = ((𝔊).J 0 ∘L aeval t f ∘L (𝔊).Ja 0 + fanY t e f ρ u c) +
      ((((𝔊).S ^ c) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L aeval t f) ∘L (𝔊).Ja 0 + fanZ t e f ρ u c) := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h := DFunLike.congr_fun P.Sc_eq x
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply] at h ⊢
    rw [h]
    abel
  have hκ : 0 ≤ κ t e * (u + 2 * (1 + l1 f) * u ^ 2) := by
    have := l1_nonneg f
    have := P.u_pos
    have := κ_nonneg (t := t) (e := e)
    positivity
  have h1 : ‖(((𝔊).S ^ c) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L aeval t f) ∘L (𝔊).Ja 0‖ ≤
      κ t e * (u + 2 * (1 + l1 f) * u ^ 2) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul P.norm_Sc_J_sub_le norm_Ja_le_one (norm_nonneg _) hκ).trans (by rw [mul_one]))
  rw [hdec]
  exact (norm_add_le _ _).trans (add_le_add P.norm_main_le
    ((norm_add_le _ _).trans (add_le_add h1 P.norm_fanZ_le)))

/-- `1 ≤ ‖S^c‖`, since `S^c φ_{0,d} = φ_{1,d}` (here `d ≥ 2` is used). -/
theorem one_le_norm_Sc : 1 ≤ ‖(𝔊).S ^ c‖ := by
  have h1 := P.Sc_gap (r := 0) P.d_pos (i := d) (by omega) P.d_lt_c
  have h2 := ((𝔊).S ^ c).le_opNorm ((𝔊).φ 0 d)
  rw [h1, (𝔊).norm_φ (show 1 < d from P.two_le) P.d_lt_c, (𝔊).norm_φ P.d_pos P.d_lt_c,
    mul_one] at h2
  exact h2

/-- `‖f(t)‖ ≤ ‖S^c‖`, since the compression of `S^c` to `J K` is `f(t)`. -/
theorem norm_aeval_le_norm_Sc : ‖aeval t f‖ ≤ ‖(𝔊).S ^ c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [← P.compress v]
  calc ‖(𝔊).Ja 0 (((𝔊).S ^ c) ((𝔊).J 0 v))‖ ≤ ‖((𝔊).S ^ c) ((𝔊).J 0 v)‖ := (𝔊).norm_Ja_le 0 _
    _ ≤ ‖(𝔊).S ^ c‖ * ‖(𝔊).J 0 v‖ := ((𝔊).S ^ c).le_opNorm _
    _ ≤ ‖(𝔊).S ^ c‖ * ‖v‖ := mul_le_mul_of_nonneg_left ((𝔊).norm_J_le 0 v) (norm_nonneg _)

/-! ### The boundary sum -/

/-- A bound for the chain vectors in the columns which occur in the recursions; it does not depend on
`c`. -/
theorem norm_h_le (r : ℕ) :
    ∀ i : ℕ, i + r ≤ 2 * d → ‖(𝔊).h r i‖ ≤ (1 + l1 f) ^ r * (κ' t e + 2) := by
  have hl := l1_nonneg f
  have hκ := κ'_nonneg (t := t) (e := e)
  have hu := P.u_pos
  have hu1 := P.u_le
  have hu2 : 2 * u ^ 2 ≤ 2 := by nlinarith
  induction r with
  | zero =>
    intro i hi
    rw [pow_zero, one_mul]
    by_cases hid : i < d
    · rw [P.h_zero hid]
      exact ((𝔊).norm_J_le 0 _).trans ((P.block.norm_pow_e_le i).trans (by linarith))
    · rw [P.h_gap 0 (by omega)]
      exact (P.norm_g_le 0 (by omega)).trans (by linarith)
  | succ r ih =>
    intro i hi
    have hA : 1 ≤ (1 + l1 f) ^ r := one_le_pow₀ (by linarith)
    have hB : 2 ≤ (1 + l1 f) ^ r * (κ' t e + 2) := by nlinarith
    have hlB : 0 ≤ l1 f * ((1 + l1 f) ^ r * (κ' t e + 2)) := by positivity
    have e1 : (1 + l1 f) ^ (r + 1) * (κ' t e + 2) =
        (1 + l1 f) ^ r * (κ' t e + 2) + l1 f * ((1 + l1 f) ^ r * (κ' t e + 2)) := by ring
    rw [e1]
    by_cases hid : i + (r + 1) < d
    · rw [P.h_head hid]
      have h1 : ‖psum d f (fun k => (𝔊).h r (i + k))‖ ≤
          l1 f * ((1 + l1 f) ^ r * (κ' t e + 2)) :=
        norm_psum_le d f _ fun k hk => ih (i + k) (by omega)
      have h2 : ‖(u : ℂ) • (𝔊).φ (r + 1) i‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hu.le]
        have := (𝔊).norm_φ_le (r + 1) i
        have := norm_nonneg ((𝔊).φ (r + 1) i)
        nlinarith
      have h3 := norm_add_le (psum d f (fun k => (𝔊).h r (i + k))) ((u : ℂ) • (𝔊).φ (r + 1) i)
      linarith
    · rw [P.h_gap (r + 1) (by omega)]
      have := P.norm_g_le (r + 1) (i := i) (by omega)
      linarith

/-- The copy head contributes at most `2 κ u²` to the boundary sum. -/
theorem βhead_zero_le : (𝔊).βhead 0 ≤ κ t e * (2 * u ^ 2) := by
  have h : (𝔊).βhead 0 = ‖coord t e (d - 1)‖ * (u ^ 2 * ρ ^ d) / 1 :=
    (𝔊).βhead_copy fan_head_zero
  have h1 : u ^ 2 * ρ ^ d ≤ 2 * u ^ 2 := by
    have := P.ρ_pow_le (i := d) (by omega)
    nlinarith [sq_nonneg u]
  rw [h, div_one]
  exact mul_le_mul (norm_coord_le_κ _) h1 (mul_nonneg (sq_nonneg u) (pow_nonneg P.ρ_pos.le _))
    κ_nonneg

/-- The head of a row `r + 1 ≥ 1` contributes at most `C u` to the boundary sum. -/
theorem βhead_succ_le {r : ℕ} (hr : r + 1 < d) : (𝔊).βhead (r + 1) ≤ 2 * (1 + l1 f) * u := by
  have hu := P.u_pos
  have h : (𝔊).βhead (r + 1) = 1 / u * ‖(𝔊).g (r + 1) (d - (r + 2) + 1) -
      psum d f (fun j => (𝔊).h (r + 1 - 1) (d - (r + 2) + 1 + j))‖ :=
    (𝔊).βhead_recur (fan_head_succ r)
  have h1 : ‖(𝔊).g (r + 1) (d - (r + 2) + 1)‖ ≤ 2 * u ^ 2 := P.norm_g_le _ (by omega)
  have h2 : ‖psum d f (fun j => (𝔊).h (r + 1 - 1) (d - (r + 2) + 1 + j))‖ ≤
      l1 f * (2 * u ^ 2) := by
    rw [Nat.add_sub_cancel, psum_congr_of_coeff_zero d P.coeff_zero
      (F' := fun j => (𝔊).g r (d - (r + 2) + 1 + j)) (fun j hj _ => P.h_gap r (by omega))]
    exact norm_psum_le d f _ fun j hj => P.norm_g_le r (by omega)
  have h3 := norm_sub_le ((𝔊).g (r + 1) (d - (r + 2) + 1))
    (psum d f (fun j => (𝔊).h (r + 1 - 1) (d - (r + 2) + 1 + j)))
  rw [h, one_div, inv_mul_le_iff₀ hu]
  nlinarith

/-- The boundary sum (2.7) of the grid of Proposition A.5:
`β ≤ d (2 κ u² + C u) + d (1 + |f|₁)^d (κ' + 2) / (u² ρ^{c-1})`. -/
theorem β_le :
    (𝔊).β ≤ d * (κ t e * (2 * u ^ 2) + 2 * (1 + l1 f) * u) +
      d * ((1 + l1 f) ^ d * (κ' t e + 2) / (u ^ 2 * ρ ^ (c - 1))) := by
  have hβ : (𝔊).β = ∑ r ∈ Finset.range d, (𝔊).βhead r +
      ∑ r ∈ Finset.range (d - 1), ‖(𝔊).h (r + 1) 0‖ / (u ^ 2 * ρ ^ (c - 1)) := rfl
  have hu := P.u_pos
  have hgap : 0 < u ^ 2 * ρ ^ (c - 1) := mul_pos (pow_pos hu 2) (pow_pos P.ρ_pos _)
  have hl := l1_nonneg f
  have hκ := κ_nonneg (t := t) (e := e)
  have hκ' := κ'_nonneg (t := t) (e := e)
  have hH : 0 ≤ (1 + l1 f) ^ d * (κ' t e + 2) / (u ^ 2 * ρ ^ (c - 1)) :=
    div_nonneg (by positivity) hgap.le
  rw [hβ]
  refine add_le_add ?_ ?_
  · calc ∑ r ∈ Finset.range d, (𝔊).βhead r
        ≤ ∑ r ∈ Finset.range d, (κ t e * (2 * u ^ 2) + 2 * (1 + l1 f) * u) :=
          Finset.sum_le_sum fun r hr => by
            have h1 : 0 ≤ 2 * (1 + l1 f) * u := by positivity
            have h2 : 0 ≤ κ t e * (2 * u ^ 2) := by positivity
            cases r with
            | zero =>
              have := P.βhead_zero_le
              linarith
            | succ r =>
              have := P.βhead_succ_le (Finset.mem_range.1 hr)
              linarith
      _ = d * (κ t e * (2 * u ^ 2) + 2 * (1 + l1 f) * u) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · calc ∑ r ∈ Finset.range (d - 1), ‖(𝔊).h (r + 1) 0‖ / (u ^ 2 * ρ ^ (c - 1))
        ≤ ∑ r ∈ Finset.range (d - 1),
            (1 + l1 f) ^ d * (κ' t e + 2) / (u ^ 2 * ρ ^ (c - 1)) :=
          Finset.sum_le_sum fun r hr => by
            have hr' := Finset.mem_range.1 hr
            refine div_le_div_of_nonneg_right ((P.norm_h_le (r + 1) 0 (by omega)).trans ?_)
              hgap.le
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by linarith) (by omega)) (by linarith)
      _ = ((d - 1 : ℕ) : ℝ) * ((1 + l1 f) ^ d * (κ' t e + 2) / (u ^ 2 * ρ ^ (c - 1))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ d * ((1 + l1 f) ^ d * (κ' t e + 2) / (u ^ 2 * ρ ^ (c - 1))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) hH

end FanPar

end Subset
