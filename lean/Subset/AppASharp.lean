/-
Appendix A of `subset.tex`, proof of Theorem A.3(c): the two-sided estimate of `‖S^c‖` for the grid of
Proposition A.2 with standard parameters.

* `affGrid_norm_Sc_upper` : "The upper bound in (c)";
* `affGrid_norm_Sc_lower` : "The lower bound in (c)", for a fixed `k < m` and a point `z` of the circle,
  with the explicit error `(j+1) 2^{j+1} / √d` for `‖q(F_d)^{j+1} v_d − q(z)^{j+1} v_d‖`.
-/

import Subset.AppAStep
import Subset.AppASharpU
import Subset.AppASharpL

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

variable {t : K →L[ℂ] K} {e : K} {α β : ℂ} {ρ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "hh" => d + 1
local notation "𝔊" => affGrid t e α β 2 ρ Γ m γ c
local notation "𝔄'" => affA' t e α β 2 ρ Γ m γ c
local notation "𝔏" => affL t e α β 2 ρ Γ m γ c

/-- **The upper bound in Theorem A.3(c)** for one conversion step with standard parameters:
with `r' = |α| + |β|`,
`‖S^c‖ ≤ max{‖q(t)‖, (16 + r'²[1/(d+1)² + 1/(1 − (r'/4)²)])^{1/2}} + η + 2/(d+1)`. -/
theorem affGrid_norm_Sc_upper (hb : IsBlock t e) {η δ B : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hαβ : ‖α‖ + ‖β‖ ≤ 2) (h : StdPar t e ρ Γ m γ c η δ B) :
    ‖(𝔊).S ^ c‖ ≤ max ‖aeval t (C α + C β * X)‖
      (Real.sqrt (16 + (‖α‖ + ‖β‖) ^ 2 *
        (1 / (((d : ℕ) : ℝ) + 1) ^ 2 + 1 / (1 - ((‖α‖ + ‖β‖) / 4) ^ 2))))
      + η + 2 / (((d : ℕ) : ℝ) + 1) := by
  have P : AffPar t e α β 2 ρ Γ m γ c :=
    ⟨hb, hαβ, one_le_two, h.one_lt_ρ, h.Γ_pos, h.one_le_m, h.γ_pos, h.c_ge⟩
  have O := affine_conversion_standard (α := α) (β := β) hb hη hη1 hαβ h
  have hc := h.c_ge
  have hdc : d ≤ c := by omega
  have hd0 : (0 : ℝ) ≤ ((d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hκ' := κ'_nonneg (t := t) (e := e)
  have hΓ0 := h.Γ_pos
  have hγ : γ * ρ ^ d ≤ Γ := by
    have h1 := mul_le_mul_of_nonneg_left h.ρ_pow h.γ_pos.le
    linarith [h.γΓ]
  have hm1 := h.one_le_m
  set n : ℕ := m - 1 with hn
  have hmn : m = n + 1 := by omega
  have h2m : (2 : ℝ) ^ m = 2 * 2 ^ n := by rw [hmn, pow_succ]; ring
  have hG : convG Γ (2 * 2) m = Γ * 4 ^ n := by
    rw [convG, ← hn]; norm_num
  have hGpos : 0 < Γ * 4 ^ n := by positivity
  have hmb : 4 * (((d : ℕ) : ℝ) + 1) * (κ' t e + 1) ≤ Γ * 2 ^ m := h.m_big
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have hbig : (2 : ℝ) ^ m * (κ' t e + 1) * (((d : ℕ) : ℝ) + 1) ≤ Γ * 4 ^ n := by
    rw [h2m] at hmb ⊢
    have h1 := mul_le_mul_of_nonneg_right hmb (show (0 : ℝ) ≤ 2 ^ n by positivity)
    rw [h4]
    nlinarith
  set R : ℝ := ‖α‖ + ‖β‖ with hR
  have hR0 : 0 ≤ R := by positivity
  have hden : 0 < 1 - (R / 4) ^ 2 := by nlinarith
  set u : ℝ := 1 / (1 - (R / 4) ^ 2) with hu
  have hu0 : 0 ≤ u := by positivity
  set Cb : ℝ := R ^ (2 * m) * (κ' t e + 1) ^ 2 + (Γ * 4 ^ n) ^ 2 * u with hCb
  have hC0 : 0 ≤ Cb := by positivity
  have hΥ : ‖(𝔊).Υ hh m‖ ≤ Real.sqrt Cb := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have h1 := norm_sq_affΥ_le P hγ h.Γ_le (by linarith) hm1
      le_rfl x
    rw [hG] at h1
    have e : ((2 : ℝ) * 2) = 4 := by norm_num
    rw [e] at h1
    have h2 : ‖(𝔊).Υ hh m x‖ ^ 2 ≤ (Real.sqrt Cb * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC0]; exact h1
    exact (abs_le_of_sq_le_sq' h2 (by positivity)).2
  have hratio : R ^ m * (κ' t e + 1) / (Γ * 4 ^ n) ≤ 1 / (((d : ℕ) : ℝ) + 1) := by
    rw [div_le_div_iff₀ hGpos (by positivity)]
    have hRp : R ^ m ≤ 2 ^ m := pow_le_pow_left₀ hR0 hαβ _
    have h1 : R ^ m * (κ' t e + 1) * (((d : ℕ) : ℝ) + 1) ≤
        2 ^ m * (κ' t e + 1) * (((d : ℕ) : ℝ) + 1) := by gcongr
    linarith
  have hlast : (R * ‖(𝔊).Υ hh m‖ / (Γ * 4 ^ n)) ^ 2 ≤
      R ^ 2 * (1 / (((d : ℕ) : ℝ) + 1) ^ 2 + u) := by
    have h1 : R * ‖(𝔊).Υ hh m‖ / (Γ * 4 ^ n) ≤ R * Real.sqrt Cb / (Γ * 4 ^ n) := by gcongr
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
    rw [div_pow, mul_pow, Real.sq_sqrt hC0, hCb]
    have e : R ^ 2 * (R ^ (2 * m) * (κ' t e + 1) ^ 2 + (Γ * 4 ^ n) ^ 2 * u) /
        (Γ * 4 ^ n) ^ 2 = R ^ 2 * ((R ^ m * (κ' t e + 1) / (Γ * 4 ^ n)) ^ 2 + u) := by
      field_simp
      ring
    rw [e]
    have h3 := pow_le_pow_left₀ (by positivity) hratio 2
    have e2 : (1 / (((d : ℕ) : ℝ) + 1)) ^ 2 = 1 / (((d : ℕ) : ℝ) + 1) ^ 2 := by
      rw [div_pow, one_pow]
    rw [e2] at h3
    gcongr
  set N' : ℝ := Real.sqrt (16 + R ^ 2 * (1 / (((d : ℕ) : ℝ) + 1) ^ 2 + u)) with hN'
  have hRest : ‖𝔄' + 𝔏‖ ≤ N' := by
    refine (norm_affRest_le P).trans (Real.sqrt_le_sqrt ?_)
    rw [hG]
    have e : ((2 : ℝ) * 2) ^ 2 = 16 := by norm_num
    rw [e]
    linarith
  have hJaL : ‖(𝔊).Ja 0 ∘L 𝔏‖ ≤ 2 / (((d : ℕ) : ℝ) + 1) := by
    refine (norm_Ja_affL_le P).trans ?_
    rw [hG, div_le_div_iff₀ hGpos (by positivity)]
    have e : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [e]
    have : (0 : ℝ) ≤ 2 ^ m * (((d : ℕ) : ℝ) + 1) := by positivity
    nlinarith
  set q : K →L[ℂ] K := aeval t (C α + C β * X) with hq
  have hMx0 : 0 ≤ max ‖q‖ N' := le_max_of_le_left (norm_nonneg _)
  have hJaJ : ∀ v : K, (𝔊).Ja 0 ((𝔊).J 0 v) = v := fun v => (𝔊).Ja_J (Nat.succ_pos _) hdc v
  have hnJ : ∀ v : K, ‖(𝔊).J 0 v‖ = ‖v‖ := fun v => (𝔊).norm_J (Nat.succ_pos _) hdc v
  have hS : ∀ x : (𝔊).E, ((𝔊).S ^ c) x =
      ((𝔊).S ^ c) ((𝔊).J 0 ((𝔊).Ja 0 x)) + (𝔄' + 𝔏) x := fun x => by
    conv_lhs => rw [affGrid_Sc_eq P]
    rw [_root_.add_apply, _root_.add_apply, _root_.add_apply, add_assoc]
    rfl
  have hRJ : ∀ v : K, (𝔄' + 𝔏) ((𝔊).J 0 v) = 0 := fun v => by
    have := hS ((𝔊).J 0 v)
    rw [hJaJ] at this
    exact left_eq_add.1 this
  have hpy : ∀ (a : K) (y : (𝔊).E), ‖(𝔊).J 0 a + (y - (𝔊).J 0 ((𝔊).Ja 0 y))‖ ^ 2 =
      ‖a‖ ^ 2 + ‖y - (𝔊).J 0 ((𝔊).Ja 0 y)‖ ^ 2 := fun a y => by
    have h0 : ⟪(𝔊).J 0 a, y - (𝔊).J 0 ((𝔊).Ja 0 y)⟫_ℂ = 0 := by
      rw [(𝔊).inner_J_left, map_sub, hJaJ, sub_self, inner_zero_right]
    rw [@norm_add_sq ℂ, h0, hnJ]
    simp
  have hsplit : ∀ y : (𝔊).E, ‖y‖ ^ 2 = ‖(𝔊).Ja 0 y‖ ^ 2 + ‖y - (𝔊).J 0 ((𝔊).Ja 0 y)‖ ^ 2 :=
    fun y => by
      have := hpy ((𝔊).Ja 0 y) y
      rwa [add_sub_cancel] at this
  have hperp : ∀ y : (𝔊).E, ‖y - (𝔊).J 0 ((𝔊).Ja 0 y)‖ ≤ ‖y‖ := fun y => by
    have h1 := hsplit y
    have h2 : ‖y - (𝔊).J 0 ((𝔊).Ja 0 y)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(𝔊).Ja 0 y‖]
    exact (abs_le_of_sq_le_sq' h2 (norm_nonneg _)).2
  have hη' : (0 : ℝ) ≤ 2 / (((d : ℕ) : ℝ) + 1) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  set v : K := (𝔊).Ja 0 x with hv
  set x2 : (𝔊).E := x - (𝔊).J 0 v with hx2
  have hx := hsplit x
  have hvx : ‖v‖ ≤ ‖x‖ := (𝔊).norm_Ja_le 0 x
  have hx2x : ‖x2‖ ≤ ‖x‖ := hperp x
  have hRx : (𝔄' + 𝔏) x = (𝔄' + 𝔏) x2 := by rw [hx2, map_sub, hRJ, sub_zero]
  set y : (𝔊).E := (𝔄' + 𝔏) x2 with hy
  have hyn : ‖y‖ ≤ N' * ‖x2‖ := ContinuousLinearMap.le_of_opNorm_le _ hRest x2
  have hJay : ‖(𝔊).Ja 0 y‖ ≤ 2 / (((d : ℕ) : ℝ) + 1) * ‖x2‖ := by
    have h0 : (𝔊).Ja 0 (𝔄' x2) = 0 := DFunLike.congr_fun Ja_affA' x2
    have e : (𝔊).Ja 0 y = ((𝔊).Ja 0 ∘L 𝔏) x2 := by
      rw [hy, _root_.add_apply, map_add, h0, zero_add]; rfl
    rw [e]
    exact ContinuousLinearMap.le_of_opNorm_le _ hJaL x2
  have hw1 : ‖((𝔊).S ^ c) ((𝔊).J 0 v) - (𝔊).J 0 (q v)‖ ≤ η * ‖v‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ O.pow_inter v
  have hM : ‖(𝔊).J 0 (q v) + (y - (𝔊).J 0 ((𝔊).Ja 0 y))‖ ≤ max ‖q‖ N' * ‖x‖ := by
    have h1 := hpy (q v) y
    have h2 : ‖q v‖ ≤ max ‖q‖ N' * ‖v‖ :=
      (q.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have h3 : ‖y - (𝔊).J 0 ((𝔊).Ja 0 y)‖ ≤ max ‖q‖ N' * ‖x2‖ :=
      (hperp y).trans (hyn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    have h4 : ‖(𝔊).J 0 (q v) + (y - (𝔊).J 0 ((𝔊).Ja 0 y))‖ ^ 2 ≤ (max ‖q‖ N' * ‖x‖) ^ 2 := by
      rw [h1, mul_pow, hx]
      have a1 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have a2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      rw [mul_pow] at a1 a2
      linarith
    exact (abs_le_of_sq_le_sq' h4 (by positivity)).2
  have e : ((𝔊).S ^ c) x = ((𝔊).J 0 (q v) + (y - (𝔊).J 0 ((𝔊).Ja 0 y))) +
      (((𝔊).S ^ c) ((𝔊).J 0 v) - (𝔊).J 0 (q v)) + (𝔊).J 0 ((𝔊).Ja 0 y) := by
    rw [hS x, hRx]; abel
  rw [e]
  have t1 := norm_add_le (((𝔊).J 0 (q v) + (y - (𝔊).J 0 ((𝔊).Ja 0 y))) +
      (((𝔊).S ^ c) ((𝔊).J 0 v) - (𝔊).J 0 (q v))) ((𝔊).J 0 ((𝔊).Ja 0 y))
  have t2 := norm_add_le ((𝔊).J 0 (q v) + (y - (𝔊).J 0 ((𝔊).Ja 0 y)))
      (((𝔊).S ^ c) ((𝔊).J 0 v) - (𝔊).J 0 (q v))
  rw [hnJ] at t1
  have t3 := mul_le_mul_of_nonneg_left hvx hη.le
  have t4 := mul_le_mul_of_nonneg_left hx2x hη'
  rw [add_mul, add_mul]
  linarith

/-- **The lower bound in Theorem A.3(c)** for one conversion step with standard parameters: for
`k < m` and `|z| = 1`,
`‖S^c‖² ≥ 16 + Σ_{j<k} 16^{-j} (|q(z)|^{j+1} − (j+1) 2^{j+1}/√d)₊²`. -/
theorem affGrid_norm_Sc_lower (hb : IsBlock t e) {η δ B : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hαβ : ‖α‖ + ‖β‖ ≤ 2) (h : StdPar t e ρ Γ m γ c η δ B) (k : ℕ) (hk : k + 1 ≤ m) (z : ℂ)
    (hz : ‖z‖ = 1) :
    Real.sqrt (16 + ∑ j ∈ Finset.range k, (1 / 16 : ℝ) ^ j *
      (max 0 (‖α + β * z‖ ^ (j + 1)
        - ((j : ℝ) + 1) * 2 ^ (j + 1) / Real.sqrt ((d : ℕ) : ℝ))) ^ 2) ≤ ‖(𝔊).S ^ c‖ := by
  have P : AffPar t e α β 2 ρ Γ m γ c :=
    ⟨hb, hαβ, one_le_two, h.one_lt_ρ, h.Γ_pos, h.one_le_m, h.γ_pos, h.c_ge⟩
  have hc := h.c_ge
  have hdc : d ≤ c := by omega
  have hd : 0 < d := P.d_pos
  have hκ' := κ'_nonneg (t := t) (e := e)
  have hm2 : 2 ≤ m := by
    by_contra hcon
    have hm1 : m = 1 := by have := h.one_le_m; omega
    have hmb := h.m_big
    rw [hm1, pow_one] at hmb
    have hd1 : (1 : ℝ) ≤ ((d : ℕ) : ℝ) := by exact_mod_cast hd
    nlinarith [h.Γ_le, h.Γ_pos]
  have h44 : ((2 * 2 : ℝ) : ℂ) = 4 := by norm_num
  have hstep : ∀ s, 1 ≤ s → s < m →
      ((𝔊).S ^ c) (affHead t e α β 2 ρ Γ m γ c s z) = (4 : ℂ) • affHead t e α β 2 ρ Γ m γ c (s + 1) z :=
    fun s hs1 hs => by rw [affGrid_Sc_affHead P hs1 hs, h44]
  have h4 : 4 ≤ ‖(𝔊).S ^ c‖ := by
    have h1 := ((𝔊).S ^ c).le_opNorm (affHead t e α β 2 ρ Γ m γ c (m - 1) z)
    rw [hstep (m - 1) (by omega) (by omega), norm_smul, norm_affHead (by omega) hdc hz hd,
      norm_affHead (by omega) hdc hz hd, mul_one, mul_one] at h1
    simpa using h1
  have key := sq_norm_ge_of_column ((𝔊).S ^ c) (fun j => affHead t e α β 2 ρ Γ m γ c (m - j) z) k
    (fun i _ => norm_affHead (Nat.sub_le _ _) hdc hz hd)
    (fun i hi j hj hij => inner_affHead_ne (Nat.sub_le _ _) hdc z (by omega))
    (fun j hj => by
      have e1 : m - j = m - (j + 1) + 1 := by omega
      show ((𝔊).S ^ c) (affHead t e α β 2 ρ Γ m γ c (m - (j + 1)) z) = _
      rw [hstep (m - (j + 1)) (by omega) (by omega), e1]) h4
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, le_trans (add_le_add_right
    (Finset.sum_le_sum fun j hj => ?_) _) key⟩
  have hj' := Finset.mem_range.1 hj
  show _ ≤ ‖⟪affHead t e α β 2 ρ Γ m γ c (m - j) z, ((𝔊).S ^ c) (affHead t e α β 2 ρ Γ m γ c m z)⟫_ℂ‖ ^ 2
  rw [norm_inner_affHead_Sc P z j (by omega)]
  have hG : convG Γ (2 * 2) (m - j) / convG Γ (2 * 2) m = (1 / 4 : ℝ) ^ j := by
    have e1 : m - 1 = (m - j - 1) + j := by omega
    have hΓ := h.Γ_pos.ne'
    rw [convG, convG, e1, pow_add, one_div, inv_pow]
    have h4j : ((2 : ℝ) * 2) ^ j = 4 ^ j := by norm_num
    rw [h4j]
    field_simp
  have hb1 := norm_inner_circV_pow_sub_le (K := K) hαβ hz hd (j + 1)
  have hb2 : ‖α + β * z‖ ^ (j + 1) - ((j : ℝ) + 1) * 2 ^ (j + 1) / Real.sqrt ((d : ℕ) : ℝ) ≤
      ‖⟪circV K z, (affQ K α β ^ (j + 1)) (circV K z)⟫_ℂ‖ := by
    have h1 := norm_sub_norm_le ((α + β * z) ^ (j + 1))
      (⟪circV K z, (affQ K α β ^ (j + 1)) (circV K z)⟫_ℂ)
    rw [norm_sub_rev, norm_pow] at h1
    push_cast at hb1
    linarith
  have hb3 : max 0 (‖α + β * z‖ ^ (j + 1) - ((j : ℝ) + 1) * 2 ^ (j + 1) / Real.sqrt ((d : ℕ) : ℝ)) ≤
      ‖⟪circV K z, (affQ K α β ^ (j + 1)) (circV K z)⟫_ℂ‖ := max_le (norm_nonneg _) hb2
  rw [hG, mul_pow]
  have e16 : ((1 / 4 : ℝ) ^ j) ^ 2 = (1 / 16) ^ j := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e16]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) hb3 2) (by positivity)

end Subset
