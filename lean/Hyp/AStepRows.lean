/-
Fans in a row system: a copy row followed by shade rows of decreasing head lengths.
General facts about the chain vectors, the row errors `rerr` and `S ^ per` on the rows of a fan.
(Used by both step constructions, `Hyp.AStep` and `Hyp.CStep`.)
-/

import Hyp.RowLow

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg IsBlock Alg2)

/-! ### Small general facts -/

theorem Rows.norm_real_smul_φ_le (P : Rows) {x : ℝ} (hx : 0 ≤ x) (r l : ℕ) :
    ‖((x : ℝ) : ℂ) • P.φ r l‖ ≤ x := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hx]
  exact mul_le_of_le_one_right hx (P.norm_φ_le r l)

/-- $`\|cX\|_1 = |c|`. -/
theorem l1_C_mul_X (c : ℂ) : l1 (C c * X) = ‖c‖ := by
  rw [l1_C_mul, ← pow_one (X : ℂ[X]), l1_X_pow, mul_one]

theorem natDegree_C_mul_X_le (c : ℂ) : (C c * X).natDegree ≤ 1 :=
  (natDegree_C_mul_le c X).trans natDegree_X_le

theorem coeff_C_mul_X_zero (c : ℂ) : (C c * X).coeff 0 = 0 := by
  rw [coeff_C_mul_X, ite_eq_right (by omega)]

theorem aeval_C_mul_X_apply {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (t : K →L[ℂ] K) (c : ℂ) (v : K) : aeval t (C c * X) v = c • t v := by
  rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rfl

/-- A *fan* with base row $`r_0` in a row system for a block of size $`d`: row $`r_0` is a copy row
with scale $`\sigma`, the rows $`r_0 + j` for $`0 < j < d` are shade rows with head length
$`d - j`, polynomial $`N` and scale $`\Gamma`, where $`N(0) = 0` and $`\deg N \le d`, and all rows
of the fan have the gap scale $`\varepsilon`. Thus
$$`h_{r_0+j+1,l} = \sum_k N_k\,h_{r_0+j,l+k} + \Gamma\varphi_{r_0+j+1,l} \quad (j + 1 + l < d),`
and the heads of the fan carry $`\sigma\,\iota_{r_0}(N(t)^jt^le)` plus small terms. -/
@[blueprint]
structure Fan (P : Rows) (d r0 : ℕ) (sc : ℝ) (N : ℂ[X]) (Γ ε : ℝ) : Prop where
  /-- the fan fits into the rows: $`r_0 + d \le R` -/
  le : r0 + d ≤ P.R
  /-- row $`r_0` is a copy row with scale $`\sigma` -/
  base : P.kind r0 = .copy sc
  /-- the rows $`r_0 + j`, $`0 < j < d`, are shade rows with head length $`d - j`, polynomial $`N` and scale $`\Gamma` -/
  shade : ∀ j, 0 < j → j < d → P.kind (r0 + j) = .shade (d - j) N Γ
  /-- all rows of the fan have gap scale $`\varepsilon` -/
  eps : ∀ j, j < d → P.ε (r0 + j) = ε
  /-- $`N(0) = 0` -/
  coeff0 : N.coeff 0 = 0
  /-- $`\deg N \le d` -/
  deg : N.natDegree ≤ d

section Fan

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {d : ℕ}
variable (b : Blk t d) {P : Rows} {r0 : ℕ} {sc : ℝ} {N : ℂ[X]} {Γ ε : ℝ}

theorem Fan.hl_eq (F : Fan P d r0 sc N Γ ε) {j : ℕ} (hj : j < d) : P.hl d (r0 + j) = d - j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [Rows.hl, F.base]
  · simp [Rows.hl, F.shade j hj0 hj]

theorem Fan.sc_pos (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) : 0 < sc :=
  hP.copy_pos r0 sc F.base

theorem Fan.ε_pos (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) : 0 < ε := by
  have h := hP.ε_pos (r0 + 0)
  rwa [F.eps 0 hP.d_pos] at h

theorem Fan.Γ_pos (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) {j : ℕ} (hj0 : 0 < j) (hj : j < d) :
    0 < Γ :=
  (hP.shade_ok _ _ _ _ (F.shade j hj0 hj)).2.2

theorem Fan.hh_base (F : Fan P d r0 sc N Γ ε) {l : ℕ} (hl : l < d) :
    hh b P r0 l = (sc : ℂ) • ι b P r0 ((t ^ l) b.e) :=
  hh_copy b P (by have := F.le; omega) F.base hl

theorem Fan.hh_gap (F : Fan P d r0 sc N Γ ε) {j l : ℕ} (hj : j < d) (hl : d ≤ j + l) :
    hh b P (r0 + j) l = ((ε * P.ρ ^ l : ℝ) : ℂ) • P.φ (r0 + j) l := by
  rw [Hyp.hh_gap b P (by have := F.le; omega) (by rw [F.hl_eq hj]; omega), Rows.gapv, F.eps j hj]

theorem Fan.hh_step (F : Fan P d r0 sc N Γ ε) {j l : ℕ} (hjl : j + 1 + l < d) :
    hh b P (r0 + j + 1) l =
      psum N (fun k => hh b P (r0 + j) (l + k)) + (Γ : ℂ) • P.φ (r0 + j + 1) l :=
  hh_shade b P (r := r0 + j) (by have := F.le; omega)
    (F.shade (j + 1) (by omega) (by omega)) (i := l) (by omega)

/-- The gap vectors of a fan at the positions $`l \le 2d` are bounded by $`2\varepsilon`, if
$`\rho^{2d} \le 2`. -/
@[blueprint]
theorem Fan.norm_hh_gap_le (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) (hρ : P.ρ ^ (2 * d) ≤ 2)
    {j l : ℕ} (hj : j < d) (hl : d ≤ j + l) (hl2 : l ≤ 2 * d) : ‖hh b P (r0 + j) l‖ ≤ 2 * ε := by
  have hε0 := F.ε_pos hP
  have h2 : P.ρ ^ l ≤ 2 := (pow_le_pow_right₀ hP.ρ_ge hl2).trans hρ
  have h0 : 0 ≤ P.ρ ^ l := pow_nonneg (zero_le_one.trans hP.ρ_ge) l
  rw [F.hh_gap b hj hl]
  refine (P.norm_real_smul_φ_le (mul_nonneg hε0.le h0) _ _).trans ?_
  nlinarith

/-- A fan does not meet the copy of any row outside the fan. -/
theorem Fan.ιa_hh_eq_zero (F : Fan P d r0 sc N Γ ε) {r' : ℕ} (hr' : ∀ j, j < d → r' ≠ r0 + j) :
    ∀ j, j < d → ∀ i, ιa b P r' (hh b P (r0 + j) i) = 0 := by
  intro j
  induction j with
  | zero =>
    intro hd i
    have h0 : r' ≠ r0 := hr' 0 hd
    rcases Nat.lt_or_ge i d with h | h
    · rw [Nat.add_zero, F.hh_base b h, map_smul, ιa_ι_of_ne b P h0, smul_zero]
    · rw [F.hh_gap b hd (by omega), map_smul, ιa_φ_eq_zero b P (Or.inl (hr' 0 hd)), smul_zero]
  | succ j ih =>
    intro hj i
    rcases Nat.lt_or_ge (j + 1 + i) d with h | h
    · have e : hh b P (r0 + (j + 1)) i = _ := F.hh_step b h
      have hne : r' ≠ r0 + j + 1 := hr' (j + 1) hj
      rw [e, map_add, map_smul, map_psum, ιa_φ_eq_zero b P (Or.inl hne), smul_zero, add_zero,
        psum_congr N (fun k _ => ih (by omega) (i + k)), psum_zero]
    · rw [F.hh_gap b hj (by omega), map_smul, ιa_φ_eq_zero b P (Or.inl (hr' (j + 1) hj)), smul_zero]

/-- The chain vectors of a fan are bounded at the positions $`l \le 2d`:
$`\|h_{r_0+j,l}\| \le (\lambda + 1)^j(M + 1)` if $`\|N\|_1 \le \lambda`, where $`M` bounds the
vectors $`t^ie`. -/
@[blueprint]
theorem Fan.norm_hh_le (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) (hρ : P.ρ ^ (2 * d) ≤ 2)
    (hsc : sc ≤ 1) (hΓ : Γ ≤ 1) (hε : 2 * ε ≤ 1) {lam : ℝ} (hN : l1 N ≤ lam) :
    ∀ j, j < d → ∀ l, l ≤ 2 * d → ‖hh b P (r0 + j) l‖ ≤ (lam + 1) ^ j * (b.N + 1) := by
  have hlam : 0 ≤ lam := (l1_nonneg N).trans hN
  have hbN := b.N_nonneg
  have hgap : ∀ j, j < d → ∀ l, l ≤ 2 * d → d ≤ j + l → ‖hh b P (r0 + j) l‖ ≤ 1 :=
    fun j hj l hl hjl => (F.norm_hh_gap_le b hP hρ hj hjl hl).trans hε
  intro j
  induction j with
  | zero =>
    intro _ l hl
    rcases Nat.lt_or_ge l d with h | h
    · rw [Nat.add_zero, F.hh_base b h, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (F.sc_pos hP).le, pow_zero, one_mul]
      have h1 : ‖ι b P r0 ((t ^ l) b.e)‖ ≤ b.N := (norm_ι_le b P r0 _).trans (b.norm_pow_e_le l)
      have h2 := F.sc_pos hP
      nlinarith [norm_nonneg (ι b P r0 ((t ^ l) b.e))]
    · have h1 := hgap 0 hP.d_pos l hl (by omega)
      rw [pow_zero, one_mul]
      linarith
  | succ j ih =>
    intro hj l hl
    have h1 : 1 ≤ (lam + 1) ^ j * (b.N + 1) := by
      have : 1 ≤ (lam + 1) ^ j := one_le_pow₀ (by linarith)
      nlinarith
    rcases Nat.lt_or_ge (j + 1 + l) d with h | h
    · have hΓ0 := F.Γ_pos hP (j := j + 1) (by omega) hj
      have e : hh b P (r0 + (j + 1)) l = _ := F.hh_step b h
      rw [e]
      have hps : ‖psum N (fun k => hh b P (r0 + j) (l + k))‖ ≤ l1 N * ((lam + 1) ^ j * (b.N + 1)) :=
        norm_psum_le N _ fun k hk _ => ih (by omega) (l + k) (by have := F.deg; omega)
      calc ‖psum N (fun k => hh b P (r0 + j) (l + k)) + (Γ : ℂ) • P.φ (r0 + j + 1) l‖
          ≤ l1 N * ((lam + 1) ^ j * (b.N + 1)) + Γ :=
            (norm_add_le _ _).trans (add_le_add hps (P.norm_real_smul_φ_le hΓ0.le _ _))
        _ ≤ lam * ((lam + 1) ^ j * (b.N + 1)) + 1 :=
            add_le_add (mul_le_mul_of_nonneg_right hN (by linarith)) hΓ
        _ ≤ (lam + 1) ^ (j + 1) * (b.N + 1) := by rw [pow_succ]; nlinarith
    · refine (hgap (j + 1) hj l hl (by omega)).trans ?_
      have : 1 ≤ (lam + 1) ^ (j + 1) := one_le_pow₀ (by linarith)
      nlinarith

/-- At the end of a shade head the polynomial combination meets only gap vectors, since
$`N(0) = 0`: if $`d \le j + l + 1`, then
$`\|\sum_k N_k\,h_{r_0+j,l+k}\| \le 2\lambda\varepsilon` for $`\|N\|_1 \le \lambda`. -/
@[blueprint]
theorem Fan.norm_psum_end_le (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) (hρ : P.ρ ^ (2 * d) ≤ 2)
    {lam : ℝ} (hN : l1 N ≤ lam) {j l : ℕ} (hj : j < d) (hjl : d ≤ j + l + 1) (hl : l < d) :
    ‖psum N (fun k => hh b P (r0 + j) (l + k))‖ ≤ lam * (2 * ε) := by
  have hε0 := F.ε_pos hP
  refine (norm_psum_le N _ fun k hk hk0 => ?_).trans (mul_le_mul_of_nonneg_right hN (by linarith))
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd F.coeff0 hk0
    · exact h
  exact F.norm_hh_gap_le b hP hρ hj (by omega) (by have := F.deg; omega)

/-! ### The row errors of a fan -/

theorem Fan.rerr_base_le (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) (hρ : P.ρ ^ (2 * d) ≤ 2) :
    rerr b P r0 ≤ ‖hh b P (r0 + 1) 0‖ / (ε * P.ρ ^ (P.per - 1)) + d * b.κ * (2 * ε) / sc := by
  have hε0 := F.ε_pos hP
  have hsc := F.sc_pos hP
  have he : P.ε r0 = ε := F.eps 0 hP.d_pos
  have hρd : P.ρ ^ d ≤ 2 := (pow_le_pow_right₀ hP.ρ_ge (by omega)).trans hρ
  have h1 : ∑ i : Fin d, ‖b.top (b.u i)‖ ≤ d * b.κ := by
    calc ∑ i : Fin d, ‖b.top (b.u i)‖ ≤ ∑ _i : Fin d, b.κ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := b.norm_top_le (b.u i)
          rwa [b.u.orthonormal.norm_eq_one i, mul_one] at h
      _ = d * b.κ := by simp
  have h2 : ε * P.ρ ^ d ≤ 2 * ε := by nlinarith
  have h3 : 0 ≤ ε * P.ρ ^ d := mul_nonneg hε0.le (pow_nonneg (zero_le_one.trans hP.ρ_ge) d)
  have h4 : 0 ≤ (d : ℝ) * b.κ := mul_nonneg (Nat.cast_nonneg d) b.κ_nonneg
  simp only [rerr, F.base, he]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul h1 h2 h3 h4) hsc.le)

theorem Fan.rerr_shade_le (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) (hρ : P.ρ ^ (2 * d) ≤ 2)
    {lam : ℝ} (hN : l1 N ≤ lam) {j : ℕ} (hj0 : 0 < j) (hj : j < d) :
    rerr b P (r0 + j) ≤
      ‖hh b P (r0 + j + 1) 0‖ / (ε * P.ρ ^ (P.per - 1)) + 2 * (1 + lam) * ε / Γ := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hε0 := F.ε_pos hP
  have hΓ0 := F.Γ_pos hP hj0 hj
  have hρ0 : 0 ≤ P.ρ := zero_le_one.trans hP.ρ_ge
  have hne : d - (j + 1) ≠ 0 := by omega
  have e1 : r0 + (j + 1) - 1 = r0 + j := by omega
  simp only [rerr, F.shade (j + 1) hj0 hj, F.eps (j + 1) hj, ite_eq_right hne, shendv, e1]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hΓ0.le)
  have h1 : ‖P.gapv (r0 + (j + 1)) (d - (j + 1))‖ ≤ 2 * ε := by
    rw [Rows.gapv, F.eps (j + 1) hj]
    refine (P.norm_real_smul_φ_le (mul_nonneg hε0.le (pow_nonneg hρ0 _)) _ _).trans ?_
    have := (pow_le_pow_right₀ hP.ρ_ge (by omega : d - (j + 1) ≤ 2 * d)).trans hρ
    nlinarith
  have h2 := F.norm_psum_end_le b hP hρ hN (j := j) (l := d - (j + 1)) (by omega) (by omega)
    (by omega)
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ 2 * ε + lam * (2 * ε) := add_le_add h1 h2
    _ = 2 * (1 + lam) * ε := by ring

/-! ### `S ^ per` on the rows of a fan -/

theorem Fan.Sper_interior (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) {j l : ℕ} (hj : 0 < j)
    (hjl : j + l + 1 < d) : (S b P ^ P.per) (P.φ (r0 + j) l) = P.φ (r0 + j + 1) l := by
  have hΓ0 := F.Γ_pos hP hj (by omega)
  have hΓ : (Γ : ℂ) ≠ 0 := by exact_mod_cast hΓ0.ne'
  rw [Sper_φ_shade b P hP (by have := F.le; omega) (F.shade j hj (by omega)) (by omega : l < d - j),
    F.hh_step b (by omega), add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hΓ, one_smul]

theorem Fan.Sper_shend (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) {j l : ℕ} (hj : 0 < j)
    (hjl : j + l + 1 = d) :
    (S b P ^ P.per) (P.φ (r0 + j) l) =
      (Γ : ℂ)⁻¹ • (hh b P (r0 + j + 1) l - psum N (fun k => hh b P (r0 + j) (l + k))) :=
  Sper_φ_shade b P hP (by have := F.le; omega) (F.shade j hj (by omega)) (by omega : l < d - j)

theorem Fan.Sper_gap (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) {j l : ℕ} (hj : j + 1 < d)
    (hjl : d ≤ j + l) (hl : l < P.per) :
    (S b P ^ P.per) (P.φ (r0 + j) l) = P.φ (r0 + j + 1) l := by
  have hε0 := F.ε_pos hP
  have hρ0 : 0 < P.ρ := zero_lt_one.trans_le hP.ρ_ge
  have hne : ((ε * P.ρ ^ l : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos hε0 (pow_pos hρ0 l)).ne'
  have e : hh b P (r0 + j + 1) l = _ := F.hh_gap b (j := j + 1) hj (by omega)
  rw [Sper_φ_gap b P hP (by have := F.le; omega) (by rw [F.hl_eq (by omega)]; omega) hl,
    F.eps j (by omega), e, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rfl

/-- $`N(t)t^le = \sum_k N_k\,t^{l+k}e`. -/
theorem aeval_pow_e (N : ℂ[X]) (l : ℕ) :
    aeval t N ((t ^ l) b.e) = psum N (fun k => (t ^ (l + k)) b.e) := by
  rw [← psum_pow_apply]
  refine psum_congr N fun k _ => ?_
  rw [add_comm, pow_add]
  rfl

/-- $`S^\pi` on the copy row of a fan is $`\iota_{r_0}N(t)\iota_{r_0}^*` up to the vectors
$`h_{r_0+1,l} - \sigma\,\iota_{r_0}(N(t)t^le)`, which are small. -/
theorem Fan.Sper_ι_sub (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) (v : K) :
    (S b P ^ P.per) (ι b P r0 v) - ι b P r0 (aeval t N v) =
      ∑ l : Fin d, (b.cK l v / (sc : ℂ)) •
        (hh b P (r0 + 1) l - (sc : ℂ) • ι b P r0 (aeval t N ((t ^ (l : ℕ)) b.e))) := by
  have hsc : (sc : ℂ) ≠ 0 := by exact_mod_cast (F.sc_pos hP).ne'
  have e : ι b P r0 (aeval t N v) = ∑ l : Fin d,
      (b.cK l v / (sc : ℂ)) • ((sc : ℂ) • ι b P r0 (aeval t N ((t ^ (l : ℕ)) b.e))) := by
    conv_lhs => rw [← b.repr v]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, smul_smul, div_mul_cancel₀ _ hsc]
  rw [Sper_ι b P hP (by have := F.le; have := hP.d_pos; omega) F.base v, e,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_sub]

/-- The error vectors of {name}`Fan.Sper_ι_sub` are at most
$`\Gamma + 2(1 + \lambda)\varepsilon + \|h_{r_0+d,0}\|`. -/
theorem Fan.norm_Y_le (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) (hρ : P.ρ ^ (2 * d) ≤ 2)
    (hΓ : 0 ≤ Γ) {lam : ℝ} (hN : l1 N ≤ lam) {l : ℕ} (hl : l < d) :
    ‖hh b P (r0 + 1) l - (sc : ℂ) • ι b P r0 (aeval t N ((t ^ l) b.e))‖ ≤
      Γ + 2 * (1 + lam) * ε + ‖hh b P (r0 + d) 0‖ := by
  have hε0 := F.ε_pos hP
  have hlam : 0 ≤ lam := (l1_nonneg N).trans hN
  have hn := norm_nonneg (hh b P (r0 + d) 0)
  rw [aeval_pow_e b N l]
  rcases Nat.lt_or_ge (l + 1) d with h | h
  · have e : hh b P (r0 + 1) l = _ := F.hh_step b (j := 0) (by omega)
    have e2 : (sc : ℂ) • ι b P r0 (psum N (fun k => (t ^ (l + k)) b.e)) =
        psum N (fun k => (sc : ℂ) • ι b P r0 ((t ^ (l + k)) b.e)) := by
      rw [map_psum, ← psum_smul]
    rw [e, Nat.add_zero, e2, add_sub_right_comm, ← psum_sub]
    have h1 : ‖psum N (fun k => hh b P r0 (l + k) - (sc : ℂ) • ι b P r0 ((t ^ (l + k)) b.e))‖ ≤
        lam * (2 * ε) := by
      refine (norm_psum_le N _ fun k hk _ => ?_).trans
        (mul_le_mul_of_nonneg_right hN (by linarith))
      rcases Nat.lt_or_ge (l + k) d with h' | h'
      · rw [F.hh_base b h', sub_self, norm_zero]
        linarith
      · rw [pow_eq_zero_of_le h' b.pow_zero, zero_apply, map_zero, smul_zero, sub_zero]
        have := F.norm_hh_gap_le b hP hρ (j := 0) (l := l + k) hP.d_pos (by omega)
          (by have := F.deg; omega)
        rwa [Nat.add_zero] at this
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ lam * (2 * ε) + Γ := add_le_add h1 (P.norm_real_smul_φ_le hΓ _ _)
      _ ≤ Γ + 2 * (1 + lam) * ε + ‖hh b P (r0 + d) 0‖ := by nlinarith
  · have e0 : psum N (fun k => (t ^ (l + k)) b.e) = psum N (fun _ => (0 : K)) := by
      refine psum_congr' N fun k _ hk0 => ?_
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | h'
        · exact absurd F.coeff0 hk0
        · exact h'
      rw [pow_eq_zero_of_le (by omega) b.pow_zero, zero_apply]
    rw [e0, psum_zero, map_zero, smul_zero, sub_zero]
    rcases Nat.lt_or_ge 1 d with h1 | h1
    · have := F.norm_hh_gap_le b hP hρ (j := 1) (l := l) h1 (by omega) (by omega)
      nlinarith
    · have e' : r0 + 1 = r0 + d := by omega
      have hl0 : l = 0 := by omega
      rw [e', hl0]
      nlinarith

/-- On the copy row of a fan, $`S^\pi` acts as $`N(t)` up to a small error: if
$`\rho^{2d} \le 2` and $`\|N\|_1 \le \lambda`, then
$$`\|S^\pi\iota_{r_0}v - \iota_{r_0}N(t)v\| \le \frac{\kappa\|v\|}{\sigma}\bigl(\Gamma + 2(1 + \lambda)\varepsilon + \|h_{r_0+d,0}\|\bigr),`
where $`\kappa` bounds the coordinate functionals of the basis $`(t^le)`. -/
@[blueprint]
theorem Fan.norm_Sper_ι_sub_le (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) (hρ : P.ρ ^ (2 * d) ≤ 2)
    (hΓ : 0 ≤ Γ) {lam : ℝ} (hN : l1 N ≤ lam) (v : K) :
    ‖(S b P ^ P.per) (ι b P r0 v) - ι b P r0 (aeval t N v)‖ ≤
      b.κ * ‖v‖ / sc * (Γ + 2 * (1 + lam) * ε + ‖hh b P (r0 + d) 0‖) := by
  have hsc := F.sc_pos hP
  have hlam : 0 ≤ lam := (l1_nonneg N).trans hN
  rw [F.Sper_ι_sub b hP v]
  calc ‖∑ l : Fin d, (b.cK l v / (sc : ℂ)) •
          (hh b P (r0 + 1) l - (sc : ℂ) • ι b P r0 (aeval t N ((t ^ (l : ℕ)) b.e)))‖
      ≤ ∑ l : Fin d, ‖b.cK l v‖ / sc * (Γ + 2 * (1 + lam) * ε + ‖hh b P (r0 + d) 0‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hsc.le]
        exact mul_le_mul_of_nonneg_left (F.norm_Y_le b hP hρ hΓ hN l.2)
          (div_nonneg (norm_nonneg _) hsc.le)
    _ = (∑ l : Fin d, ‖b.cK l v‖) / sc * (Γ + 2 * (1 + lam) * ε + ‖hh b P (r0 + d) 0‖) := by
        rw [Finset.sum_div, Finset.sum_mul]
    _ ≤ b.κ * ‖v‖ / sc * (Γ + 2 * (1 + lam) * ε + ‖hh b P (r0 + d) 0‖) := by
        have hn := norm_nonneg (hh b P (r0 + d) 0)
        have hε0 := F.ε_pos hP
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (b.sum_norm_cK_le v) hsc.le) (by nlinarith)

/-- All couplings of the rows of a fan are at most $`2\theta`, provided the scales are separated as
required: the gap scale $`\varepsilon` small compared with $`\sigma` and $`\Gamma` (namely
$`2d\kappa\varepsilon \le \theta\sigma` and $`2(1 + \lambda)\varepsilon \le \theta\Gamma`), and the
row ends $`\varepsilon\rho^{\pi-1}` large compared with the chain vectors. -/
@[blueprint]
theorem Fan.rerr_le (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) (hρ : P.ρ ^ (2 * d) ≤ 2)
    (hsc : sc ≤ 1) (hΓ : Γ ≤ 1) (hε : 2 * ε ≤ 1) {lam θ : ℝ} (hN : l1 N ≤ lam)
    (hJ : ‖hh b P (r0 + d) 0‖ ≤ (lam + 1) ^ d * (b.N + 1))
    (hM : (lam + 1) ^ d * (b.N + 1) ≤ θ * (ε * P.ρ ^ (P.per - 1)))
    (h3 : d * b.κ * (2 * ε) ≤ θ * sc) (h6 : 2 * (1 + lam) * ε ≤ θ * Γ)
    {j : ℕ} (hj : j < d) : rerr b P (r0 + j) ≤ 2 * θ := by
  have hε0 := F.ε_pos hP
  have hsc0 := F.sc_pos hP
  have hlam : 0 ≤ lam := (l1_nonneg N).trans hN
  have hbN := b.N_nonneg
  have hpos : 0 < ε * P.ρ ^ (P.per - 1) :=
    mul_pos hε0 (pow_pos (zero_lt_one.trans_le hP.ρ_ge) _)
  have hend : ‖hh b P (r0 + j + 1) 0‖ / (ε * P.ρ ^ (P.per - 1)) ≤ θ := by
    rw [div_le_iff₀ hpos]
    refine le_trans ?_ hM
    rcases Nat.lt_or_ge (j + 1) d with h | h
    · refine (F.norm_hh_le b hP hρ hsc hΓ hε hN (j + 1) h 0 (Nat.zero_le _)).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) h.le) (by linarith)
    · have e : r0 + j + 1 = r0 + d := by omega
      rw [e]
      exact hJ
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · refine (F.rerr_base_le b hP hρ).trans ?_
    have h : (d : ℝ) * b.κ * (2 * ε) / sc ≤ θ := by rwa [div_le_iff₀ hsc0]
    have hend' : ‖hh b P (r0 + 1) 0‖ / (ε * P.ρ ^ (P.per - 1)) ≤ θ := hend
    linarith
  · have hΓ0 := F.Γ_pos hP hj0 hj
    refine (F.rerr_shade_le b hP hρ hN hj0 hj).trans ?_
    have h : 2 * (1 + lam) * ε / Γ ≤ θ := by rwa [div_le_iff₀ hΓ0]
    linarith

/-! ### The main part of `S ^ per` on a fan -/

/-- The coefficients of the main part of $`S^\pi` on the rows of a fan: the basis vector
$`\varphi_{r_0+j,i}` is mapped approximately to a multiple of $`\varphi_{r_0+j+1,i}` with coefficient
$`1` (two shade heads, where the polynomial combinations cancel, or two gaps), $`\zeta` (the junction with
the row after the fan, $`\zeta` being the ratio of the gap scales) or $`0`. -/
@[blueprint]
def gfan (d : ℕ) (ζ : ℝ) (j i : ℕ) : ℝ :=
  if d ≤ j + i then (if j + 1 < d then 1 else if d ≤ i then ζ else 0)
  else if 0 < j ∧ j + i + 1 < d then 1 else 0

theorem abs_gfan_le (d : ℕ) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (j i : ℕ) : |gfan d ζ j i| ≤ 1 := by
  unfold gfan
  split_ifs <;> simp [abs_of_nonneg, *]

/-- On the standard basis vectors of a fan, $`S^\pi - \iota_{r_0}N(t)\iota_{r_0}^*` is the multiple
$`\varphi_{r_0+j,i} \mapsto g\,\varphi_{r_0+j+1,i}` given by {name}`gfan`, up to an error at most
$`\theta` at the positions $`i < d` and exactly at the other positions, provided the scales are
separated and the junction with the next row behaves accordingly. -/
@[blueprint]
theorem Fan.dev_le (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) (hρ : P.ρ ^ (2 * d) ≤ 2) (hΓ : 0 ≤ Γ)
    {lam θ ν ζ : ℝ} (hθ : 0 ≤ θ) (hN : l1 N ≤ lam) (hν : ‖hh b P (r0 + d) 0‖ ≤ ν)
    (h1 : b.κ * (Γ + 2 * (1 + lam) * ε + ν) ≤ θ * sc) (h2 : 2 * (1 + lam) * ε + ν ≤ θ * Γ)
    (hJ : ∀ i, 1 ≤ i → i < P.per →
      ‖(S b P ^ P.per) (P.φ (r0 + (d - 1)) i) -
        (((if d ≤ i then ζ else 0 : ℝ) : ℂ)) • P.φ (r0 + d) i‖ ≤ if i < d then θ else 0)
    {j i : ℕ} (hj : j < d) (hi : i < P.per) :
    ‖(S b P ^ P.per) (P.φ (r0 + j) i) - ι b P r0 (aeval t N (ιa b P r0 (P.φ (r0 + j) i)))
        - ((gfan d ζ j i : ℝ) : ℂ) • P.φ (r0 + j + 1) i‖ ≤ if i < d then θ else 0 := by
  have hd := hP.d_pos
  have hper : d ≤ P.per := by have := hP.per_ge; omega
  have hr0 : r0 < P.R := by have := F.le; omega
  have hε0 := F.ε_pos hP
  have hsc0 := F.sc_pos hP
  have hlam : 0 ≤ lam := (l1_nonneg N).trans hN
  have hρ0 : 0 ≤ P.ρ := zero_le_one.trans hP.ρ_ge
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans hν
  have hzero : (0 : ℝ) ≤ if i < d then θ else 0 := by split_ifs <;> [exact hθ; exact le_rfl]
  rcases Nat.lt_or_ge (j + i) d with hji | hji
  · -- head positions
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · -- the copy row
      have hi' : i < d := by omega
      have hg : gfan d ζ 0 i = 0 := by
        rw [gfan, ite_eq_right (by omega), ite_eq_right (by omega)]
      have hφ : P.φ r0 i = ι b P r0 (b.u ⟨i, hi'⟩) := (ι_u b P r0 ⟨i, hi'⟩).symm
      rw [hg, Complex.ofReal_zero, zero_smul, sub_zero, ite_eq_left hi', Nat.add_zero,
        ιa_φ b P hr0 hi' hper, hφ]
      refine (F.norm_Sper_ι_sub_le b hP hρ hΓ hN (b.u ⟨i, hi'⟩)).trans ?_
      rw [b.u.orthonormal.norm_eq_one, mul_one, div_mul_eq_mul_div, div_le_iff₀ hsc0]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ b.κ_nonneg) h1
      linarith
    · have hιa : ιa b P r0 (P.φ (r0 + j) i) = 0 := ιa_φ_eq_zero b P (Or.inl (by omega))
      rw [hιa, map_zero, map_zero, sub_zero]
      rcases Nat.lt_or_ge (j + i + 1) d with h | h
      · -- the interior of a shade head
        have hg : gfan d ζ j i = 1 := by
          rw [gfan, ite_eq_right (by omega), ite_eq_left ⟨hj0, h⟩]
        rw [hg, F.Sper_interior b hP hj0 h, Complex.ofReal_one, one_smul, sub_self, norm_zero]
        exact hzero
      · -- the end of a shade head
        have hg : gfan d ζ j i = 0 := by
          rw [gfan, ite_eq_right (by omega), ite_eq_right (by omega)]
        have hΓ0 := F.Γ_pos hP hj0 hj
        rw [hg, Complex.ofReal_zero, zero_smul, sub_zero, ite_eq_left (by omega),
          F.Sper_shend b hP hj0 (by omega), norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hΓ0.le, inv_mul_le_iff₀ hΓ0, mul_comm Γ θ]
        refine le_trans ?_ h2
        have h3 : ‖hh b P (r0 + j + 1) i‖ ≤ 2 * ε + ν := by
          rcases Nat.lt_or_ge (j + 1) d with h' | h'
          · have h5 : ‖hh b P (r0 + (j + 1)) i‖ ≤ 2 * ε :=
              F.norm_hh_gap_le b hP hρ (j := j + 1) (l := i) h' (by omega) (by omega)
            exact h5.trans (by linarith)
          · have e : r0 + j + 1 = r0 + d := by omega
            have e' : i = 0 := by omega
            rw [e, e']
            linarith
        have h4 := F.norm_psum_end_le b hP hρ hN (j := j) (l := i) hj (by omega) (by omega)
        calc _ ≤ _ := norm_sub_le _ _
          _ ≤ (2 * ε + ν) + lam * (2 * ε) := add_le_add h3 h4
          _ = 2 * (1 + lam) * ε + ν := by ring
  · -- gap positions
    have hιa : ιa b P r0 (P.φ (r0 + j) i) = 0 := ιa_φ_eq_zero b P (by omega)
    rw [hιa, map_zero, map_zero, sub_zero]
    rcases Nat.lt_or_ge (j + 1) d with h | h
    · have hg : gfan d ζ j i = 1 := by rw [gfan, ite_eq_left hji, ite_eq_left h]
      rw [hg, F.Sper_gap b hP h hji hi, Complex.ofReal_one, one_smul, sub_self, norm_zero]
      exact hzero
    · have hj' : j = d - 1 := by omega
      subst hj'
      have hg : gfan d ζ (d - 1) i = if d ≤ i then ζ else 0 := by
        rw [gfan, ite_eq_left hji, ite_eq_right (by omega)]
      have e : r0 + (d - 1) + 1 = r0 + d := by omega
      rw [hg, e]
      exact hJ i (by omega) hi

/-- $`S^\pi` on the gap positions of the last row of a fan. -/
theorem Fan.Sper_last (F : Fan P d r0 sc N Γ ε) (hP : P.Valid d) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i < P.per) :
    (S b P ^ P.per) (P.φ (r0 + (d - 1)) i) = ((ε * P.ρ ^ i : ℝ) : ℂ)⁻¹ • hh b P (r0 + d) i := by
  have hd := hP.d_pos
  have e : r0 + (d - 1) + 1 = r0 + d := by omega
  rw [Sper_φ_gap b P hP (by have := F.le; omega) (by rw [F.hl_eq (by omega)]; omega) hi,
    F.eps (d - 1) (by omega), e]

end Fan

end Hyp
