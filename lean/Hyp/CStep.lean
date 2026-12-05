/-
The conversion step (C-step): existence of `COut`.

The row system is a single *fan* (see `Hyp.AStepRows`) for the target polynomial `N` (with `N(0) = 0`
and `deg N ≤ d`): a copy row (scale `1`) followed by `d - 1` shade rows with head lengths
`d - 1, …, 1`, coefficient polynomial `N`, shade scale `Γ` and gap weight `ε`, with `ε ≪ Γ ≪ 1` and a
huge period `per`.  Then `S ^ per = ι N(t) ι* + (an operator of norm ≤ 2)`, and on the copy
`S ^ per ≈ N(t)`.  This is the same fan as each of the two fans of the A-step (which uses `N = ∓ lam X`).
-/

import Hyp.AStep

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg IsBlock Alg2)

/-! ### The parameters -/

/-- The parameters of the conversion step: a growth rate $`\rho > 1` with $`\rho^{2d} \le 2`, a
shade scale $`0 < \Gamma \le 1`, a gap scale $`\varepsilon > 0` and a period $`\pi \ge 2d + 2`, with
the inequalities, each with error $`\theta`, that make the fan of the step small. Here $`\lambda`
bounds $`\|N\|_1`, and $`\kappa`, $`M` are the constants of the block. -/
@[blueprint]
structure CParams (d : ℕ) (lam κ Nb θ : ℝ) where
  /-- the growth rate $`\rho` of the gaps -/
  ρ : ℝ
  /-- the shade scale $`\Gamma` -/
  Γ : ℝ
  /-- the gap scale $`\varepsilon` -/
  ε : ℝ
  /-- the period $`\pi` -/
  per : ℕ
  /-- $`\rho > 1` -/
  ρ_gt : 1 < ρ
  /-- $`\rho^{2d} \le 2` -/
  ρ_pow : ρ ^ (2 * d) ≤ 2
  /-- $`\Gamma > 0` -/
  Γ_pos : 0 < Γ
  /-- $`\varepsilon > 0` -/
  ε_pos : 0 < ε
  /-- $`\pi \ge 2d + 2` -/
  per_ge : 2 * d + 2 ≤ per
  /-- $`\Gamma \le 1` -/
  Γ_le : Γ ≤ 1
  /-- $`2\varepsilon \le 1` -/
  ε_le : 2 * ε ≤ 1
  /-- the copy head -/
  h1 : κ * (Γ + 2 * (1 + lam) * ε) ≤ θ
  /-- the shade ends -/
  h2 : 2 * (1 + lam) * ε ≤ θ * Γ
  /-- the coupling of the copy row -/
  h3 : d * κ * (2 * ε) ≤ θ
  /-- the row ends -/
  h8 : (lam + 1) ^ d * (Nb + 1) ≤ θ * (ε * ρ ^ (per - 1))

/-- The parameters of the conversion step exist: for $`d \ge 1`, $`\lambda, \kappa \ge 0` and
$`0 < \theta \le 1`, choose $`\rho = 2^{1/(2d)}`, then $`\Gamma \ll \theta`, then
$`\varepsilon \ll \theta\Gamma`, and finally $`\pi` so large that $`\varepsilon\rho^{\pi-1}`
exceeds the bound $`(\lambda + 1)^d(M + 1)/\theta` for the chain vectors. -/
@[blueprint]
theorem exists_CParams (d : ℕ) (hd : 0 < d) (lam κ Nb θ : ℝ) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) : Nonempty (CParams d lam κ Nb θ) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨ρ, hρ1, hρd⟩ := exists_rho (2 * d) (by omega)
  -- `Γ`
  obtain ⟨Γ, hΓ0, hΓa, hΓC⟩ := exists_small (a := θ / 2) (C := κ) (by positivity) hκ
  have hΓ1 : Γ ≤ 1 := by linarith
  have hθΓ0 : 0 < θ * Γ := mul_pos hθ hΓ0
  have hθΓ : θ * Γ ≤ θ := by nlinarith
  -- `ε`
  have hC : 0 ≤ 2 * κ * (1 + lam) + 2 * (1 + lam) + 2 * d * κ := by positivity
  obtain ⟨ε, hε0, hεa, hεC⟩ := exists_small (a := θ * Γ / 2)
    (C := 2 + 2 * κ * (1 + lam) + 2 * (1 + lam) + 2 * d * κ) (by positivity) (by positivity)
  have hb1 : 2 * ε ≤ θ * Γ / 2 := mul_le_of_small hε0.le (by linarith) hεC le_rfl
  have hb2 : 2 * κ * (1 + lam) * ε ≤ θ * Γ / 2 := mul_le_of_small hε0.le (by nlinarith) hεC le_rfl
  have hb3 : 2 * (1 + lam) * ε ≤ θ * Γ / 2 := mul_le_of_small hε0.le (by nlinarith) hεC le_rfl
  have hb4 : 2 * d * κ * ε ≤ θ * Γ / 2 := mul_le_of_small hε0.le (by nlinarith) hεC le_rfl
  -- `per`
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((lam + 1) ^ d * (Nb + 1) / (θ * ε)) hρ1
  have hρn : ρ ^ n ≤ ρ ^ (n + 2 * d + 2 - 1) := pow_le_pow_right₀ hρ1.le (by omega)
  have h8 : (lam + 1) ^ d * (Nb + 1) ≤ θ * (ε * ρ ^ (n + 2 * d + 2 - 1)) := by
    rw [div_lt_iff₀ (mul_pos hθ hε0)] at hn
    have := mul_le_mul_of_nonneg_right hρn (mul_pos hθ hε0).le
    linarith
  exact ⟨{ ρ := ρ, Γ := Γ, ε := ε, per := n + 2 * d + 2, ρ_gt := hρ1, ρ_pow := hρd
           Γ_pos := hΓ0, ε_pos := hε0, per_ge := by omega, Γ_le := hΓ1, ε_le := by linarith
           h1 := by linarith, h2 := by linarith, h3 := by linarith, h8 := h8 }⟩

/-! ### The row system: one fan -/

section Rows

variable {d : ℕ} {lam κ Nb θ : ℝ}

/-- The row system of the conversion step for the target polynomial $`N`: $`R = d` rows, a copy row
$`0` with scale $`1`, and shade rows $`r = 1, \dots, d - 1` with head length $`d - r`, polynomial
$`N` and scale $`\Gamma`; all rows have the gap scale $`\varepsilon`. -/
@[blueprint]
def CParams.rows (q : CParams d lam κ Nb θ) (N : ℂ[X]) : Rows where
  R := d
  per := q.per
  kind r := if r = 0 then .copy 1 else .shade (d - r) N q.Γ
  ε _ := q.ε
  ρ := q.ρ

theorem CParams.valid (q : CParams d lam κ Nb θ) (N : ℂ[X]) (hd : 0 < d) (hN : N.natDegree ≤ d) :
    (q.rows N).Valid d where
  d_pos := hd
  R_pos := hd
  per_ge := by have : 2 * d + 2 ≤ (q.rows N).per := q.per_ge; omega
  row0 := ⟨1, by simp [CParams.rows]⟩
  copy_pos := by
    intro r sc h
    simp only [CParams.rows] at h
    split_ifs at h
    cases h
    exact one_pos
  shade_ok := by
    intro r n M Γ h
    have hper : 2 * d + 2 ≤ (q.rows N).per := q.per_ge
    simp only [CParams.rows] at h
    split_ifs at h
    cases h
    exact ⟨by omega, by omega, q.Γ_pos⟩
  ε_pos := fun _ => q.ε_pos
  ρ_ge := q.ρ_gt.le

/-- If $`N(0) = 0` and $`\deg N \le d`, the whole row system of the conversion step is a single
{name}`Fan` with base row $`0`. -/
@[blueprint]
theorem CParams.fan (q : CParams d lam κ Nb θ) (N : ℂ[X]) (hN0 : N.coeff 0 = 0)
    (hN : N.natDegree ≤ d) : Fan (q.rows N) d 0 1 N q.Γ q.ε where
  le := by show 0 + d ≤ d; omega
  base := by simp [CParams.rows]
  shade := by
    intro j hj0 hj
    simp only [CParams.rows, Nat.zero_add]
    rw [ite_eq_right (by omega)]
  eps := fun _ _ => rfl
  coeff0 := hN0
  deg := hN

end Rows

/-! ### The construction -/

section Main

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {d : ℕ}
variable (b : Blk t d) {lam θ : ℝ} (q : CParams d lam b.κ b.N θ) {N : ℂ[X]}

/-- The fan is the whole row system: nothing follows it. -/
theorem CParams.hh_d (i : ℕ) : hh b (q.rows N) (0 + d) i = 0 :=
  hh_of_le b _ (by show d ≤ 0 + d; omega) i

/-- All couplings of the conversion step are at most $`2\theta` ({name}`Fan.rerr_le`; nothing
follows the fan, so $`h_{d,0} = 0`), hence $`\sum_r \mathrm{err}_r \le 2d\theta`. -/
theorem CParams.rerr_sum_le (hd : 0 < d) (hN0 : N.coeff 0 = 0) (hNd : N.natDegree ≤ d)
    (hlam : l1 N ≤ lam) :
    ∑ r ∈ Finset.range (q.rows N).R, rerr b (q.rows N) r ≤ 2 * d * θ := by
  have hP := q.valid N hd hNd
  have F := q.fan N hN0 hNd
  have hlam0 : 0 ≤ lam := (l1_nonneg N).trans hlam
  have hbN := b.N_nonneg
  have hJ : ‖hh b (q.rows N) (0 + d) 0‖ ≤ (lam + 1) ^ d * (b.N + 1) := by
    rw [q.hh_d b, norm_zero]
    positivity
  have key : ∀ r ∈ Finset.range (q.rows N).R, rerr b (q.rows N) r ≤ 2 * θ := by
    intro r hr
    have hr' : r < d := Finset.mem_range.1 hr
    have := F.rerr_le b hP q.ρ_pow le_rfl q.Γ_le q.ε_le hlam hJ q.h8
      (by rw [mul_one]; exact q.h3) q.h2 hr'
    rwa [Nat.zero_add] at this
  calc ∑ r ∈ Finset.range (q.rows N).R, rerr b (q.rows N) r
      ≤ ∑ _r ∈ Finset.range (q.rows N).R, 2 * θ := Finset.sum_le_sum key
    _ = 2 * d * θ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      show (d : ℝ) * (2 * θ) = 2 * d * θ
      ring

/-- For $`\theta` small, the row system of the conversion step satisfies the hypotheses
{name}`Small` under which low-degree polynomials of $`S` are controlled. -/
@[blueprint]
theorem CParams.small (hd : 0 < d) (hN0 : N.coeff 0 = 0) (hNd : N.natDegree ≤ d)
    (hlam : l1 N ≤ lam) (hθ : 0 < θ) {B η : ℝ} (hB : 2 ≤ B) (hBk : ∀ k, ‖t ^ k‖ ≤ B) (hη : 0 < η)
    (hη1 : η ≤ 1) (hθη : 4 * d * θ ≤ η / (2 * (d + 1) * B ^ 2)) : Small b (q.rows N) B η where
  valid := q.valid N hd hNd
  ρ_pow := (pow_le_pow_right₀ q.ρ_gt.le (by omega)).trans q.ρ_pow
  B_ge := hB
  B_pow := hBk
  η_pos := hη
  η_le := hη1
  rerr_le := by
    refine (q.rerr_sum_le b hd hN0 hNd hlam).trans (le_trans ?_ hθη)
    have : (0 : ℝ) ≤ d * θ := by positivity
    linarith

/-- The operator $`S^\pi - \iota_0N(t)\iota_0^*` of the conversion step. -/
@[blueprint]
def CParams.Cop (N : ℂ[X]) : (q.rows N).E →L[ℂ] (q.rows N).E :=
  S b (q.rows N) ^ (q.rows N).per - ι b (q.rows N) 0 ∘L aeval t N ∘L ιa b (q.rows N) 0

theorem CParams.Cop_apply (x : (q.rows N).E) :
    q.Cop b N x = (S b (q.rows N) ^ (q.rows N).per) x -
      ι b (q.rows N) 0 (aeval t N (ιa b (q.rows N) 0 x)) :=
  rfl

/-- On the standard basis, $`S^\pi - \iota_0N(t)\iota_0^*` is the partial shift
$`\varphi_{r,i} \mapsto g\,\varphi_{r+1,i}` with the coefficients $`g` of {name}`gfan` (for
$`\zeta = 0`), up to an error at most $`\theta` at the positions $`i < d` and exactly at the other
positions ({name}`Fan.dev_le`). -/
@[blueprint]
theorem CParams.dev_le (hd : 0 < d) (hN0 : N.coeff 0 = 0) (hNd : N.natDegree ≤ d)
    (hlam : l1 N ≤ lam) (hθ : 0 < θ) {r i : ℕ} (hr : r < d) (hi : i < (q.rows N).per) :
    ‖q.Cop b N ((q.rows N).φ r i) - ((gfan d 0 r i : ℝ) : ℂ) • (q.rows N).φ (r + 1) i‖ ≤
      if i < d then θ else 0 := by
  have hP := q.valid N hd hNd
  have F := q.fan N hN0 hNd
  have hν : ‖hh b (q.rows N) (0 + d) 0‖ ≤ 0 := by rw [q.hh_d b, norm_zero]
  have h1 : b.κ * (q.Γ + 2 * (1 + lam) * q.ε + 0) ≤ θ * 1 := by
    rw [add_zero, mul_one]; exact q.h1
  have h2 : 2 * (1 + lam) * q.ε + 0 ≤ θ * q.Γ := by rw [add_zero]; exact q.h2
  have hJ : ∀ i, 1 ≤ i → i < (q.rows N).per →
      ‖(S b (q.rows N) ^ (q.rows N).per) ((q.rows N).φ (0 + (d - 1)) i) -
        (((if d ≤ i then (0 : ℝ) else 0 : ℝ) : ℂ)) • (q.rows N).φ (0 + d) i‖ ≤
          if i < d then θ else 0 := by
    intro i hi1 hi
    rw [F.Sper_last b hP hi1 hi, q.hh_d b, smul_zero, ite_self, Complex.ofReal_zero, zero_smul,
      sub_self, norm_zero]
    split_ifs
    · exact hθ.le
    · exact le_rfl
  have key := F.dev_le b hP q.ρ_pow q.Γ_pos.le hθ.le hlam hν h1 h2 hJ hr hi
  simp only [Nat.zero_add] at key
  rw [q.Cop_apply b]
  exact key

/-- If $`d^2\theta \le 1`, then $`\|S^\pi - \iota_0N(t)\iota_0^*\| \le 2`: the partial shift has
norm at most $`1`, since distinct basis vectors are mapped to orthogonal vectors of norm at most
$`1`, and the errors add up to at most $`d^2\theta`. -/
@[blueprint]
theorem CParams.norm_Cop_le (hd : 0 < d) (hN0 : N.coeff 0 = 0) (hNd : N.natDegree ≤ d)
    (hlam : l1 N ≤ lam) (hθ : 0 < θ) (hθd : d * d * θ ≤ 1) : ‖q.Cop b N‖ ≤ 2 := by
  have hP := q.valid N hd hNd
  have hper : d ≤ (q.rows N).per := hP.d_lt_per.le
  have h := norm_le_main_add_small (q.Cop b N)
    (fun p : Fin (q.rows N).R × Fin (q.rows N).per =>
      ((gfan d 0 p.1 p.2 : ℝ) : ℂ) • (q.rows N).φ ((p.1 : ℕ) + 1) p.2) 1 zero_le_one
    (fun p => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (abs_gfan_le d le_rfl zero_le_one _ _) ((q.rows N).norm_φ_le _ _)
        (norm_nonneg _) zero_le_one).trans (by norm_num))
    (fun p p' hpp => by
      rw [inner_smul_left, inner_smul_right, (q.rows N).inner_φ_φ, ite_eq_right, mul_zero,
        mul_zero]
      rintro ⟨h1, h2, -⟩
      exact hpp (Prod.ext (Fin.ext (by omega)) (Fin.ext h2)))
  refine h.trans ?_
  have hsum : ∑ p : Fin (q.rows N).R × Fin (q.rows N).per,
      ‖q.Cop b N (EuclideanSpace.single p (1 : ℂ)) -
        ((gfan d 0 p.1 p.2 : ℝ) : ℂ) • (q.rows N).φ ((p.1 : ℕ) + 1) p.2‖ ≤ d * d * θ := by
    calc _ ≤ ∑ p : Fin (q.rows N).R × Fin (q.rows N).per, (if (p.2 : ℕ) < d then θ else 0) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [← (q.rows N).φ_of_lt p.1.2 p.2.2]
          exact q.dev_le b hd hN0 hNd hlam hθ p.1.2 p.2.2
      _ = d * d * θ := by
          have h1 := sum_fin_dite_lt_eq (q.rows N).per d hper (fun _ => θ)
          simp only [dite_eq_ite, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul] at h1
          rw [Fintype.sum_prod_type]
          simp only [h1]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          show (d : ℝ) * (d * θ) = d * d * θ
          ring
  linarith

end Main

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- *The conversion step.* For every block $`(K, t)` of size $`d \ge 2`, every polynomial $`N` with
$`N(0) = 0` and $`\deg N \le d`, and $`0 < \eta \le 1`, the output {name}`COut` of the conversion
step exists, with the conversion exponent $`c = \pi`: take the fan of {name}`CParams.rows` for
$`\lambda = \|N\|_1` and $`\theta` small; then $`\|S^\pi\| \le \|N(t)\| + 2` by
{name}`CParams.norm_Cop_le`, and $`S^\pi\iota_0 \approx \iota_0N(t)` by
{name}`Fan.norm_Sper_ι_sub_le`, as $`h_{d,0} = 0`. -/
@[blueprint]
theorem exists_COut {t : K →L[ℂ] K} {d : ℕ} (hblk : IsBlock t d) (hd : 1 < d) (N : ℂ[X])
    (hN0 : N.coeff 0 = 0) (hNd : N.natDegree ≤ d) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    Nonempty (COut K t d N η) := by
  have hd0 : 0 < d := by omega
  obtain ⟨b⟩ := hblk.nonempty_blk
  obtain ⟨B, hB, hBk⟩ := exists_pow_bound t d b.pow_zero
  obtain ⟨θ, hθ, hθ1, hθη, hθd⟩ := exists_theta d hd0 hB hη hη1
  obtain ⟨q⟩ := exists_CParams d hd0 (l1 N) b.κ b.N θ (l1_nonneg N) b.κ_nonneg hθ hθ1
  have hP := q.valid N hd0 hNd
  have F := q.fan N hN0 hNd
  have hsm := q.small b hd0 hN0 hNd le_rfl hθ hB hBk hη hη1 hθη
  have hper : d ≤ (q.rows N).per := hP.d_lt_per.le
  have hper2 : 2 ≤ (q.rows N).per := by have := hP.per_ge; omega
  have h0 : 0 < (q.rows N).R := hP.R_pos
  have hc0 : 0 ∈ (q.rows N).copies := (q.rows N).mem_copies.2 ⟨h0, _, F.base⟩
  have hcopies : (q.rows N).copies = {0} := by
    ext r
    rw [Finset.mem_singleton, (q.rows N).mem_copies]
    constructor
    · rintro ⟨-, sc, hk⟩
      by_contra hr
      simp [CParams.rows, hr] at hk
    · rintro rfl
      exact ⟨h0, _, F.base⟩
  have hC := q.norm_Cop_le b hd0 hN0 hNd le_rfl hθ (by nlinarith)
  have hθη' : θ ≤ η := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    have hc : 1 ≤ 2 * ((d : ℝ) + 1) * B ^ 2 := by nlinarith
    have : η / (2 * (d + 1) * B ^ 2) ≤ η := div_le_self hη.le hc
    nlinarith
  exact ⟨{
    E := (q.rows N).E
    S := S b (q.rows N)
    Q := (q.rows N).R * (q.rows N).per
    c := (q.rows N).per
    ι := ιₗᵢ b (q.rows N) h0 hper
    Pr := ιa b (q.rows N) 0
    block := isBlock_S b (q.rows N) hP
    lt := by
      show d < d * (q.rows N).per
      nlinarith
    c_lt := by
      show (q.rows N).per < d * (q.rows N).per
      nlinarith
    adj := fun x v => inner_ι_left b (q.rows N) 0 v x
    norm_S := hsm.norm_S
    poly_le := fun p hp => hsm.poly_le p hp.le
    spill := fun p hp v => hsm.spill p hp.le hc0 v
    inter := fun v => hsm.inter hc0 v
    off_head := fun p hp x => by
      have := hsm.off_copies p hp.le x
      rwa [hcopies, Finset.sum_singleton] at this
    norm_pow := by
      have e : S b (q.rows N) ^ (q.rows N).per =
          q.Cop b N + ι b (q.rows N) 0 ∘L aeval t N ∘L ιa b (q.rows N) 0 := by
        rw [CParams.Cop, sub_add_cancel]
      have h1 : ‖ι b (q.rows N) 0 ∘L aeval t N ∘L ιa b (q.rows N) 0‖ ≤ ‖aeval t N‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        refine (norm_ι_le b _ 0 _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
        exact mul_le_mul_of_nonneg_left (norm_ιa_le b _ 0 x) (norm_nonneg _)
      rw [e]
      refine (norm_add_le _ _).trans ?_
      linarith
    conv := fun v => by
      have h := F.norm_Sper_ι_sub_le b hP q.ρ_pow q.Γ_pos.le le_rfl v
      rw [q.hh_d b, norm_zero, add_zero, div_one] at h
      refine h.trans ?_
      have h1 := q.h1
      calc b.κ * ‖v‖ * (q.Γ + 2 * (1 + l1 N) * q.ε)
          = b.κ * (q.Γ + 2 * (1 + l1 N) * q.ε) * ‖v‖ := by ring
        _ ≤ η * ‖v‖ := mul_le_mul_of_nonneg_right (h1.trans hθη') (norm_nonneg _) }⟩

end Hyp
