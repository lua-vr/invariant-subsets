import Subset.ConvGrid
import Subset.ConvQF

/-!
# The conversion step: the size of the rows

§4 of `overleaf/subset.tex`, proof of Proposition 4.1 (`prop:conversion`), "The size of the rows":
the maps $`\Upsilon_s, \Delta_s : \mathbb C^h \to E` ($`h = d + l`), the recursion
$`\Upsilon_s = w_s \Upsilon_{s-1} q(F) \Pi_d + \Delta_s`, the bounds $`\|\Delta_s\| \le G_s`,
$`\|\Upsilon_0\| \le \kappa' + 1` under (4.3) `eq:eps-small`, and (4.4) `eq:K1`.
-/

open Polynomial Module
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)
open Hyp (tab tab_apply tab_single eq_tab ext_single)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

theorem inner_stdv (h i j : ℕ) :
    ⟪stdv h i, stdv h j⟫_ℂ = if i = j ∧ i < h then 1 else 0 := by
  by_cases hi : i < h
  · rw [stdv_of_lt hi, EuclideanSpace.inner_single_left, map_one, one_mul,
      stdv_apply]
    by_cases hij : j = i
    · rw [ite_eq_left hij, ite_eq_left ⟨hij.symm, hi⟩]
    · rw [ite_eq_right hij, ite_eq_right (fun h' => hij h'.1.symm)]
  · rw [stdv, dite_eq_right hi, inner_zero_left, ite_eq_right (fun h' => hi h'.2)]

theorem norm_stdv_le (h i : ℕ) : ‖stdv h i‖ ≤ 1 := by
  by_cases hi : i < h
  · rw [stdv_of_lt hi, PiLp.norm_single, norm_one]
  · rw [stdv, dite_eq_right hi, norm_zero]
    exact zero_le_one

theorem norm_stdv {h i : ℕ} (hi : i < h) : ‖stdv h i‖ = 1 := by
  rw [stdv_of_lt hi, PiLp.norm_single, norm_one]

/-- The projection $`\Pi_n` of $`\mathbb C^h` onto the span of $`e'_0, \dots, e'_{n-1}`. -/
def headProj (h n : ℕ) : EuclideanSpace ℂ (Fin h) →L[ℂ] EuclideanSpace ℂ (Fin h) :=
  tab fun i : Fin h => if (i : ℕ) < n then stdv h i else 0

theorem headProj_stdv (h n : ℕ) {i : ℕ} (hi : i < h) :
    headProj h n (stdv h i) = if i < n then stdv h i else 0 := by
  rw [stdv_of_lt hi, headProj, tab_single, ← stdv_of_lt hi]

section

variable {t : K →L[ℂ] K} {e : K}

namespace Grid

variable (G : Grid t e)

/-- A diagonal map $`e'_i \mapsto c_i \varphi_{s,i}` from $`\mathbb C^h` into row $`s` has norm at
most $`\max |c_i|`. -/
theorem norm_tab_smul_φ_le {h : ℕ} (s : ℕ) (cf : Fin h → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hcf : ∀ i, |cf i| ≤ C) :
    ‖tab (fun i : Fin h => ((cf i : ℝ) : ℂ) • G.φ s i)‖ ≤ C := by
  refine Hyp.norm_tab_le_of_orth _ C hC (fun p => ?_) (fun p p' hp => ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (hcf p) (G.norm_φ_le _ _) (norm_nonneg _) hC).trans (by rw [mul_one])
  · rw [inner_smul_left, inner_smul_right, G.inner_φ_φ,
      ite_eq_right (fun h' => hp (Fin.ext h'.2.1)), mul_zero, mul_zero]

/-- The map $`\Upsilon_s : \mathbb C^h \to E`, $`\Upsilon_s e'_i = h_{s,i}`. -/
def Υ (h s : ℕ) : EuclideanSpace ℂ (Fin h) →L[ℂ] G.E := tab fun i : Fin h => G.h s i

theorem Υ_stdv {h : ℕ} (s : ℕ) {i : ℕ} (hi : i < h) : G.Υ h s (stdv h i) = G.h s i := by
  rw [stdv_of_lt hi, Υ, tab_single]

/-- $`\|h_{s,i}\| \le \|\Upsilon_s\|` for $`i < h`. -/
theorem norm_h_le_norm_Υ {h : ℕ} (s : ℕ) {i : ℕ} (hi : i < h) : ‖G.h s i‖ ≤ ‖G.Υ h s‖ := by
  rw [← G.Υ_stdv s hi]
  exact ((G.Υ h s).le_opNorm _).trans (by rw [norm_stdv hi, mul_one])

end Grid

variable {q : ℂ[X]} {ϑ τ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊" => convGrid t e q ϑ τ Γ m γ c
local notation "hh" => d + convL q

variable (t e q ϑ τ Γ m γ c) in
/-- The map $`\Delta_s : \mathbb C^h \to E`: $`\Delta_s e'_i = G_s \varphi_{s,i}` for $`i < d` and
$`\gamma \rho^i \varphi_{s,i}` for $`d \le i < h`. -/
def convΔ (s : ℕ) : EuclideanSpace ℂ (Fin hh) →L[ℂ] (𝔊).E :=
  tab fun i : Fin hh =>
    ((if (i : ℕ) < d then convG Γ ϑ s else γ * rho τ d ^ (i : ℕ) : ℝ) : ℂ) • (𝔊).φ s i

/-- The recursion of the rows: $`\Upsilon_s = w_s \Upsilon_{s-1} q(F) \Pi_d + \Delta_s` for
$`1 \le s \le m`. -/
theorem convΥ_succ {s : ℕ} (hs : s + 1 ≤ m) :
    (𝔊).Υ hh (s + 1) = (convW m (s + 1) : ℂ) •
        ((𝔊).Υ hh s ∘L aeval (truncShift hh) q ∘L headProj hh d)
      + convΔ t e q ϑ τ Γ m γ c (s + 1) := by
  refine ext_single _ _ fun i => ?_
  rw [← stdv_of_lt i.2, (𝔊).Υ_stdv _ i.2, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, headProj_stdv _ _ i.2]
  have hΔ : convΔ t e q ϑ τ Γ m γ c (s + 1) (stdv hh i) =
      ((if (i : ℕ) < d then convG Γ ϑ (s + 1) else γ * rho τ d ^ (i : ℕ) : ℝ) : ℂ)
        • (𝔊).φ (s + 1) i := by
    rw [stdv_of_lt i.2, convΔ, tab_single]
  rw [hΔ]
  by_cases hi : (i : ℕ) < d
  · rw [ite_eq_left hi, ite_eq_left hi, convGrid_h_succ hs hi,
      aeval_truncShift_stdv _ q (natDegree_le_convL q), map_psum]
    congr 2
    refine psum_congr _ _ fun j hj => ?_
    rw [(𝔊).Υ_stdv _ (by omega)]
  · rw [ite_eq_right hi, ite_eq_right hi, map_zero, map_zero, smul_zero, zero_add,
      convGrid_h_gap hs (not_lt.1 hi)]

/-- Under (4.3) `eq:eps-small` ($`\gamma \rho^h \le \Gamma`): $`\|\Delta_s\| \le G_s`. -/
theorem norm_convΔ_le (P : ConvPar t e q ϑ τ Γ m γ c) (h43 : γ * rho τ d ^ hh ≤ Γ) (s : ℕ) :
    ‖convΔ t e q ϑ τ Γ m γ c s‖ ≤ convG Γ ϑ s := by
  have hG := convG_pos P.Γ_pos P.ϑ_pos s
  refine (𝔊).norm_tab_smul_φ_le s _ _ hG.le fun i => ?_
  split_ifs with hi
  · rw [abs_of_pos hG]
  · rw [abs_of_pos (mul_pos P.γ_pos (pow_pos P.ρ_pos _))]
    refine le_trans ?_ (h43.trans (le_convG P.Γ_pos.le P.one_le_ϑ s))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one_le_ρ i.2.le) P.γ_pos.le

/-- Under (4.3) `eq:eps-small` ($`\gamma \rho^h \le \Gamma \le 1`):
$`\|\Upsilon_0\| \le \kappa' + 1`. -/
theorem norm_convΥ_zero_le (P : ConvPar t e q ϑ τ Γ m γ c) (h43 : γ * rho τ d ^ hh ≤ Γ)
    (hΓ1 : Γ ≤ 1) : ‖(𝔊).Υ hh 0‖ ≤ κ' t e + 1 := by
  have hsplit : (𝔊).Υ hh 0 =
      tab (fun i : Fin hh => if (i : ℕ) < d then (𝔊).J 0 ((t ^ (i : ℕ)) e) else 0) +
      tab (fun i : Fin hh =>
        ((if (i : ℕ) < d then 0 else γ * rho τ d ^ (i : ℕ) : ℝ) : ℂ) • (𝔊).φ 0 i) := by
    refine ext_single _ _ fun i => ?_
    rw [Grid.Υ, _root_.add_apply, tab_single, tab_single, tab_single]
    by_cases hi : (i : ℕ) < d
    · rw [ite_eq_left hi, ite_eq_left hi, convGrid_h_zero hi, Complex.ofReal_zero, zero_smul,
        add_zero]
    · rw [ite_eq_right hi, ite_eq_right hi, zero_add, convGrid_h_gap (Nat.zero_le m) (not_lt.1 hi)]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Hyp.norm_tab_le_sum _).trans ?_
    have h1 : ∑ p : Fin hh, ‖(if (p : ℕ) < d then (𝔊).J 0 ((t ^ (p : ℕ)) e) else 0 : (𝔊).E)‖ ≤
        ∑ p ∈ Finset.range hh, if p < d then ‖(t ^ p) e‖ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun p => if p < d then ‖(t ^ p) e‖ else 0) hh]
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs
      · exact (𝔊).norm_J_le 0 _
      · rw [norm_zero]
    refine h1.trans ?_
    rw [← Finset.sum_filter, κ', Fin.sum_univ_eq_sum_range (fun p => ‖(t ^ p) e‖) d]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => norm_nonneg _
    exact Finset.mem_range.2 (Finset.mem_filter.1 hp).2
  · refine (𝔊).norm_tab_smul_φ_le 0 _ 1 zero_le_one fun i => ?_
    split_ifs with hi
    · rw [abs_zero]; exact zero_le_one
    · rw [abs_of_pos (mul_pos P.γ_pos (pow_pos P.ρ_pos _))]
      refine le_trans ?_ (h43.trans hΓ1)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one_le_ρ i.2.le) P.γ_pos.le

/-- The operator $`L = q(F) \Pi_n` on $`\mathbb C^h`. -/
def convLop (h n : ℕ) (q : ℂ[X]) : EuclideanSpace ℂ (Fin h) →L[ℂ] EuclideanSpace ℂ (Fin h) :=
  aeval (truncShift h) q ∘L headProj h n

variable (t e) in
/-- The constant $`K_1 = C_b \vartheta (\kappa' + 1)/\Gamma + C_b/(1 - b/\vartheta)` of (4.4)
`eq:K1`. -/
def convK₁ (ϑ Γ C b : ℝ) : ℝ := C * ϑ * (κ' t e + 1) / Γ + C / (1 - b / ϑ)

variable (t e q ϑ τ Γ m γ c) in
/-- The rows satisfy (4.4) `eq:K1` with the constant $`K_1 \ge 0`: $`\|\Upsilon_s\| \le K_1 G_s` for
$`1 \le s \le m`. -/
def RowBound (K₁ : ℝ) : Prop :=
  0 ≤ K₁ ∧ ∀ s, 1 ≤ s → s ≤ m → ‖(𝔊).Υ hh s‖ ≤ K₁ * convG Γ ϑ s

/-- $`\Upsilon_{s+1} L^k = w_{s+1} \Upsilon_s L^{k+1} + \Delta_{s+1} L^k`. -/
theorem convΥ_succ_comp_pow {s : ℕ} (hs : s + 1 ≤ m) (k : ℕ) :
    (𝔊).Υ hh (s + 1) ∘L convLop hh d q ^ k = (convW m (s + 1) : ℂ) •
        ((𝔊).Υ hh s ∘L convLop hh d q ^ (k + 1))
      + convΔ t e q ϑ τ Γ m γ c (s + 1) ∘L convLop hh d q ^ k := by
  rw [convΥ_succ hs, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, pow_succ',
    ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc]
  rfl

/-- *Eq. (4.4)* (`eq:K1`), in the form used for the induction: if $`0 \le b < \vartheta` and
$`\|L^k\| \le C_b b^k` for all $`k`, then under (4.3) $`\|\Upsilon_s L^k\| \le K_1 G_s b^k` for
$`1 \le s \le m`. -/
theorem norm_convΥ_comp_pow_le (P : ConvPar t e q ϑ τ Γ m γ c) (h43 : γ * rho τ d ^ hh ≤ Γ)
    (hΓ1 : Γ ≤ 1) {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (hbϑ : b < ϑ)
    (hL : ∀ k, ‖convLop hh d q ^ k‖ ≤ C * b ^ k) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ m) (k : ℕ) :
    ‖(𝔊).Υ hh s ∘L convLop hh d q ^ k‖ ≤ convK₁ t e ϑ Γ C b * convG Γ ϑ s * b ^ k := by
  have hϑ := P.ϑ_pos
  have hΓ := P.Γ_pos
  have hκ := κ'_nonneg (t := t) (e := e)
  have hr : b / ϑ < 1 := (div_lt_one hϑ).2 hbϑ
  have hr0 : 0 < 1 - b / ϑ := by linarith
  have hgeo : 1 ≤ 1 / (1 - b / ϑ) := by
    rw [le_div_iff₀ hr0]
    have : 0 ≤ b / ϑ := div_nonneg hb hϑ.le
    linarith
  -- one step of the recursion
  have step : ∀ s, s + 1 ≤ m → ∀ k,
      ‖(𝔊).Υ hh (s + 1) ∘L convLop hh d q ^ k‖ ≤
        ‖(𝔊).Υ hh s ∘L convLop hh d q ^ (k + 1)‖ + convG Γ ϑ (s + 1) * (C * b ^ k) := by
    intro s hs k
    rw [convΥ_succ_comp_pow hs k]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (convW_nonneg P.two_le_m hs)]
      exact mul_le_of_le_one_left (norm_nonneg _) (convW_le_one P.two_le_m (Nat.succ_pos s))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (norm_convΔ_le P h43 _) (hL k) (norm_nonneg _)
          (convG_pos hΓ hϑ _).le)
  induction s, hs1 using Nat.le_induction generalizing k with
  | base =>
    refine (step 0 hs k).trans ?_
    have h0 : ‖(𝔊).Υ hh 0 ∘L convLop hh d q ^ (k + 1)‖ ≤ (κ' t e + 1) * (C * b ^ (k + 1)) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (norm_convΥ_zero_le P h43 hΓ1) (hL _) (norm_nonneg _) (by positivity))
    refine (add_le_add_left h0 _).trans ?_
    have e1 : convK₁ t e ϑ Γ C b * convG Γ ϑ 1 * b ^ k =
        C * ϑ * (κ' t e + 1) * b ^ k + C * (1 / (1 - b / ϑ)) * Γ * b ^ k := by
      rw [convK₁, convG_one]
      field_simp
    rw [e1, convG_one, pow_succ]
    have hbk : 0 ≤ b ^ k := pow_nonneg hb k
    have a1 : (κ' t e + 1) * (C * (b ^ k * b)) ≤ C * ϑ * (κ' t e + 1) * b ^ k := by
      have : (κ' t e + 1) * (C * (b ^ k * b)) = C * (κ' t e + 1) * b ^ k * b := by ring
      rw [this, mul_comm (C * ϑ) (κ' t e + 1), mul_comm C (κ' t e + 1)]
      have := mul_le_mul_of_nonneg_left hbϑ.le (by positivity : 0 ≤ (κ' t e + 1) * C * b ^ k)
      nlinarith
    have a2 : Γ * (C * b ^ k) ≤ C * (1 / (1 - b / ϑ)) * Γ * b ^ k := by
      have := mul_le_mul_of_nonneg_right hgeo (by positivity : 0 ≤ C * Γ * b ^ k)
      nlinarith
    linarith
  | succ s hs1 ih =>
    refine (step s hs k).trans ?_
    have ih' := ih (by omega) (k + 1)
    refine (add_le_add_left ih' _).trans ?_
    rw [convG_succ Γ ϑ hs1]
    set K₁ := convK₁ t e ϑ Γ C b
    have hG := convG_pos hΓ hϑ s
    have hK1 : K₁ * b + C * ϑ ≤ K₁ * ϑ := by
      have e2 : K₁ * (ϑ - b) = C * ϑ * (κ' t e + 1) / Γ * (ϑ - b) + C * ϑ := by
        simp only [K₁, convK₁]
        field_simp
      have : 0 ≤ C * ϑ * (κ' t e + 1) / Γ * (ϑ - b) := by
        have : 0 ≤ ϑ - b := by linarith
        positivity
      nlinarith
    have hbk : 0 ≤ b ^ k := pow_nonneg hb k
    calc K₁ * convG Γ ϑ s * b ^ (k + 1) + ϑ * convG Γ ϑ s * (C * b ^ k)
        = (K₁ * b + C * ϑ) * (convG Γ ϑ s * b ^ k) := by ring
      _ ≤ (K₁ * ϑ) * (convG Γ ϑ s * b ^ k) :=
          mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ = K₁ * (ϑ * convG Γ ϑ s) * b ^ k := by ring

/-- *Eq. (4.4)* (`eq:K1`): if $`0 \le b < \vartheta` and $`\|L^k\| \le C_b b^k` for all $`k`, then
under (4.3) the rows satisfy $`\|\Upsilon_s\| \le K_1 G_s` for $`1 \le s \le m`, with
$`K_1 = C_b \vartheta (\kappa' + 1)/\Gamma + C_b/(1 - b/\vartheta)`. -/
theorem rowBound_convK₁ (P : ConvPar t e q ϑ τ Γ m γ c) (h43 : γ * rho τ d ^ hh ≤ Γ)
    (hΓ1 : Γ ≤ 1) {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (hbϑ : b < ϑ)
    (hL : ∀ k, ‖convLop hh d q ^ k‖ ≤ C * b ^ k) :
    RowBound t e q ϑ τ Γ m γ c (convK₁ t e ϑ Γ C b) := by
  have hϑ := P.ϑ_pos
  have hr0 : 0 < 1 - b / ϑ := by have := (div_lt_one hϑ).2 hbϑ; linarith
  have hκ := κ'_nonneg (t := t) (e := e)
  refine ⟨by rw [convK₁]; have := P.Γ_pos; positivity, fun s hs1 hs => ?_⟩
  have h := norm_convΥ_comp_pow_le P h43 hΓ1 hC hb hbϑ hL hs1 hs 0
  rwa [pow_zero, pow_zero, mul_one, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id] at h

end

end Subset
