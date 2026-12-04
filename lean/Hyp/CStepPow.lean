/-
The conversion step (C-step), part 2: the bound `‖S ^ per‖ ≤ 2 max(‖t‖, 2) + 22`.

`S ^ per` is the sum of three operators:
* `copyOp`: `S ^ per` on the copy (bounded by the conversion identity);
* `lastOp`: the part on the head of the last shade row, bounded by the `ℓ²` bound
  `‖chainOp m‖ ≤ 3 Γ_m` for the operator `chainOp s : e_i ↦ hh s i` (`i ≤ d`);
* `restOp`: a weighted shift of the rows with weights `0`, `1`, `4`.
-/

import Hyp.CStepRows

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg IsBlock Alg2)

/-! ### Operators on `P.E` given by their values on the `φ r i` -/

namespace Rows

variable (P : Rows)

theorem tab_φ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : Fin P.R × Fin P.per → F)
    {r i : ℕ} (hr : r < P.R) (hi : i < P.per) : tab f (P.φ r i) = f (⟨r, hr⟩, ⟨i, hi⟩) := by
  rw [P.φ_of_lt hr hi, tab_single]

/-- Two operators agreeing on the `φ r i` are equal. -/
theorem ext_φ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (A B : P.E →L[ℂ] F)
    (h : ∀ r i, r < P.R → i < P.per → A (P.φ r i) = B (P.φ r i)) : A = B := by
  apply ext_single
  rintro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
  have := h r i hr hi
  rwa [P.φ_of_lt hr hi] at this

/-- A table whose values are multiples `c j • φ (rr j) (ii j)` of distinct basis vectors has norm
`≤ max |c j|`. -/
theorem norm_tab_smul_φ_le {J : Type} [Fintype J] [DecidableEq J] (c : J → ℂ) (rr ii : J → ℕ)
    (C : ℝ) (hC : 0 ≤ C) (hc : ∀ j, ‖c j‖ ≤ C)
    (hinj : ∀ j j', j ≠ j' → c j ≠ 0 → c j' ≠ 0 → ¬(rr j = rr j' ∧ ii j = ii j')) :
    ‖tab (fun j => c j • P.φ (rr j) (ii j))‖ ≤ C := by
  refine norm_tab_le_of_orth _ C hC (fun j => ?_) (fun j j' hjj' => ?_)
  · rw [norm_smul]
    calc ‖c j‖ * ‖P.φ (rr j) (ii j)‖ ≤ C * 1 :=
          mul_le_mul (hc j) (P.norm_φ_le _ _) (norm_nonneg _) hC
      _ = C := mul_one C
  · rw [inner_smul_left, inner_smul_right, P.inner_φ_φ]
    by_cases h1 : c j = 0
    · simp [h1]
    by_cases h2 : c j' = 0
    · simp [h2]
    rw [ite_eq_right (fun h => hinj j j' hjj' h1 h2 ⟨h.1, h.2.1⟩)]
    simp

/-- The partial isometry `φ a i ↦ φ a' (i + k)` (`i < d`), zero on the other basis vectors. -/
def W (d a a' k : ℕ) : P.E →L[ℂ] P.E :=
  tab fun q : Fin P.R × Fin P.per =>
    (if (q.1 : ℕ) = a ∧ (q.2 : ℕ) < d then (1 : ℂ) else 0) • P.φ a' (q.2 + k)

theorem W_φ (d a a' k : ℕ) {r i : ℕ} (hr : r < P.R) (hi : i < P.per) :
    P.W d a a' k (P.φ r i) = if r = a ∧ i < d then P.φ a' (i + k) else 0 := by
  rw [W, P.tab_φ _ hr hi]
  by_cases hc : r = a ∧ i < d
  · rw [ite_eq_left hc, ite_eq_left hc, one_smul]
  · rw [ite_eq_right hc, ite_eq_right hc, zero_smul]

theorem norm_W_le (d a a' k : ℕ) : ‖P.W d a a' k‖ ≤ 1 := by
  rw [W]
  refine P.norm_tab_smul_φ_le _ _ _ 1 zero_le_one (fun q => ?_) (fun q q' hqq' h1 h2 hc => ?_)
  · split_ifs <;> simp
  · have h1' : (q.1 : ℕ) = a ∧ (q.2 : ℕ) < d := by
      by_contra hn
      exact h1 (ite_eq_right hn)
    have h2' : (q'.1 : ℕ) = a ∧ (q'.2 : ℕ) < d := by
      by_contra hn
      exact h2 (ite_eq_right hn)
    apply hqq'
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [h1'.1, h2'.1]
    · have := hc.2
      omega

/-- The weighted shift of the rows $`\varphi_{r,i} \mapsto w\,\varphi_{r+1,i}`, with $`w = 0` on the head
of row $`0`, $`w = 4` on the heads of the other rows and $`w = 1` at the gap positions; it is the part
of $`S^\pi` away from the copy and the last row, where $`S^\pi\varphi_{s,i} =
(\Gamma_{s+1}/\Gamma_s)\varphi_{s+1,i}` on the heads. -/
@[blueprint]
def restOp (d : ℕ) : P.E →L[ℂ] P.E :=
  tab fun q : Fin P.R × Fin P.per =>
    (if (q.2 : ℕ) < d then (if (q.1 : ℕ) = 0 then (0 : ℂ) else 4) else 1) • P.φ (q.1 + 1) q.2

theorem restOp_φ (d : ℕ) {r i : ℕ} (hr : r < P.R) (hi : i < P.per) :
    P.restOp d (P.φ r i) = (if i < d then (if r = 0 then (0 : ℂ) else 4) else 1) • P.φ (r + 1) i := by
  rw [restOp, P.tab_φ _ hr hi]

theorem norm_restOp_le (d : ℕ) : ‖P.restOp d‖ ≤ 4 := by
  rw [restOp]
  refine P.norm_tab_smul_φ_le _ _ _ 4 (by norm_num) (fun q => ?_) (fun q q' hqq' _ _ hc => ?_)
  · split_ifs <;> simp
  · apply hqq'
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · have := hc.1
      omega
    · exact hc.2

end Rows

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {d : ℕ}

/-! ### The operators `chainOp s : φ 0 i ↦ hh s i` (`i ≤ d`) -/

/-- The operator with values $`h_{s,i}` on the basis vectors $`\varphi_{0,i}`, $`i \le d`, and $`0` on
the other basis vectors. -/
@[blueprint]
def chainOp (b : Blk t d) (P : Rows) (s : ℕ) : P.E →L[ℂ] P.E :=
  ∑ i ∈ Finset.range (d + 1), (innerSL ℂ (P.φ 0 i)).smulRight (hh b P s i)

theorem chainOp_apply (b : Blk t d) (P : Rows) (s : ℕ) (x : P.E) :
    chainOp b P s x = ∑ i ∈ Finset.range (d + 1), ⟪P.φ 0 i, x⟫_ℂ • hh b P s i := by
  simp [chainOp]

theorem chainOp_φ (b : Blk t d) (P : Rows) (s : ℕ) {r i : ℕ} (hr : r < P.R) (hi : i < P.per) :
    chainOp b P s (P.φ r i) = if r = 0 ∧ i ≤ d then hh b P s i else 0 := by
  rw [chainOp_apply]
  by_cases hc : r = 0 ∧ i ≤ d
  · rw [ite_eq_left hc, Finset.sum_eq_single i]
    · rw [P.inner_φ_φ, ite_eq_left ⟨hc.1.symm, rfl, hc.1 ▸ hr, hi⟩, one_smul]
    · intro j _ hj
      rw [P.inner_φ_φ, ite_eq_right (fun h => hj h.2.1), zero_smul]
    · intro hn
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hc.2)) hn
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [P.inner_φ_φ, ite_eq_right, zero_smul]
    rintro ⟨h1, h2, -, -⟩
    exact hc ⟨h1.symm, h2 ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩

/-- Crude bound for `chainOp`. -/
theorem norm_chainOp_le_of (b : Blk t d) (P : Rows) (s : ℕ) (C : ℝ)
    (hC : ∀ i, i ≤ d → ‖hh b P s i‖ ≤ C) : ‖chainOp b P s‖ ≤ (d + 1) * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le d))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [chainOp_apply]
  calc ‖∑ i ∈ Finset.range (d + 1), ⟪P.φ 0 i, x⟫_ℂ • hh b P s i‖
      ≤ ∑ _i ∈ Finset.range (d + 1), C * ‖x‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [norm_smul, mul_comm]
        refine mul_le_mul (hC i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) ?_ (norm_nonneg _) hC0
        calc ‖⟪P.φ 0 i, x⟫_ℂ‖ ≤ ‖P.φ 0 i‖ * ‖x‖ := norm_inner_le_norm _ _
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (P.norm_φ_le 0 i) (norm_nonneg x)
          _ = ‖x‖ := one_mul _
    _ = (d + 1) * C * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- The part of `chainOp (s + 1)` supported on row `s + 1`. -/
def newOp (P : Rows) (d : ℕ) (Γ1 ε0 : ℝ) (s : ℕ) : P.E →L[ℂ] P.E :=
  tab fun q : Fin P.R × Fin P.per =>
    (if (q.1 : ℕ) = 0 ∧ (q.2 : ℕ) ≤ d then
      (if (q.2 : ℕ) < d then ((Γ1 * 4 ^ s : ℝ) : ℂ) else ((ε0 * P.ρ ^ (q.2 : ℕ) : ℝ) : ℂ))
     else 0) • P.φ (s + 1) q.2

theorem newOp_φ (P : Rows) (d : ℕ) (Γ1 ε0 : ℝ) (s : ℕ) {r i : ℕ} (hr : r < P.R) (hi : i < P.per) :
    newOp P d Γ1 ε0 s (P.φ r i) =
      (if r = 0 ∧ i ≤ d then
        (if i < d then ((Γ1 * 4 ^ s : ℝ) : ℂ) else ((ε0 * P.ρ ^ i : ℝ) : ℂ))
       else 0) • P.φ (s + 1) i := by
  rw [newOp, P.tab_φ _ hr hi]

/-- The part $`S^\pi\iota_0\iota_0^*` of $`S^\pi` on the copy. -/
@[blueprint]
def copyOp (b : Blk t d) (P : Rows) : P.E →L[ℂ] P.E :=
  (S b P ^ P.per) ∘L (ι b P 0) ∘L (ιa b P 0)

/-- The part of $`S^\pi` on the head of the last shade row $`m`:
$`S^\pi\varphi_{m,i} = -\Gamma_m^{-1}(\alpha\,h_{m,i} + \beta\,h_{m,i+1})`, where the chain ends. -/
@[blueprint]
def lastOp (b : Blk t d) (P : Rows) (α β : ℂ) (Γ1 : ℝ) (s : ℕ) : P.E →L[ℂ] P.E :=
  (-((Γ1 * 4 ^ s : ℝ) : ℂ)⁻¹) •
    (α • (chainOp b P (s + 1) ∘L P.W d (s + 1) 0 0) + β • (chainOp b P (s + 1) ∘L P.W d (s + 1) 0 1))

namespace CSys

variable {b : Blk t d} {α β : ℂ} {η δ : ℝ} {P : Rows} {Γ1 ε0 : ℝ} {m : ℕ}

section
variable (h : CSys b α β η δ P Γ1 ε0 m)
include h

theorem norm_newOp_le (s : ℕ) : ‖newOp P d Γ1 ε0 s‖ ≤ Γ1 * 4 ^ s := by
  have h4 : (1 : ℝ) ≤ 4 ^ s := one_le_pow₀ (by norm_num)
  have hΓ : 0 ≤ Γ1 * 4 ^ s := mul_nonneg h.Γ_pos.le (by positivity)
  rw [newOp]
  refine P.norm_tab_smul_φ_le _ _ _ _ hΓ (fun q => ?_) (fun q q' hqq' h1 h2 hc => ?_)
  · by_cases hq : (q.1 : ℕ) = 0 ∧ (q.2 : ℕ) ≤ d
    · rw [ite_eq_left hq]
      by_cases hq2 : (q.2 : ℕ) < d
      · rw [ite_eq_left hq2, Complex.norm_real, Real.norm_of_nonneg hΓ]
      · rw [ite_eq_right hq2, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg h.ε_pos.le (pow_nonneg h.ρ_pos.le _))]
        have e1 := mul_le_mul_of_nonneg_left (h.ρ_pow_le hq.2) h.ε_pos.le
        have e2 := h.ε_Γ
        have e3 := mul_le_mul_of_nonneg_left h4 h.Γ_pos.le
        linarith
    · rw [ite_eq_right hq, norm_zero]
      exact hΓ
  · have h1' : (q.1 : ℕ) = 0 ∧ (q.2 : ℕ) ≤ d := by
      by_contra hn
      exact h1 (ite_eq_right hn)
    have h2' : (q'.1 : ℕ) = 0 ∧ (q'.2 : ℕ) ≤ d := by
      by_contra hn
      exact h2 (ite_eq_right hn)
    apply hqq'
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [h1'.1, h2'.1]
    · exact hc.2

/-- The recursion of the chain in operator form:
$`\mathrm{chain}_{s+1} = \alpha\,\mathrm{chain}_s W_0 + \beta\,\mathrm{chain}_s W_1 + \mathrm{new}_s`,
where $`W_k` shifts the head of row $`0` by $`k` and $`\mathrm{new}_s` is the part supported on
row $`s + 1`, of norm at most $`\Gamma_1 4^s`. -/
@[blueprint]
theorem chainOp_succ {s : ℕ} (hs : s < m) :
    chainOp b P (s + 1) =
      α • (chainOp b P s ∘L P.W d 0 0 0) + β • (chainOp b P s ∘L P.W d 0 0 1) +
        newOp P d Γ1 ε0 s := by
  refine P.ext_φ _ _ fun r i hr hi => ?_
  have hd2 := h.per_ge
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply]
  rw [chainOp_φ b P (s + 1) hr hi, newOp_φ P d Γ1 ε0 s hr hi, P.W_φ d 0 0 0 hr hi,
    P.W_φ d 0 0 1 hr hi]
  by_cases hc : r = 0 ∧ i < d
  · obtain ⟨hr0, hlt⟩ := hc
    have hi1 : i + 1 < P.per := by omega
    have e0 : chainOp b P s (P.φ 0 (i + 0)) = hh b P s i := by
      rw [Nat.add_zero i, chainOp_φ b P s h.zero_lt_R hi, ite_eq_left ⟨rfl, hlt.le⟩]
    have e1 : chainOp b P s (P.φ 0 (i + 1)) = hh b P s (i + 1) := by
      rw [chainOp_φ b P s h.zero_lt_R hi1, ite_eq_left ⟨rfl, hlt⟩]
    rw [ite_eq_left ⟨hr0, hlt.le⟩, ite_eq_left ⟨hr0, hlt⟩, ite_eq_left ⟨hr0, hlt⟩,
      ite_eq_left ⟨hr0, hlt.le⟩, ite_eq_left hlt, e0, e1, h.hh_succ hs hlt]
  · rw [ite_eq_right hc, ite_eq_right hc, map_zero, smul_zero, smul_zero, zero_add, zero_add]
    by_cases hc' : r = 0 ∧ i ≤ d
    · have hid : ¬i < d := fun hlt => hc ⟨hc'.1, hlt⟩
      rw [ite_eq_left hc', ite_eq_left hc', ite_eq_right hid, h.hh_ge (s + 1) (not_lt.mp hid),
        Rows.gapv, h.ε_eq]
    · rw [ite_eq_right hc', ite_eq_right hc', zero_smul]

theorem norm_chainOp_succ_le {s : ℕ} (hs : s < m) :
    ‖chainOp b P (s + 1)‖ ≤ 2 * ‖chainOp b P s‖ + Γ1 * 4 ^ s := by
  rw [h.chainOp_succ hs]
  have e0 : ‖chainOp b P s ∘L P.W d 0 0 0‖ ≤ ‖chainOp b P s‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (P.norm_W_le d 0 0 0) (norm_nonneg (chainOp b P s))
    rwa [mul_one] at this
  have e1 : ‖chainOp b P s ∘L P.W d 0 0 1‖ ≤ ‖chainOp b P s‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (P.norm_W_le d 0 0 1) (norm_nonneg (chainOp b P s))
    rwa [mul_one] at this
  have e2 := h.norm_newOp_le s
  calc ‖α • (chainOp b P s ∘L P.W d 0 0 0) + β • (chainOp b P s ∘L P.W d 0 0 1) +
        newOp P d Γ1 ε0 s‖
      ≤ ‖α‖ * ‖chainOp b P s ∘L P.W d 0 0 0‖ + ‖β‖ * ‖chainOp b P s ∘L P.W d 0 0 1‖ +
        ‖newOp P d Γ1 ε0 s‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ?_ ?_)) le_rfl)
        · rw [norm_smul]
        · rw [norm_smul]
    _ ≤ ‖α‖ * ‖chainOp b P s‖ + ‖β‖ * ‖chainOp b P s‖ + Γ1 * 4 ^ s := by
        gcongr
    _ ≤ 2 * ‖chainOp b P s‖ + Γ1 * 4 ^ s := by
        have := mul_le_mul_of_nonneg_right h.hαβ (norm_nonneg (chainOp b P s))
        linarith

/-- The $`\ell^2` bound for the chain vectors of the shade rows:
$`\|\mathrm{chain}_s\| \le 2^s(d + 1)(N + 1) + \Gamma_1 4^s/2` for $`s \le m`, from
$`\|\mathrm{chain}_{s+1}\| \le 2\|\mathrm{chain}_s\| + \Gamma_1 4^s`. The factor $`2` comes from
$`|\alpha| + |\beta| \le 2` and is smaller than the growth factor $`4` of the scales $`\Gamma_s`. -/
@[blueprint]
theorem norm_chainOp_le {s : ℕ} (hs : s ≤ m) :
    ‖chainOp b P s‖ ≤ 2 ^ s * ((d + 1) * (b.N + 1)) + Γ1 * 4 ^ s / 2 := by
  induction s with
  | zero =>
    have e := norm_chainOp_le_of b P 0 (b.N + 1) fun i hi => by
      have := h.norm_hh_le 0 hi
      rwa [pow_zero, one_mul] at this
    have := h.Γ_pos
    rw [pow_zero, pow_zero]
    linarith
  | succ s ih =>
    have e1 := h.norm_chainOp_succ_le (s := s) (by omega)
    have e2 := ih (by omega)
    rw [pow_succ, pow_succ]
    linarith

/-- On the last row, the scale dominates: $`\|\mathrm{chain}_m\| \le 3\Gamma_m`, once $`m` is so large that
$`4(d + 1)(N + 1) \le \Gamma_1 2^m`. -/
@[blueprint]
theorem norm_chainOp_last {s : ℕ} (hs : s + 1 = m) :
    ‖chainOp b P (s + 1)‖ ≤ 3 * (Γ1 * 4 ^ s) := by
  have hm := h.m_big
  rw [← hs, pow_succ] at hm
  have h2 : (0 : ℝ) < 2 ^ s := by positivity
  have h4 : (4 : ℝ) ^ s = 2 ^ s * 2 ^ s := by
    rw [← mul_pow]
    norm_num
  have key := h.norm_chainOp_le (s := s + 1) (by omega)
  rw [pow_succ, pow_succ, h4] at key
  rw [h4]
  have e := mul_le_mul_of_nonneg_left hm h2.le
  nlinarith

/-! ### The three parts of `S ^ per` -/

theorem norm_copyOp_le : ‖copyOp b P‖ ≤ 2 * max ‖t‖ 2 + 1 := by
  have hM1 : ‖t‖ ≤ max ‖t‖ 2 := le_max_left _ _
  have hM2 : (2 : ℝ) ≤ max ‖t‖ 2 := le_max_right _ _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  simp only [copyOp, ContinuousLinearMap.comp_apply]
  have hw : ‖ιa b P 0 x‖ ≤ ‖x‖ := norm_ιa_le b P 0 x
  generalize ιa b P 0 x = w at hw
  have h1 := h.conv w
  have h2 : ‖ι b P 0 (α • w + β • t w)‖ ≤ (‖α‖ + ‖β‖ * ‖t‖) * ‖w‖ := by
    calc ‖ι b P 0 (α • w + β • t w)‖ ≤ ‖α • w + β • t w‖ := norm_ι_le b P 0 _
      _ ≤ ‖α‖ * ‖w‖ + ‖β‖ * ‖t w‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul]
      _ ≤ ‖α‖ * ‖w‖ + ‖β‖ * (‖t‖ * ‖w‖) := by
          have := t.le_opNorm w
          gcongr
      _ = (‖α‖ + ‖β‖ * ‖t‖) * ‖w‖ := by ring
  have h3 : ‖α‖ + ‖β‖ * ‖t‖ ≤ 2 * max ‖t‖ 2 := by
    have e1 := mul_nonneg (norm_nonneg α) (by linarith : (0 : ℝ) ≤ max ‖t‖ 2 - 1)
    have e2 := mul_nonneg (norm_nonneg β) (by linarith : (0 : ℝ) ≤ max ‖t‖ 2 - ‖t‖)
    have e3 := mul_le_mul_of_nonneg_right h.hαβ (by linarith : (0 : ℝ) ≤ max ‖t‖ 2)
    linarith
  have h4 : ‖(S b P ^ P.per) (ι b P 0 w)‖ ≤
      ‖ι b P 0 (α • w + β • t w)‖ + ‖(S b P ^ P.per) (ι b P 0 w) - ι b P 0 (α • w + β • t w)‖ := by
    have := norm_add_le (ι b P 0 (α • w + β • t w))
      ((S b P ^ P.per) (ι b P 0 w) - ι b P 0 (α • w + β • t w))
    rwa [add_sub_cancel] at this
  have h5 : (‖α‖ + ‖β‖ * ‖t‖) * ‖w‖ ≤ 2 * max ‖t‖ 2 * ‖w‖ :=
    mul_le_mul_of_nonneg_right h3 (norm_nonneg w)
  have h6 : η * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right h.η_le (norm_nonneg w)
  have h7 : (2 * max ‖t‖ 2 + 1) * ‖w‖ ≤ (2 * max ‖t‖ 2 + 1) * ‖x‖ :=
    mul_le_mul_of_nonneg_left hw (by positivity)
  linarith

theorem norm_lastOp_le {s : ℕ} (hs : s + 1 = m) : ‖lastOp b P α β Γ1 s‖ ≤ 6 := by
  have hΓ : 0 < Γ1 * 4 ^ s := mul_pos h.Γ_pos (by positivity)
  have hU := h.norm_chainOp_last hs
  have e0 : ‖chainOp b P (s + 1) ∘L P.W d (s + 1) 0 0‖ ≤ 3 * (Γ1 * 4 ^ s) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (P.norm_W_le d (s + 1) 0 0)
      (norm_nonneg (chainOp b P (s + 1)))
    linarith
  have e1 : ‖chainOp b P (s + 1) ∘L P.W d (s + 1) 0 1‖ ≤ 3 * (Γ1 * 4 ^ s) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (P.norm_W_le d (s + 1) 0 1)
      (norm_nonneg (chainOp b P (s + 1)))
    linarith
  rw [lastOp, norm_smul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hΓ.le,
    inv_mul_le_iff₀ hΓ]
  calc ‖α • (chainOp b P (s + 1) ∘L P.W d (s + 1) 0 0) +
        β • (chainOp b P (s + 1) ∘L P.W d (s + 1) 0 1)‖
      ≤ ‖α‖ * ‖chainOp b P (s + 1) ∘L P.W d (s + 1) 0 0‖ +
        ‖β‖ * ‖chainOp b P (s + 1) ∘L P.W d (s + 1) 0 1‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]
        · rw [norm_smul]
    _ ≤ ‖α‖ * (3 * (Γ1 * 4 ^ s)) + ‖β‖ * (3 * (Γ1 * 4 ^ s)) := by
        gcongr
    _ ≤ Γ1 * 4 ^ s * 6 := by
        have := mul_le_mul_of_nonneg_right h.hαβ hΓ.le
        linarith

/-- $`S^\pi` is the sum of its part on the copy, its part on the head of the last shade row, and the
weighted shift of the rows. -/
@[blueprint]
theorem Sper_eq {s : ℕ} (hs : s + 1 = m) :
    S b P ^ P.per = copyOp b P + lastOp b P α β Γ1 s + P.restOp d := by
  refine P.ext_φ _ _ fun r i hr hi => ?_
  have hP := h.valid
  have hR := h.R_eq
  have hd2 := h.per_ge
  have hΓ1 : (Γ1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.Γ_pos.ne'
  simp only [add_apply]
  rw [P.restOp_φ d hr hi]
  rcases Nat.lt_or_ge i d with hlt | hge
  · -- head positions
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · -- the head of the copy row
      subst hr0
      have e1 : copyOp b P (P.φ 0 i) = (S b P ^ P.per) (P.φ 0 i) := by
        simp only [copyOp, ContinuousLinearMap.comp_apply]
        rw [ιa_φ b P hr hlt h.d_le_per, ι_u]
      have e2 : lastOp b P α β Γ1 s (P.φ 0 i) = 0 := by
        simp only [lastOp, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply]
        rw [P.W_φ d (s + 1) 0 0 hr hi, P.W_φ d (s + 1) 0 1 hr hi,
          ite_eq_right (fun hc => Nat.succ_ne_zero s hc.1.symm),
          ite_eq_right (fun hc => Nat.succ_ne_zero s hc.1.symm)]
        simp
      rw [e1, e2, ite_eq_left hlt, ite_eq_left rfl, zero_smul, add_zero, add_zero]
    · -- the heads of the shade rows
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have e1 : copyOp b P (P.φ (r' + 1) i) = 0 := by
        simp only [copyOp, ContinuousLinearMap.comp_apply]
        rw [ιa_φ_eq_zero b P (Or.inl (Nat.succ_ne_zero r').symm), map_zero, map_zero]
      rw [e1, Sper_φ_shade b P hP hr (h.kind_succ r') hlt, ite_eq_left hlt,
        ite_eq_right (Nat.succ_ne_zero r'), zero_add]
      by_cases hlast : r' = s
      · -- the last shade row
        subst hlast
        have hi1 : i + 1 < P.per := by omega
        have e2 : lastOp b P α β Γ1 r' (P.φ (r' + 1) i) =
            (-((Γ1 * 4 ^ r' : ℝ) : ℂ)⁻¹) •
              (α • hh b P (r' + 1) i + β • hh b P (r' + 1) (i + 1)) := by
          simp only [lastOp, add_apply, smul_apply,
            ContinuousLinearMap.comp_apply]
          have e3 : chainOp b P (r' + 1) (P.φ 0 (i + 0)) = hh b P (r' + 1) i := by
            rw [Nat.add_zero i, chainOp_φ b P (r' + 1) h.zero_lt_R hi, ite_eq_left ⟨rfl, hlt.le⟩]
          have e4 : chainOp b P (r' + 1) (P.φ 0 (i + 1)) = hh b P (r' + 1) (i + 1) := by
            rw [chainOp_φ b P (r' + 1) h.zero_lt_R hi1, ite_eq_left ⟨rfl, hlt⟩]
          rw [P.W_φ d (r' + 1) 0 0 hr hi, P.W_φ d (r' + 1) 0 1 hr hi,
            ite_eq_left ⟨rfl, hlt⟩, ite_eq_left ⟨rfl, hlt⟩, e3, e4]
        rw [e2, hh_of_le b P (by omega : P.R ≤ r' + 1 + 1),
          P.φ_eq_zero (r := r' + 1 + 1) (fun hc => by omega), smul_zero, add_zero, zero_sub]
        module
      · -- the other shade rows
        have hr'' : r' + 1 < m := by omega
        have e2 : lastOp b P α β Γ1 s (P.φ (r' + 1) i) = 0 := by
          simp only [lastOp, add_apply, smul_apply,
            ContinuousLinearMap.comp_apply]
          rw [P.W_φ d (s + 1) 0 0 hr hi, P.W_φ d (s + 1) 0 1 hr hi,
            ite_eq_right (fun hc => hlast (Nat.succ_injective hc.1)),
            ite_eq_right (fun hc => hlast (Nat.succ_injective hc.1))]
          simp
        have hc : ((Γ1 * 4 ^ r' : ℝ) : ℂ)⁻¹ * ((Γ1 * 4 ^ (r' + 1) : ℝ) : ℂ) = 4 := by
          push_cast
          rw [pow_succ]
          field_simp
        have e3 : α • hh b P (r' + 1) i + β • hh b P (r' + 1) (i + 1) +
            ((Γ1 * 4 ^ (r' + 1) : ℝ) : ℂ) • P.φ (r' + 1 + 1) i - α • hh b P (r' + 1) i -
              β • hh b P (r' + 1) (i + 1) = ((Γ1 * 4 ^ (r' + 1) : ℝ) : ℂ) • P.φ (r' + 1 + 1) i := by
          abel
        rw [e2, h.hh_succ hr'' hlt, zero_add, e3, smul_smul, hc]
  · -- gap positions
    have e1 : copyOp b P (P.φ r i) = 0 := by
      simp only [copyOp, ContinuousLinearMap.comp_apply]
      rw [ιa_φ_eq_zero b P (Or.inr hge), map_zero, map_zero]
    have e2 : lastOp b P α β Γ1 s (P.φ r i) = 0 := by
      simp only [lastOp, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply]
      rw [P.W_φ d (s + 1) 0 0 hr hi, P.W_φ d (s + 1) 0 1 hr hi,
        ite_eq_right (fun hc => absurd hc.2 (not_lt.mpr hge)),
        ite_eq_right (fun hc => absurd hc.2 (not_lt.mpr hge))]
      simp
    have hne : ((ε0 * P.ρ ^ i : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos h.ε_pos (pow_pos h.ρ_pos i)).ne'
    rw [e1, e2, Sper_φ_gap b P hP hr (by rw [h.hl_eq]; exact hge) hi, h.hh_ge (r + 1) hge,
      Rows.gapv, h.ε_eq, h.ε_eq, smul_smul, inv_mul_cancel₀ hne, ite_eq_right (not_lt.mpr hge),
      zero_add, zero_add]

/-- *The norm of the conversion power.* $`\|S^\pi\| \le 2\max(\|t\|, 2) + 22`, by the triangle
inequality for the three parts of $`S^\pi`: the part on the copy has norm at most
$`2\max(\|t\|, 2) + 1` by the conversion identity, the part on the last row at most $`6` by the
bound on the last row of the chain, and the weighted shift at most $`4`. -/
@[blueprint]
theorem norm_Sper_le : ‖S b P ^ P.per‖ ≤ 2 * max ‖t‖ 2 + 22 := by
  obtain ⟨s, hs⟩ : ∃ s, s + 1 = m := ⟨m - 1, by have := h.m_pos; omega⟩
  rw [h.Sper_eq hs]
  have h1 := h.norm_copyOp_le
  have h2 := h.norm_lastOp_le hs
  have h3 := P.norm_restOp_le d
  calc ‖copyOp b P + lastOp b P α β Γ1 s + P.restOp d‖
      ≤ ‖copyOp b P‖ + ‖lastOp b P α β Γ1 s‖ + ‖P.restOp d‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2 * max ‖t‖ 2 + 22 := by linarith

end

end CSys

end Hyp
