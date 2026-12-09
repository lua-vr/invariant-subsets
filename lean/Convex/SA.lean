/-
§4.b of `convex-ISP-05.tex`: super-fast nilpotent approximation
(Definition 4.4 `def:SA`, Lemma 4.5 `lem:SA-qn`), condition (∗) (`eq:star`) and Lemma 4.6(a), (b)
(`lem:star`).

The sequences of the paper are indexed by `j ≥ 1`; here by `j : ℕ`.
-/
import Convex.Basic

open Filter Topology NormedSpace
open scoped Nat

namespace ConvexISP

section Aux

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `‖A^m‖ ≤ ‖A‖^m` for operators (also for `m = 0`, on any space). -/
theorem opNorm_pow_le' (A : X →L[𝕜] X) (m : ℕ) : ‖A ^ m‖ ≤ ‖A‖ ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' A hm

/-- Telescoping estimate used in Lemma 4.5(b) and in Proposition 4.8: if
$`\|A\|, \|B\| \le M`, then $`\|A^n - B^n\| \le n M^{n-1}\|A - B\|`, from
$`A^n - B^n = \sum_{k<n} A^k (A-B) B^{n-1-k}`. -/
@[blueprint]
theorem norm_pow_sub_pow_le {R : Type*} [NormedRing R] {A B : R} {M : ℝ} (hA : ‖A‖ ≤ M)
    (hB : ‖B‖ ≤ M) (n : ℕ) : ‖A ^ n - B ^ n‖ ≤ n * M ^ (n - 1) * ‖A - B‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hA
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    have e : A ^ (n + 1 + 1) - B ^ (n + 1 + 1)
        = A ^ (n + 1) * (A - B) + (A ^ (n + 1) - B ^ (n + 1)) * B := by
      rw [pow_succ A (n + 1), pow_succ B (n + 1)]; noncomm_ring
    rw [e]
    have h1 : ‖A ^ (n + 1) * (A - B)‖ ≤ M ^ (n + 1) * ‖A - B‖ := by
      refine (norm_mul_le _ _).trans ?_
      gcongr
      exact (norm_pow_le' A (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg _) hA _)
    have h2 : ‖(A ^ (n + 1) - B ^ (n + 1)) * B‖ ≤ ((n + 1 : ℕ) * M ^ n * ‖A - B‖) * M := by
      refine (norm_mul_le _ _).trans ?_
      have ih' : ‖A ^ (n + 1) - B ^ (n + 1)‖ ≤ ((n + 1 : ℕ) : ℝ) * M ^ n * ‖A - B‖ := by
        simpa using ih
      exact mul_le_mul ih' hB (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- The step $`r(T) = \inf_k \|T^k\|^{1/k}` in the proof of Lemma 4.5(b): if for every
$`\varepsilon > 0` there is $`d \ge 1` with $`\|T^d\|^{1/d} \le \varepsilon`, then $`T` is
quasinilpotent. -/
@[blueprint]
theorem Quasinilpotent.of_forall_exists_pow_le {T : X →L[𝕜] X}
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 1 ≤ d ∧ ‖T ^ d‖ ≤ ε ^ d) : Quasinilpotent T := by
  unfold Quasinilpotent
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha (by positivity), fun a ha => ?_⟩
  set ε := min (a / 3) 1 with hεdef
  have hε : 0 < ε := lt_min (by linarith) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεa : 2 * ε < a := by have := min_le_left (a / 3) 1; linarith
  obtain ⟨d, hd1, hd⟩ := h ε hε
  set K := max 1 ‖T‖ with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt ((K / ε) ^ d) (one_lt_two)
  filter_upwards [eventually_ge_atTop (max n0 1)] with n hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnn0 : n0 ≤ n := le_of_max_le_left hn
  have key : ‖T ^ n‖ ≤ (2 * ε) ^ n := by
    have hdecomp : T ^ n = (T ^ d) ^ (n / d) * T ^ (n % d) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have hmod : n % d ≤ d := (Nat.mod_lt n (by omega)).le
    have h1 : ‖(T ^ d) ^ (n / d)‖ ≤ (ε ^ d) ^ (n / d) :=
      (opNorm_pow_le' _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hd _)
    have h2 : ‖T ^ (n % d)‖ ≤ K ^ d :=
      (opNorm_pow_le' _ _).trans <|
        (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ hK1 hmod)
    have h3 : (ε ^ d) ^ (n / d) * ε ^ d ≤ ε ^ n := by
      calc (ε ^ d) ^ (n / d) * ε ^ d ≤ (ε ^ d) ^ (n / d) * ε ^ (n % d) := by
            exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε1 hmod) (by positivity)
        _ = ε ^ n := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have hεd : 0 < ε ^ d := by positivity
    have h4 : (ε ^ d) ^ (n / d) ≤ ε ^ n / ε ^ d := by
      rw [le_div_iff₀ hεd]; exact h3
    calc ‖T ^ n‖ ≤ ‖(T ^ d) ^ (n / d)‖ * ‖T ^ (n % d)‖ := by
          rw [hdecomp]; exact norm_mul_le _ _
      _ ≤ (ε ^ n / ε ^ d) * K ^ d := mul_le_mul (h1.trans h4) h2 (norm_nonneg _) (by positivity)
      _ = ε ^ n * (K / ε) ^ d := by rw [div_pow]; ring
      _ ≤ ε ^ n * 2 ^ n := by
          gcongr
          exact hn0.le.trans (pow_le_pow_right₀ one_le_two hnn0)
      _ = (2 * ε) ^ n := by rw [mul_pow]; ring
  calc ‖T ^ n‖ ^ (1 / (n : ℝ)) ≤ ((2 * ε) ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (norm_nonneg _) key (by positivity)
    _ = 2 * ε := by
        rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) (by omega)
    _ < a := hεa

/-- `(c V A V⁻¹)^n = c^n V A^n V⁻¹`. -/
theorem smul_conj_pow {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (V : X ≃L[𝕜] Y)
    (c : 𝕜) (A : X →L[𝕜] X) (n : ℕ) :
    (c • ((V : X →L[𝕜] Y) ∘L A ∘L (V.symm : Y →L[𝕜] X))) ^ n
      = c ^ n • ((V : X →L[𝕜] Y) ∘L (A ^ n) ∘L (V.symm : Y →L[𝕜] X)) := by
  induction n with
  | zero =>
    ext y
    simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext y
    simp [pow_succ, smul_smul, mul_comm]

/-- `‖c V A V⁻¹‖ ≤ |c| ‖V‖ ‖V⁻¹‖ ‖A‖`. -/
theorem norm_smul_conj_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (V : X ≃L[𝕜] Y)
    (c : 𝕜) (A : X →L[𝕜] X) :
    ‖c • ((V : X →L[𝕜] Y) ∘L A ∘L (V.symm : Y →L[𝕜] X))‖
      ≤ ‖c‖ * (‖(V : X →L[𝕜] Y)‖ * ‖(V.symm : Y →L[𝕜] X)‖) * ‖A‖ := by
  rw [norm_smul]
  have h1 := ContinuousLinearMap.opNorm_comp_le (V : X →L[𝕜] Y) (A ∘L (V.symm : Y →L[𝕜] X))
  have h2 := ContinuousLinearMap.opNorm_comp_le A (V.symm : Y →L[𝕜] X)
  calc ‖c‖ * ‖(V : X →L[𝕜] Y) ∘L A ∘L (V.symm : Y →L[𝕜] X)‖
      ≤ ‖c‖ * (‖(V : X →L[𝕜] Y)‖ * (‖A‖ * ‖(V.symm : Y →L[𝕜] X)‖)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = ‖c‖ * (‖(V : X →L[𝕜] Y)‖ * ‖(V.symm : Y →L[𝕜] X)‖) * ‖A‖ := by ring

end Aux

section SA

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The data of Definition 4.4: operators $`N_j`, integers $`d_j \ge 1` with $`N_j^{d_j} = 0`, a
constant $`M \ge \sup_j \max\{\|T\|, \|N_j\|\}` and numbers $`\ell_j > 0` such that
$$`\ell_j e^{M\ell_j}\|T - N_j\| \le 1 \quad (j \ge 1), \qquad \frac{\ell_j}{d_j^2} \to \infty.` -/
@[blueprint "eq:SA"]
structure IsSAData (T : X →L[𝕜] X) (N : ℕ → X →L[𝕜] X) (d : ℕ → ℕ) (M : ℝ) (ℓ : ℕ → ℝ) :
    Prop where
  /-- $`d_j \ge 1`. -/
  one_le_d : ∀ j, 1 ≤ d j
  /-- $`N_j^{d_j} = 0`. -/
  nilp : ∀ j, N j ^ d j = 0
  /-- $`\max\{\|T\|, \|N_j\|\} \le M`. -/
  le_M : ∀ j, max ‖T‖ ‖N j‖ ≤ M
  /-- $`\ell_j > 0`. -/
  ℓ_pos : ∀ j, 0 < ℓ j
  /-- $`\ell_j e^{M\ell_j}\|T - N_j\| \le 1`. -/
  approx : ∀ j, ℓ j * Real.exp (M * ℓ j) * ‖T - N j‖ ≤ 1
  /-- $`\ell_j / d_j^2 \to \infty`. -/
  tendsto : Tendsto (fun j => ℓ j / (d j : ℝ) ^ 2) atTop atTop

/-- An operator $`T` on $`X` is super-fast approximable by nilpotents, $`T \in \mathrm{SA}(X)`,
if there are operators $`N_j`, integers $`d_j \ge 1` with $`N_j^{d_j} = 0`, a constant
$`M \ge \sup_j \max\{\|T\|, \|N_j\|\}` and numbers $`\ell_j > 0` such that
$`\ell_j e^{M\ell_j}\|T - N_j\| \le 1` for all $`j` and $`\ell_j / d_j^2 \to \infty`. -/
@[blueprint "def:SA"]
def SA (T : X →L[𝕜] X) : Prop :=
  ∃ (N : ℕ → X →L[𝕜] X) (d : ℕ → ℕ) (M : ℝ) (ℓ : ℕ → ℝ), IsSAData T N d M ℓ

variable {T : X →L[𝕜] X} {N : ℕ → X →L[𝕜] X} {d : ℕ → ℕ} {M : ℝ} {ℓ : ℕ → ℝ}

theorem IsSAData.M_nonneg (h : IsSAData T N d M ℓ) : 0 ≤ M :=
  (norm_nonneg T).trans ((le_max_left _ _).trans (h.le_M 0))

theorem IsSAData.norm_T_le (h : IsSAData T N d M ℓ) : ‖T‖ ≤ M :=
  (le_max_left _ _).trans (h.le_M 0)

theorem IsSAData.norm_N_le (h : IsSAData T N d M ℓ) (j : ℕ) : ‖N j‖ ≤ M :=
  (le_max_right _ _).trans (h.le_M j)

/-- Lemma 4.5(a): $`\ell_j \to \infty` and $`\|T - N_j\| \le 1/\ell_j \to 0`. -/
@[blueprint]
theorem IsSAData.lemma_a (h : IsSAData T N d M ℓ) :
    Tendsto ℓ atTop atTop ∧ (∀ j, ‖T - N j‖ ≤ 1 / ℓ j) ∧
      Tendsto (fun j => 1 / ℓ j) atTop (𝓝 0) := by
  have h1 : Tendsto ℓ atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) h.tendsto
    have hd : (1 : ℝ) ≤ (d j : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ d j := by exact_mod_cast h.one_le_d j
      nlinarith
    exact div_le_self (h.ℓ_pos j).le hd
  refine ⟨h1, fun j => ?_, ?_⟩
  · rw [le_div_iff₀ (h.ℓ_pos j)]
    have he : 1 ≤ Real.exp (M * ℓ j) :=
      Real.one_le_exp (mul_nonneg h.M_nonneg (h.ℓ_pos j).le)
    have := h.approx j
    have hpos := h.ℓ_pos j
    have hn : 0 ≤ ‖T - N j‖ := norm_nonneg _
    calc ‖T - N j‖ * ℓ j = ℓ j * 1 * ‖T - N j‖ := by ring
      _ ≤ ℓ j * Real.exp (M * ℓ j) * ‖T - N j‖ := by gcongr
      _ ≤ 1 := this
  · have := tendsto_inv_atTop_zero.comp h1
    simpa only [one_div, Function.comp_def] using this

/-- $`N_j \to T` in operator norm, by Lemma 4.5(a). -/
@[blueprint]
theorem IsSAData.tendsto_N (h : IsSAData T N d M ℓ) : Tendsto N atTop (𝓝 T) := by
  obtain ⟨-, h2, h3⟩ := h.lemma_a
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h3
  rw [norm_sub_rev]; exact h2 j

/-- The estimate in the proof of Lemma 4.5(b): if $`\ell_j \ge 1`, then
$$`\|T^{d_j}\|^{1/d_j} \le 2\max\{1, M\}\exp\Bigl(-M\frac{\ell_j}{d_j}\Bigr),`
here stated without the root. -/
@[blueprint]
theorem IsSAData.norm_pow_le (h : IsSAData T N d M ℓ) {j : ℕ} (hℓ1 : 1 ≤ ℓ j) :
    ‖T ^ d j‖ ≤ (2 * max 1 M * Real.exp (-(M * (ℓ j / (d j : ℝ))))) ^ d j := by
  have hd1 : 1 ≤ d j := h.one_le_d j
  have hdR : (0 : ℝ) < d j := by exact_mod_cast hd1
  have hM0 := h.M_nonneg
  -- `‖T - N_j‖ ≤ e^{-Mℓ_j}/ℓ_j ≤ e^{-Mℓ_j}`
  have hTN : ‖T - N j‖ ≤ Real.exp (-(M * ℓ j)) := by
    have := h.approx j
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    have hn : 0 ≤ ‖T - N j‖ := norm_nonneg _
    have he := Real.exp_pos (M * ℓ j)
    calc ‖T - N j‖ * Real.exp (M * ℓ j) = 1 * Real.exp (M * ℓ j) * ‖T - N j‖ := by ring
      _ ≤ ℓ j * Real.exp (M * ℓ j) * ‖T - N j‖ := by gcongr
      _ ≤ 1 := this
  have hexp : Real.exp (-(M * ℓ j)) = Real.exp (-(M * (ℓ j / (d j : ℝ)))) ^ d j := by
    rw [← Real.exp_natCast_mul]; congr 1; field_simp
  have hmax1 : (1 : ℝ) ≤ max 1 M := le_max_left _ _
  calc ‖T ^ d j‖ = ‖T ^ d j - N j ^ d j‖ := by rw [h.nilp j, sub_zero]
    _ ≤ d j * M ^ (d j - 1) * ‖T - N j‖ := norm_pow_sub_pow_le h.norm_T_le (h.norm_N_le j) _
    _ ≤ 2 ^ d j * (max 1 M) ^ d j * Real.exp (-(M * (ℓ j / (d j : ℝ)))) ^ d j := by
        rw [← hexp]
        have h1 : ((d j : ℕ) : ℝ) ≤ 2 ^ d j := by exact_mod_cast (Nat.lt_two_pow_self).le
        have h2 : M ^ (d j - 1) ≤ (max 1 M) ^ d j :=
          (pow_le_pow_left₀ h.M_nonneg (le_max_right _ _) _).trans
            (pow_le_pow_right₀ hmax1 (Nat.sub_le _ _))
        exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hTN (norm_nonneg _)
          (by positivity)
    _ = (2 * max 1 M * Real.exp (-(M * (ℓ j / (d j : ℝ))))) ^ d j := by
        rw [mul_pow, mul_pow]

/-- Lemma 4.5(b): every $`T \in \mathrm{SA}(X)` is quasinilpotent. -/
@[blueprint]
theorem SA.quasinilpotent (hT : SA T) : Quasinilpotent T := by
  obtain ⟨N, d, M, ℓ, h⟩ := hT
  refine Quasinilpotent.of_forall_exists_pow_le fun ε hε => ?_
  rcases h.M_nonneg.eq_or_lt with hM | hM
  · -- `M = 0`, so `T = 0`
    have hT0 : T = 0 := norm_le_zero_iff.mp (hM ▸ h.norm_T_le)
    exact ⟨1, le_rfl, by simp [hT0, hε.le]⟩
  obtain ⟨hℓ, -, -⟩ := h.lemma_a
  -- `ℓ_j / d_j ≥ ℓ_j / d_j² → ∞`
  have hℓd : Tendsto (fun j => ℓ j / (d j : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) h.tendsto
    have hd1 : (1 : ℝ) ≤ d j := by exact_mod_cast h.one_le_d j
    have hd0 : (0 : ℝ) < d j := by linarith
    rw [div_le_div_iff₀ (by positivity) hd0]
    have := (h.ℓ_pos j).le
    exact mul_le_mul_of_nonneg_left (by nlinarith) this
  have hlim : Tendsto (fun j => 2 * max 1 M * Real.exp (-(M * (ℓ j / (d j : ℝ)))))
      atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hℓd.const_mul_atTop hM)).const_mul
      (2 * max 1 M)
    simpa using this
  have hev := (hlim.eventually (ge_mem_nhds hε)).and (hℓ.eventually_ge_atTop 1)
  obtain ⟨j, hj, hℓ1⟩ := hev.exists
  exact ⟨d j, h.one_le_d j, (h.norm_pow_le hℓ1).trans (pow_le_pow_left₀ (by positivity) hj _)⟩

/-- Lemma 4.5(c): if $`V : X \to Y` is an invertible operator onto a Banach space $`Y` and $`c`
is a non-zero scalar, then $`cVTV^{-1} \in \mathrm{SA}(Y)`, with the constant $`|c|\kappa M` and
the numbers $`\ell_j/(|c|\kappa)`, where $`\kappa = \|V\|\|V^{-1}\|`. -/
@[blueprint]
theorem SA.smul_conj {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (hT : SA T)
    (V : X ≃L[𝕜] Y) {c : 𝕜} (hc : c ≠ 0) :
    SA (c • ((V : X →L[𝕜] Y) ∘L T ∘L (V.symm : Y →L[𝕜] X))) := by
  obtain ⟨N, d, M, ℓ, h⟩ := hT
  -- `κ = ‖V‖ ‖V⁻¹‖` (replaced by `max 1 κ`, which is `κ` unless `X = {0}`)
  set κ : ℝ := max 1 (‖(V : X →L[𝕜] Y)‖ * ‖(V.symm : Y →L[𝕜] X)‖) with hκ
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcκ : 0 < ‖c‖ * κ := by positivity
  have hle : ∀ A : X →L[𝕜] X,
      ‖c • ((V : X →L[𝕜] Y) ∘L A ∘L (V.symm : Y →L[𝕜] X))‖ ≤ ‖c‖ * κ * ‖A‖ := fun A =>
    (norm_smul_conj_le V c A).trans (by gcongr; exact le_max_right _ _)
  refine ⟨fun j => c • ((V : X →L[𝕜] Y) ∘L N j ∘L (V.symm : Y →L[𝕜] X)), d, ‖c‖ * κ * M,
    fun j => ℓ j / (‖c‖ * κ), ?_⟩
  refine ⟨h.one_le_d, fun j => ?_, fun j => ?_, fun j => div_pos (h.ℓ_pos j) hcκ, fun j => ?_, ?_⟩
  · rw [smul_conj_pow, h.nilp j]
    ext y
    simp
  · exact max_le ((hle T).trans (by gcongr; exact h.norm_T_le))
      ((hle (N j)).trans (by gcongr; exact h.norm_N_le j))
  · have e : c • ((V : X →L[𝕜] Y) ∘L T ∘L (V.symm : Y →L[𝕜] X))
        - c • ((V : X →L[𝕜] Y) ∘L N j ∘L (V.symm : Y →L[𝕜] X))
        = c • ((V : X →L[𝕜] Y) ∘L (T - N j) ∘L (V.symm : Y →L[𝕜] X)) := by
      ext y; simp [smul_sub]
    rw [e]
    have hexp : ‖c‖ * κ * M * (ℓ j / (‖c‖ * κ)) = M * ℓ j := by field_simp
    rw [hexp]
    have hpos : 0 ≤ ℓ j / (‖c‖ * κ) * Real.exp (M * ℓ j) :=
      mul_nonneg (div_pos (h.ℓ_pos j) hcκ).le (Real.exp_pos _).le
    calc ℓ j / (‖c‖ * κ) * Real.exp (M * ℓ j)
          * ‖c • ((V : X →L[𝕜] Y) ∘L (T - N j) ∘L (V.symm : Y →L[𝕜] X))‖
        ≤ ℓ j / (‖c‖ * κ) * Real.exp (M * ℓ j) * (‖c‖ * κ * ‖T - N j‖) :=
          mul_le_mul_of_nonneg_left (hle _) hpos
      _ = ℓ j * Real.exp (M * ℓ j) * ‖T - N j‖ := by field_simp
      _ ≤ 1 := h.approx j
  · have := h.tendsto.atTop_div_const hcκ
    refine this.congr fun j => ?_
    ring

universe w in
/-- Let $`T \in \mathrm{SA}(X)`, with $`N_j, d_j, M, \ell_j` as in Definition 4.4.
(a) $`\ell_j \to \infty` and $`\|T - N_j\| \le 1/\ell_j \to 0`.
(b) $`T` is quasinilpotent.
(c) If $`V : X \to Y` is an invertible operator onto a Banach space $`Y`, and $`c` is a non-zero
scalar, then $`cVTV^{-1} \in \mathrm{SA}(Y)`. -/
@[blueprint "lem:SA-qn"]
theorem IsSAData.properties (h : IsSAData T N d M ℓ) :
    (Tendsto ℓ atTop atTop ∧ (∀ j, ‖T - N j‖ ≤ 1 / ℓ j) ∧
      Tendsto (fun j => 1 / ℓ j) atTop (𝓝 0)) ∧ Quasinilpotent T ∧
    ∀ {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (V : X ≃L[𝕜] Y) {c : 𝕜}, c ≠ 0 →
      SA (c • ((V : X →L[𝕜] Y) ∘L T ∘L (V.symm : Y →L[𝕜] X))) :=
  ⟨h.lemma_a, SA.quasinilpotent ⟨N, d, M, ℓ, h⟩, fun V _ hc => SA.smul_conj ⟨N, d, M, ℓ, h⟩ V hc⟩

end SA

section Star

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Condition (∗):
$$`\liminf_{d \to \infty} d^2\|T^d\|^{1/d} = 0.`
The liminf is taken in `ℝ≥0∞`, where it always exists. -/
@[blueprint "eq:star"]
def PowStar (T : X →L[𝕜] X) : Prop :=
  liminf (fun d : ℕ => ENNReal.ofReal ((d : ℝ) ^ 2 * ‖T ^ d‖ ^ (1 / (d : ℝ)))) atTop = 0

/-- Under (∗), $`d^2\|T^d\|^{1/d} < \varepsilon` for infinitely many $`d`. -/
@[blueprint]
theorem PowStar.frequently_lt {T : X →L[𝕜] X} (hT : PowStar T) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 * ‖T ^ d‖ ^ (1 / (d : ℝ)) < ε := by
  have h : liminf (fun d : ℕ => ENNReal.ofReal ((d : ℝ) ^ 2 * ‖T ^ d‖ ^ (1 / (d : ℝ)))) atTop <
      ENNReal.ofReal ε := by
    rw [hT]; exact ENNReal.ofReal_pos.2 hε
  exact (frequently_lt_of_liminf_lt (by isBoundedDefault) h).mono fun d hd =>
    (ENNReal.ofReal_lt_ofReal_iff hε).1 hd

/-- Lemma 4.6(a): if $`T` satisfies (∗), then $`T` is quasinilpotent. -/
@[blueprint]
theorem PowStar.quasinilpotent {T : X →L[𝕜] X} (hT : PowStar T) : Quasinilpotent T := by
  refine Quasinilpotent.of_forall_exists_pow_le fun ε hε => ?_
  obtain ⟨d, hd, hd1⟩ := ((hT.frequently_lt hε).and_eventually (eventually_ge_atTop 1)).exists
  refine ⟨d, hd1, ?_⟩
  have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hd1)
  have h2 : ‖T ^ d‖ ^ (1 / (d : ℝ)) ≤ ε :=
    (le_mul_of_one_le_left (by positivity) h1).trans hd.le
  calc ‖T ^ d‖ = (‖T ^ d‖ ^ (1 / (d : ℝ))) ^ d := by
        rw [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)]
    _ ≤ ε ^ d := pow_le_pow_left₀ (by positivity) h2 d

/-- A criterion for (∗): it suffices that for every $`\varepsilon > 0` there is some $`d \ge 1`
with $`d^2\|T^d\|^{1/d} < \varepsilon`. If $`T` is nilpotent, (∗) is clear. Otherwise the
numbers $`d^2\|T^d\|^{1/d}`, $`d \ge 1`, are positive, and choosing $`\varepsilon` below the
first $`n` of them forces $`d > n`. -/
@[blueprint]
theorem PowStar.of_forall_exists {T : X →L[𝕜] X}
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ^ 2 * ‖T ^ d‖ ^ (1 / (d : ℝ)) < ε) :
    PowStar T := by
  set f : ℕ → ℝ := fun d => (d : ℝ) ^ 2 * ‖T ^ d‖ ^ (1 / (d : ℝ)) with hf
  suffices hfr : ∀ ε : ℝ, 0 < ε → ∃ᶠ d in atTop, f d < ε by
    refine nonpos_iff_eq_zero.1 (le_of_forall_gt fun c hc => ?_)
    obtain ⟨r, -, hr0, hrc⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
    refine lt_of_le_of_lt (liminf_le_of_frequently_le ((hfr r (ENNReal.ofReal_pos.1 hr0)).mono
      fun d hd => ENNReal.ofReal_le_ofReal hd.le) (by isBoundedDefault)) hrc
  intro ε hε
  by_cases hnil : ∃ n, T ^ n = 0
  · obtain ⟨n, hn⟩ := hnil
    refine Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop (max n 1)] with d hd
    have hTd : T ^ d = 0 := pow_eq_zero_of_le (le_of_max_le_left hd) hn
    have hd0 : (1 / (d : ℝ)) ≠ 0 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast le_of_max_le_right hd
      positivity
    simpa only [hf, hTd, norm_zero, Real.zero_rpow hd0, mul_zero] using hε
  simp only [not_exists] at hnil
  have hpos : ∀ d, 1 ≤ d → 0 < f d := fun d hd => by
    have : 0 < ‖T ^ d‖ := norm_pos_iff.2 (hnil d)
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  rw [frequently_atTop]
  intro n
  set s := Finset.Icc 1 (n + 1)
  have hs : s.Nonempty := ⟨1, by simp [s]⟩
  have hδ : 0 < min ε (s.inf' hs f) :=
    lt_min hε ((Finset.lt_inf'_iff hs).2 fun d hd => hpos d (Finset.mem_Icc.1 hd).1)
  obtain ⟨d, hd1, hd⟩ := h _ hδ
  refine ⟨d, ?_, hd.trans_le (min_le_left _ _)⟩
  by_contra hdn
  have hds : d ∈ s := Finset.mem_Icc.2 ⟨hd1, by omega⟩
  exact (hd.trans_le ((min_le_right _ _).trans (Finset.inf'_le f hds))).false

/-- Lemma 4.6(b): every $`T \in \mathrm{SA}(X)` satisfies (∗). By the estimate in the proof of
Lemma 4.5(b), and as $`\ell_j/d_j^2 \to \infty`,
$$`d_j^2\|T^{d_j}\|^{1/d_j} \le 2\max\{1,M\}\,d_j^2\exp\Bigl(-M\,\frac{\ell_j}{d_j^2}\,d_j\Bigr)`
is small for large $`j`, uniformly in $`d_j`, because $`d_j^2 \le e^{2d_j}`. -/
@[blueprint]
theorem SA.powStar {T : X →L[𝕜] X} (hT : SA T) : PowStar T := by
  obtain ⟨N, d, M, ℓ, h⟩ := hT
  refine PowStar.of_forall_exists fun ε hε => ?_
  rcases h.M_nonneg.eq_or_lt with hM | hM
  · have hT0 : T = 0 := norm_le_zero_iff.mp (hM ▸ h.norm_T_le)
    exact ⟨1, le_rfl, by simp [hT0, hε]⟩
  set c := 2 * max 1 M with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨L, hL, hL0⟩ := (((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul c).eventually
    (gt_mem_nhds (by simpa using hε))).and (eventually_ge_atTop 0)).exists
  obtain ⟨j, hj, hℓ1⟩ := ((h.tendsto.eventually_ge_atTop ((2 + L) / M)).and
    (h.lemma_a.1.eventually_ge_atTop 1)).exists
  refine ⟨d j, h.one_le_d j, ?_⟩
  have hd1 : (1 : ℝ) ≤ d j := by exact_mod_cast h.one_le_d j
  -- the `d_j`-th root of the estimate of Lemma 4.5(b)
  have hroot : ‖T ^ d j‖ ^ (1 / (d j : ℝ)) ≤ c * Real.exp (-(M * (ℓ j / (d j : ℝ)))) := by
    calc ‖T ^ d j‖ ^ (1 / (d j : ℝ))
        ≤ ((c * Real.exp (-(M * (ℓ j / (d j : ℝ))))) ^ d j) ^ (1 / (d j : ℝ)) :=
          Real.rpow_le_rpow (norm_nonneg _) (h.norm_pow_le hℓ1) (by positivity)
      _ = c * Real.exp (-(M * (ℓ j / (d j : ℝ)))) := by
          rw [one_div]
          exact Real.pow_rpow_inv_natCast (by positivity) (by have := h.one_le_d j; omega)
  -- `M ℓ_j / d_j ≥ (2 + L) d_j ≥ 2 d_j + L`
  have hexp : 2 * (d j : ℝ) + L ≤ M * (ℓ j / (d j : ℝ)) := by
    have e : M * (ℓ j / (d j : ℝ)) = M * (ℓ j / (d j : ℝ) ^ 2) * d j := by field_simp
    rw [e]
    have := (div_le_iff₀' hM).1 hj
    nlinarith
  -- `d_j² ≤ e^{2 d_j}`
  have hsq : (d j : ℝ) ^ 2 ≤ Real.exp (2 * d j) := by
    have := Real.add_one_le_exp (d j : ℝ)
    rw [show (2 : ℝ) * d j = d j + d j by ring, Real.exp_add]
    nlinarith
  calc (d j : ℝ) ^ 2 * ‖T ^ d j‖ ^ (1 / (d j : ℝ))
      ≤ Real.exp (2 * d j) * (c * Real.exp (-(2 * d j + L))) :=
        mul_le_mul hsq (hroot.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (neg_le_neg hexp)) hc0.le)) (by positivity) (by positivity)
    _ = c * Real.exp (-L) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
    _ < ε := hL

end Star

/-! ### The weighted shift of Lemma 4.6(c)

The paper's basis vectors $`e_k`, $`k \ge 1`, are here $`e_{k-1}`, so that
$`We_k = (k+1)^{-3}e_{k+1}` for $`k \ge 0`. -/

section WeightedShift

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The sequence $`(0, \dots, 0, a_0x_0, a_1x_1, \dots)` with $`m` leading zeros. -/
def shiftSeq (m : ℕ) (a x : ℕ → 𝕜) : ℕ → 𝕜 :=
  fun n => if m ≤ n then a (n - m) * x (n - m) else 0

theorem sum_norm_shiftSeq_sq_le (m : ℕ) {a : ℕ → 𝕜} {C : ℝ} (ha : ∀ k, ‖a k‖ ≤ C)
    (x : ℕ → 𝕜) (s : Finset ℕ) :
    ∑ n ∈ s, ‖shiftSeq m a x n‖ ^ 2
      ≤ C ^ 2 * ∑ k ∈ (s.filter (m ≤ ·)).image (· - m), ‖x k‖ ^ 2 := by
  have e : ∀ n, ‖shiftSeq m a x n‖ ^ 2 = if m ≤ n then ‖a (n - m) * x (n - m)‖ ^ 2 else 0 :=
    fun n => by unfold shiftSeq; split_ifs <;> simp
  simp_rw [e]
  rw [← Finset.sum_filter, Finset.sum_image fun i hi j hj hij => by
    simp only [Finset.mem_coe, Finset.mem_filter] at hi hj; omega, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha _) 2) (by positivity)

theorem lp.sum_norm_sq_le (x : lp (fun _ : ℕ => 𝕜) 2) (t : Finset ℕ) :
    ∑ k ∈ t, ‖(x : ℕ → 𝕜) k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x t

theorem memℓp_shiftSeq (m : ℕ) {a : ℕ → 𝕜} {C : ℝ} (ha : ∀ k, ‖a k‖ ≤ C)
    (x : lp (fun _ : ℕ => 𝕜) 2) : Memℓp (shiftSeq m a x) 2 :=
  memℓp_gen' (C := C ^ 2 * ‖x‖ ^ 2) fun s => by
    simpa using (sum_norm_shiftSeq_sq_le m ha x s).trans
      (mul_le_mul_of_nonneg_left (lp.sum_norm_sq_le x _) (sq_nonneg C))

theorem norm_le_of_coe_eq_shiftSeq {m : ℕ} {a : ℕ → 𝕜} {C : ℝ} (ha : ∀ k, ‖a k‖ ≤ C)
    {x y : lp (fun _ : ℕ => 𝕜) 2} (h : (y : ℕ → 𝕜) = shiftSeq m a x) : ‖y‖ ≤ C * ‖x‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (ha 0)
  refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (by positivity) fun s => ?_
  have := (sum_norm_shiftSeq_sq_le m ha x s).trans
    (mul_le_mul_of_nonneg_left (lp.sum_norm_sq_le x _) (sq_nonneg C))
  simpa [h, mul_pow] using this

/-- The weights $`\prod_{i<d}(k+i+1)^{-3}` of $`W^d`. -/
def invCubeWeight (d k : ℕ) : 𝕜 := ∏ i ∈ Finset.range d, (((k + i + 1 : ℕ) : 𝕜) ^ 3)⁻¹

theorem norm_invCubeWeight (d k : ℕ) :
    ‖(invCubeWeight d k : 𝕜)‖ = ∏ i ∈ Finset.range d, (((k + i + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
  simp only [invCubeWeight, norm_prod, norm_inv, norm_pow, RCLike.norm_natCast]

theorem prod_inv_cube_eq_factorial (d : ℕ) :
    ∏ i ∈ Finset.range d, (((0 + i + 1 : ℕ) : ℝ) ^ 3)⁻¹ = ((d ! : ℝ) ^ 3)⁻¹ := by
  simp only [zero_add]
  rw [Finset.prod_inv_distrib, Finset.prod_pow, ← Nat.cast_prod,
    Finset.prod_range_add_one_eq_factorial]

theorem norm_invCubeWeight_le (d k : ℕ) : ‖(invCubeWeight d k : 𝕜)‖ ≤ ((d ! : ℝ) ^ 3)⁻¹ := by
  rw [norm_invCubeWeight, ← prod_inv_cube_eq_factorial]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 3)
  exact_mod_cast (by omega : 0 + i + 1 ≤ k + i + 1)

/-- The weighted shift $`W` of Lemma 4.6(c) on $`\ell^2`. -/
noncomputable def invCubeShift : lp (fun _ : ℕ => 𝕜) 2 →L[𝕜] lp (fun _ : ℕ => 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨shiftSeq 1 (invCubeWeight 1) x,
        memℓp_shiftSeq 1 (fun k => norm_invCubeWeight_le 1 k) x⟩
      map_add' := fun x y => lp.ext <| funext fun n => by
        change shiftSeq 1 _ (⇑(x + y)) n = shiftSeq 1 _ ⇑x n + shiftSeq 1 _ ⇑y n
        simp only [shiftSeq, lp.coeFn_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c x => lp.ext <| funext fun n => by
        change shiftSeq 1 _ (⇑(c • x)) n = c * shiftSeq 1 _ ⇑x n
        simp only [shiftSeq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring }
    ((1 ! : ℝ) ^ 3)⁻¹ fun x => norm_le_of_coe_eq_shiftSeq (fun k => norm_invCubeWeight_le 1 k) rfl

theorem coe_invCubeShift (x : lp (fun _ : ℕ => 𝕜) 2) :
    ((invCubeShift x : lp (fun _ : ℕ => 𝕜) 2) : ℕ → 𝕜) = shiftSeq 1 (invCubeWeight 1) x :=
  rfl

theorem coe_invCubeShift_pow (d : ℕ) (x : lp (fun _ : ℕ => 𝕜) 2) :
    (((invCubeShift ^ d) x : lp (fun _ : ℕ => 𝕜) 2) : ℕ → 𝕜) = shiftSeq d (invCubeWeight d) x := by
  induction d with
  | zero => funext n; simp [shiftSeq, invCubeWeight]
  | succ d ih =>
    funext n
    rw [pow_succ', mul_apply_eq_comp, coe_invCubeShift]
    rcases Nat.lt_or_ge n (d + 1) with hn | hn
    · have h1 : ¬ d + 1 ≤ n := by omega
      by_cases h0 : 1 ≤ n
      · have h2 : ¬ d ≤ n - 1 := by omega
        simp [shiftSeq, ih, h0, h1, h2]
      · simp [shiftSeq, h0, h1]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + (d + 1) := ⟨n - (d + 1), by omega⟩
      have e1 : k + (d + 1) - 1 = k + d := by omega
      simp only [shiftSeq, ih, e1, show 1 ≤ k + (d + 1) by omega, le_add_iff_nonneg_left,
        zero_le, Nat.add_sub_cancel, ite_true, invCubeWeight, Finset.prod_range_succ,
        Finset.prod_range_zero, one_mul]
      push_cast
      ring

/-- $`\|W^d\| = (d!)^{-3}`: the bound from above holds since $`W^d` is the $`d`-fold shift with
weights $`\prod_{i=k+1}^{k+d} i^{-3} \le (d!)^{-3}`, and equality is attained at $`e_0`. -/
@[blueprint]
theorem norm_invCubeShift_pow (d : ℕ) :
    ‖(invCubeShift ^ d : lp (fun _ : ℕ => 𝕜) 2 →L[𝕜] lp (fun _ : ℕ => 𝕜) 2)‖
      = ((d ! : ℝ) ^ 3)⁻¹ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x =>
    norm_le_of_coe_eq_shiftSeq (norm_invCubeWeight_le d) (coe_invCubeShift_pow d x)) ?_
  set e : lp (fun _ : ℕ => 𝕜) 2 := lp.single 2 0 1
  have he : ‖e‖ = 1 := by rw [lp.norm_single (by norm_num)]; simp
  calc ((d ! : ℝ) ^ 3)⁻¹ = ‖(((invCubeShift ^ d) e : lp (fun _ : ℕ => 𝕜) 2) : ℕ → 𝕜) d‖ := by
        rw [coe_invCubeShift_pow, ← prod_inv_cube_eq_factorial, ← norm_invCubeWeight (𝕜 := 𝕜)]
        simp [shiftSeq, e, lp.single_apply]
    _ ≤ ‖(invCubeShift ^ d) e‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖invCubeShift ^ d‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖invCubeShift ^ d‖ := by rw [he, mul_one]

/-- First half of Lemma 4.6(c): $`W` satisfies (∗), since $`d! \ge (d/e)^d` gives
$`d^2\|W^d\|^{1/d} \le d^2(e/d)^3 = e^3/d`. -/
@[blueprint]
theorem powStar_invCubeShift :
    PowStar (invCubeShift : lp (fun _ : ℕ => 𝕜) 2 →L[𝕜] lp (fun _ : ℕ => 𝕜) 2) := by
  refine PowStar.of_forall_exists fun ε hε => ?_
  obtain ⟨d, hd⟩ := exists_nat_gt (Real.exp 3 / ε)
  have hd0 : (0 : ℝ) < d := lt_of_le_of_lt (by positivity) hd
  have hd1 : 1 ≤ d := by exact_mod_cast hd0
  refine ⟨d, hd1, ?_⟩
  rw [norm_invCubeShift_pow]
  -- `d! ≥ d^d / e^d`
  have hfac : (d : ℝ) ^ d / Real.exp d ≤ d ! := by
    have := Real.pow_div_factorial_le_exp (d : ℝ) hd0.le d
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hb : ((d ! : ℝ) ^ 3)⁻¹ ≤ ((Real.exp 1 / d) ^ 3) ^ d := by
    rw [← pow_mul, mul_comm, pow_mul, div_pow, Real.exp_one_pow, ← inv_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hfac 3)
  have hroot : (((d ! : ℝ) ^ 3)⁻¹) ^ (1 / (d : ℝ)) ≤ (Real.exp 1 / d) ^ 3 := by
    calc (((d ! : ℝ) ^ 3)⁻¹) ^ (1 / (d : ℝ)) ≤ (((Real.exp 1 / d) ^ 3) ^ d) ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hb (by positivity)
      _ = (Real.exp 1 / d) ^ 3 := by
          rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) (by omega)
  calc (d : ℝ) ^ 2 * (((d ! : ℝ) ^ 3)⁻¹) ^ (1 / (d : ℝ)) ≤ (d : ℝ) ^ 2 * (Real.exp 1 / d) ^ 3 :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = Real.exp 3 / d := by
        rw [div_pow, Real.exp_one_pow]; field_simp; norm_num
    _ < ε := by rw [div_lt_iff₀ hd0]; rw [div_lt_iff₀ hε] at hd; linarith

/-- Second half of Lemma 4.6(c): $`W \notin \mathrm{SA}(\ell^2)`. By the estimate in the proof of
Lemma 4.5(b), $`d_j^{-3} \le \|W^{d_j}\|^{1/d_j} \le 2\max\{1,M\}\exp(-M\ell_j/d_j)`, which is
impossible for large $`j`, as $`M\ell_j/d_j \ge (3 + 2\max\{1,M\})d_j` and $`d^3 \le e^{3d}`. -/
@[blueprint]
theorem not_sa_invCubeShift :
    ¬ SA (invCubeShift : lp (fun _ : ℕ => 𝕜) 2 →L[𝕜] lp (fun _ : ℕ => 𝕜) 2) := by
  rintro ⟨N, d, M, ℓ, h⟩
  rcases h.M_nonneg.eq_or_lt with hM | hM
  · have hW := hM ▸ h.norm_T_le
    have h1 := norm_invCubeShift_pow (𝕜 := 𝕜) 1
    rw [pow_one] at h1
    rw [h1] at hW
    norm_num at hW
  set c := 2 * max 1 M with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨j, hj, hℓ1⟩ := ((h.tendsto.eventually_ge_atTop ((3 + c) / M)).and
    (h.lemma_a.1.eventually_ge_atTop 1)).exists
  set D : ℝ := ((d j : ℕ) : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast h.one_le_d j
  have hdne : d j ≠ 0 := by have := h.one_le_d j; omega
  -- `(d_j^{-3})^{d_j} ≤ (d_j!)^{-3} = ‖W^{d_j}‖`
  have hlow : ((D ^ 3)⁻¹) ^ d j ≤ ‖(invCubeShift (𝕜 := 𝕜)) ^ d j‖ := by
    rw [norm_invCubeShift_pow, inv_pow, ← pow_mul, mul_comm, pow_mul]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (by rw [hD]; exact_mod_cast Nat.factorial_le_pow (d j)) 3)
  have hroot : (D ^ 3)⁻¹ ≤ c * Real.exp (-(M * (ℓ j / D))) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) hdne).1
      (hlow.trans (h.norm_pow_le hℓ1))
  -- `M ℓ_j / d_j ≥ (3 + c) d_j ≥ 3 d_j + c`
  have hexp : 3 * D + c ≤ M * (ℓ j / D) := by
    have e : M * (ℓ j / D) = M * (ℓ j / D ^ 2) * D := by field_simp
    rw [e]
    have := (div_le_iff₀' hM).1 hj
    nlinarith
  have hcube : D ^ 3 ≤ Real.exp (3 * D) := by
    have := Real.add_one_le_exp D
    calc D ^ 3 ≤ Real.exp D ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = Real.exp (3 * D) := by rw [← Real.exp_natCast_mul]; norm_num
  have hce : c * Real.exp (-c) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos c)]
    linarith [Real.add_one_le_exp c]
  have : (D ^ 3)⁻¹ < (D ^ 3)⁻¹ := calc
    (D ^ 3)⁻¹ ≤ c * Real.exp (-(3 * D + c)) :=
        hroot.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hexp)) hc0.le)
    _ = c * Real.exp (-c) * Real.exp (-(3 * D)) := by rw [neg_add, Real.exp_add]; ring
    _ < 1 * Real.exp (-(3 * D)) := mul_lt_mul_of_pos_right hce (Real.exp_pos _)
    _ ≤ (D ^ 3)⁻¹ := by
        rw [one_mul, Real.exp_neg]; exact inv_anti₀ (by positivity) hcube
  exact lt_irrefl _ this

end WeightedShift

universe u v in
/-- Let $`T \in \mathcal{B}(X)`.
(a) If $`T` satisfies (∗), then $`T` is quasinilpotent.
(b) If $`T \in \mathrm{SA}(X)`, then $`T` satisfies (∗).
(c) The weighted shift $`We_k = k^{-3}e_{k+1}` $`(k \ge 1)` on $`\ell^2` satisfies (∗), but it
does not belong to $`\mathrm{SA}(\ell^2)`. -/
@[blueprint "lem:star"]
theorem powStar_lemma :
    (∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      {T : X →L[𝕜] X}, (PowStar T → Quasinilpotent T) ∧ (SA T → PowStar T)) ∧
    ∀ {𝕜 : Type u} [RCLike 𝕜],
      PowStar (invCubeShift : lp (fun _ : ℕ => 𝕜) 2 →L[𝕜] lp (fun _ : ℕ => 𝕜) 2) ∧
      ¬ SA (invCubeShift : lp (fun _ : ℕ => 𝕜) 2 →L[𝕜] lp (fun _ : ℕ => 𝕜) 2) :=
  ⟨⟨PowStar.quasinilpotent, SA.powStar⟩, ⟨powStar_invCubeShift, not_sa_invCubeShift⟩⟩

end ConvexISP
