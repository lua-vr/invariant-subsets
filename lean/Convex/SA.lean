/-
§4.b of `convex-ISP-05.tex`: super-fast nilpotent approximation
(Definition 4.4 `def:SA`, Lemma 4.5 `lem:SA-qn`).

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

/-- Telescoping estimate used in Lemma 4.5(b) and in Proposition 4.7: if `‖A‖, ‖B‖ ≤ M`, then
`‖A^n - B^n‖ ≤ n M^{n-1} ‖A - B‖`, from `A^n - B^n = ∑_{k<n} A^k (A-B) B^{n-1-k}`. -/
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

/-- If for every `ε > 0` there is `d ≥ 1` with `‖T^d‖^{1/d} ≤ ε`, then `‖T^n‖^{1/n} → 0`
(the step `r(T) = inf_k ‖T^k‖^{1/k}` in the proof of Lemma 4.5(b)). -/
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

/-- The data of Definition 4.4 (`def:SA`): operators `N_j`, integers `d_j ≥ 1` with
`N_j^{d_j} = 0`, a constant `M ≥ sup_j max{‖T‖, ‖N_j‖}` and numbers `ℓ_j > 0` such that
`ℓ_j e^{Mℓ_j} ‖T - N_j‖ ≤ 1` for all `j` and `ℓ_j / d_j² → ∞` (4.3, `eq:SA`). -/
structure IsSAData (T : X →L[𝕜] X) (N : ℕ → X →L[𝕜] X) (d : ℕ → ℕ) (M : ℝ) (ℓ : ℕ → ℝ) :
    Prop where
  one_le_d : ∀ j, 1 ≤ d j
  nilp : ∀ j, N j ^ d j = 0
  le_M : ∀ j, max ‖T‖ ‖N j‖ ≤ M
  ℓ_pos : ∀ j, 0 < ℓ j
  approx : ∀ j, ℓ j * Real.exp (M * ℓ j) * ‖T - N j‖ ≤ 1
  tendsto : Tendsto (fun j => ℓ j / (d j : ℝ) ^ 2) atTop atTop

/-- **Definition 4.4** (`def:SA`): `T ∈ SA(X)`, `T` is super-fast approximable by nilpotents. -/
def SA (T : X →L[𝕜] X) : Prop :=
  ∃ (N : ℕ → X →L[𝕜] X) (d : ℕ → ℕ) (M : ℝ) (ℓ : ℕ → ℝ), IsSAData T N d M ℓ

variable {T : X →L[𝕜] X} {N : ℕ → X →L[𝕜] X} {d : ℕ → ℕ} {M : ℝ} {ℓ : ℕ → ℝ}

theorem IsSAData.M_nonneg (h : IsSAData T N d M ℓ) : 0 ≤ M :=
  (norm_nonneg T).trans ((le_max_left _ _).trans (h.le_M 0))

theorem IsSAData.norm_T_le (h : IsSAData T N d M ℓ) : ‖T‖ ≤ M :=
  (le_max_left _ _).trans (h.le_M 0)

theorem IsSAData.norm_N_le (h : IsSAData T N d M ℓ) (j : ℕ) : ‖N j‖ ≤ M :=
  (le_max_right _ _).trans (h.le_M j)

/-- **Lemma 4.5 (a)** (`lem:SA-qn`): `ℓ_j → ∞` and `‖T - N_j‖ ≤ 1/ℓ_j → 0`. -/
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

/-- `N_j → T` in operator norm (from Lemma 4.5(a)). -/
theorem IsSAData.tendsto_N (h : IsSAData T N d M ℓ) : Tendsto N atTop (𝓝 T) := by
  obtain ⟨-, h2, h3⟩ := h.lemma_a
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h3
  rw [norm_sub_rev]; exact h2 j

/-- **Lemma 4.5 (b)** (`lem:SA-qn`): every `T ∈ SA(X)` is quasinilpotent. -/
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
  refine ⟨d j, h.one_le_d j, ?_⟩
  have hd1 : 1 ≤ d j := h.one_le_d j
  have hdR : (0 : ℝ) < d j := by exact_mod_cast hd1
  have hℓpos := h.ℓ_pos j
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
          (pow_le_pow_left₀ hM.le (le_max_right _ _) _).trans
            (pow_le_pow_right₀ hmax1 (Nat.sub_le _ _))
        exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hTN (norm_nonneg _)
          (by positivity)
    _ = (2 * max 1 M * Real.exp (-(M * (ℓ j / (d j : ℝ))))) ^ d j := by
        rw [mul_pow, mul_pow]
    _ ≤ ε ^ d j := pow_le_pow_left₀ (by positivity) hj _

/-- **Lemma 4.5 (c)** (`lem:SA-qn`): if `V : X → Y` is an invertible operator onto a Banach
space `Y` and `c` is a non-zero scalar, then `c V T V⁻¹ ∈ SA(Y)`. -/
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

end SA

end ConvexISP
